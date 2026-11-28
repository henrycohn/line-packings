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
private def box17503_15_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1231_right.bind (run row17503Orientation.signs 6 0x903175a891a8a08184318031))).map Grid.toRows)
private def box17503_15_gram1277_run0 : Option (Grid 11) := box17503_15_gram1277_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1277_run0_eq : (box17503_15_gram1231_right.bind (run row17503Orientation.signs 6 0x903175a891a8a08184318031)) = box17503_15_gram1277_run0 := by decide +kernel

private theorem box17503_15_gram1277_run : box17503_15_gram1231_right.bind (run row17503Orientation.signs 6 0x903175a891a8a08184318031) = box17503_15_gram1277_run0 :=
  box17503_15_gram1277_run0_eq

private def box17503_15_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1277_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1277_left : Option (Grid 11) := box17503_15_gram1277_leftRows.map Grid.ofRows
private theorem box17503_15_gram1277_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1277_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1277_left := by decide +kernel

private def box17503_15_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1277_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1277_right : Option (Grid 11) := box17503_15_gram1277_rightRows.map Grid.ofRows
private theorem box17503_15_gram1277_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1277_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1277_right := by decide +kernel

private def box17503_15_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1277_left.bind (run row17503Orientation.signs 2 0xa31084a1))).map Grid.toRows)
private def box17503_15_gram1278_run0 : Option (Grid 11) := box17503_15_gram1278_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1278_run0_eq : (box17503_15_gram1277_left.bind (run row17503Orientation.signs 2 0xa31084a1)) = box17503_15_gram1278_run0 := by decide +kernel

private theorem box17503_15_gram1278_run : box17503_15_gram1277_left.bind (run row17503Orientation.signs 2 0xa31084a1) = box17503_15_gram1278_run0 :=
  box17503_15_gram1278_run0_eq

private def box17503_15_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1278_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1278_left : Option (Grid 11) := box17503_15_gram1278_leftRows.map Grid.ofRows
private theorem box17503_15_gram1278_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1278_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1278_left := by decide +kernel

private def box17503_15_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1278_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1278_right : Option (Grid 11) := box17503_15_gram1278_rightRows.map Grid.ofRows
private theorem box17503_15_gram1278_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1278_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1278_right := by decide +kernel

private def box17503_15_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1278_left.bind (run row17503Orientation.signs 8 0x95a87483954354a193814381a94153a891a851a887a184a1))).map Grid.toRows)
private def box17503_15_gram1279_run0 : Option (Grid 11) := box17503_15_gram1279_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1279_run0_eq : (box17503_15_gram1278_left.bind (run row17503Orientation.signs 8 0x95a87483954354a193814381a94153a891a851a887a184a1)) = box17503_15_gram1279_run0 := by decide +kernel

private def box17503_15_gram1279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1279_run0.bind (run row17503Orientation.signs 4 0x95a87483954354a1))).map Grid.toRows)
private def box17503_15_gram1279_run8 : Option (Grid 11) := box17503_15_gram1279_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1279_run8_eq : (box17503_15_gram1279_run0.bind (run row17503Orientation.signs 4 0x95a87483954354a1)) = box17503_15_gram1279_run8 := by decide +kernel

private theorem box17503_15_gram1279_run : box17503_15_gram1278_left.bind (run row17503Orientation.signs 12 0x95a87483954354a193814381a94153a891a851a887a184a1) = box17503_15_gram1279_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x95a87483954354a193814381a94153a891a851a887a184a1 box17503_15_gram1279_run0_eq (box17503_15_gram1279_run8_eq)

private def box17503_15_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1279_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1279_left : Option (Grid 11) := box17503_15_gram1279_leftRows.map Grid.ofRows
private theorem box17503_15_gram1279_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1279_run8 0 0 1 8 (189161105121101) false = box17503_15_gram1279_left := by decide +kernel

private def box17503_15_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1279_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1279_right : Option (Grid 11) := box17503_15_gram1279_rightRows.map Grid.ofRows
private theorem box17503_15_gram1279_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1279_run8 0 0 1 8 (189161105121101) true = box17503_15_gram1279_right := by decide +kernel

private def box17503_15_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1279_left.bind (run row17503Orientation.signs 8 0xa041403154a143815198718384a1a0818031))).map Grid.toRows)
private def box17503_15_gram1280_run0 : Option (Grid 11) := box17503_15_gram1280_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1280_run0_eq : (box17503_15_gram1279_left.bind (run row17503Orientation.signs 8 0xa041403154a143815198718384a1a0818031)) = box17503_15_gram1280_run0 := by decide +kernel

private def box17503_15_gram1280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1280_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram1280_run8 : Option (Grid 11) := box17503_15_gram1280_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1280_run8_eq : (box17503_15_gram1280_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram1280_run8 := by decide +kernel

private theorem box17503_15_gram1280_run : box17503_15_gram1279_left.bind (run row17503Orientation.signs 9 0xa041403154a143815198718384a1a0818031) = box17503_15_gram1280_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa041403154a143815198718384a1a0818031 box17503_15_gram1280_run0_eq (box17503_15_gram1280_run8_eq)

private def box17503_15_gram1280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1280_run8 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1280_left : Option (Grid 11) := box17503_15_gram1280_leftRows.map Grid.ofRows
private theorem box17503_15_gram1280_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1280_run8 0 0 1 10 (109005771662428) false = box17503_15_gram1280_left := by decide +kernel

private def box17503_15_gram1280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1280_run8 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1280_right : Option (Grid 11) := box17503_15_gram1280_rightRows.map Grid.ofRows
private theorem box17503_15_gram1280_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1280_run8 0 0 1 10 (109005771662428) true = box17503_15_gram1280_right := by decide +kernel

private def box17503_15_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1280_left.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a25121a064a961a995a853a897a184a174a1a381a2514251a941a341a04121a0a210))).map Grid.toRows)
private def box17503_15_gram1281_run0 : Option (Grid 11) := box17503_15_gram1281_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1281_run0_eq : (box17503_15_gram1280_left.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a25121a064a961a995a853a897a184a174a1a381a2514251a941a341a04121a0a210)) = box17503_15_gram1281_run0 := by decide +kernel

private def box17503_15_gram1281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1281_run0.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a25121a064a961a995a853a897a184a174a1))).map Grid.toRows)
private def box17503_15_gram1281_run8 : Option (Grid 11) := box17503_15_gram1281_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1281_run8_eq : (box17503_15_gram1281_run0.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a25121a064a961a995a853a897a184a174a1)) = box17503_15_gram1281_run8 := by decide +kernel

private def box17503_15_gram1281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1281_run8.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a251))).map Grid.toRows)
private def box17503_15_gram1281_run16 : Option (Grid 11) := box17503_15_gram1281_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1281_run16_eq : (box17503_15_gram1281_run8.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a251)) = box17503_15_gram1281_run16 := by decide +kernel

private def box17503_15_gram1281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1281_run16.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a341))).map Grid.toRows)
private def box17503_15_gram1281_run24 : Option (Grid 11) := box17503_15_gram1281_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1281_run24_eq : (box17503_15_gram1281_run16.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a341)) = box17503_15_gram1281_run24 := by decide +kernel

private def box17503_15_gram1281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1281_run24.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296))).map Grid.toRows)
private def box17503_15_gram1281_run32 : Option (Grid 11) := box17503_15_gram1281_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1281_run32_eq : (box17503_15_gram1281_run24.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296)) = box17503_15_gram1281_run32 := by decide +kernel

private def box17503_15_gram1281_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1281_run32.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285))).map Grid.toRows)
private def box17503_15_gram1281_run40 : Option (Grid 11) := box17503_15_gram1281_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1281_run40_eq : (box17503_15_gram1281_run32.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285)) = box17503_15_gram1281_run40 := by decide +kernel

private def box17503_15_gram1281_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1281_run40.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a1))).map Grid.toRows)
private def box17503_15_gram1281_run48 : Option (Grid 11) := box17503_15_gram1281_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1281_run48_eq : (box17503_15_gram1281_run40.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a1)) = box17503_15_gram1281_run48 := by decide +kernel

private def box17503_15_gram1281_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1281_run48.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a241))).map Grid.toRows)
private def box17503_15_gram1281_run56 : Option (Grid 11) := box17503_15_gram1281_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1281_run56_eq : (box17503_15_gram1281_run48.bind (run row17503Orientation.signs 8 0x21a7729692762176a2856194645382436372976292a172a142a1a241)) = box17503_15_gram1281_run56 := by decide +kernel

private def box17503_15_gram1281_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1281_run56.bind (run row17503Orientation.signs 6 0x21a7729692762176a2856194))).map Grid.toRows)
private def box17503_15_gram1281_run64 : Option (Grid 11) := box17503_15_gram1281_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1281_run64_eq : (box17503_15_gram1281_run56.bind (run row17503Orientation.signs 6 0x21a7729692762176a2856194)) = box17503_15_gram1281_run64 := by decide +kernel

private theorem box17503_15_gram1281_run : box17503_15_gram1280_left.bind (run row17503Orientation.signs 70 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a25121a064a961a995a853a897a184a174a1a381a2514251a941a341a04121a0a210) = box17503_15_gram1281_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a25121a064a961a995a853a897a184a174a1a381a2514251a941a341a04121a0a210 box17503_15_gram1281_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a25121a064a961a995a853a897a184a174a1 box17503_15_gram1281_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a251 box17503_15_gram1281_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a341 box17503_15_gram1281_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296 box17503_15_gram1281_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285 box17503_15_gram1281_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a1 box17503_15_gram1281_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7729692762176a2856194645382436372976292a172a142a1a241 box17503_15_gram1281_run56_eq (box17503_15_gram1281_run64_eq))))))))

def box17503_15_gram1281 : Tree 11 := .close 70 0x21a7729692762176a2856194645382436372976292a172a142a1a24165212130321072964276a285659292a17261725132518231213032107296a285824392a142a132512130321053a84296a285824375a154a192a142a13251a34121a0321051984296619492a14381a25121a064a961a995a853a897a184a174a1a381a2514251a941a341a04121a0a210
private theorem box17503_15_gram1281_checked : box17503_15_gram1281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1280_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1281_run (by decide +kernel)

private def box17503_15_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1280_right.bind (run row17503Orientation.signs 8 0x321032a82176a285619464827251823142802130321064a932a882a575a1a2514251a94121a0a2104210519886a791a487a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1282_run0 : Option (Grid 11) := box17503_15_gram1282_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1282_run0_eq : (box17503_15_gram1280_right.bind (run row17503Orientation.signs 8 0x321032a82176a285619464827251823142802130321064a932a882a575a1a2514251a94121a0a2104210519886a791a487a184a140a1a381a081)) = box17503_15_gram1282_run0 := by decide +kernel

private def box17503_15_gram1282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1282_run0.bind (run row17503Orientation.signs 8 0x321032a82176a285619464827251823142802130321064a932a882a575a1a2514251a94121a0a2104210))).map Grid.toRows)
private def box17503_15_gram1282_run8 : Option (Grid 11) := box17503_15_gram1282_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1282_run8_eq : (box17503_15_gram1282_run0.bind (run row17503Orientation.signs 8 0x321032a82176a285619464827251823142802130321064a932a882a575a1a2514251a94121a0a2104210)) = box17503_15_gram1282_run8 := by decide +kernel

private def box17503_15_gram1282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1282_run8.bind (run row17503Orientation.signs 8 0x321032a82176a285619464827251823142802130321064a932a8))).map Grid.toRows)
private def box17503_15_gram1282_run16 : Option (Grid 11) := box17503_15_gram1282_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1282_run16_eq : (box17503_15_gram1282_run8.bind (run row17503Orientation.signs 8 0x321032a82176a285619464827251823142802130321064a932a8)) = box17503_15_gram1282_run16 := by decide +kernel

private def box17503_15_gram1282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1282_run16.bind (run row17503Orientation.signs 5 0x321032a82176a2856194))).map Grid.toRows)
private def box17503_15_gram1282_run24 : Option (Grid 11) := box17503_15_gram1282_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1282_run24_eq : (box17503_15_gram1282_run16.bind (run row17503Orientation.signs 5 0x321032a82176a2856194)) = box17503_15_gram1282_run24 := by decide +kernel

private theorem box17503_15_gram1282_run : box17503_15_gram1280_right.bind (run row17503Orientation.signs 29 0x321032a82176a285619464827251823142802130321064a932a882a575a1a2514251a94121a0a2104210519886a791a487a184a140a1a381a081) = box17503_15_gram1282_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321032a82176a285619464827251823142802130321064a932a882a575a1a2514251a94121a0a2104210519886a791a487a184a140a1a381a081 box17503_15_gram1282_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a82176a285619464827251823142802130321064a932a882a575a1a2514251a94121a0a2104210 box17503_15_gram1282_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a82176a285619464827251823142802130321064a932a8 box17503_15_gram1282_run16_eq (box17503_15_gram1282_run24_eq)))

def box17503_15_gram1282 : Tree 11 := .close 29 0x321032a82176a285619464827251823142802130321064a932a882a575a1a2514251a94121a0a2104210519886a791a487a184a140a1a381a081
private theorem box17503_15_gram1282_checked : box17503_15_gram1282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1280_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1282_run (by decide +kernel)

def box17503_15_gram1280 : Tree 11 := .split 9 0xa041403154a143815198718384a1a0818031 1 10 (109005771662428) box17503_15_gram1281 box17503_15_gram1282
private theorem box17503_15_gram1280_checked : box17503_15_gram1280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1279_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1280_run box17503_15_gram1280_left_eq box17503_15_gram1280_right_eq box17503_15_gram1281_checked box17503_15_gram1282_checked

private def box17503_15_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1279_right.bind (run row17503Orientation.signs 8 0x312032a882a5a3844381a25121a0a2105198a381a0818431))).map Grid.toRows)
private def box17503_15_gram1283_run0 : Option (Grid 11) := box17503_15_gram1283_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1283_run0_eq : (box17503_15_gram1279_right.bind (run row17503Orientation.signs 8 0x312032a882a5a3844381a25121a0a2105198a381a0818431)) = box17503_15_gram1283_run0 := by decide +kernel

private def box17503_15_gram1283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1283_run0.bind (run row17503Orientation.signs 4 0x312032a882a5a384))).map Grid.toRows)
private def box17503_15_gram1283_run8 : Option (Grid 11) := box17503_15_gram1283_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1283_run8_eq : (box17503_15_gram1283_run0.bind (run row17503Orientation.signs 4 0x312032a882a5a384)) = box17503_15_gram1283_run8 := by decide +kernel

private theorem box17503_15_gram1283_run : box17503_15_gram1279_right.bind (run row17503Orientation.signs 12 0x312032a882a5a3844381a25121a0a2105198a381a0818431) = box17503_15_gram1283_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x312032a882a5a3844381a25121a0a2105198a381a0818431 box17503_15_gram1283_run0_eq (box17503_15_gram1283_run8_eq)

def box17503_15_gram1283 : Tree 11 := .close 12 0x312032a882a5a3844381a25121a0a2105198a381a0818431
private theorem box17503_15_gram1283_checked : box17503_15_gram1283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1279_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1283_run (by decide +kernel)

def box17503_15_gram1279 : Tree 11 := .split 12 0x95a87483954354a193814381a94153a891a851a887a184a1 1 8 (189161105121101) box17503_15_gram1280 box17503_15_gram1283
private theorem box17503_15_gram1279_checked : box17503_15_gram1279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1278_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1279_run box17503_15_gram1279_left_eq box17503_15_gram1279_right_eq box17503_15_gram1280_checked box17503_15_gram1283_checked

private def box17503_15_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1278_right.bind (run row17503Orientation.signs 4 0x54a1a94153a851a8))).map Grid.toRows)
private def box17503_15_gram1284_run0 : Option (Grid 11) := box17503_15_gram1284_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1284_run0_eq : (box17503_15_gram1278_right.bind (run row17503Orientation.signs 4 0x54a1a94153a851a8)) = box17503_15_gram1284_run0 := by decide +kernel

private theorem box17503_15_gram1284_run : box17503_15_gram1278_right.bind (run row17503Orientation.signs 4 0x54a1a94153a851a8) = box17503_15_gram1284_run0 :=
  box17503_15_gram1284_run0_eq

private def box17503_15_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1284_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1284_left : Option (Grid 11) := box17503_15_gram1284_leftRows.map Grid.ofRows
private theorem box17503_15_gram1284_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1284_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1284_left := by decide +kernel

private def box17503_15_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1284_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1284_right : Option (Grid 11) := box17503_15_gram1284_rightRows.map Grid.ofRows
private theorem box17503_15_gram1284_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1284_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1284_right := by decide +kernel

private def box17503_15_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1284_left.bind (run row17503Orientation.signs 8 0x7451519895a8954375a1438184a19381a0818031))).map Grid.toRows)
private def box17503_15_gram1285_run0 : Option (Grid 11) := box17503_15_gram1285_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1285_run0_eq : (box17503_15_gram1284_left.bind (run row17503Orientation.signs 8 0x7451519895a8954375a1438184a19381a0818031)) = box17503_15_gram1285_run0 := by decide +kernel

private def box17503_15_gram1285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1285_run0.bind (run row17503Orientation.signs 2 0x74515198))).map Grid.toRows)
private def box17503_15_gram1285_run8 : Option (Grid 11) := box17503_15_gram1285_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1285_run8_eq : (box17503_15_gram1285_run0.bind (run row17503Orientation.signs 2 0x74515198)) = box17503_15_gram1285_run8 := by decide +kernel

private theorem box17503_15_gram1285_run : box17503_15_gram1284_left.bind (run row17503Orientation.signs 10 0x7451519895a8954375a1438184a19381a0818031) = box17503_15_gram1285_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x7451519895a8954375a1438184a19381a0818031 box17503_15_gram1285_run0_eq (box17503_15_gram1285_run8_eq)

private def box17503_15_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1285_run8 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1285_left : Option (Grid 11) := box17503_15_gram1285_leftRows.map Grid.ofRows
private theorem box17503_15_gram1285_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1285_run8 0 0 1 10 (109005771662428) false = box17503_15_gram1285_left := by decide +kernel

private def box17503_15_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1285_run8 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1285_right : Option (Grid 11) := box17503_15_gram1285_rightRows.map Grid.ofRows
private theorem box17503_15_gram1285_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1285_run8 0 0 1 10 (109005771662428) true = box17503_15_gram1285_right := by decide +kernel

private def box17503_15_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1285_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a04140314381a25151a884a1))).map Grid.toRows)
private def box17503_15_gram1286_run0 : Option (Grid 11) := box17503_15_gram1286_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1286_run0_eq : (box17503_15_gram1285_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a04140314381a25151a884a1)) = box17503_15_gram1286_run0 := by decide +kernel

private def box17503_15_gram1286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1286_run0.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_15_gram1286_run8 : Option (Grid 11) := box17503_15_gram1286_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1286_run8_eq : (box17503_15_gram1286_run0.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_15_gram1286_run8 := by decide +kernel

private theorem box17503_15_gram1286_run : box17503_15_gram1285_left.bind (run row17503Orientation.signs 10 0xa25121a0a25121a0a04140314381a25151a884a1) = box17503_15_gram1286_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25121a0a04140314381a25151a884a1 box17503_15_gram1286_run0_eq (box17503_15_gram1286_run8_eq)

private def box17503_15_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1286_run8 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram1286_left : Option (Grid 11) := box17503_15_gram1286_leftRows.map Grid.ofRows
private theorem box17503_15_gram1286_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1286_run8 0 0 8 10 (-109005771662428) false = box17503_15_gram1286_left := by decide +kernel

private def box17503_15_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1286_run8 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram1286_right : Option (Grid 11) := box17503_15_gram1286_rightRows.map Grid.ofRows
private theorem box17503_15_gram1286_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1286_run8 0 0 8 10 (-109005771662428) true = box17503_15_gram1286_right := by decide +kernel

private def box17503_15_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1286_left.bind (run row17503Orientation.signs 8 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251213032106194325121a064a9a251a94121a053a891a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1287_run0 : Option (Grid 11) := box17503_15_gram1287_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1287_run0_eq : (box17503_15_gram1286_left.bind (run row17503Orientation.signs 8 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251213032106194325121a064a9a251a94121a053a891a851a8a381a081a25121a0)) = box17503_15_gram1287_run0 := by decide +kernel

private def box17503_15_gram1287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1287_run0.bind (run row17503Orientation.signs 8 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251213032106194325121a064a9a251a941))).map Grid.toRows)
private def box17503_15_gram1287_run8 : Option (Grid 11) := box17503_15_gram1287_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1287_run8_eq : (box17503_15_gram1287_run0.bind (run row17503Orientation.signs 8 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251213032106194325121a064a9a251a941)) = box17503_15_gram1287_run8 := by decide +kernel

private def box17503_15_gram1287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1287_run8.bind (run row17503Orientation.signs 8 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251))).map Grid.toRows)
private def box17503_15_gram1287_run16 : Option (Grid 11) := box17503_15_gram1287_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1287_run16_eq : (box17503_15_gram1287_run8.bind (run row17503Orientation.signs 8 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251)) = box17503_15_gram1287_run16 := by decide +kernel

private def box17503_15_gram1287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1287_run16.bind (run row17503Orientation.signs 8 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251))).map Grid.toRows)
private def box17503_15_gram1287_run24 : Option (Grid 11) := box17503_15_gram1287_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1287_run24_eq : (box17503_15_gram1287_run16.bind (run row17503Orientation.signs 8 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251)) = box17503_15_gram1287_run24 := by decide +kernel

private def box17503_15_gram1287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1287_run24.bind (run row17503Orientation.signs 8 0xa142213032104276a285645274a142a17251325182316521213032107296))).map Grid.toRows)
private def box17503_15_gram1287_run32 : Option (Grid 11) := box17503_15_gram1287_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1287_run32_eq : (box17503_15_gram1287_run24.bind (run row17503Orientation.signs 8 0xa142213032104276a285645274a142a17251325182316521213032107296)) = box17503_15_gram1287_run32 := by decide +kernel

private def box17503_15_gram1287_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1287_run32.bind (run row17503Orientation.signs 7 0xa142213032104276a285645274a1))).map Grid.toRows)
private def box17503_15_gram1287_run40 : Option (Grid 11) := box17503_15_gram1287_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1287_run40_eq : (box17503_15_gram1287_run32.bind (run row17503Orientation.signs 7 0xa142213032104276a285645274a1)) = box17503_15_gram1287_run40 := by decide +kernel

private theorem box17503_15_gram1287_run : box17503_15_gram1286_left.bind (run row17503Orientation.signs 47 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251213032106194325121a064a9a251a94121a053a891a851a8a381a081a25121a0) = box17503_15_gram1287_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251213032106194325121a064a9a251a94121a053a891a851a8a381a081a25121a0 box17503_15_gram1287_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251213032106194325121a064a9a251a941 box17503_15_gram1287_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251 box17503_15_gram1287_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251 box17503_15_gram1287_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa142213032104276a285645274a142a17251325182316521213032107296 box17503_15_gram1287_run32_eq (box17503_15_gram1287_run40_eq)))))

def box17503_15_gram1287 : Tree 11 := .close 47 0xa142213032104276a285645274a142a17251325182316521213032107296a2856592976292a1a251725142513251823121303210729675a192a1a2513251213032106194325121a064a9a251a94121a053a891a851a8a381a081a25121a0
private theorem box17503_15_gram1287_checked : box17503_15_gram1287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1286_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1287_run (by decide +kernel)

private def box17503_15_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1286_right.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130321032512130321064a975a13251a94121a053a891a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1288_run0 : Option (Grid 11) := box17503_15_gram1288_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1288_run0_eq : (box17503_15_gram1286_right.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130321032512130321064a975a13251a94121a053a891a851a8a381a081a25121a0)) = box17503_15_gram1288_run0 := by decide +kernel

private def box17503_15_gram1288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1288_run0.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130321032512130321064a975a13251a941))).map Grid.toRows)
private def box17503_15_gram1288_run8 : Option (Grid 11) := box17503_15_gram1288_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1288_run8_eq : (box17503_15_gram1288_run0.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130321032512130321064a975a13251a941)) = box17503_15_gram1288_run8 := by decide +kernel

private def box17503_15_gram1288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1288_run8.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130))).map Grid.toRows)
private def box17503_15_gram1288_run16 : Option (Grid 11) := box17503_15_gram1288_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1288_run16_eq : (box17503_15_gram1288_run8.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130)) = box17503_15_gram1288_run16 := by decide +kernel

private def box17503_15_gram1288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1288_run16.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296))).map Grid.toRows)
private def box17503_15_gram1288_run24 : Option (Grid 11) := box17503_15_gram1288_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1288_run24_eq : (box17503_15_gram1288_run16.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296)) = box17503_15_gram1288_run24 := by decide +kernel

private def box17503_15_gram1288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1288_run24.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a6926372))).map Grid.toRows)
private def box17503_15_gram1288_run32 : Option (Grid 11) := box17503_15_gram1288_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1288_run32_eq : (box17503_15_gram1288_run24.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a6926372)) = box17503_15_gram1288_run32 := by decide +kernel

private def box17503_15_gram1288_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1288_run32.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a13251))).map Grid.toRows)
private def box17503_15_gram1288_run40 : Option (Grid 11) := box17503_15_gram1288_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1288_run40_eq : (box17503_15_gram1288_run32.bind (run row17503Orientation.signs 8 0x32102176619491a2643272a142a13251)) = box17503_15_gram1288_run40 := by decide +kernel

private theorem box17503_15_gram1288_run : box17503_15_gram1286_right.bind (run row17503Orientation.signs 48 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130321032512130321064a975a13251a94121a053a891a851a8a381a081a25121a0) = box17503_15_gram1288_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130321032512130321064a975a13251a94121a053a891a851a8a381a081a25121a0 box17503_15_gram1288_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130321032512130321064a975a13251a941 box17503_15_gram1288_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130 box17503_15_gram1288_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296 box17503_15_gram1288_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x32102176619491a2643272a142a1325121306120321064a74276a285a6926372 box17503_15_gram1288_run32_eq (box17503_15_gram1288_run40_eq)))))

def box17503_15_gram1288 : Tree 11 := .close 48 0x32102176619491a2643272a142a1325121306120321064a74276a285a692637292a1a251725132518231213032107296976274a192a1a2517251425132512130321032512130321064a975a13251a94121a053a891a851a8a381a081a25121a0
private theorem box17503_15_gram1288_checked : box17503_15_gram1288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1286_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1288_run (by decide +kernel)

def box17503_15_gram1286 : Tree 11 := .split 10 0xa25121a0a25121a0a04140314381a25151a884a1 8 10 (-109005771662428) box17503_15_gram1287 box17503_15_gram1288
private theorem box17503_15_gram1286_checked : box17503_15_gram1286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1285_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1286_run box17503_15_gram1286_left_eq box17503_15_gram1286_right_eq box17503_15_gram1287_checked box17503_15_gram1288_checked

private def box17503_15_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1285_right.bind (run row17503Orientation.signs 8 0x54a1a04140315198a94195a891a891a487a1a081a941))).map Grid.toRows)
private def box17503_15_gram1289_run0 : Option (Grid 11) := box17503_15_gram1289_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1289_run0_eq : (box17503_15_gram1285_right.bind (run row17503Orientation.signs 8 0x54a1a04140315198a94195a891a891a487a1a081a941)) = box17503_15_gram1289_run0 := by decide +kernel

private def box17503_15_gram1289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1289_run0.bind (run row17503Orientation.signs 3 0x54a1a0414031))).map Grid.toRows)
private def box17503_15_gram1289_run8 : Option (Grid 11) := box17503_15_gram1289_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1289_run8_eq : (box17503_15_gram1289_run0.bind (run row17503Orientation.signs 3 0x54a1a0414031)) = box17503_15_gram1289_run8 := by decide +kernel

private theorem box17503_15_gram1289_run : box17503_15_gram1285_right.bind (run row17503Orientation.signs 11 0x54a1a04140315198a94195a891a891a487a1a081a941) = box17503_15_gram1289_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x54a1a04140315198a94195a891a891a487a1a081a941 box17503_15_gram1289_run0_eq (box17503_15_gram1289_run8_eq)

private def box17503_15_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1289_run8 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram1289_left : Option (Grid 11) := box17503_15_gram1289_leftRows.map Grid.ofRows
private theorem box17503_15_gram1289_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1289_run8 0 0 8 10 (-109005771662428) false = box17503_15_gram1289_left := by decide +kernel

private def box17503_15_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1289_run8 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram1289_right : Option (Grid 11) := box17503_15_gram1289_rightRows.map Grid.ofRows
private theorem box17503_15_gram1289_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1289_run8 0 0 8 10 (-109005771662428) true = box17503_15_gram1289_right := by decide +kernel

private def box17503_15_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1289_left.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a951984351a251a94121a095a853a891a851a886a7718387a184a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram1290_run0 : Option (Grid 11) := box17503_15_gram1290_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1290_run0_eq : (box17503_15_gram1289_left.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a951984351a251a94121a095a853a891a851a886a7718387a184a140a1a381a081a251)) = box17503_15_gram1290_run0 := by decide +kernel

private def box17503_15_gram1290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1290_run0.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a951984351a251a94121a095a853a891a851a8))).map Grid.toRows)
private def box17503_15_gram1290_run8 : Option (Grid 11) := box17503_15_gram1290_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1290_run8_eq : (box17503_15_gram1290_run0.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a951984351a251a94121a095a853a891a851a8)) = box17503_15_gram1290_run8 := by decide +kernel

private def box17503_15_gram1290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1290_run8.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a95198))).map Grid.toRows)
private def box17503_15_gram1290_run16 : Option (Grid 11) := box17503_15_gram1290_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1290_run16_eq : (box17503_15_gram1290_run8.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a95198)) = box17503_15_gram1290_run16 := by decide +kernel

private def box17503_15_gram1290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1290_run16.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a1))).map Grid.toRows)
private def box17503_15_gram1290_run24 : Option (Grid 11) := box17503_15_gram1290_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1290_run24_eq : (box17503_15_gram1290_run16.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a1)) = box17503_15_gram1290_run24 := by decide +kernel

private def box17503_15_gram1290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1290_run24.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a3414031648021303210605265714351))).map Grid.toRows)
private def box17503_15_gram1290_run32 : Option (Grid 11) := box17503_15_gram1290_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1290_run32_eq : (box17503_15_gram1290_run24.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a3414031648021303210605265714351)) = box17503_15_gram1290_run32 := by decide +kernel

private def box17503_15_gram1290_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1290_run32.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251))).map Grid.toRows)
private def box17503_15_gram1290_run40 : Option (Grid 11) := box17503_15_gram1290_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1290_run40_eq : (box17503_15_gram1290_run32.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251)) = box17503_15_gram1290_run40 := by decide +kernel

private def box17503_15_gram1290_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1290_run40.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521))).map Grid.toRows)
private def box17503_15_gram1290_run48 : Option (Grid 11) := box17503_15_gram1290_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1290_run48_eq : (box17503_15_gram1290_run40.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521)) = box17503_15_gram1290_run48 := by decide +kernel

private def box17503_15_gram1290_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1290_run48.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571))).map Grid.toRows)
private def box17503_15_gram1290_run56 : Option (Grid 11) := box17503_15_gram1290_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1290_run56_eq : (box17503_15_gram1290_run48.bind (run row17503Orientation.signs 8 0x8064865454a36453a3726372605286a16571)) = box17503_15_gram1290_run56 := by decide +kernel

private def box17503_15_gram1290_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1290_run56.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_15_gram1290_run64 : Option (Grid 11) := box17503_15_gram1290_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1290_run64_eq : (box17503_15_gram1290_run56.bind (run row17503Orientation.signs 1 0x8064)) = box17503_15_gram1290_run64 := by decide +kernel

private theorem box17503_15_gram1290_run : box17503_15_gram1289_left.bind (run row17503Orientation.signs 65 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a951984351a251a94121a095a853a891a851a886a7718387a184a140a1a381a081a251) = box17503_15_gram1290_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a951984351a251a94121a095a853a891a851a886a7718387a184a140a1a381a081a251 box17503_15_gram1290_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a951984351a251a94121a095a853a891a851a8 box17503_15_gram1290_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a95198 box17503_15_gram1290_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a1 box17503_15_gram1290_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a3414031648021303210605265714351 box17503_15_gram1290_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251 box17503_15_gram1290_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521 box17503_15_gram1290_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x8064865454a36453a3726372605286a16571 box17503_15_gram1290_run56_eq (box17503_15_gram1290_run64_eq))))))))

def box17503_15_gram1290 : Tree 11 := .close 65 0x8064865454a36453a3726372605286a16571a2717261a6514351a251725132516521502121306120321053a8619450433251a341403164802130321060526571435132514031502121a06194504375a154a14351a251a041403121a064a961a951984351a251a94121a095a853a891a851a886a7718387a184a140a1a381a081a251
private theorem box17503_15_gram1290_checked : box17503_15_gram1290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1289_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1290_run (by decide +kernel)

private def box17503_15_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1289_right.bind (run row17503Orientation.signs 8 0xa285a25121a08295619492a1a251a041403121a064a995a84351a251a94121a053a891a851a890a8a381a251))).map Grid.toRows)
private def box17503_15_gram1291_run0 : Option (Grid 11) := box17503_15_gram1291_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1291_run0_eq : (box17503_15_gram1289_right.bind (run row17503Orientation.signs 8 0xa285a25121a08295619492a1a251a041403121a064a995a84351a251a94121a053a891a851a890a8a381a251)) = box17503_15_gram1291_run0 := by decide +kernel

private def box17503_15_gram1291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1291_run0.bind (run row17503Orientation.signs 8 0xa285a25121a08295619492a1a251a041403121a064a995a84351a251))).map Grid.toRows)
private def box17503_15_gram1291_run8 : Option (Grid 11) := box17503_15_gram1291_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1291_run8_eq : (box17503_15_gram1291_run0.bind (run row17503Orientation.signs 8 0xa285a25121a08295619492a1a251a041403121a064a995a84351a251)) = box17503_15_gram1291_run8 := by decide +kernel

private def box17503_15_gram1291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1291_run8.bind (run row17503Orientation.signs 6 0xa285a25121a08295619492a1))).map Grid.toRows)
private def box17503_15_gram1291_run16 : Option (Grid 11) := box17503_15_gram1291_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1291_run16_eq : (box17503_15_gram1291_run8.bind (run row17503Orientation.signs 6 0xa285a25121a08295619492a1)) = box17503_15_gram1291_run16 := by decide +kernel

private theorem box17503_15_gram1291_run : box17503_15_gram1289_right.bind (run row17503Orientation.signs 22 0xa285a25121a08295619492a1a251a041403121a064a995a84351a251a94121a053a891a851a890a8a381a251) = box17503_15_gram1291_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa285a25121a08295619492a1a251a041403121a064a995a84351a251a94121a053a891a851a890a8a381a251 box17503_15_gram1291_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa285a25121a08295619492a1a251a041403121a064a995a84351a251 box17503_15_gram1291_run8_eq (box17503_15_gram1291_run16_eq))

private def box17503_15_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1291_run16 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1291_left : Option (Grid 11) := box17503_15_gram1291_leftRows.map Grid.ofRows
private theorem box17503_15_gram1291_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1291_run16 0 0 1 8 (183193870188513) false = box17503_15_gram1291_left := by decide +kernel

private def box17503_15_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1291_run16 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1291_right : Option (Grid 11) := box17503_15_gram1291_rightRows.map Grid.ofRows
private theorem box17503_15_gram1291_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1291_run16 0 0 1 8 (183193870188513) true = box17503_15_gram1291_right := by decide +kernel

private def box17503_15_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1291_left.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a097a875a893a853a851a850a887a3718384a140a1a381a0819081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1292_run0 : Option (Grid 11) := box17503_15_gram1292_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1292_run0_eq : (box17503_15_gram1291_left.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a097a875a893a853a851a850a887a3718384a140a1a381a0819081a251803121a0)) = box17503_15_gram1292_run0 := by decide +kernel

private def box17503_15_gram1292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1292_run0.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a097a875a893a853a851a850a887a37183))).map Grid.toRows)
private def box17503_15_gram1292_run8 : Option (Grid 11) := box17503_15_gram1292_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1292_run8_eq : (box17503_15_gram1292_run0.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a097a875a893a853a851a850a887a37183)) = box17503_15_gram1292_run8 := by decide +kernel

private def box17503_15_gram1292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1292_run8.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a0))).map Grid.toRows)
private def box17503_15_gram1292_run16 : Option (Grid 11) := box17503_15_gram1292_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1292_run16_eq : (box17503_15_gram1292_run8.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a0)) = box17503_15_gram1292_run16 := by decide +kernel

private def box17503_15_gram1292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1292_run16.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a1))).map Grid.toRows)
private def box17503_15_gram1292_run24 : Option (Grid 11) := box17503_15_gram1292_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1292_run24_eq : (box17503_15_gram1292_run16.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a1)) = box17503_15_gram1292_run24 := by decide +kernel

private def box17503_15_gram1292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1292_run24.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296))).map Grid.toRows)
private def box17503_15_gram1292_run32 : Option (Grid 11) := box17503_15_gram1292_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1292_run32_eq : (box17503_15_gram1292_run24.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296)) = box17503_15_gram1292_run32 := by decide +kernel

private def box17503_15_gram1292_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1292_run32.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a251))).map Grid.toRows)
private def box17503_15_gram1292_run40 : Option (Grid 11) := box17503_15_gram1292_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1292_run40_eq : (box17503_15_gram1292_run32.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a172a142a16571a271726163514351a251)) = box17503_15_gram1292_run40 := by decide +kernel

private def box17503_15_gram1292_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1292_run40.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a1))).map Grid.toRows)
private def box17503_15_gram1292_run48 : Option (Grid 11) := box17503_15_gram1292_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1292_run48_eq : (box17503_15_gram1292_run40.bind (run row17503Orientation.signs 8 0x604360926372907297626052634297a192a1)) = box17503_15_gram1292_run48 := by decide +kernel

private def box17503_15_gram1292_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1292_run48.bind (run row17503Orientation.signs 1 0x6043))).map Grid.toRows)
private def box17503_15_gram1292_run56 : Option (Grid 11) := box17503_15_gram1292_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1292_run56_eq : (box17503_15_gram1292_run48.bind (run row17503Orientation.signs 1 0x6043)) = box17503_15_gram1292_run56 := by decide +kernel

private theorem box17503_15_gram1292_run : box17503_15_gram1291_left.bind (run row17503Orientation.signs 57 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a097a875a893a853a851a850a887a3718384a140a1a381a0819081a251803121a0) = box17503_15_gram1292_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a097a875a893a853a851a850a887a3718384a140a1a381a0819081a251803121a0 box17503_15_gram1292_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a097a875a893a853a851a850a887a37183 box17503_15_gram1292_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a0 box17503_15_gram1292_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a1 box17503_15_gram1292_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296 box17503_15_gram1292_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x604360926372907297626052634297a192a172a142a16571a271726163514351a251 box17503_15_gram1292_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x604360926372907297626052634297a192a1 box17503_15_gram1292_run48_eq (box17503_15_gram1292_run56_eq)))))))

def box17503_15_gram1292 : Tree 11 := .close 57 0x604360926372907297626052634297a192a172a142a16571a271726163514351a25172513251652191802130612032104296927671837083a94390a29052605254a192a170a14381a25172513251502121a097a875a893a853a851a850a887a3718384a140a1a381a0819081a251803121a0
private theorem box17503_15_gram1292_checked : box17503_15_gram1292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1291_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1292_run (by decide +kernel)

private def box17503_15_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1291_right.bind (run row17503Orientation.signs 8 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a582a575a121a0a210421061a851a8718387a184a140a1a381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1293_run0 : Option (Grid 11) := box17503_15_gram1293_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1293_run0_eq : (box17503_15_gram1291_right.bind (run row17503Orientation.signs 8 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a582a575a121a0a210421061a851a8718387a184a140a1a381a081a251803121a0)) = box17503_15_gram1293_run0 := by decide +kernel

private def box17503_15_gram1293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1293_run0.bind (run row17503Orientation.signs 8 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a582a575a121a0a210421061a851a87183))).map Grid.toRows)
private def box17503_15_gram1293_run8 : Option (Grid 11) := box17503_15_gram1293_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1293_run8_eq : (box17503_15_gram1293_run0.bind (run row17503Orientation.signs 8 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a582a575a121a0a210421061a851a87183)) = box17503_15_gram1293_run8 := by decide +kernel

private def box17503_15_gram1293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1293_run8.bind (run row17503Orientation.signs 8 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a5))).map Grid.toRows)
private def box17503_15_gram1293_run16 : Option (Grid 11) := box17503_15_gram1293_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1293_run16_eq : (box17503_15_gram1293_run8.bind (run row17503Orientation.signs 8 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a5)) = box17503_15_gram1293_run16 := by decide +kernel

private def box17503_15_gram1293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1293_run16.bind (run row17503Orientation.signs 8 0x217661947183648286526452615242a16571a251))).map Grid.toRows)
private def box17503_15_gram1293_run24 : Option (Grid 11) := box17503_15_gram1293_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1293_run24_eq : (box17503_15_gram1293_run16.bind (run row17503Orientation.signs 8 0x217661947183648286526452615242a16571a251)) = box17503_15_gram1293_run24 := by decide +kernel

private def box17503_15_gram1293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1293_run24.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_15_gram1293_run32 : Option (Grid 11) := box17503_15_gram1293_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1293_run32_eq : (box17503_15_gram1293_run24.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_15_gram1293_run32 := by decide +kernel

private theorem box17503_15_gram1293_run : box17503_15_gram1291_right.bind (run row17503Orientation.signs 34 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a582a575a121a0a210421061a851a8718387a184a140a1a381a081a251803121a0) = box17503_15_gram1293_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a582a575a121a0a210421061a851a8718387a184a140a1a381a081a251803121a0 box17503_15_gram1293_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a582a575a121a0a210421061a851a87183 box17503_15_gram1293_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a5 box17503_15_gram1293_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x217661947183648286526452615242a16571a251 box17503_15_gram1293_run24_eq (box17503_15_gram1293_run32_eq))))

def box17503_15_gram1293 : Tree 11 := .close 34 0x217661947183648286526452615242a16571a25172514251823165212130321032a887a582a575a121a0a210421061a851a8718387a184a140a1a381a081a251803121a0
private theorem box17503_15_gram1293_checked : box17503_15_gram1293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1291_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1293_run (by decide +kernel)

def box17503_15_gram1291 : Tree 11 := .split 22 0xa285a25121a08295619492a1a251a041403121a064a995a84351a251a94121a053a891a851a890a8a381a251 1 8 (183193870188513) box17503_15_gram1292 box17503_15_gram1293
private theorem box17503_15_gram1291_checked : box17503_15_gram1291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1289_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1291_run box17503_15_gram1291_left_eq box17503_15_gram1291_right_eq box17503_15_gram1292_checked box17503_15_gram1293_checked

def box17503_15_gram1289 : Tree 11 := .split 11 0x54a1a04140315198a94195a891a891a487a1a081a941 8 10 (-109005771662428) box17503_15_gram1290 box17503_15_gram1291
private theorem box17503_15_gram1289_checked : box17503_15_gram1289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1285_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1289_run box17503_15_gram1289_left_eq box17503_15_gram1289_right_eq box17503_15_gram1290_checked box17503_15_gram1291_checked

def box17503_15_gram1285 : Tree 11 := .split 10 0x7451519895a8954375a1438184a19381a0818031 1 10 (109005771662428) box17503_15_gram1286 box17503_15_gram1289
private theorem box17503_15_gram1285_checked : box17503_15_gram1285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1284_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1285_run box17503_15_gram1285_left_eq box17503_15_gram1285_right_eq box17503_15_gram1286_checked box17503_15_gram1289_checked

private def box17503_15_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1284_right.bind (run row17503Orientation.signs 8 0xa251a041403121a051984381a0414031a21095a891a8954384a193814381a08184318031))).map Grid.toRows)
private def box17503_15_gram1294_run0 : Option (Grid 11) := box17503_15_gram1294_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1294_run0_eq : (box17503_15_gram1284_right.bind (run row17503Orientation.signs 8 0xa251a041403121a051984381a0414031a21095a891a8954384a193814381a08184318031)) = box17503_15_gram1294_run0 := by decide +kernel

private def box17503_15_gram1294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1294_run0.bind (run row17503Orientation.signs 8 0xa251a041403121a051984381a0414031a21095a8))).map Grid.toRows)
private def box17503_15_gram1294_run8 : Option (Grid 11) := box17503_15_gram1294_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1294_run8_eq : (box17503_15_gram1294_run0.bind (run row17503Orientation.signs 8 0xa251a041403121a051984381a0414031a21095a8)) = box17503_15_gram1294_run8 := by decide +kernel

private def box17503_15_gram1294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1294_run8.bind (run row17503Orientation.signs 2 0xa251a041))).map Grid.toRows)
private def box17503_15_gram1294_run16 : Option (Grid 11) := box17503_15_gram1294_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1294_run16_eq : (box17503_15_gram1294_run8.bind (run row17503Orientation.signs 2 0xa251a041)) = box17503_15_gram1294_run16 := by decide +kernel

private theorem box17503_15_gram1294_run : box17503_15_gram1284_right.bind (run row17503Orientation.signs 18 0xa251a041403121a051984381a0414031a21095a891a8954384a193814381a08184318031) = box17503_15_gram1294_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa251a041403121a051984381a0414031a21095a891a8954384a193814381a08184318031 box17503_15_gram1294_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa251a041403121a051984381a0414031a21095a8 box17503_15_gram1294_run8_eq (box17503_15_gram1294_run16_eq))

private def box17503_15_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1294_run16 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1294_left : Option (Grid 11) := box17503_15_gram1294_leftRows.map Grid.ofRows
private theorem box17503_15_gram1294_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1294_run16 0 0 1 10 (109005771662428) false = box17503_15_gram1294_left := by decide +kernel

private def box17503_15_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1294_run16 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1294_right : Option (Grid 11) := box17503_15_gram1294_rightRows.map Grid.ofRows
private theorem box17503_15_gram1294_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1294_run16 0 0 1 10 (109005771662428) true = box17503_15_gram1294_right := by decide +kernel

private def box17503_15_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1294_left.bind (run row17503Orientation.signs 8 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194659292a1a25182312130321064a932a882a584a1a381a251a941a34121a0a210))).map Grid.toRows)
private def box17503_15_gram1295_run0 : Option (Grid 11) := box17503_15_gram1295_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1295_run0_eq : (box17503_15_gram1294_left.bind (run row17503Orientation.signs 8 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194659292a1a25182312130321064a932a882a584a1a381a251a941a34121a0a210)) = box17503_15_gram1295_run0 := by decide +kernel

private def box17503_15_gram1295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1295_run0.bind (run row17503Orientation.signs 8 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194659292a1a25182312130321064a932a8))).map Grid.toRows)
private def box17503_15_gram1295_run8 : Option (Grid 11) := box17503_15_gram1295_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1295_run8_eq : (box17503_15_gram1295_run0.bind (run row17503Orientation.signs 8 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194659292a1a25182312130321064a932a8)) = box17503_15_gram1295_run8 := by decide +kernel

private def box17503_15_gram1295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1295_run8.bind (run row17503Orientation.signs 8 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194))).map Grid.toRows)
private def box17503_15_gram1295_run16 : Option (Grid 11) := box17503_15_gram1295_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1295_run16_eq : (box17503_15_gram1295_run8.bind (run row17503Orientation.signs 8 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194)) = box17503_15_gram1295_run16 := by decide +kernel

private def box17503_15_gram1295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1295_run16.bind (run row17503Orientation.signs 8 0xa421213032104296a2856482865242a1))).map Grid.toRows)
private def box17503_15_gram1295_run24 : Option (Grid 11) := box17503_15_gram1295_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1295_run24_eq : (box17503_15_gram1295_run16.bind (run row17503Orientation.signs 8 0xa421213032104296a2856482865242a1)) = box17503_15_gram1295_run24 := by decide +kernel

private theorem box17503_15_gram1295_run : box17503_15_gram1294_left.bind (run row17503Orientation.signs 32 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194659292a1a25182312130321064a932a882a584a1a381a251a941a34121a0a210) = box17503_15_gram1295_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194659292a1a25182312130321064a932a882a584a1a381a251a941a34121a0a210 box17503_15_gram1295_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194659292a1a25182312130321064a932a8 box17503_15_gram1295_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194 box17503_15_gram1295_run16_eq (box17503_15_gram1295_run24_eq)))

def box17503_15_gram1295 : Tree 11 := .close 32 0xa421213032104296a2856482865242a1823165212130321032a84296a2856194659292a1a25182312130321064a932a882a584a1a381a251a941a34121a0a210
private theorem box17503_15_gram1295_checked : box17503_15_gram1295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1294_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1295_run (by decide +kernel)

private def box17503_15_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1294_right.bind (run row17503Orientation.signs 8 0x8132328082302130321032a882a5a25121a0a210a381a081))).map Grid.toRows)
private def box17503_15_gram1296_run0 : Option (Grid 11) := box17503_15_gram1296_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1296_run0_eq : (box17503_15_gram1294_right.bind (run row17503Orientation.signs 8 0x8132328082302130321032a882a5a25121a0a210a381a081)) = box17503_15_gram1296_run0 := by decide +kernel

private def box17503_15_gram1296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1296_run0.bind (run row17503Orientation.signs 4 0x8132328082302130))).map Grid.toRows)
private def box17503_15_gram1296_run8 : Option (Grid 11) := box17503_15_gram1296_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1296_run8_eq : (box17503_15_gram1296_run0.bind (run row17503Orientation.signs 4 0x8132328082302130)) = box17503_15_gram1296_run8 := by decide +kernel

private theorem box17503_15_gram1296_run : box17503_15_gram1294_right.bind (run row17503Orientation.signs 12 0x8132328082302130321032a882a5a25121a0a210a381a081) = box17503_15_gram1296_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8132328082302130321032a882a5a25121a0a210a381a081 box17503_15_gram1296_run0_eq (box17503_15_gram1296_run8_eq)

def box17503_15_gram1296 : Tree 11 := .close 12 0x8132328082302130321032a882a5a25121a0a210a381a081
private theorem box17503_15_gram1296_checked : box17503_15_gram1296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1294_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1296_run (by decide +kernel)

def box17503_15_gram1294 : Tree 11 := .split 18 0xa251a041403121a051984381a0414031a21095a891a8954384a193814381a08184318031 1 10 (109005771662428) box17503_15_gram1295 box17503_15_gram1296
private theorem box17503_15_gram1294_checked : box17503_15_gram1294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1284_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1294_run box17503_15_gram1294_left_eq box17503_15_gram1294_right_eq box17503_15_gram1295_checked box17503_15_gram1296_checked

def box17503_15_gram1284 : Tree 11 := .split 4 0x54a1a94153a851a8 1 8 (189161105121101) box17503_15_gram1285 box17503_15_gram1294
private theorem box17503_15_gram1284_checked : box17503_15_gram1284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1278_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1284_run box17503_15_gram1284_left_eq box17503_15_gram1284_right_eq box17503_15_gram1285_checked box17503_15_gram1294_checked

def box17503_15_gram1278 : Tree 11 := .split 2 0xa31084a1 8 10 (-115145091884018) box17503_15_gram1279 box17503_15_gram1284
private theorem box17503_15_gram1278_checked : box17503_15_gram1278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1277_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1278_run box17503_15_gram1278_left_eq box17503_15_gram1278_right_eq box17503_15_gram1279_checked box17503_15_gram1284_checked

private def box17503_15_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1277_right.bind (run row17503Orientation.signs 8 0xa0414031435154a15198619464a995a853a895a14381a941a31091a851a891a451a487a1a081))).map Grid.toRows)
private def box17503_15_gram1297_run0 : Option (Grid 11) := box17503_15_gram1297_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1297_run0_eq : (box17503_15_gram1277_right.bind (run row17503Orientation.signs 8 0xa0414031435154a15198619464a995a853a895a14381a941a31091a851a891a451a487a1a081)) = box17503_15_gram1297_run0 := by decide +kernel

private def box17503_15_gram1297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1297_run0.bind (run row17503Orientation.signs 8 0xa0414031435154a15198619464a995a853a895a14381))).map Grid.toRows)
private def box17503_15_gram1297_run8 : Option (Grid 11) := box17503_15_gram1297_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1297_run8_eq : (box17503_15_gram1297_run0.bind (run row17503Orientation.signs 8 0xa0414031435154a15198619464a995a853a895a14381)) = box17503_15_gram1297_run8 := by decide +kernel

private def box17503_15_gram1297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1297_run8.bind (run row17503Orientation.signs 3 0xa04140314351))).map Grid.toRows)
private def box17503_15_gram1297_run16 : Option (Grid 11) := box17503_15_gram1297_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1297_run16_eq : (box17503_15_gram1297_run8.bind (run row17503Orientation.signs 3 0xa04140314351)) = box17503_15_gram1297_run16 := by decide +kernel

private theorem box17503_15_gram1297_run : box17503_15_gram1277_right.bind (run row17503Orientation.signs 19 0xa0414031435154a15198619464a995a853a895a14381a941a31091a851a891a451a487a1a081) = box17503_15_gram1297_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa0414031435154a15198619464a995a853a895a14381a941a31091a851a891a451a487a1a081 box17503_15_gram1297_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa0414031435154a15198619464a995a853a895a14381 box17503_15_gram1297_run8_eq (box17503_15_gram1297_run16_eq))

private def box17503_15_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1297_run16 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1297_left : Option (Grid 11) := box17503_15_gram1297_leftRows.map Grid.ofRows
private theorem box17503_15_gram1297_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1297_run16 0 0 8 10 (-115145091884018) false = box17503_15_gram1297_left := by decide +kernel

private def box17503_15_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1297_run16 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1297_right : Option (Grid 11) := box17503_15_gram1297_rightRows.map Grid.ofRows
private theorem box17503_15_gram1297_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1297_run16 0 0 8 10 (-115145091884018) true = box17503_15_gram1297_right := by decide +kernel

private def box17503_15_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1297_left.bind (run row17503Orientation.signs 8 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351a2514251a94121a0a310a21053a891a851a886a7a28587a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1298_run0 : Option (Grid 11) := box17503_15_gram1298_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1298_run0_eq : (box17503_15_gram1297_left.bind (run row17503Orientation.signs 8 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351a2514251a94121a0a310a21053a891a851a886a7a28587a184a140a1a381a081)) = box17503_15_gram1298_run0 := by decide +kernel

private def box17503_15_gram1298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1298_run0.bind (run row17503Orientation.signs 8 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351a2514251a94121a0a310a21053a891a8))).map Grid.toRows)
private def box17503_15_gram1298_run8 : Option (Grid 11) := box17503_15_gram1298_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1298_run8_eq : (box17503_15_gram1298_run0.bind (run row17503Orientation.signs 8 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351a2514251a94121a0a310a21053a891a8)) = box17503_15_gram1298_run8 := by decide +kernel

private def box17503_15_gram1298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1298_run8.bind (run row17503Orientation.signs 8 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351))).map Grid.toRows)
private def box17503_15_gram1298_run16 : Option (Grid 11) := box17503_15_gram1298_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1298_run16_eq : (box17503_15_gram1298_run8.bind (run row17503Orientation.signs 8 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351)) = box17503_15_gram1298_run16 := by decide +kernel

private def box17503_15_gram1298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1298_run16.bind (run row17503Orientation.signs 8 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130))).map Grid.toRows)
private def box17503_15_gram1298_run24 : Option (Grid 11) := box17503_15_gram1298_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1298_run24_eq : (box17503_15_gram1298_run16.bind (run row17503Orientation.signs 8 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130)) = box17503_15_gram1298_run24 := by decide +kernel

private def box17503_15_gram1298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1298_run24.bind (run row17503Orientation.signs 8 0x964242a16451a251924165214280824021308420321032a861a84296a685a2856194))).map Grid.toRows)
private def box17503_15_gram1298_run32 : Option (Grid 11) := box17503_15_gram1298_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1298_run32_eq : (box17503_15_gram1298_run24.bind (run row17503Orientation.signs 8 0x964242a16451a251924165214280824021308420321032a861a84296a685a2856194)) = box17503_15_gram1298_run32 := by decide +kernel

private def box17503_15_gram1298_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1298_run32.bind (run row17503Orientation.signs 8 0x964242a16451a25192416521428082402130))).map Grid.toRows)
private def box17503_15_gram1298_run40 : Option (Grid 11) := box17503_15_gram1298_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1298_run40_eq : (box17503_15_gram1298_run32.bind (run row17503Orientation.signs 8 0x964242a16451a25192416521428082402130)) = box17503_15_gram1298_run40 := by decide +kernel

private def box17503_15_gram1298_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1298_run40.bind (run row17503Orientation.signs 1 0x9642))).map Grid.toRows)
private def box17503_15_gram1298_run48 : Option (Grid 11) := box17503_15_gram1298_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1298_run48_eq : (box17503_15_gram1298_run40.bind (run row17503Orientation.signs 1 0x9642)) = box17503_15_gram1298_run48 := by decide +kernel

private theorem box17503_15_gram1298_run : box17503_15_gram1297_left.bind (run row17503Orientation.signs 49 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351a2514251a94121a0a310a21053a891a851a886a7a28587a184a140a1a381a081) = box17503_15_gram1298_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351a2514251a94121a0a310a21053a891a851a886a7a28587a184a140a1a381a081 box17503_15_gram1298_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351a2514251a94121a0a310a21053a891a8 box17503_15_gram1298_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351 box17503_15_gram1298_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130 box17503_15_gram1298_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x964242a16451a251924165214280824021308420321032a861a84296a685a2856194 box17503_15_gram1298_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x964242a16451a25192416521428082402130 box17503_15_gram1298_run40_eq (box17503_15_gram1298_run48_eq))))))

def box17503_15_gram1298 : Tree 11 := .close 49 0x964242a16451a251924165214280824021308420321032a861a84296a685a28561948254648292a182314031652142802130321064a961a932a8429682a592a14351a2514251a94121a0a310a21053a891a851a886a7a28587a184a140a1a381a081
private theorem box17503_15_gram1298_checked : box17503_15_gram1298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1297_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1298_run (by decide +kernel)

private def box17503_15_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1297_right.bind (run row17503Orientation.signs 2 0x95a891a8))).map Grid.toRows)
private def box17503_15_gram1299_run0 : Option (Grid 11) := box17503_15_gram1299_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1299_run0_eq : (box17503_15_gram1297_right.bind (run row17503Orientation.signs 2 0x95a891a8)) = box17503_15_gram1299_run0 := by decide +kernel

private theorem box17503_15_gram1299_run : box17503_15_gram1297_right.bind (run row17503Orientation.signs 2 0x95a891a8) = box17503_15_gram1299_run0 :=
  box17503_15_gram1299_run0_eq

private def box17503_15_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1299_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1299_left : Option (Grid 11) := box17503_15_gram1299_leftRows.map Grid.ofRows
private theorem box17503_15_gram1299_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1299_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1299_left := by decide +kernel

private def box17503_15_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1299_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1299_right : Option (Grid 11) := box17503_15_gram1299_rightRows.map Grid.ofRows
private theorem box17503_15_gram1299_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1299_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1299_right := by decide +kernel

private def box17503_15_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1299_left.bind (run row17503Orientation.signs 8 0xa251a041403121505043435154a153a851987183a381a0818031))).map Grid.toRows)
private def box17503_15_gram1300_run0 : Option (Grid 11) := box17503_15_gram1300_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1300_run0_eq : (box17503_15_gram1299_left.bind (run row17503Orientation.signs 8 0xa251a041403121505043435154a153a851987183a381a0818031)) = box17503_15_gram1300_run0 := by decide +kernel

private def box17503_15_gram1300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1300_run0.bind (run row17503Orientation.signs 5 0xa251a041403121505043))).map Grid.toRows)
private def box17503_15_gram1300_run8 : Option (Grid 11) := box17503_15_gram1300_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1300_run8_eq : (box17503_15_gram1300_run0.bind (run row17503Orientation.signs 5 0xa251a041403121505043)) = box17503_15_gram1300_run8 := by decide +kernel

private theorem box17503_15_gram1300_run : box17503_15_gram1299_left.bind (run row17503Orientation.signs 13 0xa251a041403121505043435154a153a851987183a381a0818031) = box17503_15_gram1300_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa251a041403121505043435154a153a851987183a381a0818031 box17503_15_gram1300_run0_eq (box17503_15_gram1300_run8_eq)

private def box17503_15_gram1300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1300_run8 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1300_left : Option (Grid 11) := box17503_15_gram1300_leftRows.map Grid.ofRows
private theorem box17503_15_gram1300_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1300_run8 0 0 1 10 (121284412105608) false = box17503_15_gram1300_left := by decide +kernel

private def box17503_15_gram1300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1300_run8 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1300_right : Option (Grid 11) := box17503_15_gram1300_rightRows.map Grid.ofRows
private theorem box17503_15_gram1300_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1300_run8 0 0 1 10 (121284412105608) true = box17503_15_gram1300_right := by decide +kernel

private def box17503_15_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1300_left.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a0619450434351a25121a064a961a995a853a875a184a154a140a1a381a251a941a041))).map Grid.toRows)
private def box17503_15_gram1301_run0 : Option (Grid 11) := box17503_15_gram1301_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1301_run0_eq : (box17503_15_gram1300_left.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a0619450434351a25121a064a961a995a853a875a184a154a140a1a381a251a941a041)) = box17503_15_gram1301_run0 := by decide +kernel

private def box17503_15_gram1301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1301_run0.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a0619450434351a25121a064a961a995a853a8))).map Grid.toRows)
private def box17503_15_gram1301_run8 : Option (Grid 11) := box17503_15_gram1301_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1301_run8_eq : (box17503_15_gram1301_run0.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a0619450434351a25121a064a961a995a853a8)) = box17503_15_gram1301_run8 := by decide +kernel

private def box17503_15_gram1301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1301_run8.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a06194))).map Grid.toRows)
private def box17503_15_gram1301_run16 : Option (Grid 11) := box17503_15_gram1301_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1301_run16_eq : (box17503_15_gram1301_run8.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a06194)) = box17503_15_gram1301_run16 := by decide +kernel

private def box17503_15_gram1301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1301_run16.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043))).map Grid.toRows)
private def box17503_15_gram1301_run24 : Option (Grid 11) := box17503_15_gram1301_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1301_run24_eq : (box17503_15_gram1301_run16.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043)) = box17503_15_gram1301_run24 := by decide +kernel

private def box17503_15_gram1301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1301_run24.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a285))).map Grid.toRows)
private def box17503_15_gram1301_run32 : Option (Grid 11) := box17503_15_gram1301_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1301_run32_eq : (box17503_15_gram1301_run24.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a285)) = box17503_15_gram1301_run32 := by decide +kernel

private def box17503_15_gram1301_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1301_run32.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194))).map Grid.toRows)
private def box17503_15_gram1301_run40 : Option (Grid 11) := box17503_15_gram1301_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1301_run40_eq : (box17503_15_gram1301_run32.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194)) = box17503_15_gram1301_run40 := by decide +kernel

private def box17503_15_gram1301_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1301_run40.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a1))).map Grid.toRows)
private def box17503_15_gram1301_run48 : Option (Grid 11) := box17503_15_gram1301_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1301_run48_eq : (box17503_15_gram1301_run40.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a1)) = box17503_15_gram1301_run48 := by decide +kernel

private def box17503_15_gram1301_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1301_run48.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254))).map Grid.toRows)
private def box17503_15_gram1301_run56 : Option (Grid 11) := box17503_15_gram1301_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1301_run56_eq : (box17503_15_gram1301_run48.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254)) = box17503_15_gram1301_run56 := by decide +kernel

private def box17503_15_gram1301_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1301_run56.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a251))).map Grid.toRows)
private def box17503_15_gram1301_run64 : Option (Grid 11) := box17503_15_gram1301_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1301_run64_eq : (box17503_15_gram1301_run56.bind (run row17503Orientation.signs 8 0x312032a8a38787a582a5a285824342a1a27175617261a251)) = box17503_15_gram1301_run64 := by decide +kernel

private def box17503_15_gram1301_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1301_run64.bind (run row17503Orientation.signs 4 0x312032a8a38787a5))).map Grid.toRows)
private def box17503_15_gram1301_run72 : Option (Grid 11) := box17503_15_gram1301_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1301_run72_eq : (box17503_15_gram1301_run64.bind (run row17503Orientation.signs 4 0x312032a8a38787a5)) = box17503_15_gram1301_run72 := by decide +kernel

private theorem box17503_15_gram1301_run : box17503_15_gram1300_left.bind (run row17503Orientation.signs 76 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a0619450434351a25121a064a961a995a853a875a184a154a140a1a381a251a941a041) = box17503_15_gram1301_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a0619450434351a25121a064a961a995a853a875a184a154a140a1a381a251a941a041 box17503_15_gram1301_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a0619450434351a25121a064a961a995a853a8 box17503_15_gram1301_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a06194 box17503_15_gram1301_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043 box17503_15_gram1301_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a285 box17503_15_gram1301_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194 box17503_15_gram1301_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a1 box17503_15_gram1301_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254 box17503_15_gram1301_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a8a38787a582a5a285824342a1a27175617261a251 box17503_15_gram1301_run64_eq (box17503_15_gram1301_run72_eq)))))))))

def box17503_15_gram1301 : Tree 11 := .close 76 0x312032a8a38787a582a5a285824342a1a27175617261a25172516521213061203210429661943254605265716480429686946194605292a16571a251425121a064806120a2856194605286716571a25121a064808295a2856194605292a1a25121a0648082955043605292a186716571a041403121a0619450434351a25121a064a961a995a853a875a184a154a140a1a381a251a941a041
private theorem box17503_15_gram1301_checked : box17503_15_gram1301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1300_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1301_run (by decide +kernel)

private def box17503_15_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1300_right.bind (run row17503Orientation.signs 8 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a154a16571a251a94121a0a21064a953a891a8519891a487a175a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1302_run0 : Option (Grid 11) := box17503_15_gram1302_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1302_run0_eq : (box17503_15_gram1300_right.bind (run row17503Orientation.signs 8 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a154a16571a251a94121a0a21064a953a891a8519891a487a175a1a381a081a941)) = box17503_15_gram1302_run0 := by decide +kernel

private def box17503_15_gram1302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1302_run0.bind (run row17503Orientation.signs 8 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a154a16571a251a94121a0a21064a953a8))).map Grid.toRows)
private def box17503_15_gram1302_run8 : Option (Grid 11) := box17503_15_gram1302_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1302_run8_eq : (box17503_15_gram1302_run0.bind (run row17503Orientation.signs 8 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a154a16571a251a94121a0a21064a953a8)) = box17503_15_gram1302_run8 := by decide +kernel

private def box17503_15_gram1302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1302_run8.bind (run row17503Orientation.signs 8 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a1))).map Grid.toRows)
private def box17503_15_gram1302_run16 : Option (Grid 11) := box17503_15_gram1302_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1302_run16_eq : (box17503_15_gram1302_run8.bind (run row17503Orientation.signs 8 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a1)) = box17503_15_gram1302_run16 := by decide +kernel

private def box17503_15_gram1302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1302_run16.bind (run row17503Orientation.signs 8 0xa194a9729172976292a1a2717261a25172512130321061a8a685619486736451635132516521))).map Grid.toRows)
private def box17503_15_gram1302_run24 : Option (Grid 11) := box17503_15_gram1302_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1302_run24_eq : (box17503_15_gram1302_run16.bind (run row17503Orientation.signs 8 0xa194a9729172976292a1a2717261a25172512130321061a8a685619486736451635132516521)) = box17503_15_gram1302_run24 := by decide +kernel

private def box17503_15_gram1302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1302_run24.bind (run row17503Orientation.signs 8 0xa194a9729172976292a1a2717261a251725121303210))).map Grid.toRows)
private def box17503_15_gram1302_run32 : Option (Grid 11) := box17503_15_gram1302_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1302_run32_eq : (box17503_15_gram1302_run24.bind (run row17503Orientation.signs 8 0xa194a9729172976292a1a2717261a251725121303210)) = box17503_15_gram1302_run32 := by decide +kernel

private def box17503_15_gram1302_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1302_run32.bind (run row17503Orientation.signs 3 0xa194a9729172))).map Grid.toRows)
private def box17503_15_gram1302_run40 : Option (Grid 11) := box17503_15_gram1302_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1302_run40_eq : (box17503_15_gram1302_run32.bind (run row17503Orientation.signs 3 0xa194a9729172)) = box17503_15_gram1302_run40 := by decide +kernel

private theorem box17503_15_gram1302_run : box17503_15_gram1300_right.bind (run row17503Orientation.signs 43 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a154a16571a251a94121a0a21064a953a891a8519891a487a175a1a381a081a941) = box17503_15_gram1302_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a154a16571a251a94121a0a21064a953a891a8519891a487a175a1a381a081a941 box17503_15_gram1302_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a154a16571a251a94121a0a21064a953a8 box17503_15_gram1302_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a1 box17503_15_gram1302_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa194a9729172976292a1a2717261a25172512130321061a8a685619486736451635132516521 box17503_15_gram1302_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa194a9729172976292a1a2717261a251725121303210 box17503_15_gram1302_run32_eq (box17503_15_gram1302_run40_eq)))))

def box17503_15_gram1302 : Tree 11 := .close 43 0xa194a9729172976292a1a2717261a25172512130321061a8a6856194867364516351325165212130321061a932a8519882a5619475a154a16571a251a94121a0a21064a953a891a8519891a487a175a1a381a081a941
private theorem box17503_15_gram1302_checked : box17503_15_gram1302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1300_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1302_run (by decide +kernel)

def box17503_15_gram1300 : Tree 11 := .split 13 0xa251a041403121505043435154a153a851987183a381a0818031 1 10 (121284412105608) box17503_15_gram1301 box17503_15_gram1302
private theorem box17503_15_gram1300_checked : box17503_15_gram1300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1299_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1300_run box17503_15_gram1300_left_eq box17503_15_gram1300_right_eq box17503_15_gram1301_checked box17503_15_gram1302_checked

private def box17503_15_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1299_right.bind (run row17503Orientation.signs 8 0x312032a882a5a25121a0a210a381a081))).map Grid.toRows)
private def box17503_15_gram1303_run0 : Option (Grid 11) := box17503_15_gram1303_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1303_run0_eq : (box17503_15_gram1299_right.bind (run row17503Orientation.signs 8 0x312032a882a5a25121a0a210a381a081)) = box17503_15_gram1303_run0 := by decide +kernel

private theorem box17503_15_gram1303_run : box17503_15_gram1299_right.bind (run row17503Orientation.signs 8 0x312032a882a5a25121a0a210a381a081) = box17503_15_gram1303_run0 :=
  box17503_15_gram1303_run0_eq

def box17503_15_gram1303 : Tree 11 := .close 8 0x312032a882a5a25121a0a210a381a081
private theorem box17503_15_gram1303_checked : box17503_15_gram1303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1299_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1303_run (by decide +kernel)

def box17503_15_gram1299 : Tree 11 := .split 2 0x95a891a8 1 8 (189161105121101) box17503_15_gram1300 box17503_15_gram1303
private theorem box17503_15_gram1299_checked : box17503_15_gram1299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1297_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1299_run box17503_15_gram1299_left_eq box17503_15_gram1299_right_eq box17503_15_gram1300_checked box17503_15_gram1303_checked

def box17503_15_gram1297 : Tree 11 := .split 19 0xa0414031435154a15198619464a995a853a895a14381a941a31091a851a891a451a487a1a081 8 10 (-115145091884018) box17503_15_gram1298 box17503_15_gram1299
private theorem box17503_15_gram1297_checked : box17503_15_gram1297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1277_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1297_run box17503_15_gram1297_left_eq box17503_15_gram1297_right_eq box17503_15_gram1298_checked box17503_15_gram1299_checked

def box17503_15_gram1277 : Tree 11 := .split 6 0x903175a891a8a08184318031 1 10 (115145091884018) box17503_15_gram1278 box17503_15_gram1297
theorem box17503_15_gram1277_checked : box17503_15_gram1277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1231_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1277_run box17503_15_gram1277_left_eq box17503_15_gram1277_right_eq box17503_15_gram1278_checked box17503_15_gram1297_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
