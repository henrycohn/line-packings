module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram117_right.bind (run row36647Orientation.signs 2 0xa2655062))).map Grid.toRows)
private def box36647_6_gram135_run0 : Option (Grid 11) := box36647_6_gram135_run0Rows.map Grid.ofRows
private theorem box36647_6_gram135_run0_eq : (box36647_6_gram117_right.bind (run row36647Orientation.signs 2 0xa2655062)) = box36647_6_gram135_run0 := by decide +kernel

private theorem box36647_6_gram135_run : box36647_6_gram117_right.bind (run row36647Orientation.signs 2 0xa2655062) = box36647_6_gram135_run0 :=
  box36647_6_gram135_run0_eq

private def box36647_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram135_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram135_left : Option (Grid 11) := box36647_6_gram135_leftRows.map Grid.ofRows
private theorem box36647_6_gram135_left_eq : splitChild? row36647Orientation.signs box36647_6_gram135_run0 0 0 4 5 (19150761106380) false = box36647_6_gram135_left := by decide +kernel

private def box36647_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram135_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram135_right : Option (Grid 11) := box36647_6_gram135_rightRows.map Grid.ofRows
private theorem box36647_6_gram135_right_eq : splitChild? row36647Orientation.signs box36647_6_gram135_run0 0 0 4 5 (19150761106380) true = box36647_6_gram135_right := by decide +kernel

private def box36647_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram135_left.bind (run row36647Orientation.signs 4 0x42a69154a4514251))).map Grid.toRows)
private def box36647_6_gram136_run0 : Option (Grid 11) := box36647_6_gram136_run0Rows.map Grid.ofRows
private theorem box36647_6_gram136_run0_eq : (box36647_6_gram135_left.bind (run row36647Orientation.signs 4 0x42a69154a4514251)) = box36647_6_gram136_run0 := by decide +kernel

private theorem box36647_6_gram136_run : box36647_6_gram135_left.bind (run row36647Orientation.signs 4 0x42a69154a4514251) = box36647_6_gram136_run0 :=
  box36647_6_gram136_run0_eq

private def box36647_6_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram136_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram136_left : Option (Grid 11) := box36647_6_gram136_leftRows.map Grid.ofRows
private theorem box36647_6_gram136_left_eq : splitChild? row36647Orientation.signs box36647_6_gram136_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram136_left := by decide +kernel

private def box36647_6_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram136_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram136_right : Option (Grid 11) := box36647_6_gram136_rightRows.map Grid.ofRows
private theorem box36647_6_gram136_right_eq : splitChild? row36647Orientation.signs box36647_6_gram136_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram136_right := by decide +kernel

private def box36647_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram136_left.bind (run row36647Orientation.signs 8 0x85a69864865485a6865485a6865485a6865485a621a686a461949154a46586949564))).map Grid.toRows)
private def box36647_6_gram137_run0 : Option (Grid 11) := box36647_6_gram137_run0Rows.map Grid.ofRows
private theorem box36647_6_gram137_run0_eq : (box36647_6_gram136_left.bind (run row36647Orientation.signs 8 0x85a69864865485a6865485a6865485a6865485a621a686a461949154a46586949564)) = box36647_6_gram137_run0 := by decide +kernel

private def box36647_6_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram137_run0.bind (run row36647Orientation.signs 8 0x85a69864865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_6_gram137_run8 : Option (Grid 11) := box36647_6_gram137_run8Rows.map Grid.ofRows
private theorem box36647_6_gram137_run8_eq : (box36647_6_gram137_run0.bind (run row36647Orientation.signs 8 0x85a69864865485a6865485a6865485a68654)) = box36647_6_gram137_run8 := by decide +kernel

private def box36647_6_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram137_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_6_gram137_run16 : Option (Grid 11) := box36647_6_gram137_run16Rows.map Grid.ofRows
private theorem box36647_6_gram137_run16_eq : (box36647_6_gram137_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_6_gram137_run16 := by decide +kernel

private theorem box36647_6_gram137_run : box36647_6_gram136_left.bind (run row36647Orientation.signs 17 0x85a69864865485a6865485a6865485a6865485a621a686a461949154a46586949564) = box36647_6_gram137_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a69864865485a6865485a6865485a6865485a621a686a461949154a46586949564 box36647_6_gram137_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a69864865485a6865485a6865485a68654 box36647_6_gram137_run8_eq (box36647_6_gram137_run16_eq))

private def box36647_6_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram137_run16 0 0 5 6 (133628207861626) false).map Grid.toRows)
private def box36647_6_gram137_left : Option (Grid 11) := box36647_6_gram137_leftRows.map Grid.ofRows
private theorem box36647_6_gram137_left_eq : splitChild? row36647Orientation.signs box36647_6_gram137_run16 0 0 5 6 (133628207861626) false = box36647_6_gram137_left := by decide +kernel

private def box36647_6_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram137_run16 0 0 5 6 (133628207861626) true).map Grid.toRows)
private def box36647_6_gram137_right : Option (Grid 11) := box36647_6_gram137_rightRows.map Grid.ofRows
private theorem box36647_6_gram137_right_eq : splitChild? row36647Orientation.signs box36647_6_gram137_run16 0 0 5 6 (133628207861626) true = box36647_6_gram137_right := by decide +kernel

private def box36647_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram137_left.bind (run row36647Orientation.signs 8 0x50844052504240818120821082a6508681658065859481949854865491546052506185a69586619486549154615285a69586a265426521658654))).map Grid.toRows)
private def box36647_6_gram138_run0 : Option (Grid 11) := box36647_6_gram138_run0Rows.map Grid.ofRows
private theorem box36647_6_gram138_run0_eq : (box36647_6_gram137_left.bind (run row36647Orientation.signs 8 0x50844052504240818120821082a6508681658065859481949854865491546052506185a69586619486549154615285a69586a265426521658654)) = box36647_6_gram138_run0 := by decide +kernel

private def box36647_6_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram138_run0.bind (run row36647Orientation.signs 8 0x50844052504240818120821082a6508681658065859481949854865491546052506185a6958661948654))).map Grid.toRows)
private def box36647_6_gram138_run8 : Option (Grid 11) := box36647_6_gram138_run8Rows.map Grid.ofRows
private theorem box36647_6_gram138_run8_eq : (box36647_6_gram138_run0.bind (run row36647Orientation.signs 8 0x50844052504240818120821082a6508681658065859481949854865491546052506185a6958661948654)) = box36647_6_gram138_run8 := by decide +kernel

private def box36647_6_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram138_run8.bind (run row36647Orientation.signs 8 0x50844052504240818120821082a6508681658065859481949854))).map Grid.toRows)
private def box36647_6_gram138_run16 : Option (Grid 11) := box36647_6_gram138_run16Rows.map Grid.ofRows
private theorem box36647_6_gram138_run16_eq : (box36647_6_gram138_run8.bind (run row36647Orientation.signs 8 0x50844052504240818120821082a6508681658065859481949854)) = box36647_6_gram138_run16 := by decide +kernel

private def box36647_6_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram138_run16.bind (run row36647Orientation.signs 5 0x50844052504240818120))).map Grid.toRows)
private def box36647_6_gram138_run24 : Option (Grid 11) := box36647_6_gram138_run24Rows.map Grid.ofRows
private theorem box36647_6_gram138_run24_eq : (box36647_6_gram138_run16.bind (run row36647Orientation.signs 5 0x50844052504240818120)) = box36647_6_gram138_run24 := by decide +kernel

private theorem box36647_6_gram138_run : box36647_6_gram137_left.bind (run row36647Orientation.signs 29 0x50844052504240818120821082a6508681658065859481949854865491546052506185a69586619486549154615285a69586a265426521658654) = box36647_6_gram138_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x50844052504240818120821082a6508681658065859481949854865491546052506185a69586619486549154615285a69586a265426521658654 box36647_6_gram138_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x50844052504240818120821082a6508681658065859481949854865491546052506185a6958661948654 box36647_6_gram138_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x50844052504240818120821082a6508681658065859481949854 box36647_6_gram138_run16_eq (box36647_6_gram138_run24_eq)))

def box36647_6_gram138 : Tree 11 := .close 29 0x50844052504240818120821082a6508681658065859481949854865491546052506185a69586619486549154615285a69586a265426521658654
private theorem box36647_6_gram138_checked : box36647_6_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram137_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram138_run (by decide +kernel)

private def box36647_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram137_right.bind (run row36647Orientation.signs 8 0x9586865485a6865485a6865485a68654615285a6a265216550626152))).map Grid.toRows)
private def box36647_6_gram139_run0 : Option (Grid 11) := box36647_6_gram139_run0Rows.map Grid.ofRows
private theorem box36647_6_gram139_run0_eq : (box36647_6_gram137_right.bind (run row36647Orientation.signs 8 0x9586865485a6865485a6865485a68654615285a6a265216550626152)) = box36647_6_gram139_run0 := by decide +kernel

private def box36647_6_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram139_run0.bind (run row36647Orientation.signs 6 0x9586865485a6865485a68654))).map Grid.toRows)
private def box36647_6_gram139_run8 : Option (Grid 11) := box36647_6_gram139_run8Rows.map Grid.ofRows
private theorem box36647_6_gram139_run8_eq : (box36647_6_gram139_run0.bind (run row36647Orientation.signs 6 0x9586865485a6865485a68654)) = box36647_6_gram139_run8 := by decide +kernel

private theorem box36647_6_gram139_run : box36647_6_gram137_right.bind (run row36647Orientation.signs 14 0x9586865485a6865485a6865485a68654615285a6a265216550626152) = box36647_6_gram139_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x9586865485a6865485a6865485a68654615285a6a265216550626152 box36647_6_gram139_run0_eq (box36647_6_gram139_run8_eq)

private def box36647_6_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram139_run8 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram139_left : Option (Grid 11) := box36647_6_gram139_leftRows.map Grid.ofRows
private theorem box36647_6_gram139_left_eq : splitChild? row36647Orientation.signs box36647_6_gram139_run8 0 0 4 5 (6431044800242) false = box36647_6_gram139_left := by decide +kernel

private def box36647_6_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram139_run8 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram139_right : Option (Grid 11) := box36647_6_gram139_rightRows.map Grid.ofRows
private theorem box36647_6_gram139_right_eq : splitChild? row36647Orientation.signs box36647_6_gram139_run8 0 0 4 5 (6431044800242) true = box36647_6_gram139_right := by decide +kernel

private def box36647_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram139_left.bind (run row36647Orientation.signs 8 0x8652821085a682a680658594819486549154815460525041))).map Grid.toRows)
private def box36647_6_gram140_run0 : Option (Grid 11) := box36647_6_gram140_run0Rows.map Grid.ofRows
private theorem box36647_6_gram140_run0_eq : (box36647_6_gram139_left.bind (run row36647Orientation.signs 8 0x8652821085a682a680658594819486549154815460525041)) = box36647_6_gram140_run0 := by decide +kernel

private def box36647_6_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram140_run0.bind (run row36647Orientation.signs 4 0x8652821085a682a6))).map Grid.toRows)
private def box36647_6_gram140_run8 : Option (Grid 11) := box36647_6_gram140_run8Rows.map Grid.ofRows
private theorem box36647_6_gram140_run8_eq : (box36647_6_gram140_run0.bind (run row36647Orientation.signs 4 0x8652821085a682a6)) = box36647_6_gram140_run8 := by decide +kernel

private theorem box36647_6_gram140_run : box36647_6_gram139_left.bind (run row36647Orientation.signs 12 0x8652821085a682a680658594819486549154815460525041) = box36647_6_gram140_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x8652821085a682a680658594819486549154815460525041 box36647_6_gram140_run0_eq (box36647_6_gram140_run8_eq)

def box36647_6_gram140 : Tree 11 := .close 12 0x8652821085a682a680658594819486549154815460525041
private theorem box36647_6_gram140_checked : box36647_6_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram139_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram140_run (by decide +kernel)

private def box36647_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram139_right.bind (run row36647Orientation.signs 8 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065819461948654915461526052506185a682a6a465426521656194956491544251))).map Grid.toRows)
private def box36647_6_gram141_run0 : Option (Grid 11) := box36647_6_gram141_run0Rows.map Grid.ofRows
private theorem box36647_6_gram141_run0_eq : (box36647_6_gram139_right.bind (run row36647Orientation.signs 8 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065819461948654915461526052506185a682a6a465426521656194956491544251)) = box36647_6_gram141_run0 := by decide +kernel

private def box36647_6_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram141_run0.bind (run row36647Orientation.signs 8 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065819461948654915461526052506185a6))).map Grid.toRows)
private def box36647_6_gram141_run8 : Option (Grid 11) := box36647_6_gram141_run8Rows.map Grid.ofRows
private theorem box36647_6_gram141_run8_eq : (box36647_6_gram141_run0.bind (run row36647Orientation.signs 8 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065819461948654915461526052506185a6)) = box36647_6_gram141_run8 := by decide +kernel

private def box36647_6_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram141_run8.bind (run row36647Orientation.signs 8 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065))).map Grid.toRows)
private def box36647_6_gram141_run16 : Option (Grid 11) := box36647_6_gram141_run16Rows.map Grid.ofRows
private theorem box36647_6_gram141_run16_eq : (box36647_6_gram141_run8.bind (run row36647Orientation.signs 8 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065)) = box36647_6_gram141_run16 := by decide +kernel

private def box36647_6_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram141_run16.bind (run row36647Orientation.signs 8 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a680658654815461526052))).map Grid.toRows)
private def box36647_6_gram141_run24 : Option (Grid 11) := box36647_6_gram141_run24Rows.map Grid.ofRows
private theorem box36647_6_gram141_run24_eq : (box36647_6_gram141_run16.bind (run row36647Orientation.signs 8 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a680658654815461526052)) = box36647_6_gram141_run24 := by decide +kernel

private def box36647_6_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram141_run24.bind (run row36647Orientation.signs 8 0xa68486a2a4828652821080658654825481546052854250618210806561949154815460528542))).map Grid.toRows)
private def box36647_6_gram141_run32 : Option (Grid 11) := box36647_6_gram141_run32Rows.map Grid.ofRows
private theorem box36647_6_gram141_run32_eq : (box36647_6_gram141_run24.bind (run row36647Orientation.signs 8 0xa68486a2a4828652821080658654825481546052854250618210806561949154815460528542)) = box36647_6_gram141_run32 := by decide +kernel

private def box36647_6_gram141_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram141_run32.bind (run row36647Orientation.signs 8 0xa68486a2a48286528210806586548254815460528542))).map Grid.toRows)
private def box36647_6_gram141_run40 : Option (Grid 11) := box36647_6_gram141_run40Rows.map Grid.ofRows
private theorem box36647_6_gram141_run40_eq : (box36647_6_gram141_run32.bind (run row36647Orientation.signs 8 0xa68486a2a48286528210806586548254815460528542)) = box36647_6_gram141_run40 := by decide +kernel

private def box36647_6_gram141_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram141_run40.bind (run row36647Orientation.signs 3 0xa68486a2a482))).map Grid.toRows)
private def box36647_6_gram141_run48 : Option (Grid 11) := box36647_6_gram141_run48Rows.map Grid.ofRows
private theorem box36647_6_gram141_run48_eq : (box36647_6_gram141_run40.bind (run row36647Orientation.signs 3 0xa68486a2a482)) = box36647_6_gram141_run48 := by decide +kernel

private theorem box36647_6_gram141_run : box36647_6_gram139_right.bind (run row36647Orientation.signs 51 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065819461948654915461526052506185a682a6a465426521656194956491544251) = box36647_6_gram141_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065819461948654915461526052506185a682a6a465426521656194956491544251 box36647_6_gram141_run0_eq (run_from_eq row36647Orientation.signs 8 35 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065819461948654915461526052506185a6 box36647_6_gram141_run8_eq (run_from_eq row36647Orientation.signs 8 27 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065 box36647_6_gram141_run16_eq (run_from_eq row36647Orientation.signs 8 19 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a680658654815461526052 box36647_6_gram141_run24_eq (run_from_eq row36647Orientation.signs 8 11 0xa68486a2a4828652821080658654825481546052854250618210806561949154815460528542 box36647_6_gram141_run32_eq (run_from_eq row36647Orientation.signs 8 3 0xa68486a2a48286528210806586548254815460528542 box36647_6_gram141_run40_eq (box36647_6_gram141_run48_eq))))))

def box36647_6_gram141 : Tree 11 := .close 51 0xa68486a2a48286528210806586548254815460528542506182108065619491548154605285425061821085a68065865481546152605285425061821085a681a6958621658065819461948654915461526052506185a682a6a465426521656194956491544251
private theorem box36647_6_gram141_checked : box36647_6_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram139_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram141_run (by decide +kernel)

def box36647_6_gram139 : Tree 11 := .split 14 0x9586865485a6865485a6865485a68654615285a6a265216550626152 4 5 (6431044800242) box36647_6_gram140 box36647_6_gram141
private theorem box36647_6_gram139_checked : box36647_6_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram137_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram139_run box36647_6_gram139_left_eq box36647_6_gram139_right_eq box36647_6_gram140_checked box36647_6_gram141_checked

def box36647_6_gram137 : Tree 11 := .split 17 0x85a69864865485a6865485a6865485a6865485a621a686a461949154a46586949564 5 6 (133628207861626) box36647_6_gram138 box36647_6_gram139
private theorem box36647_6_gram137_checked : box36647_6_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram136_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram137_run box36647_6_gram137_left_eq box36647_6_gram137_right_eq box36647_6_gram138_checked box36647_6_gram139_checked

private def box36647_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram136_right.bind (run row36647Orientation.signs 8 0x6152312021656194915443a821a6a46561949564))).map Grid.toRows)
private def box36647_6_gram142_run0 : Option (Grid 11) := box36647_6_gram142_run0Rows.map Grid.ofRows
private theorem box36647_6_gram142_run0_eq : (box36647_6_gram136_right.bind (run row36647Orientation.signs 8 0x6152312021656194915443a821a6a46561949564)) = box36647_6_gram142_run0 := by decide +kernel

private def box36647_6_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram142_run0.bind (run row36647Orientation.signs 2 0x61523120))).map Grid.toRows)
private def box36647_6_gram142_run8 : Option (Grid 11) := box36647_6_gram142_run8Rows.map Grid.ofRows
private theorem box36647_6_gram142_run8_eq : (box36647_6_gram142_run0.bind (run row36647Orientation.signs 2 0x61523120)) = box36647_6_gram142_run8 := by decide +kernel

private theorem box36647_6_gram142_run : box36647_6_gram136_right.bind (run row36647Orientation.signs 10 0x6152312021656194915443a821a6a46561949564) = box36647_6_gram142_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6152312021656194915443a821a6a46561949564 box36647_6_gram142_run0_eq (box36647_6_gram142_run8_eq)

private def box36647_6_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram142_run8 0 0 4 6 (-159067640473905) false).map Grid.toRows)
private def box36647_6_gram142_left : Option (Grid 11) := box36647_6_gram142_leftRows.map Grid.ofRows
private theorem box36647_6_gram142_left_eq : splitChild? row36647Orientation.signs box36647_6_gram142_run8 0 0 4 6 (-159067640473905) false = box36647_6_gram142_left := by decide +kernel

private def box36647_6_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram142_run8 0 0 4 6 (-159067640473905) true).map Grid.toRows)
private def box36647_6_gram142_right : Option (Grid 11) := box36647_6_gram142_rightRows.map Grid.ofRows
private theorem box36647_6_gram142_right_eq : splitChild? row36647Orientation.signs box36647_6_gram142_run8 0 0 4 6 (-159067640473905) true = box36647_6_gram142_right := by decide +kernel

private def box36647_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram142_left.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152605286a150615021321085a642a6a465216586a4869481946194986495649164))).map Grid.toRows)
private def box36647_6_gram143_run0 : Option (Grid 11) := box36647_6_gram143_run0Rows.map Grid.ofRows
private theorem box36647_6_gram143_run0_eq : (box36647_6_gram142_left.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152605286a150615021321085a642a6a465216586a4869481946194986495649164)) = box36647_6_gram143_run0 := by decide +kernel

private def box36647_6_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram143_run0.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152605286a150615021321085a642a6a465))).map Grid.toRows)
private def box36647_6_gram143_run8 : Option (Grid 11) := box36647_6_gram143_run8Rows.map Grid.ofRows
private theorem box36647_6_gram143_run8_eq : (box36647_6_gram143_run0.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152605286a150615021321085a642a6a465)) = box36647_6_gram143_run8 := by decide +kernel

private def box36647_6_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram143_run8.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152))).map Grid.toRows)
private def box36647_6_gram143_run16 : Option (Grid 11) := box36647_6_gram143_run16Rows.map Grid.ofRows
private theorem box36647_6_gram143_run16_eq : (box36647_6_gram143_run8.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152)) = box36647_6_gram143_run16 := by decide +kernel

private def box36647_6_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram143_run16.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a68065))).map Grid.toRows)
private def box36647_6_gram143_run24 : Option (Grid 11) := box36647_6_gram143_run24Rows.map Grid.ofRows
private theorem box36647_6_gram143_run24_eq : (box36647_6_gram143_run16.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a68065)) = box36647_6_gram143_run24 := by decide +kernel

private def box36647_6_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram143_run24.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a6986486549382))).map Grid.toRows)
private def box36647_6_gram143_run32 : Option (Grid 11) := box36647_6_gram143_run32Rows.map Grid.ofRows
private theorem box36647_6_gram143_run32_eq : (box36647_6_gram143_run24.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a6986486549382)) = box36647_6_gram143_run32 := by decide +kernel

private def box36647_6_gram143_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram143_run32.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a6928643858654938243828542))).map Grid.toRows)
private def box36647_6_gram143_run40 : Option (Grid 11) := box36647_6_gram143_run40Rows.map Grid.ofRows
private theorem box36647_6_gram143_run40_eq : (box36647_6_gram143_run32.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061539785a6928643858654938243828542)) = box36647_6_gram143_run40 := by decide +kernel

private def box36647_6_gram143_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram143_run40.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061))).map Grid.toRows)
private def box36647_6_gram143_run48 : Option (Grid 11) := box36647_6_gram143_run48Rows.map Grid.ofRows
private theorem box36647_6_gram143_run48_eq : (box36647_6_gram143_run40.bind (run row36647Orientation.signs 8 0x9584986498a285628652823032548061)) = box36647_6_gram143_run48 := by decide +kernel

private theorem box36647_6_gram143_run : box36647_6_gram142_left.bind (run row36647Orientation.signs 56 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152605286a150615021321085a642a6a465216586a4869481946194986495649164) = box36647_6_gram143_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152605286a150615021321085a642a6a465216586a4869481946194986495649164 box36647_6_gram143_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152605286a150615021321085a642a6a465 box36647_6_gram143_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152 box36647_6_gram143_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a68065 box36647_6_gram143_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a6986486549382 box36647_6_gram143_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x9584986498a285628652823032548061539785a6928643858654938243828542 box36647_6_gram143_run40_eq (box36647_6_gram143_run48_eq))))))

def box36647_6_gram143 : Tree 11 := .close 56 0x9584986498a285628652823032548061539785a69286438586549382438285428210539785a682a681a69864865493828061821082a985a692a682a681a680658194a984a96498648564916492546152605286a150615021321085a642a6a465216586a4869481946194986495649164
private theorem box36647_6_gram143_checked : box36647_6_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram142_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram143_run (by decide +kernel)

private def box36647_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram142_right.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194a96498649164615286a1502182a67495a4654265216581946194986495649164))).map Grid.toRows)
private def box36647_6_gram144_run0 : Option (Grid 11) := box36647_6_gram144_run0Rows.map Grid.ofRows
private theorem box36647_6_gram144_run0_eq : (box36647_6_gram142_right.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194a96498649164615286a1502182a67495a4654265216581946194986495649164)) = box36647_6_gram144_run0 := by decide +kernel

private def box36647_6_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram144_run0.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194a96498649164615286a1502182a67495))).map Grid.toRows)
private def box36647_6_gram144_run8 : Option (Grid 11) := box36647_6_gram144_run8Rows.map Grid.ofRows
private theorem box36647_6_gram144_run8_eq : (box36647_6_gram144_run0.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194a96498649164615286a1502182a67495)) = box36647_6_gram144_run8 := by decide +kernel

private def box36647_6_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram144_run8.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194))).map Grid.toRows)
private def box36647_6_gram144_run16 : Option (Grid 11) := box36647_6_gram144_run16Rows.map Grid.ofRows
private theorem box36647_6_gram144_run16_eq : (box36647_6_gram144_run8.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194)) = box36647_6_gram144_run16 := by decide +kernel

private def box36647_6_gram144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram144_run16.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a94065))).map Grid.toRows)
private def box36647_6_gram144_run24 : Option (Grid 11) := box36647_6_gram144_run24Rows.map Grid.ofRows
private theorem box36647_6_gram144_run24_eq : (box36647_6_gram144_run16.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a94065)) = box36647_6_gram144_run24 := by decide +kernel

private def box36647_6_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram144_run24.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a14061816085a66052405250619041604140727083))).map Grid.toRows)
private def box36647_6_gram144_run32 : Option (Grid 11) := box36647_6_gram144_run32Rows.map Grid.ofRows
private theorem box36647_6_gram144_run32_eq : (box36647_6_gram144_run24.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a14061816085a66052405250619041604140727083)) = box36647_6_gram144_run32 := by decide +kernel

private def box36647_6_gram144_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram144_run32.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a140618160))).map Grid.toRows)
private def box36647_6_gram144_run40 : Option (Grid 11) := box36647_6_gram144_run40Rows.map Grid.ofRows
private theorem box36647_6_gram144_run40_eq : (box36647_6_gram144_run32.bind (run row36647Orientation.signs 8 0xa210a0989086a065a08498648054506286a140618160)) = box36647_6_gram144_run40 := by decide +kernel

private def box36647_6_gram144_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram144_run40.bind (run row36647Orientation.signs 3 0xa210a0989086))).map Grid.toRows)
private def box36647_6_gram144_run48 : Option (Grid 11) := box36647_6_gram144_run48Rows.map Grid.ofRows
private theorem box36647_6_gram144_run48_eq : (box36647_6_gram144_run40.bind (run row36647Orientation.signs 3 0xa210a0989086)) = box36647_6_gram144_run48 := by decide +kernel

private theorem box36647_6_gram144_run : box36647_6_gram142_right.bind (run row36647Orientation.signs 51 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194a96498649164615286a1502182a67495a4654265216581946194986495649164) = box36647_6_gram144_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194a96498649164615286a1502182a67495a4654265216581946194986495649164 box36647_6_gram144_run0_eq (run_from_eq row36647Orientation.signs 8 35 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194a96498649164615286a1502182a67495 box36647_6_gram144_run8_eq (run_from_eq row36647Orientation.signs 8 27 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194 box36647_6_gram144_run16_eq (run_from_eq row36647Orientation.signs 8 19 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a94065 box36647_6_gram144_run24_eq (run_from_eq row36647Orientation.signs 8 11 0xa210a0989086a065a08498648054506286a14061816085a66052405250619041604140727083 box36647_6_gram144_run32_eq (run_from_eq row36647Orientation.signs 8 3 0xa210a0989086a065a08498648054506286a140618160 box36647_6_gram144_run40_eq (box36647_6_gram144_run48_eq))))))

def box36647_6_gram144 : Tree 11 := .close 51 0xa210a0989086a065a08498648054506286a14061816085a6605240525061904160414072708387428210816486a18061421082a940658194986481649254605286a150618194a96498649164615286a1502182a67495a4654265216581946194986495649164
private theorem box36647_6_gram144_checked : box36647_6_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram142_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram144_run (by decide +kernel)

def box36647_6_gram142 : Tree 11 := .split 10 0x6152312021656194915443a821a6a46561949564 4 6 (-159067640473905) box36647_6_gram143 box36647_6_gram144
private theorem box36647_6_gram142_checked : box36647_6_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram136_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram142_run box36647_6_gram142_left_eq box36647_6_gram142_right_eq box36647_6_gram143_checked box36647_6_gram144_checked

def box36647_6_gram136 : Tree 11 := .split 4 0x42a69154a4514251 4 6 (-171787356780043) box36647_6_gram137 box36647_6_gram142
private theorem box36647_6_gram136_checked : box36647_6_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram135_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram136_run box36647_6_gram136_left_eq box36647_6_gram136_right_eq box36647_6_gram137_checked box36647_6_gram142_checked

private theorem box36647_6_gram145_run : box36647_6_gram135_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram135_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram135_right

private def box36647_6_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram135_right 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram145_left : Option (Grid 11) := box36647_6_gram145_leftRows.map Grid.ofRows
private theorem box36647_6_gram145_left_eq : splitChild? row36647Orientation.signs box36647_6_gram135_right 0 0 4 6 (-171787356780043) false = box36647_6_gram145_left := by decide +kernel

private def box36647_6_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram135_right 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram145_right : Option (Grid 11) := box36647_6_gram145_rightRows.map Grid.ofRows
private theorem box36647_6_gram145_right_eq : splitChild? row36647Orientation.signs box36647_6_gram135_right 0 0 4 6 (-171787356780043) true = box36647_6_gram145_right := by decide +kernel

private def box36647_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram145_left.bind (run row36647Orientation.signs 3 0x986442a6a496))).map Grid.toRows)
private def box36647_6_gram146_run0 : Option (Grid 11) := box36647_6_gram146_run0Rows.map Grid.ofRows
private theorem box36647_6_gram146_run0_eq : (box36647_6_gram145_left.bind (run row36647Orientation.signs 3 0x986442a6a496)) = box36647_6_gram146_run0 := by decide +kernel

private theorem box36647_6_gram146_run : box36647_6_gram145_left.bind (run row36647Orientation.signs 3 0x986442a6a496) = box36647_6_gram146_run0 :=
  box36647_6_gram146_run0_eq

private def box36647_6_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram146_run0 0 0 4 5 (31870477412518) false).map Grid.toRows)
private def box36647_6_gram146_left : Option (Grid 11) := box36647_6_gram146_leftRows.map Grid.ofRows
private theorem box36647_6_gram146_left_eq : splitChild? row36647Orientation.signs box36647_6_gram146_run0 0 0 4 5 (31870477412518) false = box36647_6_gram146_left := by decide +kernel

private def box36647_6_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram146_run0 0 0 4 5 (31870477412518) true).map Grid.toRows)
private def box36647_6_gram146_right : Option (Grid 11) := box36647_6_gram146_rightRows.map Grid.ofRows
private theorem box36647_6_gram146_right_eq : splitChild? row36647Orientation.signs box36647_6_gram146_run0 0 0 4 5 (31870477412518) true = box36647_6_gram146_right := by decide +kernel

private def box36647_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram146_left.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_6_gram147_run0 : Option (Grid 11) := box36647_6_gram147_run0Rows.map Grid.ofRows
private theorem box36647_6_gram147_run0_eq : (box36647_6_gram146_left.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_6_gram147_run0 := by decide +kernel

private theorem box36647_6_gram147_run : box36647_6_gram146_left.bind (run row36647Orientation.signs 4 0x21a6619491549564) = box36647_6_gram147_run0 :=
  box36647_6_gram147_run0_eq

private def box36647_6_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram147_run0 0 0 5 6 (133628207861626) false).map Grid.toRows)
private def box36647_6_gram147_left : Option (Grid 11) := box36647_6_gram147_leftRows.map Grid.ofRows
private theorem box36647_6_gram147_left_eq : splitChild? row36647Orientation.signs box36647_6_gram147_run0 0 0 5 6 (133628207861626) false = box36647_6_gram147_left := by decide +kernel

private def box36647_6_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram147_run0 0 0 5 6 (133628207861626) true).map Grid.toRows)
private def box36647_6_gram147_right : Option (Grid 11) := box36647_6_gram147_rightRows.map Grid.ofRows
private theorem box36647_6_gram147_right_eq : splitChild? row36647Orientation.signs box36647_6_gram147_run0 0 0 5 6 (133628207861626) true = box36647_6_gram147_right := by decide +kernel

private def box36647_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram147_left.bind (run row36647Orientation.signs 8 0x40a84085a08450844081a0618041812085a682a681a6a165806586546154605250614051502185a686a4869461949154215464526152a0524251a465a2654265216595646152))).map Grid.toRows)
private def box36647_6_gram148_run0 : Option (Grid 11) := box36647_6_gram148_run0Rows.map Grid.ofRows
private theorem box36647_6_gram148_run0_eq : (box36647_6_gram147_left.bind (run row36647Orientation.signs 8 0x40a84085a08450844081a0618041812085a682a681a6a165806586546154605250614051502185a686a4869461949154215464526152a0524251a465a2654265216595646152)) = box36647_6_gram148_run0 := by decide +kernel

private def box36647_6_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram148_run0.bind (run row36647Orientation.signs 8 0x40a84085a08450844081a0618041812085a682a681a6a165806586546154605250614051502185a686a4869461949154215464526152))).map Grid.toRows)
private def box36647_6_gram148_run8 : Option (Grid 11) := box36647_6_gram148_run8Rows.map Grid.ofRows
private theorem box36647_6_gram148_run8_eq : (box36647_6_gram148_run0.bind (run row36647Orientation.signs 8 0x40a84085a08450844081a0618041812085a682a681a6a165806586546154605250614051502185a686a4869461949154215464526152)) = box36647_6_gram148_run8 := by decide +kernel

private def box36647_6_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram148_run8.bind (run row36647Orientation.signs 8 0x40a84085a08450844081a0618041812085a682a681a6a1658065865461546052506140515021))).map Grid.toRows)
private def box36647_6_gram148_run16 : Option (Grid 11) := box36647_6_gram148_run16Rows.map Grid.ofRows
private theorem box36647_6_gram148_run16_eq : (box36647_6_gram148_run8.bind (run row36647Orientation.signs 8 0x40a84085a08450844081a0618041812085a682a681a6a1658065865461546052506140515021)) = box36647_6_gram148_run16 := by decide +kernel

private def box36647_6_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram148_run16.bind (run row36647Orientation.signs 8 0x40a84085a08450844081a0618041812085a682a681a6))).map Grid.toRows)
private def box36647_6_gram148_run24 : Option (Grid 11) := box36647_6_gram148_run24Rows.map Grid.ofRows
private theorem box36647_6_gram148_run24_eq : (box36647_6_gram148_run16.bind (run row36647Orientation.signs 8 0x40a84085a08450844081a0618041812085a682a681a6)) = box36647_6_gram148_run24 := by decide +kernel

private def box36647_6_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram148_run24.bind (run row36647Orientation.signs 3 0x40a84085a084))).map Grid.toRows)
private def box36647_6_gram148_run32 : Option (Grid 11) := box36647_6_gram148_run32Rows.map Grid.ofRows
private theorem box36647_6_gram148_run32_eq : (box36647_6_gram148_run24.bind (run row36647Orientation.signs 3 0x40a84085a084)) = box36647_6_gram148_run32 := by decide +kernel

private theorem box36647_6_gram148_run : box36647_6_gram147_left.bind (run row36647Orientation.signs 35 0x40a84085a08450844081a0618041812085a682a681a6a165806586546154605250614051502185a686a4869461949154215464526152a0524251a465a2654265216595646152) = box36647_6_gram148_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x40a84085a08450844081a0618041812085a682a681a6a165806586546154605250614051502185a686a4869461949154215464526152a0524251a465a2654265216595646152 box36647_6_gram148_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x40a84085a08450844081a0618041812085a682a681a6a165806586546154605250614051502185a686a4869461949154215464526152 box36647_6_gram148_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x40a84085a08450844081a0618041812085a682a681a6a1658065865461546052506140515021 box36647_6_gram148_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x40a84085a08450844081a0618041812085a682a681a6 box36647_6_gram148_run24_eq (box36647_6_gram148_run32_eq))))

def box36647_6_gram148 : Tree 11 := .close 35 0x40a84085a08450844081a0618041812085a682a681a6a165806586546154605250614051502185a686a4869461949154215464526152a0524251a465a2654265216595646152
private theorem box36647_6_gram148_checked : box36647_6_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram147_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram148_run (by decide +kernel)

private def box36647_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram147_right.bind (run row36647Orientation.signs 8 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a686949564865421546452425185a6216586a4869421a69276a465a26542656152a052))).map Grid.toRows)
private def box36647_6_gram149_run0 : Option (Grid 11) := box36647_6_gram149_run0Rows.map Grid.ofRows
private theorem box36647_6_gram149_run0_eq : (box36647_6_gram147_right.bind (run row36647Orientation.signs 8 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a686949564865421546452425185a6216586a4869421a69276a465a26542656152a052)) = box36647_6_gram149_run0 := by decide +kernel

private def box36647_6_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram149_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a686949564865421546452425185a6216586a4))).map Grid.toRows)
private def box36647_6_gram149_run8 : Option (Grid 11) := box36647_6_gram149_run8Rows.map Grid.ofRows
private theorem box36647_6_gram149_run8_eq : (box36647_6_gram149_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a686949564865421546452425185a6216586a4)) = box36647_6_gram149_run8 := by decide +kernel

private def box36647_6_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram149_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a68694))).map Grid.toRows)
private def box36647_6_gram149_run16 : Option (Grid 11) := box36647_6_gram149_run16Rows.map Grid.ofRows
private theorem box36647_6_gram149_run16_eq : (box36647_6_gram149_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a68694)) = box36647_6_gram149_run16 := by decide +kernel

private def box36647_6_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram149_run16.bind (run row36647Orientation.signs 8 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165))).map Grid.toRows)
private def box36647_6_gram149_run24 : Option (Grid 11) := box36647_6_gram149_run24Rows.map Grid.ofRows
private theorem box36647_6_gram149_run24_eq : (box36647_6_gram149_run16.bind (run row36647Orientation.signs 8 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165)) = box36647_6_gram149_run24 := by decide +kernel

private def box36647_6_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram149_run24.bind (run row36647Orientation.signs 8 0x40a84085a065a084605285425042408180418120821082a9a9615061))).map Grid.toRows)
private def box36647_6_gram149_run32 : Option (Grid 11) := box36647_6_gram149_run32Rows.map Grid.ofRows
private theorem box36647_6_gram149_run32_eq : (box36647_6_gram149_run24.bind (run row36647Orientation.signs 8 0x40a84085a065a084605285425042408180418120821082a9a9615061)) = box36647_6_gram149_run32 := by decide +kernel

private def box36647_6_gram149_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram149_run32.bind (run row36647Orientation.signs 6 0x40a84085a065a08460528542))).map Grid.toRows)
private def box36647_6_gram149_run40 : Option (Grid 11) := box36647_6_gram149_run40Rows.map Grid.ofRows
private theorem box36647_6_gram149_run40_eq : (box36647_6_gram149_run32.bind (run row36647Orientation.signs 6 0x40a84085a065a08460528542)) = box36647_6_gram149_run40 := by decide +kernel

private theorem box36647_6_gram149_run : box36647_6_gram147_right.bind (run row36647Orientation.signs 46 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a686949564865421546452425185a6216586a4869421a69276a465a26542656152a052) = box36647_6_gram149_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a686949564865421546452425185a6216586a4869421a69276a465a26542656152a052 box36647_6_gram149_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a686949564865421546452425185a6216586a4 box36647_6_gram149_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a68694 box36647_6_gram149_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165 box36647_6_gram149_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84085a065a084605285425042408180418120821082a9a9615061 box36647_6_gram149_run32_eq (box36647_6_gram149_run40_eq)))))

def box36647_6_gram149 : Tree 11 := .close 46 0x40a84085a065a084605285425042408180418120821082a9a9615061804191849854815485a682a681a6a165a9648654615461524051502185a686949564865421546452425185a6216586a4869421a69276a465a26542656152a052
private theorem box36647_6_gram149_checked : box36647_6_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram147_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram149_run (by decide +kernel)

def box36647_6_gram147 : Tree 11 := .split 4 0x21a6619491549564 5 6 (133628207861626) box36647_6_gram148 box36647_6_gram149
private theorem box36647_6_gram147_checked : box36647_6_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram146_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram147_run box36647_6_gram147_left_eq box36647_6_gram147_right_eq box36647_6_gram148_checked box36647_6_gram149_checked

private def box36647_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram146_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_6_gram150_run0 : Option (Grid 11) := box36647_6_gram150_run0Rows.map Grid.ofRows
private theorem box36647_6_gram150_run0_eq : (box36647_6_gram146_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_6_gram150_run0 := by decide +kernel

private theorem box36647_6_gram150_run : box36647_6_gram146_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_6_gram150_run0 :=
  box36647_6_gram150_run0_eq

private def box36647_6_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram150_run0 0 0 5 6 (133628207861626) false).map Grid.toRows)
private def box36647_6_gram150_left : Option (Grid 11) := box36647_6_gram150_leftRows.map Grid.ofRows
private theorem box36647_6_gram150_left_eq : splitChild? row36647Orientation.signs box36647_6_gram150_run0 0 0 5 6 (133628207861626) false = box36647_6_gram150_left := by decide +kernel

private def box36647_6_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram150_run0 0 0 5 6 (133628207861626) true).map Grid.toRows)
private def box36647_6_gram150_right : Option (Grid 11) := box36647_6_gram150_rightRows.map Grid.ofRows
private theorem box36647_6_gram150_right_eq : splitChild? row36647Orientation.signs box36647_6_gram150_run0 0 0 5 6 (133628207861626) true = box36647_6_gram150_right := by decide +kernel

private def box36647_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram150_left.bind (run row36647Orientation.signs 8 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154615260524051502186a4869495642154a4526452a052425121a6a465a2654265))).map Grid.toRows)
private def box36647_6_gram151_run0 : Option (Grid 11) := box36647_6_gram151_run0Rows.map Grid.ofRows
private theorem box36647_6_gram151_run0_eq : (box36647_6_gram150_left.bind (run row36647Orientation.signs 8 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154615260524051502186a4869495642154a4526452a052425121a6a465a2654265)) = box36647_6_gram151_run0 := by decide +kernel

private def box36647_6_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram151_run0.bind (run row36647Orientation.signs 8 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154615260524051502186a4869495642154))).map Grid.toRows)
private def box36647_6_gram151_run8 : Option (Grid 11) := box36647_6_gram151_run8Rows.map Grid.ofRows
private theorem box36647_6_gram151_run8_eq : (box36647_6_gram151_run0.bind (run row36647Orientation.signs 8 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154615260524051502186a4869495642154)) = box36647_6_gram151_run8 := by decide +kernel

private def box36647_6_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram151_run8.bind (run row36647Orientation.signs 8 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154))).map Grid.toRows)
private def box36647_6_gram151_run16 : Option (Grid 11) := box36647_6_gram151_run16Rows.map Grid.ofRows
private theorem box36647_6_gram151_run16_eq : (box36647_6_gram151_run8.bind (run row36647Orientation.signs 8 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154)) = box36647_6_gram151_run16 := by decide +kernel

private def box36647_6_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram151_run16.bind (run row36647Orientation.signs 8 0x40a84081a0618041812082a982a69276a084985460524081a961))).map Grid.toRows)
private def box36647_6_gram151_run24 : Option (Grid 11) := box36647_6_gram151_run24Rows.map Grid.ofRows
private theorem box36647_6_gram151_run24_eq : (box36647_6_gram151_run16.bind (run row36647Orientation.signs 8 0x40a84081a0618041812082a982a69276a084985460524081a961)) = box36647_6_gram151_run24 := by decide +kernel

private def box36647_6_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram151_run24.bind (run row36647Orientation.signs 5 0x40a84081a06180418120))).map Grid.toRows)
private def box36647_6_gram151_run32 : Option (Grid 11) := box36647_6_gram151_run32Rows.map Grid.ofRows
private theorem box36647_6_gram151_run32_eq : (box36647_6_gram151_run24.bind (run row36647Orientation.signs 5 0x40a84081a06180418120)) = box36647_6_gram151_run32 := by decide +kernel

private theorem box36647_6_gram151_run : box36647_6_gram150_left.bind (run row36647Orientation.signs 37 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154615260524051502186a4869495642154a4526452a052425121a6a465a2654265) = box36647_6_gram151_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154615260524051502186a4869495642154a4526452a052425121a6a465a2654265 box36647_6_gram151_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154615260524051502186a4869495642154 box36647_6_gram151_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154 box36647_6_gram151_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x40a84081a0618041812082a982a69276a084985460524081a961 box36647_6_gram151_run24_eq (box36647_6_gram151_run32_eq))))

def box36647_6_gram151 : Tree 11 := .close 37 0x40a84081a0618041812082a982a69276a084985460524081a96150617651804185a681a6a16591546154615260524051502186a4869495642154a4526452a052425121a6a465a2654265
private theorem box36647_6_gram151_checked : box36647_6_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram150_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram151_run (by decide +kernel)

private def box36647_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram150_right.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154a4526452a05250614251216561949154615221a69276a465a265426595647652))).map Grid.toRows)
private def box36647_6_gram152_run0 : Option (Grid 11) := box36647_6_gram152_run0Rows.map Grid.ofRows
private theorem box36647_6_gram152_run0_eq : (box36647_6_gram150_right.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154a4526452a05250614251216561949154615221a69276a465a265426595647652)) = box36647_6_gram152_run0 := by decide +kernel

private def box36647_6_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram152_run0.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154a4526452a05250614251216561949154))).map Grid.toRows)
private def box36647_6_gram152_run8 : Option (Grid 11) := box36647_6_gram152_run8Rows.map Grid.ofRows
private theorem box36647_6_gram152_run8_eq : (box36647_6_gram152_run0.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154a4526452a05250614251216561949154)) = box36647_6_gram152_run8 := by decide +kernel

private def box36647_6_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram152_run8.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154))).map Grid.toRows)
private def box36647_6_gram152_run16 : Option (Grid 11) := box36647_6_gram152_run16Rows.map Grid.ofRows
private theorem box36647_6_gram152_run16_eq : (box36647_6_gram152_run8.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154)) = box36647_6_gram152_run16 := by decide +kernel

private def box36647_6_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram152_run16.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6))).map Grid.toRows)
private def box36647_6_gram152_run24 : Option (Grid 11) := box36647_6_gram152_run24Rows.map Grid.ofRows
private theorem box36647_6_gram152_run24_eq : (box36647_6_gram152_run16.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6)) = box36647_6_gram152_run24 := by decide +kernel

private def box36647_6_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram152_run24.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061))).map Grid.toRows)
private def box36647_6_gram152_run32 : Option (Grid 11) := box36647_6_gram152_run32Rows.map Grid.ofRows
private theorem box36647_6_gram152_run32_eq : (box36647_6_gram152_run24.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061)) = box36647_6_gram152_run32 := by decide +kernel

private def box36647_6_gram152_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram152_run32.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854))).map Grid.toRows)
private def box36647_6_gram152_run40 : Option (Grid 11) := box36647_6_gram152_run40Rows.map Grid.ofRows
private theorem box36647_6_gram152_run40_eq : (box36647_6_gram152_run32.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854)) = box36647_6_gram152_run40 := by decide +kernel

private def box36647_6_gram152_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram152_run40.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9))).map Grid.toRows)
private def box36647_6_gram152_run48 : Option (Grid 11) := box36647_6_gram152_run48Rows.map Grid.ofRows
private theorem box36647_6_gram152_run48_eq : (box36647_6_gram152_run40.bind (run row36647Orientation.signs 8 0x40a8a498a0844081a9618041812091548041812082a9)) = box36647_6_gram152_run48 := by decide +kernel

private def box36647_6_gram152_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram152_run48.bind (run row36647Orientation.signs 3 0x40a8a498a084))).map Grid.toRows)
private def box36647_6_gram152_run56 : Option (Grid 11) := box36647_6_gram152_run56Rows.map Grid.ofRows
private theorem box36647_6_gram152_run56_eq : (box36647_6_gram152_run48.bind (run row36647Orientation.signs 3 0x40a8a498a084)) = box36647_6_gram152_run56 := by decide +kernel

private theorem box36647_6_gram152_run : box36647_6_gram150_right.bind (run row36647Orientation.signs 59 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154a4526452a05250614251216561949154615221a69276a465a265426595647652) = box36647_6_gram152_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154a4526452a05250614251216561949154615221a69276a465a265426595647652 box36647_6_gram152_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154a4526452a05250614251216561949154 box36647_6_gram152_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154 box36647_6_gram152_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6 box36647_6_gram152_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061 box36647_6_gram152_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854 box36647_6_gram152_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8a498a0844081a9618041812091548041812082a9 box36647_6_gram152_run48_eq (box36647_6_gram152_run56_eq)))))))

def box36647_6_gram152 : Tree 11 := .close 59 0x40a8a498a0844081a9618041812091548041812082a9985495628041821085a981a992a69854a9614051804185a991549562a0615061405192a698546052a961506185a681a6a1659154615461526052869495642154a4526452a05250614251216561949154615221a69276a465a265426595647652
private theorem box36647_6_gram152_checked : box36647_6_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram150_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram152_run (by decide +kernel)

def box36647_6_gram150 : Tree 11 := .split 3 0x619491549564 5 6 (133628207861626) box36647_6_gram151 box36647_6_gram152
private theorem box36647_6_gram150_checked : box36647_6_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram146_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram150_run box36647_6_gram150_left_eq box36647_6_gram150_right_eq box36647_6_gram151_checked box36647_6_gram152_checked

def box36647_6_gram146 : Tree 11 := .split 3 0x986442a6a496 4 5 (31870477412518) box36647_6_gram147 box36647_6_gram150
private theorem box36647_6_gram146_checked : box36647_6_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram145_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram146_run box36647_6_gram146_left_eq box36647_6_gram146_right_eq box36647_6_gram147_checked box36647_6_gram150_checked

private def box36647_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram145_right.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6426561949154615242a621a661949564))).map Grid.toRows)
private def box36647_6_gram153_run0 : Option (Grid 11) := box36647_6_gram153_run0Rows.map Grid.ofRows
private theorem box36647_6_gram153_run0_eq : (box36647_6_gram145_right.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6426561949154615242a621a661949564)) = box36647_6_gram153_run0 := by decide +kernel

private def box36647_6_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram153_run0.bind (run row36647Orientation.signs 7 0x61545462645261526542425121a6))).map Grid.toRows)
private def box36647_6_gram153_run8 : Option (Grid 11) := box36647_6_gram153_run8Rows.map Grid.ofRows
private theorem box36647_6_gram153_run8_eq : (box36647_6_gram153_run0.bind (run row36647Orientation.signs 7 0x61545462645261526542425121a6)) = box36647_6_gram153_run8 := by decide +kernel

private theorem box36647_6_gram153_run : box36647_6_gram145_right.bind (run row36647Orientation.signs 15 0x61545462645261526542425121a6426561949154615242a621a661949564) = box36647_6_gram153_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x61545462645261526542425121a6426561949154615242a621a661949564 box36647_6_gram153_run0_eq (box36647_6_gram153_run8_eq)

def box36647_6_gram153 : Tree 11 := .close 15 0x61545462645261526542425121a6426561949154615242a621a661949564
private theorem box36647_6_gram153_checked : box36647_6_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram145_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram153_run (by decide +kernel)

def box36647_6_gram145 : Tree 11 := .split 0 0x0 4 6 (-171787356780043) box36647_6_gram146 box36647_6_gram153
private theorem box36647_6_gram145_checked : box36647_6_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram135_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram145_run box36647_6_gram145_left_eq box36647_6_gram145_right_eq box36647_6_gram146_checked box36647_6_gram153_checked

def box36647_6_gram135 : Tree 11 := .split 2 0xa2655062 4 5 (19150761106380) box36647_6_gram136 box36647_6_gram145
theorem box36647_6_gram135_checked : box36647_6_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram117_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram135_run box36647_6_gram135_left_eq box36647_6_gram135_right_eq box36647_6_gram136_checked box36647_6_gram145_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
