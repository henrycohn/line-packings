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
private def box17503_13_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1169_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram1179_run0 : Option (Grid 11) := box17503_13_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1179_run0_eq : (box17503_13_gram1169_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram1179_run0 := by decide +kernel

private theorem box17503_13_gram1179_run : box17503_13_gram1169_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram1179_run0 :=
  box17503_13_gram1179_run0_eq

private def box17503_13_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1179_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1179_left : Option (Grid 11) := box17503_13_gram1179_leftRows.map Grid.ofRows
private theorem box17503_13_gram1179_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1179_run0 0 0 1 8 (128102879811978) false = box17503_13_gram1179_left := by decide +kernel

private def box17503_13_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1179_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1179_right : Option (Grid 11) := box17503_13_gram1179_rightRows.map Grid.ofRows
private theorem box17503_13_gram1179_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1179_run0 0 0 1 8 (128102879811978) true = box17503_13_gram1179_right := by decide +kernel

private def box17503_13_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1179_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031))).map Grid.toRows)
private def box17503_13_gram1180_run0 : Option (Grid 11) := box17503_13_gram1180_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1180_run0_eq : (box17503_13_gram1179_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031)) = box17503_13_gram1180_run0 := by decide +kernel

private theorem box17503_13_gram1180_run : box17503_13_gram1179_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031) = box17503_13_gram1180_run0 :=
  box17503_13_gram1180_run0_eq

private def box17503_13_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1180_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram1180_left : Option (Grid 11) := box17503_13_gram1180_leftRows.map Grid.ofRows
private theorem box17503_13_gram1180_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1180_run0 0 0 1 10 (163102426405524) false = box17503_13_gram1180_left := by decide +kernel

private def box17503_13_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1180_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram1180_right : Option (Grid 11) := box17503_13_gram1180_rightRows.map Grid.ofRows
private theorem box17503_13_gram1180_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1180_run0 0 0 1 10 (163102426405524) true = box17503_13_gram1180_right := by decide +kernel

private def box17503_13_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1180_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_13_gram1181_run0 : Option (Grid 11) := box17503_13_gram1181_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1181_run0_eq : (box17503_13_gram1180_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_13_gram1181_run0 := by decide +kernel

private theorem box17503_13_gram1181_run : box17503_13_gram1180_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_13_gram1181_run0 :=
  box17503_13_gram1181_run0_eq

private def box17503_13_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1181_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram1181_left : Option (Grid 11) := box17503_13_gram1181_leftRows.map Grid.ofRows
private theorem box17503_13_gram1181_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1181_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram1181_left := by decide +kernel

private def box17503_13_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1181_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram1181_right : Option (Grid 11) := box17503_13_gram1181_rightRows.map Grid.ofRows
private theorem box17503_13_gram1181_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1181_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram1181_right := by decide +kernel

private def box17503_13_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1181_left.bind (run row17503Orientation.signs 6 0x53a886a782a5a28587a1a381))).map Grid.toRows)
private def box17503_13_gram1182_run0 : Option (Grid 11) := box17503_13_gram1182_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1182_run0_eq : (box17503_13_gram1181_left.bind (run row17503Orientation.signs 6 0x53a886a782a5a28587a1a381)) = box17503_13_gram1182_run0 := by decide +kernel

private theorem box17503_13_gram1182_run : box17503_13_gram1181_left.bind (run row17503Orientation.signs 6 0x53a886a782a5a28587a1a381) = box17503_13_gram1182_run0 :=
  box17503_13_gram1182_run0_eq

private def box17503_13_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1182_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram1182_left : Option (Grid 11) := box17503_13_gram1182_leftRows.map Grid.ofRows
private theorem box17503_13_gram1182_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1182_run0 0 0 1 8 (116080718971593) false = box17503_13_gram1182_left := by decide +kernel

private def box17503_13_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1182_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram1182_right : Option (Grid 11) := box17503_13_gram1182_rightRows.map Grid.ofRows
private theorem box17503_13_gram1182_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1182_run0 0 0 1 8 (116080718971593) true = box17503_13_gram1182_right := by decide +kernel

private def box17503_13_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1182_left.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a182a042a021a0a9806480a28560529081408182a050a884a1a0818031))).map Grid.toRows)
private def box17503_13_gram1183_run0 : Option (Grid 11) := box17503_13_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1183_run0_eq : (box17503_13_gram1182_left.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a182a042a021a0a9806480a28560529081408182a050a884a1a0818031)) = box17503_13_gram1183_run0 := by decide +kernel

private def box17503_13_gram1183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1183_run0.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a182a042a021a0a9806480a285))).map Grid.toRows)
private def box17503_13_gram1183_run8 : Option (Grid 11) := box17503_13_gram1183_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1183_run8_eq : (box17503_13_gram1183_run0.bind (run row17503Orientation.signs 8 0xa142218082404296a28592a182a042a021a0a9806480a285)) = box17503_13_gram1183_run8 := by decide +kernel

private def box17503_13_gram1183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1183_run8.bind (run row17503Orientation.signs 4 0xa142218082404296))).map Grid.toRows)
private def box17503_13_gram1183_run16 : Option (Grid 11) := box17503_13_gram1183_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1183_run16_eq : (box17503_13_gram1183_run8.bind (run row17503Orientation.signs 4 0xa142218082404296)) = box17503_13_gram1183_run16 := by decide +kernel

private theorem box17503_13_gram1183_run : box17503_13_gram1182_left.bind (run row17503Orientation.signs 20 0xa142218082404296a28592a182a042a021a0a9806480a28560529081408182a050a884a1a0818031) = box17503_13_gram1183_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa142218082404296a28592a182a042a021a0a9806480a28560529081408182a050a884a1a0818031 box17503_13_gram1183_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa142218082404296a28592a182a042a021a0a9806480a285 box17503_13_gram1183_run8_eq (box17503_13_gram1183_run16_eq))

def box17503_13_gram1183 : Tree 11 := .close 20 0xa142218082404296a28592a182a042a021a0a9806480a28560529081408182a050a884a1a0818031
private theorem box17503_13_gram1183_checked : box17503_13_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1182_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1183_run (by decide +kernel)

private def box17503_13_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1182_right.bind (run row17503Orientation.signs 8 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a3438190814081a94153a891a861a886a791a495a3718387a184a1a981a38193818031))).map Grid.toRows)
private def box17503_13_gram1184_run0 : Option (Grid 11) := box17503_13_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1184_run0_eq : (box17503_13_gram1182_right.bind (run row17503Orientation.signs 8 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a3438190814081a94153a891a861a886a791a495a3718387a184a1a981a38193818031)) = box17503_13_gram1184_run0 := by decide +kernel

private def box17503_13_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1184_run0.bind (run row17503Orientation.signs 8 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a3438190814081a94153a891a861a886a791a4))).map Grid.toRows)
private def box17503_13_gram1184_run8 : Option (Grid 11) := box17503_13_gram1184_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1184_run8_eq : (box17503_13_gram1184_run0.bind (run row17503Orientation.signs 8 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a3438190814081a94153a891a861a886a791a4)) = box17503_13_gram1184_run8 := by decide +kernel

private def box17503_13_gram1184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1184_run8.bind (run row17503Orientation.signs 8 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a34381))).map Grid.toRows)
private def box17503_13_gram1184_run16 : Option (Grid 11) := box17503_13_gram1184_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1184_run16_eq : (box17503_13_gram1184_run8.bind (run row17503Orientation.signs 8 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a34381)) = box17503_13_gram1184_run16 := by decide +kernel

private def box17503_13_gram1184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1184_run16.bind (run row17503Orientation.signs 8 0x64806052867195a86194648050436052438140818671))).map Grid.toRows)
private def box17503_13_gram1184_run24 : Option (Grid 11) := box17503_13_gram1184_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1184_run24_eq : (box17503_13_gram1184_run16.bind (run row17503Orientation.signs 8 0x64806052867195a86194648050436052438140818671)) = box17503_13_gram1184_run24 := by decide +kernel

private def box17503_13_gram1184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1184_run24.bind (run row17503Orientation.signs 3 0x648060528671))).map Grid.toRows)
private def box17503_13_gram1184_run32 : Option (Grid 11) := box17503_13_gram1184_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1184_run32_eq : (box17503_13_gram1184_run24.bind (run row17503Orientation.signs 3 0x648060528671)) = box17503_13_gram1184_run32 := by decide +kernel

private theorem box17503_13_gram1184_run : box17503_13_gram1182_right.bind (run row17503Orientation.signs 35 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a3438190814081a94153a891a861a886a791a495a3718387a184a1a981a38193818031) = box17503_13_gram1184_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a3438190814081a94153a891a861a886a791a495a3718387a184a1a981a38193818031 box17503_13_gram1184_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a3438190814081a94153a891a861a886a791a4 box17503_13_gram1184_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a34381 box17503_13_gram1184_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x64806052867195a86194648050436052438140818671 box17503_13_gram1184_run24_eq (box17503_13_gram1184_run32_eq))))

private def box17503_13_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1184_run32 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram1184_left : Option (Grid 11) := box17503_13_gram1184_leftRows.map Grid.ofRows
private theorem box17503_13_gram1184_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1184_run32 0 0 1 10 (156913523330730) false = box17503_13_gram1184_left := by decide +kernel

private def box17503_13_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1184_run32 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram1184_right : Option (Grid 11) := box17503_13_gram1184_rightRows.map Grid.ofRows
private theorem box17503_13_gram1184_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1184_run32 0 0 1 10 (156913523330730) true = box17503_13_gram1184_right := by decide +kernel

private def box17503_13_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1184_left.bind (run row17503Orientation.signs 8 0x9062605292a19081a2512150652051a850a891a4608484a140a1a081a941a031))).map Grid.toRows)
private def box17503_13_gram1185_run0 : Option (Grid 11) := box17503_13_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1185_run0_eq : (box17503_13_gram1184_left.bind (run row17503Orientation.signs 8 0x9062605292a19081a2512150652051a850a891a4608484a140a1a081a941a031)) = box17503_13_gram1185_run0 := by decide +kernel

private def box17503_13_gram1185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1185_run0.bind (run row17503Orientation.signs 8 0x9062605292a19081a2512150652051a8))).map Grid.toRows)
private def box17503_13_gram1185_run8 : Option (Grid 11) := box17503_13_gram1185_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1185_run8_eq : (box17503_13_gram1185_run0.bind (run row17503Orientation.signs 8 0x9062605292a19081a2512150652051a8)) = box17503_13_gram1185_run8 := by decide +kernel

private theorem box17503_13_gram1185_run : box17503_13_gram1184_left.bind (run row17503Orientation.signs 16 0x9062605292a19081a2512150652051a850a891a4608484a140a1a081a941a031) = box17503_13_gram1185_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9062605292a19081a2512150652051a850a891a4608484a140a1a081a941a031 box17503_13_gram1185_run0_eq (box17503_13_gram1185_run8_eq)

def box17503_13_gram1185 : Tree 11 := .close 16 0x9062605292a19081a2512150652051a850a891a4608484a140a1a081a941a031
private theorem box17503_13_gram1185_checked : box17503_13_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1184_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1185_run (by decide +kernel)

private def box17503_13_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1184_right.bind (run row17503Orientation.signs 8 0x319091809062605292a19381a2512150652093a891a851a850a8519891a4608484a140a1a081a031))).map Grid.toRows)
private def box17503_13_gram1186_run0 : Option (Grid 11) := box17503_13_gram1186_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1186_run0_eq : (box17503_13_gram1184_right.bind (run row17503Orientation.signs 8 0x319091809062605292a19381a2512150652093a891a851a850a8519891a4608484a140a1a081a031)) = box17503_13_gram1186_run0 := by decide +kernel

private def box17503_13_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1186_run0.bind (run row17503Orientation.signs 8 0x319091809062605292a19381a2512150652093a891a851a8))).map Grid.toRows)
private def box17503_13_gram1186_run8 : Option (Grid 11) := box17503_13_gram1186_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1186_run8_eq : (box17503_13_gram1186_run0.bind (run row17503Orientation.signs 8 0x319091809062605292a19381a2512150652093a891a851a8)) = box17503_13_gram1186_run8 := by decide +kernel

private def box17503_13_gram1186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1186_run8.bind (run row17503Orientation.signs 4 0x3190918090626052))).map Grid.toRows)
private def box17503_13_gram1186_run16 : Option (Grid 11) := box17503_13_gram1186_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1186_run16_eq : (box17503_13_gram1186_run8.bind (run row17503Orientation.signs 4 0x3190918090626052)) = box17503_13_gram1186_run16 := by decide +kernel

private theorem box17503_13_gram1186_run : box17503_13_gram1184_right.bind (run row17503Orientation.signs 20 0x319091809062605292a19381a2512150652093a891a851a850a8519891a4608484a140a1a081a031) = box17503_13_gram1186_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x319091809062605292a19381a2512150652093a891a851a850a8519891a4608484a140a1a081a031 box17503_13_gram1186_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x319091809062605292a19381a2512150652093a891a851a8 box17503_13_gram1186_run8_eq (box17503_13_gram1186_run16_eq))

def box17503_13_gram1186 : Tree 11 := .close 20 0x319091809062605292a19381a2512150652093a891a851a850a8519891a4608484a140a1a081a031
private theorem box17503_13_gram1186_checked : box17503_13_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1184_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1186_run (by decide +kernel)

def box17503_13_gram1184 : Tree 11 := .split 35 0x64806052867195a8619464805043605243814081867191a4619450438490648064a954a3438190814081a94153a891a861a886a791a495a3718387a184a1a981a38193818031 1 10 (156913523330730) box17503_13_gram1185 box17503_13_gram1186
private theorem box17503_13_gram1184_checked : box17503_13_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1182_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1184_run box17503_13_gram1184_left_eq box17503_13_gram1184_right_eq box17503_13_gram1185_checked box17503_13_gram1186_checked

def box17503_13_gram1182 : Tree 11 := .split 6 0x53a886a782a5a28587a1a381 1 8 (116080718971593) box17503_13_gram1183 box17503_13_gram1184
private theorem box17503_13_gram1182_checked : box17503_13_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1181_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1182_run box17503_13_gram1182_left_eq box17503_13_gram1182_right_eq box17503_13_gram1183_checked box17503_13_gram1184_checked

private def box17503_13_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1181_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_13_gram1187_run0 : Option (Grid 11) := box17503_13_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1187_run0_eq : (box17503_13_gram1181_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_13_gram1187_run0 := by decide +kernel

private theorem box17503_13_gram1187_run : box17503_13_gram1181_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_13_gram1187_run0 :=
  box17503_13_gram1187_run0_eq

private def box17503_13_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1187_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram1187_left : Option (Grid 11) := box17503_13_gram1187_leftRows.map Grid.ofRows
private theorem box17503_13_gram1187_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1187_run0 0 0 1 8 (116080718971593) false = box17503_13_gram1187_left := by decide +kernel

private def box17503_13_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1187_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram1187_right : Option (Grid 11) := box17503_13_gram1187_rightRows.map Grid.ofRows
private theorem box17503_13_gram1187_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1187_run0 0 0 1 8 (116080718971593) true = box17503_13_gram1187_right := by decide +kernel

private def box17503_13_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1187_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a920a285928591a4906292a182a021a0a285605282a0a980958050a8a08190818031))).map Grid.toRows)
private def box17503_13_gram1188_run0 : Option (Grid 11) := box17503_13_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1188_run0_eq : (box17503_13_gram1187_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a920a285928591a4906292a182a021a0a285605282a0a980958050a8a08190818031)) = box17503_13_gram1188_run0 := by decide +kernel

private def box17503_13_gram1188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1188_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a920a285928591a4906292a182a021a0a285))).map Grid.toRows)
private def box17503_13_gram1188_run8 : Option (Grid 11) := box17503_13_gram1188_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1188_run8_eq : (box17503_13_gram1188_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a920a285928591a4906292a182a021a0a285)) = box17503_13_gram1188_run8 := by decide +kernel

private def box17503_13_gram1188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1188_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a1908121a0a920))).map Grid.toRows)
private def box17503_13_gram1188_run16 : Option (Grid 11) := box17503_13_gram1188_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1188_run16_eq : (box17503_13_gram1188_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a1908121a0a920)) = box17503_13_gram1188_run16 := by decide +kernel

private theorem box17503_13_gram1188_run : box17503_13_gram1187_left.bind (run row17503Orientation.signs 23 0x90a2a092905292a1908121a0a920a285928591a4906292a182a021a0a285605282a0a980958050a8a08190818031) = box17503_13_gram1188_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2a092905292a1908121a0a920a285928591a4906292a182a021a0a285605282a0a980958050a8a08190818031 box17503_13_gram1188_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a092905292a1908121a0a920a285928591a4906292a182a021a0a285 box17503_13_gram1188_run8_eq (box17503_13_gram1188_run16_eq))

def box17503_13_gram1188 : Tree 11 := .close 23 0x90a2a092905292a1908121a0a920a285928591a4906292a182a021a0a285605282a0a980958050a8a08190818031
private theorem box17503_13_gram1188_checked : box17503_13_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1187_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1188_run (by decide +kernel)

private def box17503_13_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1187_right.bind (run row17503Orientation.signs 8 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1189_run0 : Option (Grid 11) := box17503_13_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1189_run0_eq : (box17503_13_gram1187_right.bind (run row17503Orientation.signs 8 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a850a884a1a381a0818031)) = box17503_13_gram1189_run0 := by decide +kernel

private def box17503_13_gram1189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1189_run0.bind (run row17503Orientation.signs 8 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0a28591a4a943954354a1938143814081))).map Grid.toRows)
private def box17503_13_gram1189_run8 : Option (Grid 11) := box17503_13_gram1189_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1189_run8_eq : (box17503_13_gram1189_run0.bind (run row17503Orientation.signs 8 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0a28591a4a943954354a1938143814081)) = box17503_13_gram1189_run8 := by decide +kernel

private def box17503_13_gram1189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1189_run8.bind (run row17503Orientation.signs 8 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1189_run16 : Option (Grid 11) := box17503_13_gram1189_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1189_run16_eq : (box17503_13_gram1189_run8.bind (run row17503Orientation.signs 8 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0)) = box17503_13_gram1189_run16 := by decide +kernel

private def box17503_13_gram1189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1189_run16.bind (run row17503Orientation.signs 6 0x90a4a09490a2a09292a1a941))).map Grid.toRows)
private def box17503_13_gram1189_run24 : Option (Grid 11) := box17503_13_gram1189_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1189_run24_eq : (box17503_13_gram1189_run16.bind (run row17503Orientation.signs 6 0x90a4a09490a2a09292a1a941)) = box17503_13_gram1189_run24 := by decide +kernel

private theorem box17503_13_gram1189_run : box17503_13_gram1187_right.bind (run row17503Orientation.signs 30 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a850a884a1a381a0818031) = box17503_13_gram1189_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a850a884a1a381a0818031 box17503_13_gram1189_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0a28591a4a943954354a1938143814081 box17503_13_gram1189_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0 box17503_13_gram1189_run16_eq (box17503_13_gram1189_run24_eq)))

def box17503_13_gram1189 : Tree 11 := .close 30 0x90a4a09490a2a09292a1a9419180a920905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a850a884a1a381a0818031
private theorem box17503_13_gram1189_checked : box17503_13_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1187_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1189_run (by decide +kernel)

def box17503_13_gram1187 : Tree 11 := .split 2 0xa25151a8 1 8 (116080718971593) box17503_13_gram1188 box17503_13_gram1189
private theorem box17503_13_gram1187_checked : box17503_13_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1181_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1187_run box17503_13_gram1187_left_eq box17503_13_gram1187_right_eq box17503_13_gram1188_checked box17503_13_gram1189_checked

def box17503_13_gram1181 : Tree 11 := .split 1 0x51a4 8 10 (-113591201807177) box17503_13_gram1182 box17503_13_gram1187
private theorem box17503_13_gram1181_checked : box17503_13_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1180_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1181_run box17503_13_gram1181_left_eq box17503_13_gram1181_right_eq box17503_13_gram1182_checked box17503_13_gram1187_checked

private def box17503_13_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1180_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a851a487a184a1a371a041a031))).map Grid.toRows)
private def box17503_13_gram1190_run0 : Option (Grid 11) := box17503_13_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1190_run0_eq : (box17503_13_gram1180_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a851a487a184a1a371a041a031)) = box17503_13_gram1190_run0 := by decide +kernel

private def box17503_13_gram1190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1190_run0.bind (run row17503Orientation.signs 3 0x504354a14381))).map Grid.toRows)
private def box17503_13_gram1190_run8 : Option (Grid 11) := box17503_13_gram1190_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1190_run8_eq : (box17503_13_gram1190_run0.bind (run row17503Orientation.signs 3 0x504354a14381)) = box17503_13_gram1190_run8 := by decide +kernel

private theorem box17503_13_gram1190_run : box17503_13_gram1180_right.bind (run row17503Orientation.signs 11 0x504354a1438153a851a851a487a184a1a371a041a031) = box17503_13_gram1190_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x504354a1438153a851a851a487a184a1a371a041a031 box17503_13_gram1190_run0_eq (box17503_13_gram1190_run8_eq)

private def box17503_13_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1190_run8 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram1190_left : Option (Grid 11) := box17503_13_gram1190_leftRows.map Grid.ofRows
private theorem box17503_13_gram1190_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1190_run8 0 0 8 10 (-113591201807177) false = box17503_13_gram1190_left := by decide +kernel

private def box17503_13_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1190_run8 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram1190_right : Option (Grid 11) := box17503_13_gram1190_rightRows.map Grid.ofRows
private theorem box17503_13_gram1190_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1190_run8 0 0 8 10 (-113591201807177) true = box17503_13_gram1190_right := by decide +kernel

private def box17503_13_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1190_left.bind (run row17503Orientation.signs 8 0x91a46194a9416480867191a461946052648091a850a886a7718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_13_gram1191_run0 : Option (Grid 11) := box17503_13_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1191_run0_eq : (box17503_13_gram1190_left.bind (run row17503Orientation.signs 8 0x91a46194a9416480867191a461946052648091a850a886a7718387a184a140a1a981a081)) = box17503_13_gram1191_run0 := by decide +kernel

private def box17503_13_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1191_run0.bind (run row17503Orientation.signs 8 0x91a46194a9416480867191a461946052648091a8))).map Grid.toRows)
private def box17503_13_gram1191_run8 : Option (Grid 11) := box17503_13_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1191_run8_eq : (box17503_13_gram1191_run0.bind (run row17503Orientation.signs 8 0x91a46194a9416480867191a461946052648091a8)) = box17503_13_gram1191_run8 := by decide +kernel

private def box17503_13_gram1191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1191_run8.bind (run row17503Orientation.signs 2 0x91a46194))).map Grid.toRows)
private def box17503_13_gram1191_run16 : Option (Grid 11) := box17503_13_gram1191_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1191_run16_eq : (box17503_13_gram1191_run8.bind (run row17503Orientation.signs 2 0x91a46194)) = box17503_13_gram1191_run16 := by decide +kernel

private theorem box17503_13_gram1191_run : box17503_13_gram1190_left.bind (run row17503Orientation.signs 18 0x91a46194a9416480867191a461946052648091a850a886a7718387a184a140a1a981a081) = box17503_13_gram1191_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x91a46194a9416480867191a461946052648091a850a886a7718387a184a140a1a981a081 box17503_13_gram1191_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x91a46194a9416480867191a461946052648091a8 box17503_13_gram1191_run8_eq (box17503_13_gram1191_run16_eq))

private def box17503_13_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1191_run16 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram1191_left : Option (Grid 11) := box17503_13_gram1191_leftRows.map Grid.ofRows
private theorem box17503_13_gram1191_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1191_run16 0 0 1 8 (116080718971593) false = box17503_13_gram1191_left := by decide +kernel

private def box17503_13_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1191_run16 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram1191_right : Option (Grid 11) := box17503_13_gram1191_rightRows.map Grid.ofRows
private theorem box17503_13_gram1191_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1191_run16 0 0 1 8 (116080718971593) true = box17503_13_gram1191_right := by decide +kernel

private def box17503_13_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1191_left.bind (run row17503Orientation.signs 8 0x90629271726161806130609490626052927150a860849781a0819081408186718031))).map Grid.toRows)
private def box17503_13_gram1192_run0 : Option (Grid 11) := box17503_13_gram1192_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1192_run0_eq : (box17503_13_gram1191_left.bind (run row17503Orientation.signs 8 0x90629271726161806130609490626052927150a860849781a0819081408186718031)) = box17503_13_gram1192_run0 := by decide +kernel

private def box17503_13_gram1192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1192_run0.bind (run row17503Orientation.signs 8 0x906292717261618061306094906260529271))).map Grid.toRows)
private def box17503_13_gram1192_run8 : Option (Grid 11) := box17503_13_gram1192_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1192_run8_eq : (box17503_13_gram1192_run0.bind (run row17503Orientation.signs 8 0x906292717261618061306094906260529271)) = box17503_13_gram1192_run8 := by decide +kernel

private def box17503_13_gram1192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1192_run8.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_13_gram1192_run16 : Option (Grid 11) := box17503_13_gram1192_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1192_run16_eq : (box17503_13_gram1192_run8.bind (run row17503Orientation.signs 1 0x9062)) = box17503_13_gram1192_run16 := by decide +kernel

private theorem box17503_13_gram1192_run : box17503_13_gram1191_left.bind (run row17503Orientation.signs 17 0x90629271726161806130609490626052927150a860849781a0819081408186718031) = box17503_13_gram1192_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x90629271726161806130609490626052927150a860849781a0819081408186718031 box17503_13_gram1192_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x906292717261618061306094906260529271 box17503_13_gram1192_run8_eq (box17503_13_gram1192_run16_eq))

def box17503_13_gram1192 : Tree 11 := .close 17 0x90629271726161806130609490626052927150a860849781a0819081408186718031
private theorem box17503_13_gram1192_checked : box17503_13_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1191_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1192_run (by decide +kernel)

private def box17503_13_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1191_right.bind (run row17503Orientation.signs 8 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a891a861a851a850a8519891a4608495a3718387a1a9819781a381a08190818031))).map Grid.toRows)
private def box17503_13_gram1193_run0 : Option (Grid 11) := box17503_13_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1193_run0_eq : (box17503_13_gram1191_right.bind (run row17503Orientation.signs 8 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a891a861a851a850a8519891a4608495a3718387a1a9819781a381a08190818031)) = box17503_13_gram1193_run0 := by decide +kernel

private def box17503_13_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1193_run0.bind (run row17503Orientation.signs 8 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a891a861a851a850a8519891a4608495a3))).map Grid.toRows)
private def box17503_13_gram1193_run8 : Option (Grid 11) := box17503_13_gram1193_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1193_run8_eq : (box17503_13_gram1193_run0.bind (run row17503Orientation.signs 8 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a891a861a851a850a8519891a4608495a3)) = box17503_13_gram1193_run8 := by decide +kernel

private def box17503_13_gram1193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1193_run8.bind (run row17503Orientation.signs 8 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a8))).map Grid.toRows)
private def box17503_13_gram1193_run16 : Option (Grid 11) := box17503_13_gram1193_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1193_run16_eq : (box17503_13_gram1193_run8.bind (run row17503Orientation.signs 8 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a8)) = box17503_13_gram1193_run16 := by decide +kernel

private def box17503_13_gram1193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1193_run16.bind (run row17503Orientation.signs 8 0x2096609492a34093a25390626052938143819081608140818671))).map Grid.toRows)
private def box17503_13_gram1193_run24 : Option (Grid 11) := box17503_13_gram1193_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1193_run24_eq : (box17503_13_gram1193_run16.bind (run row17503Orientation.signs 8 0x2096609492a34093a25390626052938143819081608140818671)) = box17503_13_gram1193_run24 := by decide +kernel

private def box17503_13_gram1193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1193_run24.bind (run row17503Orientation.signs 5 0x2096609492a34093a253))).map Grid.toRows)
private def box17503_13_gram1193_run32 : Option (Grid 11) := box17503_13_gram1193_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1193_run32_eq : (box17503_13_gram1193_run24.bind (run row17503Orientation.signs 5 0x2096609492a34093a253)) = box17503_13_gram1193_run32 := by decide +kernel

private theorem box17503_13_gram1193_run : box17503_13_gram1191_right.bind (run row17503Orientation.signs 37 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a891a861a851a850a8519891a4608495a3718387a1a9819781a381a08190818031) = box17503_13_gram1193_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a891a861a851a850a8519891a4608495a3718387a1a9819781a381a08190818031 box17503_13_gram1193_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a891a861a851a850a8519891a4608495a3 box17503_13_gram1193_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a8 box17503_13_gram1193_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x2096609492a34093a25390626052938143819081608140818671 box17503_13_gram1193_run24_eq (box17503_13_gram1193_run32_eq))))

def box17503_13_gram1193 : Tree 11 := .close 37 0x2096609492a34093a253906260529381438190816081408186719271a251725184902150652075a853a891a861a851a850a8519891a4608495a3718387a1a9819781a381a08190818031
private theorem box17503_13_gram1193_checked : box17503_13_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1191_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1193_run (by decide +kernel)

def box17503_13_gram1191 : Tree 11 := .split 18 0x91a46194a9416480867191a461946052648091a850a886a7718387a184a140a1a981a081 1 8 (116080718971593) box17503_13_gram1192 box17503_13_gram1193
private theorem box17503_13_gram1191_checked : box17503_13_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1190_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1191_run box17503_13_gram1191_left_eq box17503_13_gram1191_right_eq box17503_13_gram1192_checked box17503_13_gram1193_checked

private def box17503_13_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1190_right.bind (run row17503Orientation.signs 5 0x605253a891a850a886a7))).map Grid.toRows)
private def box17503_13_gram1194_run0 : Option (Grid 11) := box17503_13_gram1194_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1194_run0_eq : (box17503_13_gram1190_right.bind (run row17503Orientation.signs 5 0x605253a891a850a886a7)) = box17503_13_gram1194_run0 := by decide +kernel

private theorem box17503_13_gram1194_run : box17503_13_gram1190_right.bind (run row17503Orientation.signs 5 0x605253a891a850a886a7) = box17503_13_gram1194_run0 :=
  box17503_13_gram1194_run0_eq

private def box17503_13_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1194_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram1194_left : Option (Grid 11) := box17503_13_gram1194_leftRows.map Grid.ofRows
private theorem box17503_13_gram1194_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1194_run0 0 0 1 8 (116080718971593) false = box17503_13_gram1194_left := by decide +kernel

private def box17503_13_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1194_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram1194_right : Option (Grid 11) := box17503_13_gram1194_rightRows.map Grid.ofRows
private theorem box17503_13_gram1194_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1194_run0 0 0 1 8 (116080718971593) true = box17503_13_gram1194_right := by decide +kernel

private def box17503_13_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1194_left.bind (run row17503Orientation.signs 8 0x54324381849032404296906292a121a064804250a28591a4608454a3a9436052938143814081425182a06480a250215053a851a850a854a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1195_run0 : Option (Grid 11) := box17503_13_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1195_run0_eq : (box17503_13_gram1194_left.bind (run row17503Orientation.signs 8 0x54324381849032404296906292a121a064804250a28591a4608454a3a9436052938143814081425182a06480a250215053a851a850a854a384a140a1a381a0818031)) = box17503_13_gram1195_run0 := by decide +kernel

private def box17503_13_gram1195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1195_run0.bind (run row17503Orientation.signs 8 0x54324381849032404296906292a121a064804250a28591a4608454a3a9436052938143814081425182a06480a250215053a8))).map Grid.toRows)
private def box17503_13_gram1195_run8 : Option (Grid 11) := box17503_13_gram1195_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1195_run8_eq : (box17503_13_gram1195_run0.bind (run row17503Orientation.signs 8 0x54324381849032404296906292a121a064804250a28591a4608454a3a9436052938143814081425182a06480a250215053a8)) = box17503_13_gram1195_run8 := by decide +kernel

private def box17503_13_gram1195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1195_run8.bind (run row17503Orientation.signs 8 0x54324381849032404296906292a121a064804250a28591a4608454a3a94360529381))).map Grid.toRows)
private def box17503_13_gram1195_run16 : Option (Grid 11) := box17503_13_gram1195_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1195_run16_eq : (box17503_13_gram1195_run8.bind (run row17503Orientation.signs 8 0x54324381849032404296906292a121a064804250a28591a4608454a3a94360529381)) = box17503_13_gram1195_run16 := by decide +kernel

private def box17503_13_gram1195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1195_run16.bind (run row17503Orientation.signs 8 0x54324381849032404296906292a121a06480))).map Grid.toRows)
private def box17503_13_gram1195_run24 : Option (Grid 11) := box17503_13_gram1195_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1195_run24_eq : (box17503_13_gram1195_run16.bind (run row17503Orientation.signs 8 0x54324381849032404296906292a121a06480)) = box17503_13_gram1195_run24 := by decide +kernel

private def box17503_13_gram1195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1195_run24.bind (run row17503Orientation.signs 1 0x5432))).map Grid.toRows)
private def box17503_13_gram1195_run32 : Option (Grid 11) := box17503_13_gram1195_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1195_run32_eq : (box17503_13_gram1195_run24.bind (run row17503Orientation.signs 1 0x5432)) = box17503_13_gram1195_run32 := by decide +kernel

private theorem box17503_13_gram1195_run : box17503_13_gram1194_left.bind (run row17503Orientation.signs 33 0x54324381849032404296906292a121a064804250a28591a4608454a3a9436052938143814081425182a06480a250215053a851a850a854a384a140a1a381a0818031) = box17503_13_gram1195_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x54324381849032404296906292a121a064804250a28591a4608454a3a9436052938143814081425182a06480a250215053a851a850a854a384a140a1a381a0818031 box17503_13_gram1195_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x54324381849032404296906292a121a064804250a28591a4608454a3a9436052938143814081425182a06480a250215053a8 box17503_13_gram1195_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x54324381849032404296906292a121a064804250a28591a4608454a3a94360529381 box17503_13_gram1195_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x54324381849032404296906292a121a06480 box17503_13_gram1195_run24_eq (box17503_13_gram1195_run32_eq))))

def box17503_13_gram1195 : Tree 11 := .close 33 0x54324381849032404296906292a121a064804250a28591a4608454a3a9436052938143814081425182a06480a250215053a851a850a854a384a140a1a381a0818031
private theorem box17503_13_gram1195_checked : box17503_13_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1194_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1195_run (by decide +kernel)

private def box17503_13_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1194_right.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a853a891a851a850a886a791a495a37183a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram1196_run0 : Option (Grid 11) := box17503_13_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1196_run0_eq : (box17503_13_gram1194_right.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a853a891a851a850a886a791a495a37183a94387a184a1a38193814381a0818031)) = box17503_13_gram1196_run0 := by decide +kernel

private def box17503_13_gram1196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1196_run0.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a853a891a851a850a886a791a495a37183))).map Grid.toRows)
private def box17503_13_gram1196_run8 : Option (Grid 11) := box17503_13_gram1196_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1196_run8_eq : (box17503_13_gram1196_run0.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a853a891a851a850a886a791a495a37183)) = box17503_13_gram1196_run8 := by decide +kernel

private def box17503_13_gram1196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1196_run8.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a8))).map Grid.toRows)
private def box17503_13_gram1196_run16 : Option (Grid 11) := box17503_13_gram1196_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1196_run16_eq : (box17503_13_gram1196_run8.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a8)) = box17503_13_gram1196_run16 := by decide +kernel

private def box17503_13_gram1196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1196_run16.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943))).map Grid.toRows)
private def box17503_13_gram1196_run24 : Option (Grid 11) := box17503_13_gram1196_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1196_run24_eq : (box17503_13_gram1196_run16.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943)) = box17503_13_gram1196_run24 := by decide +kernel

private def box17503_13_gram1196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1196_run24.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a9418490918021508240324051984296906292714251))).map Grid.toRows)
private def box17503_13_gram1196_run32 : Option (Grid 11) := box17503_13_gram1196_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1196_run32_eq : (box17503_13_gram1196_run24.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a9418490918021508240324051984296906292714251)) = box17503_13_gram1196_run32 := by decide +kernel

private def box17503_13_gram1196_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1196_run32.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a94184909180))).map Grid.toRows)
private def box17503_13_gram1196_run40 : Option (Grid 11) := box17503_13_gram1196_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1196_run40_eq : (box17503_13_gram1196_run32.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a253425393814381a94184909180)) = box17503_13_gram1196_run40 := by decide +kernel

private def box17503_13_gram1196_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1196_run40.bind (run row17503Orientation.signs 3 0x321032a9a285))).map Grid.toRows)
private def box17503_13_gram1196_run48 : Option (Grid 11) := box17503_13_gram1196_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1196_run48_eq : (box17503_13_gram1196_run40.bind (run row17503Orientation.signs 3 0x321032a9a285)) = box17503_13_gram1196_run48 := by decide +kernel

private theorem box17503_13_gram1196_run : box17503_13_gram1194_right.bind (run row17503Orientation.signs 51 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a853a891a851a850a886a791a495a37183a94387a184a1a38193814381a0818031) = box17503_13_gram1196_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a853a891a851a850a886a791a495a37183a94387a184a1a38193814381a0818031 box17503_13_gram1196_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a853a891a851a850a886a791a495a37183 box17503_13_gram1196_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a8 box17503_13_gram1196_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943 box17503_13_gram1196_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a9a28521a4a253425393814381a9418490918021508240324051984296906292714251 box17503_13_gram1196_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a9a28521a4a253425393814381a94184909180 box17503_13_gram1196_run40_eq (box17503_13_gram1196_run48_eq))))))

def box17503_13_gram1196 : Tree 11 := .close 51 0x321032a9a28521a4a253425393814381a94184909180215082403240519842969062927142516480215095a8519891a4608454a3a943605297819381438190814081648095a853a891a851a850a886a791a495a37183a94387a184a1a38193814381a0818031
private theorem box17503_13_gram1196_checked : box17503_13_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1194_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1196_run (by decide +kernel)

def box17503_13_gram1194 : Tree 11 := .split 5 0x605253a891a850a886a7 1 8 (116080718971593) box17503_13_gram1195 box17503_13_gram1196
private theorem box17503_13_gram1194_checked : box17503_13_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1190_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1194_run box17503_13_gram1194_left_eq box17503_13_gram1194_right_eq box17503_13_gram1195_checked box17503_13_gram1196_checked

def box17503_13_gram1190 : Tree 11 := .split 11 0x504354a1438153a851a851a487a184a1a371a041a031 8 10 (-113591201807177) box17503_13_gram1191 box17503_13_gram1194
private theorem box17503_13_gram1190_checked : box17503_13_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1180_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1190_run box17503_13_gram1190_left_eq box17503_13_gram1190_right_eq box17503_13_gram1191_checked box17503_13_gram1194_checked

def box17503_13_gram1180 : Tree 11 := .split 6 0x4081903191a4a98193818031 1 10 (163102426405524) box17503_13_gram1181 box17503_13_gram1190
private theorem box17503_13_gram1180_checked : box17503_13_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1179_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1180_run box17503_13_gram1180_left_eq box17503_13_gram1180_right_eq box17503_13_gram1181_checked box17503_13_gram1190_checked

private def box17503_13_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1179_right.bind (run row17503Orientation.signs 8 0x503153a8519891a451a495a39381a371a941903153a891a891a4718387a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1197_run0 : Option (Grid 11) := box17503_13_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1197_run0_eq : (box17503_13_gram1179_right.bind (run row17503Orientation.signs 8 0x503153a8519891a451a495a39381a371a941903153a891a891a4718387a1a981a3819381a0818031)) = box17503_13_gram1197_run0 := by decide +kernel

private def box17503_13_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1197_run0.bind (run row17503Orientation.signs 8 0x503153a8519891a451a495a39381a371a941903153a891a8))).map Grid.toRows)
private def box17503_13_gram1197_run8 : Option (Grid 11) := box17503_13_gram1197_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1197_run8_eq : (box17503_13_gram1197_run0.bind (run row17503Orientation.signs 8 0x503153a8519891a451a495a39381a371a941903153a891a8)) = box17503_13_gram1197_run8 := by decide +kernel

private def box17503_13_gram1197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1197_run8.bind (run row17503Orientation.signs 4 0x503153a8519891a4))).map Grid.toRows)
private def box17503_13_gram1197_run16 : Option (Grid 11) := box17503_13_gram1197_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1197_run16_eq : (box17503_13_gram1197_run8.bind (run row17503Orientation.signs 4 0x503153a8519891a4)) = box17503_13_gram1197_run16 := by decide +kernel

private theorem box17503_13_gram1197_run : box17503_13_gram1179_right.bind (run row17503Orientation.signs 20 0x503153a8519891a451a495a39381a371a941903153a891a891a4718387a1a981a3819381a0818031) = box17503_13_gram1197_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x503153a8519891a451a495a39381a371a941903153a891a891a4718387a1a981a3819381a0818031 box17503_13_gram1197_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x503153a8519891a451a495a39381a371a941903153a891a8 box17503_13_gram1197_run8_eq (box17503_13_gram1197_run16_eq))

private def box17503_13_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1197_run16 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram1197_left : Option (Grid 11) := box17503_13_gram1197_leftRows.map Grid.ofRows
private theorem box17503_13_gram1197_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1197_run16 0 0 1 10 (163102426405524) false = box17503_13_gram1197_left := by decide +kernel

private def box17503_13_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1197_run16 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram1197_right : Option (Grid 11) := box17503_13_gram1197_rightRows.map Grid.ofRows
private theorem box17503_13_gram1197_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1197_run16 0 0 1 10 (163102426405524) true = box17503_13_gram1197_right := by decide +kernel

private def box17503_13_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1197_left.bind (run row17503Orientation.signs 3 0x40a1a371a031))).map Grid.toRows)
private def box17503_13_gram1198_run0 : Option (Grid 11) := box17503_13_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1198_run0_eq : (box17503_13_gram1197_left.bind (run row17503Orientation.signs 3 0x40a1a371a031)) = box17503_13_gram1198_run0 := by decide +kernel

private theorem box17503_13_gram1198_run : box17503_13_gram1197_left.bind (run row17503Orientation.signs 3 0x40a1a371a031) = box17503_13_gram1198_run0 :=
  box17503_13_gram1198_run0_eq

private def box17503_13_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1198_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram1198_left : Option (Grid 11) := box17503_13_gram1198_leftRows.map Grid.ofRows
private theorem box17503_13_gram1198_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1198_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram1198_left := by decide +kernel

private def box17503_13_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1198_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram1198_right : Option (Grid 11) := box17503_13_gram1198_rightRows.map Grid.ofRows
private theorem box17503_13_gram1198_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1198_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram1198_right := by decide +kernel

private def box17503_13_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1198_left.bind (run row17503Orientation.signs 8 0x6084648086716194648095a8849186716194a941648091a460528491a94191a861a850a886a7718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram1199_run0 : Option (Grid 11) := box17503_13_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1199_run0_eq : (box17503_13_gram1198_left.bind (run row17503Orientation.signs 8 0x6084648086716194648095a8849186716194a941648091a460528491a94191a861a850a886a7718387a184a1a081)) = box17503_13_gram1199_run0 := by decide +kernel

private def box17503_13_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1199_run0.bind (run row17503Orientation.signs 8 0x6084648086716194648095a8849186716194a941648091a460528491a941))).map Grid.toRows)
private def box17503_13_gram1199_run8 : Option (Grid 11) := box17503_13_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1199_run8_eq : (box17503_13_gram1199_run0.bind (run row17503Orientation.signs 8 0x6084648086716194648095a8849186716194a941648091a460528491a941)) = box17503_13_gram1199_run8 := by decide +kernel

private def box17503_13_gram1199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1199_run8.bind (run row17503Orientation.signs 7 0x6084648086716194648095a88491))).map Grid.toRows)
private def box17503_13_gram1199_run16 : Option (Grid 11) := box17503_13_gram1199_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1199_run16_eq : (box17503_13_gram1199_run8.bind (run row17503Orientation.signs 7 0x6084648086716194648095a88491)) = box17503_13_gram1199_run16 := by decide +kernel

private theorem box17503_13_gram1199_run : box17503_13_gram1198_left.bind (run row17503Orientation.signs 23 0x6084648086716194648095a8849186716194a941648091a460528491a94191a861a850a886a7718387a184a1a081) = box17503_13_gram1199_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x6084648086716194648095a8849186716194a941648091a460528491a94191a861a850a886a7718387a184a1a081 box17503_13_gram1199_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x6084648086716194648095a8849186716194a941648091a460528491a941 box17503_13_gram1199_run8_eq (box17503_13_gram1199_run16_eq))

private def box17503_13_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1199_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1199_left : Option (Grid 11) := box17503_13_gram1199_leftRows.map Grid.ofRows
private theorem box17503_13_gram1199_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1199_run16 0 0 1 8 (140125040652363) false = box17503_13_gram1199_left := by decide +kernel

private def box17503_13_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1199_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1199_right : Option (Grid 11) := box17503_13_gram1199_rightRows.map Grid.ofRows
private theorem box17503_13_gram1199_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1199_run16 0 0 1 8 (140125040652363) true = box17503_13_gram1199_right := by decide +kernel

private def box17503_13_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1199_left.bind (run row17503Orientation.signs 8 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671a25142516480215050a8519854a3718384a18491a3814381a081908186718031))).map Grid.toRows)
private def box17503_13_gram1200_run0 : Option (Grid 11) := box17503_13_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1200_run0_eq : (box17503_13_gram1199_left.bind (run row17503Orientation.signs 8 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671a25142516480215050a8519854a3718384a18491a3814381a081908186718031)) = box17503_13_gram1200_run0 := by decide +kernel

private def box17503_13_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1200_run0.bind (run row17503Orientation.signs 8 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671a25142516480215050a8519854a37183))).map Grid.toRows)
private def box17503_13_gram1200_run8 : Option (Grid 11) := box17503_13_gram1200_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1200_run8_eq : (box17503_13_gram1200_run0.bind (run row17503Orientation.signs 8 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671a25142516480215050a8519854a37183)) = box17503_13_gram1200_run8 := by decide +kernel

private def box17503_13_gram1200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1200_run8.bind (run row17503Orientation.signs 8 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671))).map Grid.toRows)
private def box17503_13_gram1200_run16 : Option (Grid 11) := box17503_13_gram1200_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1200_run16_eq : (box17503_13_gram1200_run8.bind (run row17503Orientation.signs 8 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671)) = box17503_13_gram1200_run16 := by decide +kernel

private def box17503_13_gram1200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1200_run16.bind (run row17503Orientation.signs 8 0x9052504292717261218021508240612050984296829554a3))).map Grid.toRows)
private def box17503_13_gram1200_run24 : Option (Grid 11) := box17503_13_gram1200_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1200_run24_eq : (box17503_13_gram1200_run16.bind (run row17503Orientation.signs 8 0x9052504292717261218021508240612050984296829554a3)) = box17503_13_gram1200_run24 := by decide +kernel

private def box17503_13_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1200_run24.bind (run row17503Orientation.signs 4 0x9052504292717261))).map Grid.toRows)
private def box17503_13_gram1200_run32 : Option (Grid 11) := box17503_13_gram1200_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1200_run32_eq : (box17503_13_gram1200_run24.bind (run row17503Orientation.signs 4 0x9052504292717261)) = box17503_13_gram1200_run32 := by decide +kernel

private theorem box17503_13_gram1200_run : box17503_13_gram1199_left.bind (run row17503Orientation.signs 36 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671a25142516480215050a8519854a3718384a18491a3814381a081908186718031) = box17503_13_gram1200_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671a25142516480215050a8519854a3718384a18491a3814381a081908186718031 box17503_13_gram1200_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671a25142516480215050a8519854a37183 box17503_13_gram1200_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671 box17503_13_gram1200_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9052504292717261218021508240612050984296829554a3 box17503_13_gram1200_run24_eq (box17503_13_gram1200_run32_eq))))

def box17503_13_gram1200 : Tree 11 := .close 36 0x9052504292717261218021508240612050984296829554a39062605292a197814381608140818671a25142516480215050a8519854a3718384a18491a3814381a081908186718031
private theorem box17503_13_gram1200_checked : box17503_13_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1199_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1200_run (by decide +kernel)

private def box17503_13_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1199_right.bind (run row17503Orientation.signs 8 0x6052608186716571652075a861a851a850a8a09887a1a08190818031))).map Grid.toRows)
private def box17503_13_gram1201_run0 : Option (Grid 11) := box17503_13_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1201_run0_eq : (box17503_13_gram1199_right.bind (run row17503Orientation.signs 8 0x6052608186716571652075a861a851a850a8a09887a1a08190818031)) = box17503_13_gram1201_run0 := by decide +kernel

private def box17503_13_gram1201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1201_run0.bind (run row17503Orientation.signs 6 0x6052608186716571652075a8))).map Grid.toRows)
private def box17503_13_gram1201_run8 : Option (Grid 11) := box17503_13_gram1201_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1201_run8_eq : (box17503_13_gram1201_run0.bind (run row17503Orientation.signs 6 0x6052608186716571652075a8)) = box17503_13_gram1201_run8 := by decide +kernel

private theorem box17503_13_gram1201_run : box17503_13_gram1199_right.bind (run row17503Orientation.signs 14 0x6052608186716571652075a861a851a850a8a09887a1a08190818031) = box17503_13_gram1201_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x6052608186716571652075a861a851a850a8a09887a1a08190818031 box17503_13_gram1201_run0_eq (box17503_13_gram1201_run8_eq)

def box17503_13_gram1201 : Tree 11 := .close 14 0x6052608186716571652075a861a851a850a8a09887a1a08190818031
private theorem box17503_13_gram1201_checked : box17503_13_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1199_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1201_run (by decide +kernel)

def box17503_13_gram1199 : Tree 11 := .split 23 0x6084648086716194648095a8849186716194a941648091a460528491a94191a861a850a886a7718387a184a1a081 1 8 (140125040652363) box17503_13_gram1200 box17503_13_gram1201
private theorem box17503_13_gram1199_checked : box17503_13_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1198_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1199_run box17503_13_gram1199_left_eq box17503_13_gram1199_right_eq box17503_13_gram1200_checked box17503_13_gram1201_checked

private def box17503_13_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1198_right.bind (run row17503Orientation.signs 5 0x8490908153a891a886a7))).map Grid.toRows)
private def box17503_13_gram1202_run0 : Option (Grid 11) := box17503_13_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1202_run0_eq : (box17503_13_gram1198_right.bind (run row17503Orientation.signs 5 0x8490908153a891a886a7)) = box17503_13_gram1202_run0 := by decide +kernel

private theorem box17503_13_gram1202_run : box17503_13_gram1198_right.bind (run row17503Orientation.signs 5 0x8490908153a891a886a7) = box17503_13_gram1202_run0 :=
  box17503_13_gram1202_run0_eq

private def box17503_13_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1202_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1202_left : Option (Grid 11) := box17503_13_gram1202_leftRows.map Grid.ofRows
private theorem box17503_13_gram1202_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1202_run0 0 0 1 8 (140125040652363) false = box17503_13_gram1202_left := by decide +kernel

private def box17503_13_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1202_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1202_right : Option (Grid 11) := box17503_13_gram1202_rightRows.map Grid.ofRows
private theorem box17503_13_gram1202_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1202_run0 0 0 1 8 (140125040652363) true = box17503_13_gram1202_right := by decide +kernel

private def box17503_13_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1202_left.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150519891a486716194648095a854a3a94360524381408150a884a19381a0818031))).map Grid.toRows)
private def box17503_13_gram1203_run0 : Option (Grid 11) := box17503_13_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1203_run0_eq : (box17503_13_gram1202_left.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150519891a486716194648095a854a3a94360524381408150a884a19381a0818031)) = box17503_13_gram1203_run0 := by decide +kernel

private def box17503_13_gram1203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1203_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150519891a486716194648095a854a3a943))).map Grid.toRows)
private def box17503_13_gram1203_run8 : Option (Grid 11) := box17503_13_gram1203_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1203_run8_eq : (box17503_13_gram1203_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150519891a486716194648095a854a3a943)) = box17503_13_gram1203_run8 := by decide +kernel

private def box17503_13_gram1203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1203_run8.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150))).map Grid.toRows)
private def box17503_13_gram1203_run16 : Option (Grid 11) := box17503_13_gram1203_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1203_run16_eq : (box17503_13_gram1203_run8.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150)) = box17503_13_gram1203_run16 := by decide +kernel

private def box17503_13_gram1203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1203_run16.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3a2538240324042964253924332404296924342969243429664808671))).map Grid.toRows)
private def box17503_13_gram1203_run24 : Option (Grid 11) := box17503_13_gram1203_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1203_run24_eq : (box17503_13_gram1203_run16.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3a2538240324042964253924332404296924342969243429664808671)) = box17503_13_gram1203_run24 := by decide +kernel

private def box17503_13_gram1203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1203_run24.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3a25382403240429642539243))).map Grid.toRows)
private def box17503_13_gram1203_run32 : Option (Grid 11) := box17503_13_gram1203_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1203_run32_eq : (box17503_13_gram1203_run24.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3a25382403240429642539243)) = box17503_13_gram1203_run32 := by decide +kernel

private def box17503_13_gram1203_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1203_run32.bind (run row17503Orientation.signs 4 0xa142213032a94296))).map Grid.toRows)
private def box17503_13_gram1203_run40 : Option (Grid 11) := box17503_13_gram1203_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1203_run40_eq : (box17503_13_gram1203_run32.bind (run row17503Orientation.signs 4 0xa142213032a94296)) = box17503_13_gram1203_run40 := by decide +kernel

private theorem box17503_13_gram1203_run : box17503_13_gram1202_left.bind (run row17503Orientation.signs 44 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150519891a486716194648095a854a3a94360524381408150a884a19381a0818031) = box17503_13_gram1203_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150519891a486716194648095a854a3a94360524381408150a884a19381a0818031 box17503_13_gram1203_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150519891a486716194648095a854a3a943 box17503_13_gram1203_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150 box17503_13_gram1203_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa142213032a94296a28592a3a2538240324042964253924332404296924342969243429664808671 box17503_13_gram1203_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa142213032a94296a28592a3a25382403240429642539243 box17503_13_gram1203_run32_eq (box17503_13_gram1203_run40_eq)))))

def box17503_13_gram1203 : Tree 11 := .close 44 0xa142213032a94296a28592a3a25382403240429642539243324042969243429692434296648086713210619492a19381a251425164802150519891a486716194648095a854a3a94360524381408150a884a19381a0818031
private theorem box17503_13_gram1203_checked : box17503_13_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1202_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1203_run (by decide +kernel)

private def box17503_13_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1202_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429691a492a19381a2514251a94164802150519891a454a36052438195a853a891a850a886a787a184a18491a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram1204_run0 : Option (Grid 11) := box17503_13_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1204_run0_eq : (box17503_13_gram1202_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429691a492a19381a2514251a94164802150519891a454a36052438195a853a891a850a886a787a184a18491a981a381a0818031)) = box17503_13_gram1204_run0 := by decide +kernel

private def box17503_13_gram1204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1204_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429691a492a19381a2514251a94164802150519891a454a36052438195a853a891a850a8))).map Grid.toRows)
private def box17503_13_gram1204_run8 : Option (Grid 11) := box17503_13_gram1204_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1204_run8_eq : (box17503_13_gram1204_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429691a492a19381a2514251a94164802150519891a454a36052438195a853a891a850a8)) = box17503_13_gram1204_run8 := by decide +kernel

private def box17503_13_gram1204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1204_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429691a492a19381a2514251a941648021505198))).map Grid.toRows)
private def box17503_13_gram1204_run16 : Option (Grid 11) := box17503_13_gram1204_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1204_run16_eq : (box17503_13_gram1204_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429691a492a19381a2514251a941648021505198)) = box17503_13_gram1204_run16 := by decide +kernel

private def box17503_13_gram1204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1204_run16.bind (run row17503Orientation.signs 7 0x312032a921a9a2858240429691a4))).map Grid.toRows)
private def box17503_13_gram1204_run24 : Option (Grid 11) := box17503_13_gram1204_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1204_run24_eq : (box17503_13_gram1204_run16.bind (run row17503Orientation.signs 7 0x312032a921a9a2858240429691a4)) = box17503_13_gram1204_run24 := by decide +kernel

private theorem box17503_13_gram1204_run : box17503_13_gram1202_right.bind (run row17503Orientation.signs 31 0x312032a921a9a2858240429691a492a19381a2514251a94164802150519891a454a36052438195a853a891a850a886a787a184a18491a981a381a0818031) = box17503_13_gram1204_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312032a921a9a2858240429691a492a19381a2514251a94164802150519891a454a36052438195a853a891a850a886a787a184a18491a981a381a0818031 box17503_13_gram1204_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a921a9a2858240429691a492a19381a2514251a94164802150519891a454a36052438195a853a891a850a8 box17503_13_gram1204_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a9a2858240429691a492a19381a2514251a941648021505198 box17503_13_gram1204_run16_eq (box17503_13_gram1204_run24_eq)))

def box17503_13_gram1204 : Tree 11 := .close 31 0x312032a921a9a2858240429691a492a19381a2514251a94164802150519891a454a36052438195a853a891a850a886a787a184a18491a981a381a0818031
private theorem box17503_13_gram1204_checked : box17503_13_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1202_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1204_run (by decide +kernel)

def box17503_13_gram1202 : Tree 11 := .split 5 0x8490908153a891a886a7 1 8 (140125040652363) box17503_13_gram1203 box17503_13_gram1204
private theorem box17503_13_gram1202_checked : box17503_13_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1198_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1202_run box17503_13_gram1202_left_eq box17503_13_gram1202_right_eq box17503_13_gram1203_checked box17503_13_gram1204_checked

def box17503_13_gram1198 : Tree 11 := .split 3 0x40a1a371a031 8 10 (-113591201807177) box17503_13_gram1199 box17503_13_gram1202
private theorem box17503_13_gram1198_checked : box17503_13_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1197_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1198_run box17503_13_gram1198_left_eq box17503_13_gram1198_right_eq box17503_13_gram1199_checked box17503_13_gram1202_checked

private def box17503_13_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1197_right.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371a941648053a891a861a850a886a791a4718387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_13_gram1205_run0 : Option (Grid 11) := box17503_13_gram1205_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1205_run0_eq : (box17503_13_gram1197_right.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371a941648053a891a861a850a886a791a4718387a184a140a1a981a081a371a031)) = box17503_13_gram1205_run0 := by decide +kernel

private def box17503_13_gram1205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1205_run0.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371a941648053a891a861a850a886a791a4))).map Grid.toRows)
private def box17503_13_gram1205_run8 : Option (Grid 11) := box17503_13_gram1205_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1205_run8_eq : (box17503_13_gram1205_run0.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371a941648053a891a861a850a886a791a4)) = box17503_13_gram1205_run8 := by decide +kernel

private def box17503_13_gram1205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1205_run8.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371))).map Grid.toRows)
private def box17503_13_gram1205_run16 : Option (Grid 11) := box17503_13_gram1205_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1205_run16_eq : (box17503_13_gram1205_run8.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371)) = box17503_13_gram1205_run16 := by decide +kernel

private def box17503_13_gram1205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1205_run16.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194))).map Grid.toRows)
private def box17503_13_gram1205_run24 : Option (Grid 11) := box17503_13_gram1205_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1205_run24_eq : (box17503_13_gram1205_run16.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194)) = box17503_13_gram1205_run24 := by decide +kernel

private def box17503_13_gram1205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1205_run24.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a484919781938143818671))).map Grid.toRows)
private def box17503_13_gram1205_run32 : Option (Grid 11) := box17503_13_gram1205_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1205_run32_eq : (box17503_13_gram1205_run24.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a484919781938143818671)) = box17503_13_gram1205_run32 := by decide +kernel

private def box17503_13_gram1205_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1205_run32.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a941648082403240))).map Grid.toRows)
private def box17503_13_gram1205_run40 : Option (Grid 11) := box17503_13_gram1205_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1205_run40_eq : (box17503_13_gram1205_run32.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296a285928591a46194a941648082403240)) = box17503_13_gram1205_run40 := by decide +kernel

private def box17503_13_gram1205_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1205_run40.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296))).map Grid.toRows)
private def box17503_13_gram1205_run48 : Option (Grid 11) := box17503_13_gram1205_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1205_run48_eq : (box17503_13_gram1205_run40.bind (run row17503Orientation.signs 8 0x90525042908192717261213032a995a84296)) = box17503_13_gram1205_run48 := by decide +kernel

private def box17503_13_gram1205_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1205_run48.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_13_gram1205_run56 : Option (Grid 11) := box17503_13_gram1205_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1205_run56_eq : (box17503_13_gram1205_run48.bind (run row17503Orientation.signs 1 0x9052)) = box17503_13_gram1205_run56 := by decide +kernel

private theorem box17503_13_gram1205_run : box17503_13_gram1197_right.bind (run row17503Orientation.signs 57 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371a941648053a891a861a850a886a791a4718387a184a140a1a981a081a371a031) = box17503_13_gram1205_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371a941648053a891a861a850a886a791a4718387a184a140a1a981a081a371a031 box17503_13_gram1205_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371a941648053a891a861a850a886a791a4 box17503_13_gram1205_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371 box17503_13_gram1205_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194 box17503_13_gram1205_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a484919781938143818671 box17503_13_gram1205_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x90525042908192717261213032a995a84296a285928591a46194a941648082403240 box17503_13_gram1205_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x90525042908192717261213032a995a84296 box17503_13_gram1205_run48_eq (box17503_13_gram1205_run56_eq)))))))

def box17503_13_gram1205 : Tree 11 := .close 57 0x90525042908192717261213032a995a84296a285928591a46194a94164808240324095a8429691a48491978193814381867192714251a9416480519891a451a46194608495a354a36052849197814381a371a941648053a891a861a850a886a791a4718387a184a140a1a981a081a371a031
private theorem box17503_13_gram1205_checked : box17503_13_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1197_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1205_run (by decide +kernel)

def box17503_13_gram1197 : Tree 11 := .split 20 0x503153a8519891a451a495a39381a371a941903153a891a891a4718387a1a981a3819381a0818031 1 10 (163102426405524) box17503_13_gram1198 box17503_13_gram1205
private theorem box17503_13_gram1197_checked : box17503_13_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1179_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1197_run box17503_13_gram1197_left_eq box17503_13_gram1197_right_eq box17503_13_gram1198_checked box17503_13_gram1205_checked

def box17503_13_gram1179 : Tree 11 := .split 1 0x91a8 1 8 (128102879811978) box17503_13_gram1180 box17503_13_gram1197
theorem box17503_13_gram1179_checked : box17503_13_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1169_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1179_run box17503_13_gram1179_left_eq box17503_13_gram1179_right_eq box17503_13_gram1180_checked box17503_13_gram1197_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
