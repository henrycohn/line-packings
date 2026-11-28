module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_4_gram193_run : box36653_4_gram119_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram119_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram119_right

private def box36653_4_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram119_right 0 0 0 5 (145103347932143) false).map Grid.toRows)
private def box36653_4_gram193_left : Option (Grid 11) := box36653_4_gram193_leftRows.map Grid.ofRows
private theorem box36653_4_gram193_left_eq : splitChild? row36653Orientation.signs box36653_4_gram119_right 0 0 0 5 (145103347932143) false = box36653_4_gram193_left := by decide +kernel

private def box36653_4_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram119_right 0 0 0 5 (145103347932143) true).map Grid.toRows)
private def box36653_4_gram193_right : Option (Grid 11) := box36653_4_gram193_rightRows.map Grid.ofRows
private theorem box36653_4_gram193_right_eq : splitChild? row36653Orientation.signs box36653_4_gram119_right 0 0 0 5 (145103347932143) true = box36653_4_gram193_right := by decide +kernel

private def box36653_4_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram193_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram194_run0 : Option (Grid 11) := box36653_4_gram194_run0Rows.map Grid.ofRows
private theorem box36653_4_gram194_run0_eq : (box36653_4_gram193_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram194_run0 := by decide +kernel

private theorem box36653_4_gram194_run : box36653_4_gram193_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram194_run0 :=
  box36653_4_gram194_run0_eq

private def box36653_4_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram194_run0 0 0 0 8 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram194_left : Option (Grid 11) := box36653_4_gram194_leftRows.map Grid.ofRows
private theorem box36653_4_gram194_left_eq : splitChild? row36653Orientation.signs box36653_4_gram194_run0 0 0 0 8 (42575925275774) false = box36653_4_gram194_left := by decide +kernel

private def box36653_4_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram194_run0 0 0 0 8 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram194_right : Option (Grid 11) := box36653_4_gram194_rightRows.map Grid.ofRows
private theorem box36653_4_gram194_right_eq : splitChild? row36653Orientation.signs box36653_4_gram194_run0 0 0 0 8 (42575925275774) true = box36653_4_gram194_right := by decide +kernel

private def box36653_4_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram194_left.bind (run row36653Orientation.signs 6 0x603253103210a08331808150))).map Grid.toRows)
private def box36653_4_gram195_run0 : Option (Grid 11) := box36653_4_gram195_run0Rows.map Grid.ofRows
private theorem box36653_4_gram195_run0_eq : (box36653_4_gram194_left.bind (run row36653Orientation.signs 6 0x603253103210a08331808150)) = box36653_4_gram195_run0 := by decide +kernel

private theorem box36653_4_gram195_run : box36653_4_gram194_left.bind (run row36653Orientation.signs 6 0x603253103210a08331808150) = box36653_4_gram195_run0 :=
  box36653_4_gram195_run0_eq

private def box36653_4_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram195_run0 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram195_left : Option (Grid 11) := box36653_4_gram195_leftRows.map Grid.ofRows
private theorem box36653_4_gram195_left_eq : splitChild? row36653Orientation.signs box36653_4_gram195_run0 0 0 5 8 (-42575925275775) false = box36653_4_gram195_left := by decide +kernel

private def box36653_4_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram195_run0 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram195_right : Option (Grid 11) := box36653_4_gram195_rightRows.map Grid.ofRows
private theorem box36653_4_gram195_right_eq : splitChild? row36653Orientation.signs box36653_4_gram195_run0 0 0 5 8 (-42575925275775) true = box36653_4_gram195_right := by decide +kernel

private def box36653_4_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram195_left.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365652053a8a685608554a1a380a1806520a0856085a0526520a285608565828250))).map Grid.toRows)
private def box36653_4_gram196_run0 : Option (Grid 11) := box36653_4_gram196_run0Rows.map Grid.ofRows
private theorem box36653_4_gram196_run0_eq : (box36653_4_gram195_left.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365652053a8a685608554a1a380a1806520a0856085a0526520a285608565828250)) = box36653_4_gram196_run0 := by decide +kernel

private def box36653_4_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_run0.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365652053a8a685608554a1a380a1806520))).map Grid.toRows)
private def box36653_4_gram196_run8 : Option (Grid 11) := box36653_4_gram196_run8Rows.map Grid.ofRows
private theorem box36653_4_gram196_run8_eq : (box36653_4_gram196_run0.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365652053a8a685608554a1a380a1806520)) = box36653_4_gram196_run8 := by decide +kernel

private def box36653_4_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_run8.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365))).map Grid.toRows)
private def box36653_4_gram196_run16 : Option (Grid 11) := box36653_4_gram196_run16Rows.map Grid.ofRows
private theorem box36653_4_gram196_run16_eq : (box36653_4_gram196_run8.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365)) = box36653_4_gram196_run16 := by decide +kernel

private def box36653_4_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_run16.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a365653260323250))).map Grid.toRows)
private def box36653_4_gram196_run24 : Option (Grid 11) := box36653_4_gram196_run24Rows.map Grid.ofRows
private theorem box36653_4_gram196_run24_eq : (box36653_4_gram196_run16.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a365653260323250)) = box36653_4_gram196_run24 := by decide +kernel

private def box36653_4_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_run24.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680))).map Grid.toRows)
private def box36653_4_gram196_run32 : Option (Grid 11) := box36653_4_gram196_run32Rows.map Grid.ofRows
private theorem box36653_4_gram196_run32_eq : (box36653_4_gram196_run24.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680)) = box36653_4_gram196_run32 := by decide +kernel

private def box36653_4_gram196_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_run32.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a054803250814053103165618440515480))).map Grid.toRows)
private def box36653_4_gram196_run40 : Option (Grid 11) := box36653_4_gram196_run40Rows.map Grid.ofRows
private theorem box36653_4_gram196_run40_eq : (box36653_4_gram196_run32.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a054803250814053103165618440515480)) = box36653_4_gram196_run40 := by decide +kernel

private def box36653_4_gram196_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_run40.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0))).map Grid.toRows)
private def box36653_4_gram196_run48 : Option (Grid 11) := box36653_4_gram196_run48Rows.map Grid.ofRows
private theorem box36653_4_gram196_run48_eq : (box36653_4_gram196_run40.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0)) = box36653_4_gram196_run48 := by decide +kernel

private def box36653_4_gram196_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_run48.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a0548081405310))).map Grid.toRows)
private def box36653_4_gram196_run56 : Option (Grid 11) := box36653_4_gram196_run56Rows.map Grid.ofRows
private theorem box36653_4_gram196_run56_eq : (box36653_4_gram196_run48.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a0548081405310)) = box36653_4_gram196_run56 := by decide +kernel

private def box36653_4_gram196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_run56.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184))).map Grid.toRows)
private def box36653_4_gram196_run64 : Option (Grid 11) := box36653_4_gram196_run64Rows.map Grid.ofRows
private theorem box36653_4_gram196_run64_eq : (box36653_4_gram196_run56.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184)) = box36653_4_gram196_run64 := by decide +kernel

private def box36653_4_gram196_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_run64.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a6402130))).map Grid.toRows)
private def box36653_4_gram196_run72 : Option (Grid 11) := box36653_4_gram196_run72Rows.map Grid.ofRows
private theorem box36653_4_gram196_run72_eq : (box36653_4_gram196_run64.bind (run row36653Orientation.signs 8 0x4086316561a421a4608465326032405164806450a6402130)) = box36653_4_gram196_run72 := by decide +kernel

private def box36653_4_gram196_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_run72.bind (run row36653Orientation.signs 4 0x4086316561a421a4))).map Grid.toRows)
private def box36653_4_gram196_run80 : Option (Grid 11) := box36653_4_gram196_run80Rows.map Grid.ofRows
private theorem box36653_4_gram196_run80_eq : (box36653_4_gram196_run72.bind (run row36653Orientation.signs 4 0x4086316561a421a4)) = box36653_4_gram196_run80 := by decide +kernel

private theorem box36653_4_gram196_run : box36653_4_gram195_left.bind (run row36653Orientation.signs 84 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365652053a8a685608554a1a380a1806520a0856085a0526520a285608565828250) = box36653_4_gram196_run80 :=
  run_from_eq row36653Orientation.signs 8 76 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365652053a8a685608554a1a380a1806520a0856085a0526520a285608565828250 box36653_4_gram196_run0_eq (run_from_eq row36653Orientation.signs 8 68 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365652053a8a685608554a1a380a1806520 box36653_4_gram196_run8_eq (run_from_eq row36653Orientation.signs 8 60 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365 box36653_4_gram196_run16_eq (run_from_eq row36653Orientation.signs 8 52 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a365653260323250 box36653_4_gram196_run24_eq (run_from_eq row36653Orientation.signs 8 44 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680 box36653_4_gram196_run32_eq (run_from_eq row36653Orientation.signs 8 36 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a054803250814053103165618440515480 box36653_4_gram196_run40_eq (run_from_eq row36653Orientation.signs 8 28 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0 box36653_4_gram196_run48_eq (run_from_eq row36653Orientation.signs 8 20 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a0548081405310 box36653_4_gram196_run56_eq (run_from_eq row36653Orientation.signs 8 12 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184 box36653_4_gram196_run64_eq (run_from_eq row36653Orientation.signs 8 4 0x4086316561a421a4608465326032405164806450a6402130 box36653_4_gram196_run72_eq (box36653_4_gram196_run80_eq))))))))))

private def box36653_4_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram196_run80 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram196_left : Option (Grid 11) := box36653_4_gram196_leftRows.map Grid.ofRows
private theorem box36653_4_gram196_left_eq : splitChild? row36653Orientation.signs box36653_4_gram196_run80 0 0 0 5 (119471492268051) false = box36653_4_gram196_left := by decide +kernel

private def box36653_4_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram196_run80 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram196_right : Option (Grid 11) := box36653_4_gram196_rightRows.map Grid.ofRows
private theorem box36653_4_gram196_right_eq : splitChild? row36653Orientation.signs box36653_4_gram196_run80 0 0 0 5 (119471492268051) true = box36653_4_gram196_right := by decide +kernel

private def box36653_4_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_left.bind (run row36653Orientation.signs 7 0x6021216061506540213054103210))).map Grid.toRows)
private def box36653_4_gram197_run0 : Option (Grid 11) := box36653_4_gram197_run0Rows.map Grid.ofRows
private theorem box36653_4_gram197_run0_eq : (box36653_4_gram196_left.bind (run row36653Orientation.signs 7 0x6021216061506540213054103210)) = box36653_4_gram197_run0 := by decide +kernel

private theorem box36653_4_gram197_run : box36653_4_gram196_left.bind (run row36653Orientation.signs 7 0x6021216061506540213054103210) = box36653_4_gram197_run0 :=
  box36653_4_gram197_run0_eq

def box36653_4_gram197 : Tree 11 := .close 7 0x6021216061506540213054103210
private theorem box36653_4_gram197_checked : box36653_4_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram196_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram197_run (by decide +kernel)

private def box36653_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram196_right.bind (run row36653Orientation.signs 1 0x6510))).map Grid.toRows)
private def box36653_4_gram198_run0 : Option (Grid 11) := box36653_4_gram198_run0Rows.map Grid.ofRows
private theorem box36653_4_gram198_run0_eq : (box36653_4_gram196_right.bind (run row36653Orientation.signs 1 0x6510)) = box36653_4_gram198_run0 := by decide +kernel

private theorem box36653_4_gram198_run : box36653_4_gram196_right.bind (run row36653Orientation.signs 1 0x6510) = box36653_4_gram198_run0 :=
  box36653_4_gram198_run0_eq

def box36653_4_gram198 : Tree 11 := .close 1 0x6510
private theorem box36653_4_gram198_checked : box36653_4_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram196_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram198_run (by decide +kernel)

def box36653_4_gram196 : Tree 11 := .split 84 0x4086316561a421a4608465326032405164806450a64021305420612032104286a685a16531656184608465326032405164a05480814053103210a6853165618465324251405164a0548032508140531031656184405154806450814040515480612065324051a680325053a854a6a685a36565326032325053a8a3653260652053a8a6856085a365652053a8a685608554a1a380a1806520a0856085a0526520a285608565828250 0 5 (119471492268051) box36653_4_gram197 box36653_4_gram198
private theorem box36653_4_gram196_checked : box36653_4_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram195_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram196_run box36653_4_gram196_left_eq box36653_4_gram196_right_eq box36653_4_gram197_checked box36653_4_gram198_checked

private def box36653_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram195_right.bind (run row36653Orientation.signs 8 0x504254a14260423042866084a1544051548064506520608540515480652060856582408182508150))).map Grid.toRows)
private def box36653_4_gram199_run0 : Option (Grid 11) := box36653_4_gram199_run0Rows.map Grid.ofRows
private theorem box36653_4_gram199_run0_eq : (box36653_4_gram195_right.bind (run row36653Orientation.signs 8 0x504254a14260423042866084a1544051548064506520608540515480652060856582408182508150)) = box36653_4_gram199_run0 := by decide +kernel

private def box36653_4_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram199_run0.bind (run row36653Orientation.signs 8 0x504254a14260423042866084a15440515480645065206085))).map Grid.toRows)
private def box36653_4_gram199_run8 : Option (Grid 11) := box36653_4_gram199_run8Rows.map Grid.ofRows
private theorem box36653_4_gram199_run8_eq : (box36653_4_gram199_run0.bind (run row36653Orientation.signs 8 0x504254a14260423042866084a15440515480645065206085)) = box36653_4_gram199_run8 := by decide +kernel

private def box36653_4_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram199_run8.bind (run row36653Orientation.signs 4 0x504254a142604230))).map Grid.toRows)
private def box36653_4_gram199_run16 : Option (Grid 11) := box36653_4_gram199_run16Rows.map Grid.ofRows
private theorem box36653_4_gram199_run16_eq : (box36653_4_gram199_run8.bind (run row36653Orientation.signs 4 0x504254a142604230)) = box36653_4_gram199_run16 := by decide +kernel

private theorem box36653_4_gram199_run : box36653_4_gram195_right.bind (run row36653Orientation.signs 20 0x504254a14260423042866084a1544051548064506520608540515480652060856582408182508150) = box36653_4_gram199_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x504254a14260423042866084a1544051548064506520608540515480652060856582408182508150 box36653_4_gram199_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x504254a14260423042866084a15440515480645065206085 box36653_4_gram199_run8_eq (box36653_4_gram199_run16_eq))

def box36653_4_gram199 : Tree 11 := .close 20 0x504254a14260423042866084a1544051548064506520608540515480652060856582408182508150
private theorem box36653_4_gram199_checked : box36653_4_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram195_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram199_run (by decide +kernel)

def box36653_4_gram195 : Tree 11 := .split 6 0x603253103210a08331808150 5 8 (-42575925275775) box36653_4_gram196 box36653_4_gram199
private theorem box36653_4_gram195_checked : box36653_4_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram194_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram195_run box36653_4_gram195_left_eq box36653_4_gram195_right_eq box36653_4_gram196_checked box36653_4_gram199_checked

private theorem box36653_4_gram200_run : box36653_4_gram194_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram194_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram194_right

private def box36653_4_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram194_right 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram200_left : Option (Grid 11) := box36653_4_gram200_leftRows.map Grid.ofRows
private theorem box36653_4_gram200_left_eq : splitChild? row36653Orientation.signs box36653_4_gram194_right 0 0 5 8 (-42575925275775) false = box36653_4_gram200_left := by decide +kernel

private def box36653_4_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram194_right 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram200_right : Option (Grid 11) := box36653_4_gram200_rightRows.map Grid.ofRows
private theorem box36653_4_gram200_right_eq : splitChild? row36653Orientation.signs box36653_4_gram194_right 0 0 5 8 (-42575925275775) true = box36653_4_gram200_right := by decide +kernel

private theorem box36653_4_gram201_run : box36653_4_gram200_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram200_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram200_left

private def box36653_4_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram200_left 0 0 0 8 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram201_left : Option (Grid 11) := box36653_4_gram201_leftRows.map Grid.ofRows
private theorem box36653_4_gram201_left_eq : splitChild? row36653Orientation.signs box36653_4_gram200_left 0 0 0 8 (68207780939866) false = box36653_4_gram201_left := by decide +kernel

private def box36653_4_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram200_left 0 0 0 8 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram201_right : Option (Grid 11) := box36653_4_gram201_rightRows.map Grid.ofRows
private theorem box36653_4_gram201_right_eq : splitChild? row36653Orientation.signs box36653_4_gram200_left 0 0 0 8 (68207780939866) true = box36653_4_gram201_right := by decide +kernel

private def box36653_4_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram201_left.bind (run row36653Orientation.signs 8 0x80a5a085a0835083853053a8a34040515480438040515480a0524051548053805310a285a0834081318082508150))).map Grid.toRows)
private def box36653_4_gram202_run0 : Option (Grid 11) := box36653_4_gram202_run0Rows.map Grid.ofRows
private theorem box36653_4_gram202_run0_eq : (box36653_4_gram201_left.bind (run row36653Orientation.signs 8 0x80a5a085a0835083853053a8a34040515480438040515480a0524051548053805310a285a0834081318082508150)) = box36653_4_gram202_run0 := by decide +kernel

private def box36653_4_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram202_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0835083853053a8a34040515480438040515480a05240515480))).map Grid.toRows)
private def box36653_4_gram202_run8 : Option (Grid 11) := box36653_4_gram202_run8Rows.map Grid.ofRows
private theorem box36653_4_gram202_run8_eq : (box36653_4_gram202_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0835083853053a8a34040515480438040515480a05240515480)) = box36653_4_gram202_run8 := by decide +kernel

private def box36653_4_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram202_run8.bind (run row36653Orientation.signs 7 0x80a5a085a0835083853053a8a340))).map Grid.toRows)
private def box36653_4_gram202_run16 : Option (Grid 11) := box36653_4_gram202_run16Rows.map Grid.ofRows
private theorem box36653_4_gram202_run16_eq : (box36653_4_gram202_run8.bind (run row36653Orientation.signs 7 0x80a5a085a0835083853053a8a340)) = box36653_4_gram202_run16 := by decide +kernel

private theorem box36653_4_gram202_run : box36653_4_gram201_left.bind (run row36653Orientation.signs 23 0x80a5a085a0835083853053a8a34040515480438040515480a0524051548053805310a285a0834081318082508150) = box36653_4_gram202_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x80a5a085a0835083853053a8a34040515480438040515480a0524051548053805310a285a0834081318082508150 box36653_4_gram202_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x80a5a085a0835083853053a8a34040515480438040515480a05240515480 box36653_4_gram202_run8_eq (box36653_4_gram202_run16_eq))

def box36653_4_gram202 : Tree 11 := .close 23 0x80a5a085a0835083853053a8a34040515480438040515480a0524051548053805310a285a0834081318082508150
private theorem box36653_4_gram202_checked : box36653_4_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram201_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram202_run (by decide +kernel)

private def box36653_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram201_right.bind (run row36653Orientation.signs 4 0x5310a08331808150))).map Grid.toRows)
private def box36653_4_gram203_run0 : Option (Grid 11) := box36653_4_gram203_run0Rows.map Grid.ofRows
private theorem box36653_4_gram203_run0_eq : (box36653_4_gram201_right.bind (run row36653Orientation.signs 4 0x5310a08331808150)) = box36653_4_gram203_run0 := by decide +kernel

private theorem box36653_4_gram203_run : box36653_4_gram201_right.bind (run row36653Orientation.signs 4 0x5310a08331808150) = box36653_4_gram203_run0 :=
  box36653_4_gram203_run0_eq

private def box36653_4_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram203_run0 0 0 0 5 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram203_left : Option (Grid 11) := box36653_4_gram203_leftRows.map Grid.ofRows
private theorem box36653_4_gram203_left_eq : splitChild? row36653Orientation.signs box36653_4_gram203_run0 0 0 0 5 (119471492268051) false = box36653_4_gram203_left := by decide +kernel

private def box36653_4_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram203_run0 0 0 0 5 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram203_right : Option (Grid 11) := box36653_4_gram203_rightRows.map Grid.ofRows
private theorem box36653_4_gram203_right_eq : splitChild? row36653Orientation.signs box36653_4_gram203_run0 0 0 0 5 (119471492268051) true = box36653_4_gram203_right := by decide +kernel

private def box36653_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram203_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a340a052405154804380a285405154808250))).map Grid.toRows)
private def box36653_4_gram204_run0 : Option (Grid 11) := box36653_4_gram204_run0Rows.map Grid.ofRows
private theorem box36653_4_gram204_run0_eq : (box36653_4_gram203_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a340a052405154804380a285405154808250)) = box36653_4_gram204_run0 := by decide +kernel

private def box36653_4_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram204_run0.bind (run row36653Orientation.signs 4 0x80a5a085a083a340))).map Grid.toRows)
private def box36653_4_gram204_run8 : Option (Grid 11) := box36653_4_gram204_run8Rows.map Grid.ofRows
private theorem box36653_4_gram204_run8_eq : (box36653_4_gram204_run0.bind (run row36653Orientation.signs 4 0x80a5a085a083a340)) = box36653_4_gram204_run8 := by decide +kernel

private theorem box36653_4_gram204_run : box36653_4_gram203_left.bind (run row36653Orientation.signs 12 0x80a5a085a083a340a052405154804380a285405154808250) = box36653_4_gram204_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a085a083a340a052405154804380a285405154808250 box36653_4_gram204_run0_eq (box36653_4_gram204_run8_eq)

def box36653_4_gram204 : Tree 11 := .close 12 0x80a5a085a083a340a052405154804380a285405154808250
private theorem box36653_4_gram204_checked : box36653_4_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram203_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram204_run (by decide +kernel)

private def box36653_4_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram203_right.bind (run row36653Orientation.signs 8 0xa085a083508380535380a34053a84380a340405154804380a05240515480a285408182508150))).map Grid.toRows)
private def box36653_4_gram205_run0 : Option (Grid 11) := box36653_4_gram205_run0Rows.map Grid.ofRows
private theorem box36653_4_gram205_run0_eq : (box36653_4_gram203_right.bind (run row36653Orientation.signs 8 0xa085a083508380535380a34053a84380a340405154804380a05240515480a285408182508150)) = box36653_4_gram205_run0 := by decide +kernel

private def box36653_4_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram205_run0.bind (run row36653Orientation.signs 8 0xa085a083508380535380a34053a84380a34040515480))).map Grid.toRows)
private def box36653_4_gram205_run8 : Option (Grid 11) := box36653_4_gram205_run8Rows.map Grid.ofRows
private theorem box36653_4_gram205_run8_eq : (box36653_4_gram205_run0.bind (run row36653Orientation.signs 8 0xa085a083508380535380a34053a84380a34040515480)) = box36653_4_gram205_run8 := by decide +kernel

private def box36653_4_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram205_run8.bind (run row36653Orientation.signs 3 0xa085a0835083))).map Grid.toRows)
private def box36653_4_gram205_run16 : Option (Grid 11) := box36653_4_gram205_run16Rows.map Grid.ofRows
private theorem box36653_4_gram205_run16_eq : (box36653_4_gram205_run8.bind (run row36653Orientation.signs 3 0xa085a0835083)) = box36653_4_gram205_run16 := by decide +kernel

private theorem box36653_4_gram205_run : box36653_4_gram203_right.bind (run row36653Orientation.signs 19 0xa085a083508380535380a34053a84380a340405154804380a05240515480a285408182508150) = box36653_4_gram205_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa085a083508380535380a34053a84380a340405154804380a05240515480a285408182508150 box36653_4_gram205_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa085a083508380535380a34053a84380a34040515480 box36653_4_gram205_run8_eq (box36653_4_gram205_run16_eq))

def box36653_4_gram205 : Tree 11 := .close 19 0xa085a083508380535380a34053a84380a340405154804380a05240515480a285408182508150
private theorem box36653_4_gram205_checked : box36653_4_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram203_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram205_run (by decide +kernel)

def box36653_4_gram203 : Tree 11 := .split 4 0x5310a08331808150 0 5 (119471492268051) box36653_4_gram204 box36653_4_gram205
private theorem box36653_4_gram203_checked : box36653_4_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram201_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram203_run box36653_4_gram203_left_eq box36653_4_gram203_right_eq box36653_4_gram204_checked box36653_4_gram205_checked

def box36653_4_gram201 : Tree 11 := .split 0 0x0 0 8 (68207780939866) box36653_4_gram202 box36653_4_gram203
private theorem box36653_4_gram201_checked : box36653_4_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram200_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram201_run box36653_4_gram201_left_eq box36653_4_gram201_right_eq box36653_4_gram202_checked box36653_4_gram203_checked

private def box36653_4_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram200_right.bind (run row36653Orientation.signs 8 0x504254a140515420a1544263324042864251405164a054a0a08354a14380a340a384a154405154804380a05240515480a285408182508150))).map Grid.toRows)
private def box36653_4_gram206_run0 : Option (Grid 11) := box36653_4_gram206_run0Rows.map Grid.ofRows
private theorem box36653_4_gram206_run0_eq : (box36653_4_gram200_right.bind (run row36653Orientation.signs 8 0x504254a140515420a1544263324042864251405164a054a0a08354a14380a340a384a154405154804380a05240515480a285408182508150)) = box36653_4_gram206_run0 := by decide +kernel

private def box36653_4_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram206_run0.bind (run row36653Orientation.signs 8 0x504254a140515420a1544263324042864251405164a054a0a08354a14380a340a384a15440515480))).map Grid.toRows)
private def box36653_4_gram206_run8 : Option (Grid 11) := box36653_4_gram206_run8Rows.map Grid.ofRows
private theorem box36653_4_gram206_run8_eq : (box36653_4_gram206_run0.bind (run row36653Orientation.signs 8 0x504254a140515420a1544263324042864251405164a054a0a08354a14380a340a384a15440515480)) = box36653_4_gram206_run8 := by decide +kernel

private def box36653_4_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram206_run8.bind (run row36653Orientation.signs 8 0x504254a140515420a1544263324042864251405164a054a0))).map Grid.toRows)
private def box36653_4_gram206_run16 : Option (Grid 11) := box36653_4_gram206_run16Rows.map Grid.ofRows
private theorem box36653_4_gram206_run16_eq : (box36653_4_gram206_run8.bind (run row36653Orientation.signs 8 0x504254a140515420a1544263324042864251405164a054a0)) = box36653_4_gram206_run16 := by decide +kernel

private def box36653_4_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram206_run16.bind (run row36653Orientation.signs 4 0x504254a140515420))).map Grid.toRows)
private def box36653_4_gram206_run24 : Option (Grid 11) := box36653_4_gram206_run24Rows.map Grid.ofRows
private theorem box36653_4_gram206_run24_eq : (box36653_4_gram206_run16.bind (run row36653Orientation.signs 4 0x504254a140515420)) = box36653_4_gram206_run24 := by decide +kernel

private theorem box36653_4_gram206_run : box36653_4_gram200_right.bind (run row36653Orientation.signs 28 0x504254a140515420a1544263324042864251405164a054a0a08354a14380a340a384a154405154804380a05240515480a285408182508150) = box36653_4_gram206_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x504254a140515420a1544263324042864251405164a054a0a08354a14380a340a384a154405154804380a05240515480a285408182508150 box36653_4_gram206_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x504254a140515420a1544263324042864251405164a054a0a08354a14380a340a384a15440515480 box36653_4_gram206_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x504254a140515420a1544263324042864251405164a054a0 box36653_4_gram206_run16_eq (box36653_4_gram206_run24_eq)))

def box36653_4_gram206 : Tree 11 := .close 28 0x504254a140515420a1544263324042864251405164a054a0a08354a14380a340a384a154405154804380a05240515480a285408182508150
private theorem box36653_4_gram206_checked : box36653_4_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram200_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram206_run (by decide +kernel)

def box36653_4_gram200 : Tree 11 := .split 0 0x0 5 8 (-42575925275775) box36653_4_gram201 box36653_4_gram206
private theorem box36653_4_gram200_checked : box36653_4_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram194_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram200_run box36653_4_gram200_left_eq box36653_4_gram200_right_eq box36653_4_gram201_checked box36653_4_gram206_checked

def box36653_4_gram194 : Tree 11 := .split 1 0x2150 0 8 (42575925275774) box36653_4_gram195 box36653_4_gram200
private theorem box36653_4_gram194_checked : box36653_4_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram193_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram194_run box36653_4_gram194_left_eq box36653_4_gram194_right_eq box36653_4_gram195_checked box36653_4_gram200_checked

private def box36653_4_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram193_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_4_gram207_run0 : Option (Grid 11) := box36653_4_gram207_run0Rows.map Grid.ofRows
private theorem box36653_4_gram207_run0_eq : (box36653_4_gram193_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_4_gram207_run0 := by decide +kernel

private theorem box36653_4_gram207_run : box36653_4_gram193_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_4_gram207_run0 :=
  box36653_4_gram207_run0_eq

private def box36653_4_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram207_run0 0 0 0 8 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram207_left : Option (Grid 11) := box36653_4_gram207_leftRows.map Grid.ofRows
private theorem box36653_4_gram207_left_eq : splitChild? row36653Orientation.signs box36653_4_gram207_run0 0 0 0 8 (42575925275774) false = box36653_4_gram207_left := by decide +kernel

private def box36653_4_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram207_run0 0 0 0 8 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram207_right : Option (Grid 11) := box36653_4_gram207_rightRows.map Grid.ofRows
private theorem box36653_4_gram207_right_eq : splitChild? row36653Orientation.signs box36653_4_gram207_run0 0 0 0 8 (42575925275774) true = box36653_4_gram207_right := by decide +kernel

private def box36653_4_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram207_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_4_gram208_run0 : Option (Grid 11) := box36653_4_gram208_run0Rows.map Grid.ofRows
private theorem box36653_4_gram208_run0_eq : (box36653_4_gram207_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_4_gram208_run0 := by decide +kernel

private theorem box36653_4_gram208_run : box36653_4_gram207_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_4_gram208_run0 :=
  box36653_4_gram208_run0_eq

private def box36653_4_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram208_run0 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram208_left : Option (Grid 11) := box36653_4_gram208_leftRows.map Grid.ofRows
private theorem box36653_4_gram208_left_eq : splitChild? row36653Orientation.signs box36653_4_gram208_run0 0 0 5 8 (-42575925275775) false = box36653_4_gram208_left := by decide +kernel

private def box36653_4_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram208_run0 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram208_right : Option (Grid 11) := box36653_4_gram208_rightRows.map Grid.ofRows
private theorem box36653_4_gram208_right_eq : splitChild? row36653Orientation.signs box36653_4_gram208_run0 0 0 5 8 (-42575925275775) true = box36653_4_gram208_right := by decide +kernel

private theorem box36653_4_gram209_run : box36653_4_gram208_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram208_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram208_left

private def box36653_4_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram208_left 0 0 0 5 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram209_left : Option (Grid 11) := box36653_4_gram209_leftRows.map Grid.ofRows
private theorem box36653_4_gram209_left_eq : splitChild? row36653Orientation.signs box36653_4_gram208_left 0 0 0 5 (170735203596235) false = box36653_4_gram209_left := by decide +kernel

private def box36653_4_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram208_left 0 0 0 5 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram209_right : Option (Grid 11) := box36653_4_gram209_rightRows.map Grid.ofRows
private theorem box36653_4_gram209_right_eq : splitChild? row36653Orientation.signs box36653_4_gram208_left 0 0 0 5 (170735203596235) true = box36653_4_gram209_right := by decide +kernel

private def box36653_4_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram209_left.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a68054806520a685a085a0526052405154806520a285608565824051548082502150))).map Grid.toRows)
private def box36653_4_gram210_run0 : Option (Grid 11) := box36653_4_gram210_run0Rows.map Grid.ofRows
private theorem box36653_4_gram210_run0_eq : (box36653_4_gram209_left.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a68054806520a685a085a0526052405154806520a285608565824051548082502150)) = box36653_4_gram210_run0 := by decide +kernel

private def box36653_4_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram210_run0.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a68054806520a685a085a052605240515480))).map Grid.toRows)
private def box36653_4_gram210_run8 : Option (Grid 11) := box36653_4_gram210_run8Rows.map Grid.ofRows
private theorem box36653_4_gram210_run8_eq : (box36653_4_gram210_run0.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a68054806520a685a085a052605240515480)) = box36653_4_gram210_run8 := by decide +kernel

private def box36653_4_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram210_run8.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a680))).map Grid.toRows)
private def box36653_4_gram210_run16 : Option (Grid 11) := box36653_4_gram210_run16Rows.map Grid.ofRows
private theorem box36653_4_gram210_run16_eq : (box36653_4_gram210_run8.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a680)) = box36653_4_gram210_run16 := by decide +kernel

private theorem box36653_4_gram210_run : box36653_4_gram209_left.bind (run row36653Orientation.signs 24 0x42104286408660846052405164a0a68054806520a685a085a0526052405154806520a285608565824051548082502150) = box36653_4_gram210_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x42104286408660846052405164a0a68054806520a685a085a0526052405154806520a285608565824051548082502150 box36653_4_gram210_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x42104286408660846052405164a0a68054806520a685a085a052605240515480 box36653_4_gram210_run8_eq (box36653_4_gram210_run16_eq))

def box36653_4_gram210 : Tree 11 := .close 24 0x42104286408660846052405164a0a68054806520a685a085a0526052405154806520a285608565824051548082502150
private theorem box36653_4_gram210_checked : box36653_4_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram209_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram210_run (by decide +kernel)

private def box36653_4_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram209_right.bind (run row36653Orientation.signs 4 0xa052a28565828250))).map Grid.toRows)
private def box36653_4_gram211_run0 : Option (Grid 11) := box36653_4_gram211_run0Rows.map Grid.ofRows
private theorem box36653_4_gram211_run0_eq : (box36653_4_gram209_right.bind (run row36653Orientation.signs 4 0xa052a28565828250)) = box36653_4_gram211_run0 := by decide +kernel

private theorem box36653_4_gram211_run : box36653_4_gram209_right.bind (run row36653Orientation.signs 4 0xa052a28565828250) = box36653_4_gram211_run0 :=
  box36653_4_gram211_run0_eq

private def box36653_4_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram211_run0 0 0 0 8 (16944069611682) false).map Grid.toRows)
private def box36653_4_gram211_left : Option (Grid 11) := box36653_4_gram211_leftRows.map Grid.ofRows
private theorem box36653_4_gram211_left_eq : splitChild? row36653Orientation.signs box36653_4_gram211_run0 0 0 0 8 (16944069611682) false = box36653_4_gram211_left := by decide +kernel

private def box36653_4_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram211_run0 0 0 0 8 (16944069611682) true).map Grid.toRows)
private def box36653_4_gram211_right : Option (Grid 11) := box36653_4_gram211_rightRows.map Grid.ofRows
private theorem box36653_4_gram211_right_eq : splitChild? row36653Orientation.signs box36653_4_gram211_run0 0 0 0 8 (16944069611682) true = box36653_4_gram211_right := by decide +kernel

private def box36653_4_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram211_left.bind (run row36653Orientation.signs 8 0x5410408660846052405164a0a68054806520a685a08560836052408181508130))).map Grid.toRows)
private def box36653_4_gram212_run0 : Option (Grid 11) := box36653_4_gram212_run0Rows.map Grid.ofRows
private theorem box36653_4_gram212_run0_eq : (box36653_4_gram211_left.bind (run row36653Orientation.signs 8 0x5410408660846052405164a0a68054806520a685a08560836052408181508130)) = box36653_4_gram212_run0 := by decide +kernel

private def box36653_4_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram212_run0.bind (run row36653Orientation.signs 8 0x5410408660846052405164a0a6805480))).map Grid.toRows)
private def box36653_4_gram212_run8 : Option (Grid 11) := box36653_4_gram212_run8Rows.map Grid.ofRows
private theorem box36653_4_gram212_run8_eq : (box36653_4_gram212_run0.bind (run row36653Orientation.signs 8 0x5410408660846052405164a0a6805480)) = box36653_4_gram212_run8 := by decide +kernel

private theorem box36653_4_gram212_run : box36653_4_gram211_left.bind (run row36653Orientation.signs 16 0x5410408660846052405164a0a68054806520a685a08560836052408181508130) = box36653_4_gram212_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x5410408660846052405164a0a68054806520a685a08560836052408181508130 box36653_4_gram212_run0_eq (box36653_4_gram212_run8_eq)

def box36653_4_gram212 : Tree 11 := .close 16 0x5410408660846052405164a0a68054806520a685a08560836052408181508130
private theorem box36653_4_gram212_checked : box36653_4_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram211_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram212_run (by decide +kernel)

private def box36653_4_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram211_right.bind (run row36653Orientation.signs 8 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380652060846453405154804380405154804051548040515480605254a1405154805310a185658240815380318082508150))).map Grid.toRows)
private def box36653_4_gram213_run0 : Option (Grid 11) := box36653_4_gram213_run0Rows.map Grid.ofRows
private theorem box36653_4_gram213_run0_eq : (box36653_4_gram211_right.bind (run row36653Orientation.signs 8 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380652060846453405154804380405154804051548040515480605254a1405154805310a185658240815380318082508150)) = box36653_4_gram213_run0 := by decide +kernel

private def box36653_4_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram213_run0.bind (run row36653Orientation.signs 8 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380652060846453405154804380405154804051548040515480605254a140515480))).map Grid.toRows)
private def box36653_4_gram213_run8 : Option (Grid 11) := box36653_4_gram213_run8Rows.map Grid.ofRows
private theorem box36653_4_gram213_run8_eq : (box36653_4_gram213_run0.bind (run row36653Orientation.signs 8 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380652060846453405154804380405154804051548040515480605254a140515480)) = box36653_4_gram213_run8 := by decide +kernel

private def box36653_4_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram213_run8.bind (run row36653Orientation.signs 8 0x408660846052645140516150652054206120421042866184608464536052405154808140652060846453605240515480438065206084645340515480438040515480))).map Grid.toRows)
private def box36653_4_gram213_run16 : Option (Grid 11) := box36653_4_gram213_run16Rows.map Grid.ofRows
private theorem box36653_4_gram213_run16_eq : (box36653_4_gram213_run8.bind (run row36653Orientation.signs 8 0x408660846052645140516150652054206120421042866184608464536052405154808140652060846453605240515480438065206084645340515480438040515480)) = box36653_4_gram213_run16 := by decide +kernel

private def box36653_4_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram213_run16.bind (run row36653Orientation.signs 8 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380))).map Grid.toRows)
private def box36653_4_gram213_run24 : Option (Grid 11) := box36653_4_gram213_run24Rows.map Grid.ofRows
private theorem box36653_4_gram213_run24_eq : (box36653_4_gram213_run16.bind (run row36653Orientation.signs 8 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380)) = box36653_4_gram213_run24 := by decide +kernel

private def box36653_4_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram213_run24.bind (run row36653Orientation.signs 8 0x40866084605264514051615065205420612042104286618460846453605240515480))).map Grid.toRows)
private def box36653_4_gram213_run32 : Option (Grid 11) := box36653_4_gram213_run32Rows.map Grid.ofRows
private theorem box36653_4_gram213_run32_eq : (box36653_4_gram213_run24.bind (run row36653Orientation.signs 8 0x40866084605264514051615065205420612042104286618460846453605240515480)) = box36653_4_gram213_run32 := by decide +kernel

private def box36653_4_gram213_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram213_run32.bind (run row36653Orientation.signs 8 0x408660846052645140516150652054206120))).map Grid.toRows)
private def box36653_4_gram213_run40 : Option (Grid 11) := box36653_4_gram213_run40Rows.map Grid.ofRows
private theorem box36653_4_gram213_run40_eq : (box36653_4_gram213_run32.bind (run row36653Orientation.signs 8 0x408660846052645140516150652054206120)) = box36653_4_gram213_run40 := by decide +kernel

private def box36653_4_gram213_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram213_run40.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_4_gram213_run48 : Option (Grid 11) := box36653_4_gram213_run48Rows.map Grid.ofRows
private theorem box36653_4_gram213_run48_eq : (box36653_4_gram213_run40.bind (run row36653Orientation.signs 1 0x4086)) = box36653_4_gram213_run48 := by decide +kernel

private theorem box36653_4_gram213_run : box36653_4_gram211_right.bind (run row36653Orientation.signs 49 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380652060846453405154804380405154804051548040515480605254a1405154805310a185658240815380318082508150) = box36653_4_gram213_run48 :=
  run_from_eq row36653Orientation.signs 8 41 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380652060846453405154804380405154804051548040515480605254a1405154805310a185658240815380318082508150 box36653_4_gram213_run0_eq (run_from_eq row36653Orientation.signs 8 33 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380652060846453405154804380405154804051548040515480605254a140515480 box36653_4_gram213_run8_eq (run_from_eq row36653Orientation.signs 8 25 0x408660846052645140516150652054206120421042866184608464536052405154808140652060846453605240515480438065206084645340515480438040515480 box36653_4_gram213_run16_eq (run_from_eq row36653Orientation.signs 8 17 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380 box36653_4_gram213_run24_eq (run_from_eq row36653Orientation.signs 8 9 0x40866084605264514051615065205420612042104286618460846453605240515480 box36653_4_gram213_run32_eq (run_from_eq row36653Orientation.signs 8 1 0x408660846052645140516150652054206120 box36653_4_gram213_run40_eq (box36653_4_gram213_run48_eq))))))

def box36653_4_gram213 : Tree 11 := .close 49 0x4086608460526451405161506520542061204210428661846084645360524051548081406520608464536052405154804380652060846453405154804380405154804051548040515480605254a1405154805310a185658240815380318082508150
private theorem box36653_4_gram213_checked : box36653_4_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram211_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram213_run (by decide +kernel)

def box36653_4_gram211 : Tree 11 := .split 4 0xa052a28565828250 0 8 (16944069611682) box36653_4_gram212 box36653_4_gram213
private theorem box36653_4_gram211_checked : box36653_4_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram209_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram211_run box36653_4_gram211_left_eq box36653_4_gram211_right_eq box36653_4_gram212_checked box36653_4_gram213_checked

def box36653_4_gram209 : Tree 11 := .split 0 0x0 0 5 (170735203596235) box36653_4_gram210 box36653_4_gram211
private theorem box36653_4_gram209_checked : box36653_4_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram208_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram209_run box36653_4_gram209_left_eq box36653_4_gram209_right_eq box36653_4_gram210_checked box36653_4_gram211_checked

private def box36653_4_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram208_right.bind (run row36653Orientation.signs 8 0x8064605240516480548065206420421042866084405164a0548054a140515480a180a0526052405154a8a285a085658282508150))).map Grid.toRows)
private def box36653_4_gram214_run0 : Option (Grid 11) := box36653_4_gram214_run0Rows.map Grid.ofRows
private theorem box36653_4_gram214_run0_eq : (box36653_4_gram208_right.bind (run row36653Orientation.signs 8 0x8064605240516480548065206420421042866084405164a0548054a140515480a180a0526052405154a8a285a085658282508150)) = box36653_4_gram214_run0 := by decide +kernel

private def box36653_4_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram214_run0.bind (run row36653Orientation.signs 8 0x8064605240516480548065206420421042866084405164a0548054a140515480a180a052))).map Grid.toRows)
private def box36653_4_gram214_run8 : Option (Grid 11) := box36653_4_gram214_run8Rows.map Grid.ofRows
private theorem box36653_4_gram214_run8_eq : (box36653_4_gram214_run0.bind (run row36653Orientation.signs 8 0x8064605240516480548065206420421042866084405164a0548054a140515480a180a052)) = box36653_4_gram214_run8 := by decide +kernel

private def box36653_4_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram214_run8.bind (run row36653Orientation.signs 8 0x8064605240516480548065206420421042866084))).map Grid.toRows)
private def box36653_4_gram214_run16 : Option (Grid 11) := box36653_4_gram214_run16Rows.map Grid.ofRows
private theorem box36653_4_gram214_run16_eq : (box36653_4_gram214_run8.bind (run row36653Orientation.signs 8 0x8064605240516480548065206420421042866084)) = box36653_4_gram214_run16 := by decide +kernel

private def box36653_4_gram214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram214_run16.bind (run row36653Orientation.signs 2 0x80646052))).map Grid.toRows)
private def box36653_4_gram214_run24 : Option (Grid 11) := box36653_4_gram214_run24Rows.map Grid.ofRows
private theorem box36653_4_gram214_run24_eq : (box36653_4_gram214_run16.bind (run row36653Orientation.signs 2 0x80646052)) = box36653_4_gram214_run24 := by decide +kernel

private theorem box36653_4_gram214_run : box36653_4_gram208_right.bind (run row36653Orientation.signs 26 0x8064605240516480548065206420421042866084405164a0548054a140515480a180a0526052405154a8a285a085658282508150) = box36653_4_gram214_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x8064605240516480548065206420421042866084405164a0548054a140515480a180a0526052405154a8a285a085658282508150 box36653_4_gram214_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x8064605240516480548065206420421042866084405164a0548054a140515480a180a052 box36653_4_gram214_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x8064605240516480548065206420421042866084 box36653_4_gram214_run16_eq (box36653_4_gram214_run24_eq)))

def box36653_4_gram214 : Tree 11 := .close 26 0x8064605240516480548065206420421042866084405164a0548054a140515480a180a0526052405154a8a285a085658282508150
private theorem box36653_4_gram214_checked : box36653_4_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram208_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram214_run (by decide +kernel)

def box36653_4_gram208 : Tree 11 := .split 1 0xa083 5 8 (-42575925275775) box36653_4_gram209 box36653_4_gram214
private theorem box36653_4_gram208_checked : box36653_4_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram207_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram208_run box36653_4_gram208_left_eq box36653_4_gram208_right_eq box36653_4_gram209_checked box36653_4_gram214_checked

private theorem box36653_4_gram215_run : box36653_4_gram207_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram207_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram207_right

private def box36653_4_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram207_right 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram215_left : Option (Grid 11) := box36653_4_gram215_leftRows.map Grid.ofRows
private theorem box36653_4_gram215_left_eq : splitChild? row36653Orientation.signs box36653_4_gram207_right 0 0 5 8 (-42575925275775) false = box36653_4_gram215_left := by decide +kernel

private def box36653_4_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram207_right 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram215_right : Option (Grid 11) := box36653_4_gram215_rightRows.map Grid.ofRows
private theorem box36653_4_gram215_right_eq : splitChild? row36653Orientation.signs box36653_4_gram207_right 0 0 5 8 (-42575925275775) true = box36653_4_gram215_right := by decide +kernel

private theorem box36653_4_gram216_run : box36653_4_gram215_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram215_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram215_left

private def box36653_4_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram215_left 0 0 0 5 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram216_left : Option (Grid 11) := box36653_4_gram216_leftRows.map Grid.ofRows
private theorem box36653_4_gram216_left_eq : splitChild? row36653Orientation.signs box36653_4_gram215_left 0 0 0 5 (170735203596235) false = box36653_4_gram216_left := by decide +kernel

private def box36653_4_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram215_left 0 0 0 5 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram216_right : Option (Grid 11) := box36653_4_gram216_rightRows.map Grid.ofRows
private theorem box36653_4_gram216_right_eq : splitChild? row36653Orientation.signs box36653_4_gram215_left 0 0 0 5 (170735203596235) true = box36653_4_gram216_right := by decide +kernel

private theorem box36653_4_gram217_run : box36653_4_gram216_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram216_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram216_left

private def box36653_4_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram216_left 0 0 0 8 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram217_left : Option (Grid 11) := box36653_4_gram217_leftRows.map Grid.ofRows
private theorem box36653_4_gram217_left_eq : splitChild? row36653Orientation.signs box36653_4_gram216_left 0 0 0 8 (68207780939866) false = box36653_4_gram217_left := by decide +kernel

private def box36653_4_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram216_left 0 0 0 8 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram217_right : Option (Grid 11) := box36653_4_gram217_rightRows.map Grid.ofRows
private theorem box36653_4_gram217_right_eq : splitChild? row36653Orientation.signs box36653_4_gram216_left 0 0 0 8 (68207780939866) true = box36653_4_gram217_right := by decide +kernel

private def box36653_4_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram217_left.bind (run row36653Orientation.signs 8 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380a340a052605254a1405154804380a685a285a185a08365824051548082508150))).map Grid.toRows)
private def box36653_4_gram218_run0 : Option (Grid 11) := box36653_4_gram218_run0Rows.map Grid.ofRows
private theorem box36653_4_gram218_run0_eq : (box36653_4_gram217_left.bind (run row36653Orientation.signs 8 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380a340a052605254a1405154804380a685a285a185a08365824051548082508150)) = box36653_4_gram218_run0 := by decide +kernel

private def box36653_4_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram218_run0.bind (run row36653Orientation.signs 8 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380a340a052605254a1405154804380a685))).map Grid.toRows)
private def box36653_4_gram218_run8 : Option (Grid 11) := box36653_4_gram218_run8Rows.map Grid.ofRows
private theorem box36653_4_gram218_run8_eq : (box36653_4_gram218_run0.bind (run row36653Orientation.signs 8 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380a340a052605254a1405154804380a685)) = box36653_4_gram218_run8 := by decide +kernel

private def box36653_4_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram218_run8.bind (run row36653Orientation.signs 8 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380))).map Grid.toRows)
private def box36653_4_gram218_run16 : Option (Grid 11) := box36653_4_gram218_run16Rows.map Grid.ofRows
private theorem box36653_4_gram218_run16_eq : (box36653_4_gram218_run8.bind (run row36653Orientation.signs 8 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380)) = box36653_4_gram218_run16 := by decide +kernel

private def box36653_4_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram218_run16.bind (run row36653Orientation.signs 8 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a3406520))).map Grid.toRows)
private def box36653_4_gram218_run24 : Option (Grid 11) := box36653_4_gram218_run24Rows.map Grid.ofRows
private theorem box36653_4_gram218_run24_eq : (box36653_4_gram218_run16.bind (run row36653Orientation.signs 8 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a3406520)) = box36653_4_gram218_run24 := by decide +kernel

private def box36653_4_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram218_run24.bind (run row36653Orientation.signs 8 0xa0646052405164a0a6806520542065a84286a685a0856084))).map Grid.toRows)
private def box36653_4_gram218_run32 : Option (Grid 11) := box36653_4_gram218_run32Rows.map Grid.ofRows
private theorem box36653_4_gram218_run32_eq : (box36653_4_gram218_run24.bind (run row36653Orientation.signs 8 0xa0646052405164a0a6806520542065a84286a685a0856084)) = box36653_4_gram218_run32 := by decide +kernel

private def box36653_4_gram218_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram218_run32.bind (run row36653Orientation.signs 4 0xa0646052405164a0))).map Grid.toRows)
private def box36653_4_gram218_run40 : Option (Grid 11) := box36653_4_gram218_run40Rows.map Grid.ofRows
private theorem box36653_4_gram218_run40_eq : (box36653_4_gram218_run32.bind (run row36653Orientation.signs 4 0xa0646052405164a0)) = box36653_4_gram218_run40 := by decide +kernel

private theorem box36653_4_gram218_run : box36653_4_gram217_left.bind (run row36653Orientation.signs 44 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380a340a052605254a1405154804380a685a285a185a08365824051548082508150) = box36653_4_gram218_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380a340a052605254a1405154804380a685a285a185a08365824051548082508150 box36653_4_gram218_run0_eq (run_from_eq row36653Orientation.signs 8 28 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380a340a052605254a1405154804380a685 box36653_4_gram218_run8_eq (run_from_eq row36653Orientation.signs 8 20 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380 box36653_4_gram218_run16_eq (run_from_eq row36653Orientation.signs 8 12 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a3406520 box36653_4_gram218_run24_eq (run_from_eq row36653Orientation.signs 8 4 0xa0646052405164a0a6806520542065a84286a685a0856084 box36653_4_gram218_run32_eq (box36653_4_gram218_run40_eq)))))

def box36653_4_gram218 : Tree 11 := .close 44 0xa0646052405164a0a6806520542065a84286a685a0856084a083a643a052605264a04380a34065204210a286a083a6436043405154804380a340a052605254a1405154804380a685a285a185a08365824051548082508150
private theorem box36653_4_gram218_checked : box36653_4_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram217_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram218_run (by decide +kernel)

private def box36653_4_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram217_right.bind (run row36653Orientation.signs 7 0xa083a38443804051531031808150))).map Grid.toRows)
private def box36653_4_gram219_run0 : Option (Grid 11) := box36653_4_gram219_run0Rows.map Grid.ofRows
private theorem box36653_4_gram219_run0_eq : (box36653_4_gram217_right.bind (run row36653Orientation.signs 7 0xa083a38443804051531031808150)) = box36653_4_gram219_run0 := by decide +kernel

private theorem box36653_4_gram219_run : box36653_4_gram217_right.bind (run row36653Orientation.signs 7 0xa083a38443804051531031808150) = box36653_4_gram219_run0 :=
  box36653_4_gram219_run0_eq

private def box36653_4_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram219_run0 0 0 5 8 (-68207780939867) false).map Grid.toRows)
private def box36653_4_gram219_left : Option (Grid 11) := box36653_4_gram219_leftRows.map Grid.ofRows
private theorem box36653_4_gram219_left_eq : splitChild? row36653Orientation.signs box36653_4_gram219_run0 0 0 5 8 (-68207780939867) false = box36653_4_gram219_left := by decide +kernel

private def box36653_4_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram219_run0 0 0 5 8 (-68207780939867) true).map Grid.toRows)
private def box36653_4_gram219_right : Option (Grid 11) := box36653_4_gram219_rightRows.map Grid.ofRows
private theorem box36653_4_gram219_right_eq : splitChild? row36653Orientation.signs box36653_4_gram219_run0 0 0 5 8 (-68207780939867) true = box36653_4_gram219_right := by decide +kernel

private def box36653_4_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram219_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a38443804051a085a05254a1a285a1858250))).map Grid.toRows)
private def box36653_4_gram220_run0 : Option (Grid 11) := box36653_4_gram220_run0Rows.map Grid.ofRows
private theorem box36653_4_gram220_run0_eq : (box36653_4_gram219_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a38443804051a085a05254a1a285a1858250)) = box36653_4_gram220_run0 := by decide +kernel

private def box36653_4_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram220_run0.bind (run row36653Orientation.signs 4 0x80a5a083a340a384))).map Grid.toRows)
private def box36653_4_gram220_run8 : Option (Grid 11) := box36653_4_gram220_run8Rows.map Grid.ofRows
private theorem box36653_4_gram220_run8_eq : (box36653_4_gram220_run0.bind (run row36653Orientation.signs 4 0x80a5a083a340a384)) = box36653_4_gram220_run8 := by decide +kernel

private theorem box36653_4_gram220_run : box36653_4_gram219_left.bind (run row36653Orientation.signs 12 0x80a5a083a340a38443804051a085a05254a1a285a1858250) = box36653_4_gram220_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a083a340a38443804051a085a05254a1a285a1858250 box36653_4_gram220_run0_eq (box36653_4_gram220_run8_eq)

def box36653_4_gram220 : Tree 11 := .close 12 0x80a5a083a340a38443804051a085a05254a1a285a1858250
private theorem box36653_4_gram220_checked : box36653_4_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram219_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram220_run (by decide +kernel)

private def box36653_4_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram219_right.bind (run row36653Orientation.signs 8 0x10844063805350626052653243803240421065a853a860a84286a085a3846483a643a052405154804380a285328540515480538082508150))).map Grid.toRows)
private def box36653_4_gram221_run0 : Option (Grid 11) := box36653_4_gram221_run0Rows.map Grid.ofRows
private theorem box36653_4_gram221_run0_eq : (box36653_4_gram219_right.bind (run row36653Orientation.signs 8 0x10844063805350626052653243803240421065a853a860a84286a085a3846483a643a052405154804380a285328540515480538082508150)) = box36653_4_gram221_run0 := by decide +kernel

private def box36653_4_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram221_run0.bind (run row36653Orientation.signs 8 0x10844063805350626052653243803240421065a853a860a84286a085a3846483a643a05240515480))).map Grid.toRows)
private def box36653_4_gram221_run8 : Option (Grid 11) := box36653_4_gram221_run8Rows.map Grid.ofRows
private theorem box36653_4_gram221_run8_eq : (box36653_4_gram221_run0.bind (run row36653Orientation.signs 8 0x10844063805350626052653243803240421065a853a860a84286a085a3846483a643a05240515480)) = box36653_4_gram221_run8 := by decide +kernel

private def box36653_4_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram221_run8.bind (run row36653Orientation.signs 8 0x10844063805350626052653243803240421065a853a860a8))).map Grid.toRows)
private def box36653_4_gram221_run16 : Option (Grid 11) := box36653_4_gram221_run16Rows.map Grid.ofRows
private theorem box36653_4_gram221_run16_eq : (box36653_4_gram221_run8.bind (run row36653Orientation.signs 8 0x10844063805350626052653243803240421065a853a860a8)) = box36653_4_gram221_run16 := by decide +kernel

private def box36653_4_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram221_run16.bind (run row36653Orientation.signs 4 0x1084406380535062))).map Grid.toRows)
private def box36653_4_gram221_run24 : Option (Grid 11) := box36653_4_gram221_run24Rows.map Grid.ofRows
private theorem box36653_4_gram221_run24_eq : (box36653_4_gram221_run16.bind (run row36653Orientation.signs 4 0x1084406380535062)) = box36653_4_gram221_run24 := by decide +kernel

private theorem box36653_4_gram221_run : box36653_4_gram219_right.bind (run row36653Orientation.signs 28 0x10844063805350626052653243803240421065a853a860a84286a085a3846483a643a052405154804380a285328540515480538082508150) = box36653_4_gram221_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x10844063805350626052653243803240421065a853a860a84286a085a3846483a643a052405154804380a285328540515480538082508150 box36653_4_gram221_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x10844063805350626052653243803240421065a853a860a84286a085a3846483a643a05240515480 box36653_4_gram221_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x10844063805350626052653243803240421065a853a860a8 box36653_4_gram221_run16_eq (box36653_4_gram221_run24_eq)))

def box36653_4_gram221 : Tree 11 := .close 28 0x10844063805350626052653243803240421065a853a860a84286a085a3846483a643a052405154804380a285328540515480538082508150
private theorem box36653_4_gram221_checked : box36653_4_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram219_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram221_run (by decide +kernel)

def box36653_4_gram219 : Tree 11 := .split 7 0xa083a38443804051531031808150 5 8 (-68207780939867) box36653_4_gram220 box36653_4_gram221
private theorem box36653_4_gram219_checked : box36653_4_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram217_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram219_run box36653_4_gram219_left_eq box36653_4_gram219_right_eq box36653_4_gram220_checked box36653_4_gram221_checked

def box36653_4_gram217 : Tree 11 := .split 0 0x0 0 8 (68207780939866) box36653_4_gram218 box36653_4_gram219
private theorem box36653_4_gram217_checked : box36653_4_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram216_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram217_run box36653_4_gram217_left_eq box36653_4_gram217_right_eq box36653_4_gram218_checked box36653_4_gram219_checked

private theorem box36653_4_gram222_run : box36653_4_gram216_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram216_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram216_right

private def box36653_4_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram216_right 0 0 0 8 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram222_left : Option (Grid 11) := box36653_4_gram222_leftRows.map Grid.ofRows
private theorem box36653_4_gram222_left_eq : splitChild? row36653Orientation.signs box36653_4_gram216_right 0 0 0 8 (68207780939866) false = box36653_4_gram222_left := by decide +kernel

private def box36653_4_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram216_right 0 0 0 8 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram222_right : Option (Grid 11) := box36653_4_gram222_rightRows.map Grid.ofRows
private theorem box36653_4_gram222_right_eq : splitChild? row36653Orientation.signs box36653_4_gram216_right 0 0 0 8 (68207780939866) true = box36653_4_gram222_right := by decide +kernel

private def box36653_4_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram222_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_4_gram223_run0 : Option (Grid 11) := box36653_4_gram223_run0Rows.map Grid.ofRows
private theorem box36653_4_gram223_run0_eq : (box36653_4_gram222_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_4_gram223_run0 := by decide +kernel

private theorem box36653_4_gram223_run : box36653_4_gram222_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_4_gram223_run0 :=
  box36653_4_gram223_run0_eq

private def box36653_4_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram223_run0 0 0 5 8 (-68207780939867) false).map Grid.toRows)
private def box36653_4_gram223_left : Option (Grid 11) := box36653_4_gram223_leftRows.map Grid.ofRows
private theorem box36653_4_gram223_left_eq : splitChild? row36653Orientation.signs box36653_4_gram223_run0 0 0 5 8 (-68207780939867) false = box36653_4_gram223_left := by decide +kernel

private def box36653_4_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram223_run0 0 0 5 8 (-68207780939867) true).map Grid.toRows)
private def box36653_4_gram223_right : Option (Grid 11) := box36653_4_gram223_rightRows.map Grid.ofRows
private theorem box36653_4_gram223_right_eq : splitChild? row36653Orientation.signs box36653_4_gram223_run0 0 0 5 8 (-68207780939867) true = box36653_4_gram223_right := by decide +kernel

private def box36653_4_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram223_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_4_gram224_run0 : Option (Grid 11) := box36653_4_gram224_run0Rows.map Grid.ofRows
private theorem box36653_4_gram224_run0_eq : (box36653_4_gram223_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_4_gram224_run0 := by decide +kernel

private theorem box36653_4_gram224_run : box36653_4_gram223_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_4_gram224_run0 :=
  box36653_4_gram224_run0_eq

private def box36653_4_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram224_run0 0 0 0 5 (183551131428281) false).map Grid.toRows)
private def box36653_4_gram224_left : Option (Grid 11) := box36653_4_gram224_leftRows.map Grid.ofRows
private theorem box36653_4_gram224_left_eq : splitChild? row36653Orientation.signs box36653_4_gram224_run0 0 0 0 5 (183551131428281) false = box36653_4_gram224_left := by decide +kernel

private def box36653_4_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram224_run0 0 0 0 5 (183551131428281) true).map Grid.toRows)
private def box36653_4_gram224_right : Option (Grid 11) := box36653_4_gram224_rightRows.map Grid.ofRows
private theorem box36653_4_gram224_right_eq : splitChild? row36653Orientation.signs box36653_4_gram224_run0 0 0 0 5 (183551131428281) true = box36653_4_gram224_right := by decide +kernel

private def box36653_4_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram224_left.bind (run row36653Orientation.signs 8 0x63213250612053a8a36560a46184645354a14380321053a8a386a685a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_4_gram225_run0 : Option (Grid 11) := box36653_4_gram225_run0Rows.map Grid.ofRows
private theorem box36653_4_gram225_run0_eq : (box36653_4_gram224_left.bind (run row36653Orientation.signs 8 0x63213250612053a8a36560a46184645354a14380321053a8a386a685a1856582408153803180825081502150)) = box36653_4_gram225_run0 := by decide +kernel

private def box36653_4_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram225_run0.bind (run row36653Orientation.signs 8 0x63213250612053a8a36560a46184645354a14380321053a8a386a685))).map Grid.toRows)
private def box36653_4_gram225_run8 : Option (Grid 11) := box36653_4_gram225_run8Rows.map Grid.ofRows
private theorem box36653_4_gram225_run8_eq : (box36653_4_gram225_run0.bind (run row36653Orientation.signs 8 0x63213250612053a8a36560a46184645354a14380321053a8a386a685)) = box36653_4_gram225_run8 := by decide +kernel

private def box36653_4_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram225_run8.bind (run row36653Orientation.signs 6 0x63213250612053a8a36560a4))).map Grid.toRows)
private def box36653_4_gram225_run16 : Option (Grid 11) := box36653_4_gram225_run16Rows.map Grid.ofRows
private theorem box36653_4_gram225_run16_eq : (box36653_4_gram225_run8.bind (run row36653Orientation.signs 6 0x63213250612053a8a36560a4)) = box36653_4_gram225_run16 := by decide +kernel

private theorem box36653_4_gram225_run : box36653_4_gram224_left.bind (run row36653Orientation.signs 22 0x63213250612053a8a36560a46184645354a14380321053a8a386a685a1856582408153803180825081502150) = box36653_4_gram225_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x63213250612053a8a36560a46184645354a14380321053a8a386a685a1856582408153803180825081502150 box36653_4_gram225_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x63213250612053a8a36560a46184645354a14380321053a8a386a685 box36653_4_gram225_run8_eq (box36653_4_gram225_run16_eq))

def box36653_4_gram225 : Tree 11 := .close 22 0x63213250612053a8a36560a46184645354a14380321053a8a386a685a1856582408153803180825081502150
private theorem box36653_4_gram225_checked : box36653_4_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram224_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram225_run (by decide +kernel)

private def box36653_4_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram224_right.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0838162316264a06120a36560a46184605264a053103210a685a085658240813180825081502150))).map Grid.toRows)
private def box36653_4_gram226_run0 : Option (Grid 11) := box36653_4_gram226_run0Rows.map Grid.ofRows
private theorem box36653_4_gram226_run0_eq : (box36653_4_gram224_right.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0838162316264a06120a36560a46184605264a053103210a685a085658240813180825081502150)) = box36653_4_gram226_run0 := by decide +kernel

private def box36653_4_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram226_run0.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0838162316264a06120a36560a46184605264a053103210))).map Grid.toRows)
private def box36653_4_gram226_run8 : Option (Grid 11) := box36653_4_gram226_run8Rows.map Grid.ofRows
private theorem box36653_4_gram226_run8_eq : (box36653_4_gram226_run0.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0838162316264a06120a36560a46184605264a053103210)) = box36653_4_gram226_run8 := by decide +kernel

private def box36653_4_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram226_run8.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0838162316264a0))).map Grid.toRows)
private def box36653_4_gram226_run16 : Option (Grid 11) := box36653_4_gram226_run16Rows.map Grid.ofRows
private theorem box36653_4_gram226_run16_eq : (box36653_4_gram226_run8.bind (run row36653Orientation.signs 8 0x63216120321060a46184a0838162316264a0)) = box36653_4_gram226_run16 := by decide +kernel

private def box36653_4_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram226_run16.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_4_gram226_run24 : Option (Grid 11) := box36653_4_gram226_run24Rows.map Grid.ofRows
private theorem box36653_4_gram226_run24_eq : (box36653_4_gram226_run16.bind (run row36653Orientation.signs 1 0x6321)) = box36653_4_gram226_run24 := by decide +kernel

private theorem box36653_4_gram226_run : box36653_4_gram224_right.bind (run row36653Orientation.signs 25 0x63216120321060a46184a0838162316264a06120a36560a46184605264a053103210a685a085658240813180825081502150) = box36653_4_gram226_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x63216120321060a46184a0838162316264a06120a36560a46184605264a053103210a685a085658240813180825081502150 box36653_4_gram226_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x63216120321060a46184a0838162316264a06120a36560a46184605264a053103210 box36653_4_gram226_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x63216120321060a46184a0838162316264a0 box36653_4_gram226_run16_eq (box36653_4_gram226_run24_eq)))

def box36653_4_gram226 : Tree 11 := .close 25 0x63216120321060a46184a0838162316264a06120a36560a46184605264a053103210a685a085658240813180825081502150
private theorem box36653_4_gram226_checked : box36653_4_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram224_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram226_run (by decide +kernel)

def box36653_4_gram224 : Tree 11 := .split 3 0xa052a2858250 0 5 (183551131428281) box36653_4_gram225 box36653_4_gram226
private theorem box36653_4_gram224_checked : box36653_4_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram223_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram224_run box36653_4_gram224_left_eq box36653_4_gram224_right_eq box36653_4_gram225_checked box36653_4_gram226_checked

private def box36653_4_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram223_right.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a083605264a0a3406520a08560a4a0526052405154804380a685a285a0856582405154808250))).map Grid.toRows)
private def box36653_4_gram227_run0 : Option (Grid 11) := box36653_4_gram227_run0Rows.map Grid.ofRows
private theorem box36653_4_gram227_run0_eq : (box36653_4_gram223_right.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a083605264a0a3406520a08560a4a0526052405154804380a685a285a0856582405154808250)) = box36653_4_gram227_run0 := by decide +kernel

private def box36653_4_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram227_run0.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a083605264a0a3406520a08560a4a052605240515480))).map Grid.toRows)
private def box36653_4_gram227_run8 : Option (Grid 11) := box36653_4_gram227_run8Rows.map Grid.ofRows
private theorem box36653_4_gram227_run8_eq : (box36653_4_gram227_run0.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a083605264a0a3406520a08560a4a052605240515480)) = box36653_4_gram227_run8 := by decide +kernel

private def box36653_4_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram227_run8.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a083605264a0))).map Grid.toRows)
private def box36653_4_gram227_run16 : Option (Grid 11) := box36653_4_gram227_run16Rows.map Grid.ofRows
private theorem box36653_4_gram227_run16_eq : (box36653_4_gram227_run8.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a083605264a0)) = box36653_4_gram227_run16 := by decide +kernel

private theorem box36653_4_gram227_run : box36653_4_gram223_right.bind (run row36653Orientation.signs 24 0x5041542040a64286a685a083605264a0a3406520a08560a4a0526052405154804380a685a285a0856582405154808250) = box36653_4_gram227_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5041542040a64286a685a083605264a0a3406520a08560a4a0526052405154804380a685a285a0856582405154808250 box36653_4_gram227_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5041542040a64286a685a083605264a0a3406520a08560a4a052605240515480 box36653_4_gram227_run8_eq (box36653_4_gram227_run16_eq))

def box36653_4_gram227 : Tree 11 := .close 24 0x5041542040a64286a685a083605264a0a3406520a08560a4a0526052405154804380a685a285a0856582405154808250
private theorem box36653_4_gram227_checked : box36653_4_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram223_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram227_run (by decide +kernel)

def box36653_4_gram223 : Tree 11 := .split 3 0x531031808150 5 8 (-68207780939867) box36653_4_gram224 box36653_4_gram227
private theorem box36653_4_gram223_checked : box36653_4_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram222_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram223_run box36653_4_gram223_left_eq box36653_4_gram223_right_eq box36653_4_gram224_checked box36653_4_gram227_checked

private def box36653_4_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram222_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_4_gram228_run0 : Option (Grid 11) := box36653_4_gram228_run0Rows.map Grid.ofRows
private theorem box36653_4_gram228_run0_eq : (box36653_4_gram222_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_4_gram228_run0 := by decide +kernel

private theorem box36653_4_gram228_run : box36653_4_gram222_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_4_gram228_run0 :=
  box36653_4_gram228_run0_eq

private def box36653_4_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram228_run0 0 0 5 8 (-68207780939867) false).map Grid.toRows)
private def box36653_4_gram228_left : Option (Grid 11) := box36653_4_gram228_leftRows.map Grid.ofRows
private theorem box36653_4_gram228_left_eq : splitChild? row36653Orientation.signs box36653_4_gram228_run0 0 0 5 8 (-68207780939867) false = box36653_4_gram228_left := by decide +kernel

private def box36653_4_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram228_run0 0 0 5 8 (-68207780939867) true).map Grid.toRows)
private def box36653_4_gram228_right : Option (Grid 11) := box36653_4_gram228_rightRows.map Grid.ofRows
private theorem box36653_4_gram228_right_eq : splitChild? row36653Orientation.signs box36653_4_gram228_run0 0 0 5 8 (-68207780939867) true = box36653_4_gram228_right := by decide +kernel

private theorem box36653_4_gram229_run : box36653_4_gram228_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram228_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram228_left

private def box36653_4_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram228_left 0 0 0 5 (183551131428281) false).map Grid.toRows)
private def box36653_4_gram229_left : Option (Grid 11) := box36653_4_gram229_leftRows.map Grid.ofRows
private theorem box36653_4_gram229_left_eq : splitChild? row36653Orientation.signs box36653_4_gram228_left 0 0 0 5 (183551131428281) false = box36653_4_gram229_left := by decide +kernel

private def box36653_4_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram228_left 0 0 0 5 (183551131428281) true).map Grid.toRows)
private def box36653_4_gram229_right : Option (Grid 11) := box36653_4_gram229_rightRows.map Grid.ofRows
private theorem box36653_4_gram229_right_eq : splitChild? row36653Orientation.signs box36653_4_gram228_left 0 0 0 5 (183551131428281) true = box36653_4_gram229_right := by decide +kernel

private def box36653_4_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram229_left.bind (run row36653Orientation.signs 6 0x54a14210a185408181502150))).map Grid.toRows)
private def box36653_4_gram230_run0 : Option (Grid 11) := box36653_4_gram230_run0Rows.map Grid.ofRows
private theorem box36653_4_gram230_run0_eq : (box36653_4_gram229_left.bind (run row36653Orientation.signs 6 0x54a14210a185408181502150)) = box36653_4_gram230_run0 := by decide +kernel

private theorem box36653_4_gram230_run : box36653_4_gram229_left.bind (run row36653Orientation.signs 6 0x54a14210a185408181502150) = box36653_4_gram230_run0 :=
  box36653_4_gram230_run0_eq

private def box36653_4_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram230_run0 0 0 0 8 (81023708771912) false).map Grid.toRows)
private def box36653_4_gram230_left : Option (Grid 11) := box36653_4_gram230_leftRows.map Grid.ofRows
private theorem box36653_4_gram230_left_eq : splitChild? row36653Orientation.signs box36653_4_gram230_run0 0 0 0 8 (81023708771912) false = box36653_4_gram230_left := by decide +kernel

private def box36653_4_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram230_run0 0 0 0 8 (81023708771912) true).map Grid.toRows)
private def box36653_4_gram230_right : Option (Grid 11) := box36653_4_gram230_rightRows.map Grid.ofRows
private theorem box36653_4_gram230_right_eq : splitChild? row36653Orientation.signs box36653_4_gram230_run0 0 0 0 8 (81023708771912) true = box36653_4_gram230_right := by decide +kernel

private def box36653_4_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram230_left.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a685618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_4_gram231_run0 : Option (Grid 11) := box36653_4_gram231_run0Rows.map Grid.ofRows
private theorem box36653_4_gram231_run0_eq : (box36653_4_gram230_left.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a685618464536582408153804380318082508150)) = box36653_4_gram231_run0 := by decide +kernel

private def box36653_4_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram231_run0.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a6856184))).map Grid.toRows)
private def box36653_4_gram231_run8 : Option (Grid 11) := box36653_4_gram231_run8Rows.map Grid.ofRows
private theorem box36653_4_gram231_run8_eq : (box36653_4_gram231_run0.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a6856184)) = box36653_4_gram231_run8 := by decide +kernel

private def box36653_4_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram231_run8.bind (run row36653Orientation.signs 2 0x31626132))).map Grid.toRows)
private def box36653_4_gram231_run16 : Option (Grid 11) := box36653_4_gram231_run16Rows.map Grid.ofRows
private theorem box36653_4_gram231_run16_eq : (box36653_4_gram231_run8.bind (run row36653Orientation.signs 2 0x31626132)) = box36653_4_gram231_run16 := by decide +kernel

private theorem box36653_4_gram231_run : box36653_4_gram230_left.bind (run row36653Orientation.signs 18 0x31626132324143806120321043a64286a685618464536582408153804380318082508150) = box36653_4_gram231_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x31626132324143806120321043a64286a685618464536582408153804380318082508150 box36653_4_gram231_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x31626132324143806120321043a64286a6856184 box36653_4_gram231_run8_eq (box36653_4_gram231_run16_eq))

def box36653_4_gram231 : Tree 11 := .close 18 0x31626132324143806120321043a64286a685618464536582408153804380318082508150
private theorem box36653_4_gram231_checked : box36653_4_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram230_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram231_run (by decide +kernel)

private def box36653_4_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram230_right.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380321053a843a64286a685a384546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_4_gram232_run0 : Option (Grid 11) := box36653_4_gram232_run0Rows.map Grid.ofRows
private theorem box36653_4_gram232_run0_eq : (box36653_4_gram230_right.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380321053a843a64286a685a384546364536582408153804380318082508150)) = box36653_4_gram232_run0 := by decide +kernel

private def box36653_4_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram232_run0.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380321053a843a64286a685a3845463))).map Grid.toRows)
private def box36653_4_gram232_run8 : Option (Grid 11) := box36653_4_gram232_run8Rows.map Grid.ofRows
private theorem box36653_4_gram232_run8_eq : (box36653_4_gram232_run0.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380321053a843a64286a685a3845463)) = box36653_4_gram232_run8 := by decide +kernel

private def box36653_4_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram232_run8.bind (run row36653Orientation.signs 6 0x403242514051324154314321))).map Grid.toRows)
private def box36653_4_gram232_run16 : Option (Grid 11) := box36653_4_gram232_run16Rows.map Grid.ofRows
private theorem box36653_4_gram232_run16_eq : (box36653_4_gram232_run8.bind (run row36653Orientation.signs 6 0x403242514051324154314321)) = box36653_4_gram232_run16 := by decide +kernel

private theorem box36653_4_gram232_run : box36653_4_gram230_right.bind (run row36653Orientation.signs 22 0x4032425140513241543143214380321053a843a64286a685a384546364536582408153804380318082508150) = box36653_4_gram232_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4032425140513241543143214380321053a843a64286a685a384546364536582408153804380318082508150 box36653_4_gram232_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x4032425140513241543143214380321053a843a64286a685a3845463 box36653_4_gram232_run8_eq (box36653_4_gram232_run16_eq))

def box36653_4_gram232 : Tree 11 := .close 22 0x4032425140513241543143214380321053a843a64286a685a384546364536582408153804380318082508150
private theorem box36653_4_gram232_checked : box36653_4_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram230_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram232_run (by decide +kernel)

def box36653_4_gram230 : Tree 11 := .split 6 0x54a14210a185408181502150 0 8 (81023708771912) box36653_4_gram231 box36653_4_gram232
private theorem box36653_4_gram230_checked : box36653_4_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram229_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram230_run box36653_4_gram230_left_eq box36653_4_gram230_right_eq box36653_4_gram231_checked box36653_4_gram232_checked

private def box36653_4_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram229_right.bind (run row36653Orientation.signs 6 0x4210405154a16120a1852150))).map Grid.toRows)
private def box36653_4_gram233_run0 : Option (Grid 11) := box36653_4_gram233_run0Rows.map Grid.ofRows
private theorem box36653_4_gram233_run0_eq : (box36653_4_gram229_right.bind (run row36653Orientation.signs 6 0x4210405154a16120a1852150)) = box36653_4_gram233_run0 := by decide +kernel

private theorem box36653_4_gram233_run : box36653_4_gram229_right.bind (run row36653Orientation.signs 6 0x4210405154a16120a1852150) = box36653_4_gram233_run0 :=
  box36653_4_gram233_run0_eq

private def box36653_4_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram233_run0 0 0 0 8 (81023708771912) false).map Grid.toRows)
private def box36653_4_gram233_left : Option (Grid 11) := box36653_4_gram233_leftRows.map Grid.ofRows
private theorem box36653_4_gram233_left_eq : splitChild? row36653Orientation.signs box36653_4_gram233_run0 0 0 0 8 (81023708771912) false = box36653_4_gram233_left := by decide +kernel

private def box36653_4_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram233_run0 0 0 0 8 (81023708771912) true).map Grid.toRows)
private def box36653_4_gram233_right : Option (Grid 11) := box36653_4_gram233_rightRows.map Grid.ofRows
private theorem box36653_4_gram233_right_eq : splitChild? row36653Orientation.signs box36653_4_gram233_run0 0 0 0 8 (81023708771912) true = box36653_4_gram233_right := by decide +kernel

private def box36653_4_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram233_left.bind (run row36653Orientation.signs 8 0x534154314321316053a84286a365618454636453a6436543658260323261824142315480438032104286a685618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_4_gram234_run0 : Option (Grid 11) := box36653_4_gram234_run0Rows.map Grid.ofRows
private theorem box36653_4_gram234_run0_eq : (box36653_4_gram233_left.bind (run row36653Orientation.signs 8 0x534154314321316053a84286a365618454636453a6436543658260323261824142315480438032104286a685618464536582408153804380318082508150)) = box36653_4_gram234_run0 := by decide +kernel

private def box36653_4_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram234_run0.bind (run row36653Orientation.signs 8 0x534154314321316053a84286a365618454636453a6436543658260323261824142315480438032104286a6856184))).map Grid.toRows)
private def box36653_4_gram234_run8 : Option (Grid 11) := box36653_4_gram234_run8Rows.map Grid.ofRows
private theorem box36653_4_gram234_run8_eq : (box36653_4_gram234_run0.bind (run row36653Orientation.signs 8 0x534154314321316053a84286a365618454636453a6436543658260323261824142315480438032104286a6856184)) = box36653_4_gram234_run8 := by decide +kernel

private def box36653_4_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram234_run8.bind (run row36653Orientation.signs 8 0x534154314321316053a84286a365618454636453a6436543658260323261))).map Grid.toRows)
private def box36653_4_gram234_run16 : Option (Grid 11) := box36653_4_gram234_run16Rows.map Grid.ofRows
private theorem box36653_4_gram234_run16_eq : (box36653_4_gram234_run8.bind (run row36653Orientation.signs 8 0x534154314321316053a84286a365618454636453a6436543658260323261)) = box36653_4_gram234_run16 := by decide +kernel

private def box36653_4_gram234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram234_run16.bind (run row36653Orientation.signs 7 0x534154314321316053a84286a365))).map Grid.toRows)
private def box36653_4_gram234_run24 : Option (Grid 11) := box36653_4_gram234_run24Rows.map Grid.ofRows
private theorem box36653_4_gram234_run24_eq : (box36653_4_gram234_run16.bind (run row36653Orientation.signs 7 0x534154314321316053a84286a365)) = box36653_4_gram234_run24 := by decide +kernel

private theorem box36653_4_gram234_run : box36653_4_gram233_left.bind (run row36653Orientation.signs 31 0x534154314321316053a84286a365618454636453a6436543658260323261824142315480438032104286a685618464536582408153804380318082508150) = box36653_4_gram234_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x534154314321316053a84286a365618454636453a6436543658260323261824142315480438032104286a685618464536582408153804380318082508150 box36653_4_gram234_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x534154314321316053a84286a365618454636453a6436543658260323261824142315480438032104286a6856184 box36653_4_gram234_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x534154314321316053a84286a365618454636453a6436543658260323261 box36653_4_gram234_run16_eq (box36653_4_gram234_run24_eq)))

def box36653_4_gram234 : Tree 11 := .close 31 0x534154314321316053a84286a365618454636453a6436543658260323261824142315480438032104286a685618464536582408153804380318082508150
private theorem box36653_4_gram234_checked : box36653_4_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram233_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram234_run (by decide +kernel)

private def box36653_4_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram233_right.bind (run row36653Orientation.signs 8 0x61a5a6856184a154546364536582a14282414286a6436431423154804380a28561846483408153804380318082508150))).map Grid.toRows)
private def box36653_4_gram235_run0 : Option (Grid 11) := box36653_4_gram235_run0Rows.map Grid.ofRows
private theorem box36653_4_gram235_run0_eq : (box36653_4_gram233_right.bind (run row36653Orientation.signs 8 0x61a5a6856184a154546364536582a14282414286a6436431423154804380a28561846483408153804380318082508150)) = box36653_4_gram235_run0 := by decide +kernel

private def box36653_4_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram235_run0.bind (run row36653Orientation.signs 8 0x61a5a6856184a154546364536582a14282414286a6436431423154804380a285))).map Grid.toRows)
private def box36653_4_gram235_run8 : Option (Grid 11) := box36653_4_gram235_run8Rows.map Grid.ofRows
private theorem box36653_4_gram235_run8_eq : (box36653_4_gram235_run0.bind (run row36653Orientation.signs 8 0x61a5a6856184a154546364536582a14282414286a6436431423154804380a285)) = box36653_4_gram235_run8 := by decide +kernel

private def box36653_4_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram235_run8.bind (run row36653Orientation.signs 8 0x61a5a6856184a154546364536582a142))).map Grid.toRows)
private def box36653_4_gram235_run16 : Option (Grid 11) := box36653_4_gram235_run16Rows.map Grid.ofRows
private theorem box36653_4_gram235_run16_eq : (box36653_4_gram235_run8.bind (run row36653Orientation.signs 8 0x61a5a6856184a154546364536582a142)) = box36653_4_gram235_run16 := by decide +kernel

private theorem box36653_4_gram235_run : box36653_4_gram233_right.bind (run row36653Orientation.signs 24 0x61a5a6856184a154546364536582a14282414286a6436431423154804380a28561846483408153804380318082508150) = box36653_4_gram235_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x61a5a6856184a154546364536582a14282414286a6436431423154804380a28561846483408153804380318082508150 box36653_4_gram235_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x61a5a6856184a154546364536582a14282414286a6436431423154804380a285 box36653_4_gram235_run8_eq (box36653_4_gram235_run16_eq))

def box36653_4_gram235 : Tree 11 := .close 24 0x61a5a6856184a154546364536582a14282414286a6436431423154804380a28561846483408153804380318082508150
private theorem box36653_4_gram235_checked : box36653_4_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram233_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram235_run (by decide +kernel)

def box36653_4_gram233 : Tree 11 := .split 6 0x4210405154a16120a1852150 0 8 (81023708771912) box36653_4_gram234 box36653_4_gram235
private theorem box36653_4_gram233_checked : box36653_4_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram229_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram233_run box36653_4_gram233_left_eq box36653_4_gram233_right_eq box36653_4_gram234_checked box36653_4_gram235_checked

def box36653_4_gram229 : Tree 11 := .split 0 0x0 0 5 (183551131428281) box36653_4_gram230 box36653_4_gram233
private theorem box36653_4_gram229_checked : box36653_4_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram228_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram229_run box36653_4_gram229_left_eq box36653_4_gram229_right_eq box36653_4_gram230_checked box36653_4_gram233_checked

private def box36653_4_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram228_right.bind (run row36653Orientation.signs 5 0x4380a285408182508150))).map Grid.toRows)
private def box36653_4_gram236_run0 : Option (Grid 11) := box36653_4_gram236_run0Rows.map Grid.ofRows
private theorem box36653_4_gram236_run0_eq : (box36653_4_gram228_right.bind (run row36653Orientation.signs 5 0x4380a285408182508150)) = box36653_4_gram236_run0 := by decide +kernel

private theorem box36653_4_gram236_run : box36653_4_gram228_right.bind (run row36653Orientation.signs 5 0x4380a285408182508150) = box36653_4_gram236_run0 :=
  box36653_4_gram236_run0_eq

private def box36653_4_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram236_run0 0 0 0 5 (183551131428281) false).map Grid.toRows)
private def box36653_4_gram236_left : Option (Grid 11) := box36653_4_gram236_leftRows.map Grid.ofRows
private theorem box36653_4_gram236_left_eq : splitChild? row36653Orientation.signs box36653_4_gram236_run0 0 0 0 5 (183551131428281) false = box36653_4_gram236_left := by decide +kernel

private def box36653_4_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram236_run0 0 0 0 5 (183551131428281) true).map Grid.toRows)
private def box36653_4_gram236_right : Option (Grid 11) := box36653_4_gram236_rightRows.map Grid.ofRows
private theorem box36653_4_gram236_right_eq : splitChild? row36653Orientation.signs box36653_4_gram236_run0 0 0 0 5 (183551131428281) true = box36653_4_gram236_right := by decide +kernel

private def box36653_4_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram236_left.bind (run row36653Orientation.signs 8 0x326132414231432143803180326081506120428680a560a46184a0836453605254a14380a340a685a185a0856582a0524081425154805380825081502150))).map Grid.toRows)
private def box36653_4_gram237_run0 : Option (Grid 11) := box36653_4_gram237_run0Rows.map Grid.ofRows
private theorem box36653_4_gram237_run0_eq : (box36653_4_gram236_left.bind (run row36653Orientation.signs 8 0x326132414231432143803180326081506120428680a560a46184a0836453605254a14380a340a685a185a0856582a0524081425154805380825081502150)) = box36653_4_gram237_run0 := by decide +kernel

private def box36653_4_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram237_run0.bind (run row36653Orientation.signs 8 0x326132414231432143803180326081506120428680a560a46184a0836453605254a14380a340a685a185a0856582))).map Grid.toRows)
private def box36653_4_gram237_run8 : Option (Grid 11) := box36653_4_gram237_run8Rows.map Grid.ofRows
private theorem box36653_4_gram237_run8_eq : (box36653_4_gram237_run0.bind (run row36653Orientation.signs 8 0x326132414231432143803180326081506120428680a560a46184a0836453605254a14380a340a685a185a0856582)) = box36653_4_gram237_run8 := by decide +kernel

private def box36653_4_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram237_run8.bind (run row36653Orientation.signs 8 0x326132414231432143803180326081506120428680a560a46184a0836453))).map Grid.toRows)
private def box36653_4_gram237_run16 : Option (Grid 11) := box36653_4_gram237_run16Rows.map Grid.ofRows
private theorem box36653_4_gram237_run16_eq : (box36653_4_gram237_run8.bind (run row36653Orientation.signs 8 0x326132414231432143803180326081506120428680a560a46184a0836453)) = box36653_4_gram237_run16 := by decide +kernel

private def box36653_4_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram237_run16.bind (run row36653Orientation.signs 7 0x3261324142314321438031803260))).map Grid.toRows)
private def box36653_4_gram237_run24 : Option (Grid 11) := box36653_4_gram237_run24Rows.map Grid.ofRows
private theorem box36653_4_gram237_run24_eq : (box36653_4_gram237_run16.bind (run row36653Orientation.signs 7 0x3261324142314321438031803260)) = box36653_4_gram237_run24 := by decide +kernel

private theorem box36653_4_gram237_run : box36653_4_gram236_left.bind (run row36653Orientation.signs 31 0x326132414231432143803180326081506120428680a560a46184a0836453605254a14380a340a685a185a0856582a0524081425154805380825081502150) = box36653_4_gram237_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x326132414231432143803180326081506120428680a560a46184a0836453605254a14380a340a685a185a0856582a0524081425154805380825081502150 box36653_4_gram237_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x326132414231432143803180326081506120428680a560a46184a0836453605254a14380a340a685a185a0856582 box36653_4_gram237_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x326132414231432143803180326081506120428680a560a46184a0836453 box36653_4_gram237_run16_eq (box36653_4_gram237_run24_eq)))

def box36653_4_gram237 : Tree 11 := .close 31 0x326132414231432143803180326081506120428680a560a46184a0836453605254a14380a340a685a185a0856582a0524081425154805380825081502150
private theorem box36653_4_gram237_checked : box36653_4_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram236_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram237_run (by decide +kernel)

private def box36653_4_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram236_right.bind (run row36653Orientation.signs 4 0x4210408181502150))).map Grid.toRows)
private def box36653_4_gram238_run0 : Option (Grid 11) := box36653_4_gram238_run0Rows.map Grid.ofRows
private theorem box36653_4_gram238_run0_eq : (box36653_4_gram236_right.bind (run row36653Orientation.signs 4 0x4210408181502150)) = box36653_4_gram238_run0 := by decide +kernel

private theorem box36653_4_gram238_run : box36653_4_gram236_right.bind (run row36653Orientation.signs 4 0x4210408181502150) = box36653_4_gram238_run0 :=
  box36653_4_gram238_run0_eq

private def box36653_4_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram238_run0 0 0 0 8 (81023708771912) false).map Grid.toRows)
private def box36653_4_gram238_left : Option (Grid 11) := box36653_4_gram238_leftRows.map Grid.ofRows
private theorem box36653_4_gram238_left_eq : splitChild? row36653Orientation.signs box36653_4_gram238_run0 0 0 0 8 (81023708771912) false = box36653_4_gram238_left := by decide +kernel

private def box36653_4_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram238_run0 0 0 0 8 (81023708771912) true).map Grid.toRows)
private def box36653_4_gram238_right : Option (Grid 11) := box36653_4_gram238_rightRows.map Grid.ofRows
private theorem box36653_4_gram238_right_eq : splitChild? row36653Orientation.signs box36653_4_gram238_run0 0 0 0 8 (81023708771912) true = box36653_4_gram238_right := by decide +kernel

private def box36653_4_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram238_left.bind (run row36653Orientation.signs 8 0x326132414321438032104286618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_4_gram239_run0 : Option (Grid 11) := box36653_4_gram239_run0Rows.map Grid.ofRows
private theorem box36653_4_gram239_run0_eq : (box36653_4_gram238_left.bind (run row36653Orientation.signs 8 0x326132414321438032104286618464536582408153804380318082508150)) = box36653_4_gram239_run0 := by decide +kernel

private def box36653_4_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram239_run0.bind (run row36653Orientation.signs 7 0x3261324143214380321042866184))).map Grid.toRows)
private def box36653_4_gram239_run8 : Option (Grid 11) := box36653_4_gram239_run8Rows.map Grid.ofRows
private theorem box36653_4_gram239_run8_eq : (box36653_4_gram239_run0.bind (run row36653Orientation.signs 7 0x3261324143214380321042866184)) = box36653_4_gram239_run8 := by decide +kernel

private theorem box36653_4_gram239_run : box36653_4_gram238_left.bind (run row36653Orientation.signs 15 0x326132414321438032104286618464536582408153804380318082508150) = box36653_4_gram239_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x326132414321438032104286618464536582408153804380318082508150 box36653_4_gram239_run0_eq (box36653_4_gram239_run8_eq)

def box36653_4_gram239 : Tree 11 := .close 15 0x326132414321438032104286618464536582408153804380318082508150
private theorem box36653_4_gram239_checked : box36653_4_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram238_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram239_run (by decide +kernel)

private def box36653_4_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram238_right.bind (run row36653Orientation.signs 8 0x432132403210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_4_gram240_run0 : Option (Grid 11) := box36653_4_gram240_run0Rows.map Grid.ofRows
private theorem box36653_4_gram240_run0_eq : (box36653_4_gram238_right.bind (run row36653Orientation.signs 8 0x432132403210428664536582408153804380318082508150)) = box36653_4_gram240_run0 := by decide +kernel

private def box36653_4_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram240_run0.bind (run row36653Orientation.signs 4 0x4321324032104286))).map Grid.toRows)
private def box36653_4_gram240_run8 : Option (Grid 11) := box36653_4_gram240_run8Rows.map Grid.ofRows
private theorem box36653_4_gram240_run8_eq : (box36653_4_gram240_run0.bind (run row36653Orientation.signs 4 0x4321324032104286)) = box36653_4_gram240_run8 := by decide +kernel

private theorem box36653_4_gram240_run : box36653_4_gram238_right.bind (run row36653Orientation.signs 12 0x432132403210428664536582408153804380318082508150) = box36653_4_gram240_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x432132403210428664536582408153804380318082508150 box36653_4_gram240_run0_eq (box36653_4_gram240_run8_eq)

def box36653_4_gram240 : Tree 11 := .close 12 0x432132403210428664536582408153804380318082508150
private theorem box36653_4_gram240_checked : box36653_4_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram238_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram240_run (by decide +kernel)

def box36653_4_gram238 : Tree 11 := .split 4 0x4210408181502150 0 8 (81023708771912) box36653_4_gram239 box36653_4_gram240
private theorem box36653_4_gram238_checked : box36653_4_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram236_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram238_run box36653_4_gram238_left_eq box36653_4_gram238_right_eq box36653_4_gram239_checked box36653_4_gram240_checked

def box36653_4_gram236 : Tree 11 := .split 5 0x4380a285408182508150 0 5 (183551131428281) box36653_4_gram237 box36653_4_gram238
private theorem box36653_4_gram236_checked : box36653_4_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram228_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram236_run box36653_4_gram236_left_eq box36653_4_gram236_right_eq box36653_4_gram237_checked box36653_4_gram238_checked

def box36653_4_gram228 : Tree 11 := .split 3 0x531031808150 5 8 (-68207780939867) box36653_4_gram229 box36653_4_gram236
private theorem box36653_4_gram228_checked : box36653_4_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram222_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram228_run box36653_4_gram228_left_eq box36653_4_gram228_right_eq box36653_4_gram229_checked box36653_4_gram236_checked

def box36653_4_gram222 : Tree 11 := .split 0 0x0 0 8 (68207780939866) box36653_4_gram223 box36653_4_gram228
private theorem box36653_4_gram222_checked : box36653_4_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram216_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram222_run box36653_4_gram222_left_eq box36653_4_gram222_right_eq box36653_4_gram223_checked box36653_4_gram228_checked

def box36653_4_gram216 : Tree 11 := .split 0 0x0 0 5 (170735203596235) box36653_4_gram217 box36653_4_gram222
private theorem box36653_4_gram216_checked : box36653_4_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram215_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram216_run box36653_4_gram216_left_eq box36653_4_gram216_right_eq box36653_4_gram217_checked box36653_4_gram222_checked

private def box36653_4_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram215_right.bind (run row36653Orientation.signs 8 0x43804051548054a1405154a8a1856582318082508150))).map Grid.toRows)
private def box36653_4_gram241_run0 : Option (Grid 11) := box36653_4_gram241_run0Rows.map Grid.ofRows
private theorem box36653_4_gram241_run0_eq : (box36653_4_gram215_right.bind (run row36653Orientation.signs 8 0x43804051548054a1405154a8a1856582318082508150)) = box36653_4_gram241_run0 := by decide +kernel

private def box36653_4_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram241_run0.bind (run row36653Orientation.signs 3 0x438040515480))).map Grid.toRows)
private def box36653_4_gram241_run8 : Option (Grid 11) := box36653_4_gram241_run8Rows.map Grid.ofRows
private theorem box36653_4_gram241_run8_eq : (box36653_4_gram241_run0.bind (run row36653Orientation.signs 3 0x438040515480)) = box36653_4_gram241_run8 := by decide +kernel

private theorem box36653_4_gram241_run : box36653_4_gram215_right.bind (run row36653Orientation.signs 11 0x43804051548054a1405154a8a1856582318082508150) = box36653_4_gram241_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x43804051548054a1405154a8a1856582318082508150 box36653_4_gram241_run0_eq (box36653_4_gram241_run8_eq)

private def box36653_4_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram241_run8 0 0 0 5 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram241_left : Option (Grid 11) := box36653_4_gram241_leftRows.map Grid.ofRows
private theorem box36653_4_gram241_left_eq : splitChild? row36653Orientation.signs box36653_4_gram241_run8 0 0 0 5 (170735203596235) false = box36653_4_gram241_left := by decide +kernel

private def box36653_4_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram241_run8 0 0 0 5 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram241_right : Option (Grid 11) := box36653_4_gram241_rightRows.map Grid.ofRows
private theorem box36653_4_gram241_right_eq : splitChild? row36653Orientation.signs box36653_4_gram241_run8 0 0 0 5 (170735203596235) true = box36653_4_gram241_right := by decide +kernel

private def box36653_4_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram241_left.bind (run row36653Orientation.signs 8 0x5420541042634051324054204286645354a1438053406520a1856043605242514051548053808250815021505310))).map Grid.toRows)
private def box36653_4_gram242_run0 : Option (Grid 11) := box36653_4_gram242_run0Rows.map Grid.ofRows
private theorem box36653_4_gram242_run0_eq : (box36653_4_gram241_left.bind (run row36653Orientation.signs 8 0x5420541042634051324054204286645354a1438053406520a1856043605242514051548053808250815021505310)) = box36653_4_gram242_run0 := by decide +kernel

private def box36653_4_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram242_run0.bind (run row36653Orientation.signs 8 0x5420541042634051324054204286645354a1438053406520a18560436052))).map Grid.toRows)
private def box36653_4_gram242_run8 : Option (Grid 11) := box36653_4_gram242_run8Rows.map Grid.ofRows
private theorem box36653_4_gram242_run8_eq : (box36653_4_gram242_run0.bind (run row36653Orientation.signs 8 0x5420541042634051324054204286645354a1438053406520a18560436052)) = box36653_4_gram242_run8 := by decide +kernel

private def box36653_4_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram242_run8.bind (run row36653Orientation.signs 7 0x5420541042634051324054204286))).map Grid.toRows)
private def box36653_4_gram242_run16 : Option (Grid 11) := box36653_4_gram242_run16Rows.map Grid.ofRows
private theorem box36653_4_gram242_run16_eq : (box36653_4_gram242_run8.bind (run row36653Orientation.signs 7 0x5420541042634051324054204286)) = box36653_4_gram242_run16 := by decide +kernel

private theorem box36653_4_gram242_run : box36653_4_gram241_left.bind (run row36653Orientation.signs 23 0x5420541042634051324054204286645354a1438053406520a1856043605242514051548053808250815021505310) = box36653_4_gram242_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x5420541042634051324054204286645354a1438053406520a1856043605242514051548053808250815021505310 box36653_4_gram242_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x5420541042634051324054204286645354a1438053406520a18560436052 box36653_4_gram242_run8_eq (box36653_4_gram242_run16_eq))

def box36653_4_gram242 : Tree 11 := .close 23 0x5420541042634051324054204286645354a1438053406520a1856043605242514051548053808250815021505310
private theorem box36653_4_gram242_checked : box36653_4_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram241_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram242_run (by decide +kernel)

private def box36653_4_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram241_right.bind (run row36653Orientation.signs 7 0x3260604354a15310a18581502150))).map Grid.toRows)
private def box36653_4_gram243_run0 : Option (Grid 11) := box36653_4_gram243_run0Rows.map Grid.ofRows
private theorem box36653_4_gram243_run0_eq : (box36653_4_gram241_right.bind (run row36653Orientation.signs 7 0x3260604354a15310a18581502150)) = box36653_4_gram243_run0 := by decide +kernel

private theorem box36653_4_gram243_run : box36653_4_gram241_right.bind (run row36653Orientation.signs 7 0x3260604354a15310a18581502150) = box36653_4_gram243_run0 :=
  box36653_4_gram243_run0_eq

private def box36653_4_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram243_run0 0 0 0 8 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram243_left : Option (Grid 11) := box36653_4_gram243_leftRows.map Grid.ofRows
private theorem box36653_4_gram243_left_eq : splitChild? row36653Orientation.signs box36653_4_gram243_run0 0 0 0 8 (68207780939866) false = box36653_4_gram243_left := by decide +kernel

private def box36653_4_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram243_run0 0 0 0 8 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram243_right : Option (Grid 11) := box36653_4_gram243_rightRows.map Grid.ofRows
private theorem box36653_4_gram243_right_eq : splitChild? row36653Orientation.signs box36653_4_gram243_run0 0 0 0 8 (68207780939866) true = box36653_4_gram243_right := by decide +kernel

private def box36653_4_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram243_left.bind (run row36653Orientation.signs 8 0x436243803240421042866453658240515480538043808250))).map Grid.toRows)
private def box36653_4_gram244_run0 : Option (Grid 11) := box36653_4_gram244_run0Rows.map Grid.ofRows
private theorem box36653_4_gram244_run0_eq : (box36653_4_gram243_left.bind (run row36653Orientation.signs 8 0x436243803240421042866453658240515480538043808250)) = box36653_4_gram244_run0 := by decide +kernel

private def box36653_4_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram244_run0.bind (run row36653Orientation.signs 4 0x4362438032404210))).map Grid.toRows)
private def box36653_4_gram244_run8 : Option (Grid 11) := box36653_4_gram244_run8Rows.map Grid.ofRows
private theorem box36653_4_gram244_run8_eq : (box36653_4_gram244_run0.bind (run row36653Orientation.signs 4 0x4362438032404210)) = box36653_4_gram244_run8 := by decide +kernel

private theorem box36653_4_gram244_run : box36653_4_gram243_left.bind (run row36653Orientation.signs 12 0x436243803240421042866453658240515480538043808250) = box36653_4_gram244_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x436243803240421042866453658240515480538043808250 box36653_4_gram244_run0_eq (box36653_4_gram244_run8_eq)

def box36653_4_gram244 : Tree 11 := .close 12 0x436243803240421042866453658240515480538043808250
private theorem box36653_4_gram244_checked : box36653_4_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram243_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram244_run (by decide +kernel)

private def box36653_4_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram243_right.bind (run row36653Orientation.signs 8 0x6321321061842163316264326132324061204210428661846453604365824051548053804380318082508150))).map Grid.toRows)
private def box36653_4_gram245_run0 : Option (Grid 11) := box36653_4_gram245_run0Rows.map Grid.ofRows
private theorem box36653_4_gram245_run0_eq : (box36653_4_gram243_right.bind (run row36653Orientation.signs 8 0x6321321061842163316264326132324061204210428661846453604365824051548053804380318082508150)) = box36653_4_gram245_run0 := by decide +kernel

private def box36653_4_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram245_run0.bind (run row36653Orientation.signs 8 0x63213210618421633162643261323240612042104286618464536043))).map Grid.toRows)
private def box36653_4_gram245_run8 : Option (Grid 11) := box36653_4_gram245_run8Rows.map Grid.ofRows
private theorem box36653_4_gram245_run8_eq : (box36653_4_gram245_run0.bind (run row36653Orientation.signs 8 0x63213210618421633162643261323240612042104286618464536043)) = box36653_4_gram245_run8 := by decide +kernel

private def box36653_4_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram245_run8.bind (run row36653Orientation.signs 6 0x632132106184216331626432))).map Grid.toRows)
private def box36653_4_gram245_run16 : Option (Grid 11) := box36653_4_gram245_run16Rows.map Grid.ofRows
private theorem box36653_4_gram245_run16_eq : (box36653_4_gram245_run8.bind (run row36653Orientation.signs 6 0x632132106184216331626432)) = box36653_4_gram245_run16 := by decide +kernel

private theorem box36653_4_gram245_run : box36653_4_gram243_right.bind (run row36653Orientation.signs 22 0x6321321061842163316264326132324061204210428661846453604365824051548053804380318082508150) = box36653_4_gram245_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x6321321061842163316264326132324061204210428661846453604365824051548053804380318082508150 box36653_4_gram245_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x63213210618421633162643261323240612042104286618464536043 box36653_4_gram245_run8_eq (box36653_4_gram245_run16_eq))

def box36653_4_gram245 : Tree 11 := .close 22 0x6321321061842163316264326132324061204210428661846453604365824051548053804380318082508150
private theorem box36653_4_gram245_checked : box36653_4_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram243_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram245_run (by decide +kernel)

def box36653_4_gram243 : Tree 11 := .split 7 0x3260604354a15310a18581502150 0 8 (68207780939866) box36653_4_gram244 box36653_4_gram245
private theorem box36653_4_gram243_checked : box36653_4_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram241_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram243_run box36653_4_gram243_left_eq box36653_4_gram243_right_eq box36653_4_gram244_checked box36653_4_gram245_checked

def box36653_4_gram241 : Tree 11 := .split 11 0x43804051548054a1405154a8a1856582318082508150 0 5 (170735203596235) box36653_4_gram242 box36653_4_gram243
private theorem box36653_4_gram241_checked : box36653_4_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram215_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram241_run box36653_4_gram241_left_eq box36653_4_gram241_right_eq box36653_4_gram242_checked box36653_4_gram243_checked

def box36653_4_gram215 : Tree 11 := .split 0 0x0 5 8 (-42575925275775) box36653_4_gram216 box36653_4_gram241
private theorem box36653_4_gram215_checked : box36653_4_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram207_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram215_run box36653_4_gram215_left_eq box36653_4_gram215_right_eq box36653_4_gram216_checked box36653_4_gram241_checked

def box36653_4_gram207 : Tree 11 := .split 2 0x40512150 0 8 (42575925275774) box36653_4_gram208 box36653_4_gram215
private theorem box36653_4_gram207_checked : box36653_4_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram193_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram207_run box36653_4_gram207_left_eq box36653_4_gram207_right_eq box36653_4_gram208_checked box36653_4_gram215_checked

def box36653_4_gram193 : Tree 11 := .split 0 0x0 0 5 (145103347932143) box36653_4_gram194 box36653_4_gram207
theorem box36653_4_gram193_checked : box36653_4_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram119_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram193_run box36653_4_gram193_left_eq box36653_4_gram193_right_eq box36653_4_gram194_checked box36653_4_gram207_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
