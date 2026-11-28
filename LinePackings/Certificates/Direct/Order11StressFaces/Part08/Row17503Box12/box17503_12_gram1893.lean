module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1892_left.bind (run row17503Orientation.signs 3 0x53a8a37187a1))).map Grid.toRows)
private def box17503_12_gram1893_run0 : Option (Grid 11) := box17503_12_gram1893_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1893_run0_eq : (box17503_12_gram1892_left.bind (run row17503Orientation.signs 3 0x53a8a37187a1)) = box17503_12_gram1893_run0 := by decide +kernel

private theorem box17503_12_gram1893_run : box17503_12_gram1892_left.bind (run row17503Orientation.signs 3 0x53a8a37187a1) = box17503_12_gram1893_run0 :=
  box17503_12_gram1893_run0_eq

private def box17503_12_gram1893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1893_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1893_left : Option (Grid 11) := box17503_12_gram1893_leftRows.map Grid.ofRows
private theorem box17503_12_gram1893_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1893_run0 0 0 1 8 (127412003606019) false = box17503_12_gram1893_left := by decide +kernel

private def box17503_12_gram1893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1893_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1893_right : Option (Grid 11) := box17503_12_gram1893_rightRows.map Grid.ofRows
private theorem box17503_12_gram1893_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1893_run0 0 0 1 8 (127412003606019) true = box17503_12_gram1893_right := by decide +kernel

private def box17503_12_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1893_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram1894_run0 : Option (Grid 11) := box17503_12_gram1894_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1894_run0_eq : (box17503_12_gram1893_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1894_run0 := by decide +kernel

private theorem box17503_12_gram1894_run : box17503_12_gram1893_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1894_run0 :=
  box17503_12_gram1894_run0_eq

private def box17503_12_gram1894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1894_run0 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram1894_left : Option (Grid 11) := box17503_12_gram1894_leftRows.map Grid.ofRows
private theorem box17503_12_gram1894_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1894_run0 0 0 1 10 (187378836967208) false = box17503_12_gram1894_left := by decide +kernel

private def box17503_12_gram1894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1894_run0 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram1894_right : Option (Grid 11) := box17503_12_gram1894_rightRows.map Grid.ofRows
private theorem box17503_12_gram1894_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1894_run0 0 0 1 10 (187378836967208) true = box17503_12_gram1894_right := by decide +kernel

private def box17503_12_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1894_left.bind (run row17503Orientation.signs 6 0x938191a451a454a151a4a031))).map Grid.toRows)
private def box17503_12_gram1895_run0 : Option (Grid 11) := box17503_12_gram1895_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1895_run0_eq : (box17503_12_gram1894_left.bind (run row17503Orientation.signs 6 0x938191a451a454a151a4a031)) = box17503_12_gram1895_run0 := by decide +kernel

private theorem box17503_12_gram1895_run : box17503_12_gram1894_left.bind (run row17503Orientation.signs 6 0x938191a451a454a151a4a031) = box17503_12_gram1895_run0 :=
  box17503_12_gram1895_run0_eq

private def box17503_12_gram1895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1895_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1895_left : Option (Grid 11) := box17503_12_gram1895_leftRows.map Grid.ofRows
private theorem box17503_12_gram1895_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1895_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1895_left := by decide +kernel

private def box17503_12_gram1895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1895_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1895_right : Option (Grid 11) := box17503_12_gram1895_rightRows.map Grid.ofRows
private theorem box17503_12_gram1895_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1895_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1895_right := by decide +kernel

private def box17503_12_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1895_left.bind (run row17503Orientation.signs 8 0x8490648053a891a46052a9819081a371903191a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_12_gram1896_run0 : Option (Grid 11) := box17503_12_gram1896_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1896_run0_eq : (box17503_12_gram1895_left.bind (run row17503Orientation.signs 8 0x8490648053a891a46052a9819081a371903191a850a886a791a4718387a184a140a1a981a081)) = box17503_12_gram1896_run0 := by decide +kernel

private def box17503_12_gram1896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1896_run0.bind (run row17503Orientation.signs 8 0x8490648053a891a46052a9819081a371903191a850a8))).map Grid.toRows)
private def box17503_12_gram1896_run8 : Option (Grid 11) := box17503_12_gram1896_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1896_run8_eq : (box17503_12_gram1896_run0.bind (run row17503Orientation.signs 8 0x8490648053a891a46052a9819081a371903191a850a8)) = box17503_12_gram1896_run8 := by decide +kernel

private def box17503_12_gram1896_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1896_run8.bind (run row17503Orientation.signs 3 0x8490648053a8))).map Grid.toRows)
private def box17503_12_gram1896_run16 : Option (Grid 11) := box17503_12_gram1896_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1896_run16_eq : (box17503_12_gram1896_run8.bind (run row17503Orientation.signs 3 0x8490648053a8)) = box17503_12_gram1896_run16 := by decide +kernel

private theorem box17503_12_gram1896_run : box17503_12_gram1895_left.bind (run row17503Orientation.signs 19 0x8490648053a891a46052a9819081a371903191a850a886a791a4718387a184a140a1a981a081) = box17503_12_gram1896_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8490648053a891a46052a9819081a371903191a850a886a791a4718387a184a140a1a981a081 box17503_12_gram1896_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8490648053a891a46052a9819081a371903191a850a8 box17503_12_gram1896_run8_eq (box17503_12_gram1896_run16_eq))

private def box17503_12_gram1896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1896_run16 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1896_left : Option (Grid 11) := box17503_12_gram1896_leftRows.map Grid.ofRows
private theorem box17503_12_gram1896_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1896_run16 0 0 1 8 (115346340908974) false = box17503_12_gram1896_left := by decide +kernel

private def box17503_12_gram1896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1896_run16 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1896_right : Option (Grid 11) := box17503_12_gram1896_rightRows.map Grid.ofRows
private theorem box17503_12_gram1896_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1896_run16 0 0 1 8 (115346340908974) true = box17503_12_gram1896_right := by decide +kernel

private def box17503_12_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1896_left.bind (run row17503Orientation.signs 8 0x2096928560949062605290814081927182a0a2502150652095a851a850a891a4608495a3a94384a19781a38193814381a08140818031))).map Grid.toRows)
private def box17503_12_gram1897_run0 : Option (Grid 11) := box17503_12_gram1897_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1897_run0_eq : (box17503_12_gram1896_left.bind (run row17503Orientation.signs 8 0x2096928560949062605290814081927182a0a2502150652095a851a850a891a4608495a3a94384a19781a38193814381a08140818031)) = box17503_12_gram1897_run0 := by decide +kernel

private def box17503_12_gram1897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1897_run0.bind (run row17503Orientation.signs 8 0x2096928560949062605290814081927182a0a2502150652095a851a850a891a4608495a3a943))).map Grid.toRows)
private def box17503_12_gram1897_run8 : Option (Grid 11) := box17503_12_gram1897_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1897_run8_eq : (box17503_12_gram1897_run0.bind (run row17503Orientation.signs 8 0x2096928560949062605290814081927182a0a2502150652095a851a850a891a4608495a3a943)) = box17503_12_gram1897_run8 := by decide +kernel

private def box17503_12_gram1897_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1897_run8.bind (run row17503Orientation.signs 8 0x2096928560949062605290814081927182a0a2502150))).map Grid.toRows)
private def box17503_12_gram1897_run16 : Option (Grid 11) := box17503_12_gram1897_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1897_run16_eq : (box17503_12_gram1897_run8.bind (run row17503Orientation.signs 8 0x2096928560949062605290814081927182a0a2502150)) = box17503_12_gram1897_run16 := by decide +kernel

private def box17503_12_gram1897_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1897_run16.bind (run row17503Orientation.signs 3 0x209692856094))).map Grid.toRows)
private def box17503_12_gram1897_run24 : Option (Grid 11) := box17503_12_gram1897_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1897_run24_eq : (box17503_12_gram1897_run16.bind (run row17503Orientation.signs 3 0x209692856094)) = box17503_12_gram1897_run24 := by decide +kernel

private theorem box17503_12_gram1897_run : box17503_12_gram1896_left.bind (run row17503Orientation.signs 27 0x2096928560949062605290814081927182a0a2502150652095a851a850a891a4608495a3a94384a19781a38193814381a08140818031) = box17503_12_gram1897_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x2096928560949062605290814081927182a0a2502150652095a851a850a891a4608495a3a94384a19781a38193814381a08140818031 box17503_12_gram1897_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x2096928560949062605290814081927182a0a2502150652095a851a850a891a4608495a3a943 box17503_12_gram1897_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x2096928560949062605290814081927182a0a2502150 box17503_12_gram1897_run16_eq (box17503_12_gram1897_run24_eq)))

def box17503_12_gram1897 : Tree 11 := .close 27 0x2096928560949062605290814081927182a0a2502150652095a851a850a891a4608495a3a94384a19781a38193814381a08140818031
private theorem box17503_12_gram1897_checked : box17503_12_gram1897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1896_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1897_run (by decide +kernel)

private def box17503_12_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1896_right.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a451a4608495a384a354a37183a94387a184a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1898_run0 : Option (Grid 11) := box17503_12_gram1898_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1898_run0_eq : (box17503_12_gram1896_right.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a451a4608495a384a354a37183a94387a184a140a19781a38193814381a0818031)) = box17503_12_gram1898_run0 := by decide +kernel

private def box17503_12_gram1898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1898_run0.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a451a4608495a384a354a37183a94387a1))).map Grid.toRows)
private def box17503_12_gram1898_run8 : Option (Grid 11) := box17503_12_gram1898_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1898_run8_eq : (box17503_12_gram1898_run0.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a451a4608495a384a354a37183a94387a1)) = box17503_12_gram1898_run8 := by decide +kernel

private def box17503_12_gram1898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1898_run8.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a4))).map Grid.toRows)
private def box17503_12_gram1898_run16 : Option (Grid 11) := box17503_12_gram1898_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1898_run16_eq : (box17503_12_gram1898_run8.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a4)) = box17503_12_gram1898_run16 := by decide +kernel

private def box17503_12_gram1898_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1898_run16.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130431095a84296409691a461946094a94390626052938143819081927142516480))).map Grid.toRows)
private def box17503_12_gram1898_run24 : Option (Grid 11) := box17503_12_gram1898_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1898_run24_eq : (box17503_12_gram1898_run16.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130431095a84296409691a461946094a94390626052938143819081927142516480)) = box17503_12_gram1898_run24 := by decide +kernel

private def box17503_12_gram1898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1898_run24.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943))).map Grid.toRows)
private def box17503_12_gram1898_run32 : Option (Grid 11) := box17503_12_gram1898_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1898_run32_eq : (box17503_12_gram1898_run24.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943)) = box17503_12_gram1898_run32 := by decide +kernel

private def box17503_12_gram1898_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1898_run32.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130))).map Grid.toRows)
private def box17503_12_gram1898_run40 : Option (Grid 11) := box17503_12_gram1898_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1898_run40_eq : (box17503_12_gram1898_run32.bind (run row17503Orientation.signs 8 0x9532938192719761726191806180324021406130)) = box17503_12_gram1898_run40 := by decide +kernel

private def box17503_12_gram1898_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1898_run40.bind (run row17503Orientation.signs 2 0x95329381))).map Grid.toRows)
private def box17503_12_gram1898_run48 : Option (Grid 11) := box17503_12_gram1898_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1898_run48_eq : (box17503_12_gram1898_run40.bind (run row17503Orientation.signs 2 0x95329381)) = box17503_12_gram1898_run48 := by decide +kernel

private theorem box17503_12_gram1898_run : box17503_12_gram1896_right.bind (run row17503Orientation.signs 50 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a451a4608495a384a354a37183a94387a184a140a19781a38193814381a0818031) = box17503_12_gram1898_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a451a4608495a384a354a37183a94387a184a140a19781a38193814381a0818031 box17503_12_gram1898_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a451a4608495a384a354a37183a94387a1 box17503_12_gram1898_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a4 box17503_12_gram1898_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x9532938192719761726191806180324021406130431095a84296409691a461946094a94390626052938143819081927142516480 box17503_12_gram1898_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943 box17503_12_gram1898_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9532938192719761726191806180324021406130 box17503_12_gram1898_run40_eq (box17503_12_gram1898_run48_eq))))))

def box17503_12_gram1898 : Tree 11 := .close 50 0x9532938192719761726191806180324021406130431095a84296409691a461946094a943906260529381438190819271425164802150652053a891a851a850a886a791a451a4608495a384a354a37183a94387a184a140a19781a38193814381a0818031
private theorem box17503_12_gram1898_checked : box17503_12_gram1898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1896_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1898_run (by decide +kernel)

def box17503_12_gram1896 : Tree 11 := .split 19 0x8490648053a891a46052a9819081a371903191a850a886a791a4718387a184a140a1a981a081 1 8 (115346340908974) box17503_12_gram1897 box17503_12_gram1898
private theorem box17503_12_gram1896_checked : box17503_12_gram1896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1895_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1896_run box17503_12_gram1896_left_eq box17503_12_gram1896_right_eq box17503_12_gram1897_checked box17503_12_gram1898_checked

private def box17503_12_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1895_right.bind (run row17503Orientation.signs 7 0x9031605291a850a886a784a1a081))).map Grid.toRows)
private def box17503_12_gram1899_run0 : Option (Grid 11) := box17503_12_gram1899_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1899_run0_eq : (box17503_12_gram1895_right.bind (run row17503Orientation.signs 7 0x9031605291a850a886a784a1a081)) = box17503_12_gram1899_run0 := by decide +kernel

private theorem box17503_12_gram1899_run : box17503_12_gram1895_right.bind (run row17503Orientation.signs 7 0x9031605291a850a886a784a1a081) = box17503_12_gram1899_run0 :=
  box17503_12_gram1899_run0_eq

private def box17503_12_gram1899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1899_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1899_left : Option (Grid 11) := box17503_12_gram1899_leftRows.map Grid.ofRows
private theorem box17503_12_gram1899_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1899_run0 0 0 1 8 (115346340908974) false = box17503_12_gram1899_left := by decide +kernel

private def box17503_12_gram1899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1899_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1899_right : Option (Grid 11) := box17503_12_gram1899_rightRows.map Grid.ofRows
private theorem box17503_12_gram1899_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1899_run0 0 0 1 8 (115346340908974) true = box17503_12_gram1899_right := by decide +kernel

private def box17503_12_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1899_left.bind (run row17503Orientation.signs 8 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a1938143814081425182a06480a25053a851a850a8918484a1a981a381a08140818031))).map Grid.toRows)
private def box17503_12_gram1900_run0 : Option (Grid 11) := box17503_12_gram1900_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1900_run0_eq : (box17503_12_gram1899_left.bind (run row17503Orientation.signs 8 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a1938143814081425182a06480a25053a851a850a8918484a1a981a381a08140818031)) = box17503_12_gram1900_run0 := by decide +kernel

private def box17503_12_gram1900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1900_run0.bind (run row17503Orientation.signs 8 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a1938143814081425182a06480a25053a851a8))).map Grid.toRows)
private def box17503_12_gram1900_run8 : Option (Grid 11) := box17503_12_gram1900_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1900_run8_eq : (box17503_12_gram1900_run0.bind (run row17503Orientation.signs 8 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a1938143814081425182a06480a25053a851a8)) = box17503_12_gram1900_run8 := by decide +kernel

private def box17503_12_gram1900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1900_run8.bind (run row17503Orientation.signs 8 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a19381))).map Grid.toRows)
private def box17503_12_gram1900_run16 : Option (Grid 11) := box17503_12_gram1900_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1900_run16_eq : (box17503_12_gram1900_run8.bind (run row17503Orientation.signs 8 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a19381)) = box17503_12_gram1900_run16 := by decide +kernel

private def box17503_12_gram1900_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1900_run16.bind (run row17503Orientation.signs 8 0x8094906260524052504292a121a0a2404296))).map Grid.toRows)
private def box17503_12_gram1900_run24 : Option (Grid 11) := box17503_12_gram1900_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1900_run24_eq : (box17503_12_gram1900_run16.bind (run row17503Orientation.signs 8 0x8094906260524052504292a121a0a2404296)) = box17503_12_gram1900_run24 := by decide +kernel

private def box17503_12_gram1900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1900_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram1900_run32 : Option (Grid 11) := box17503_12_gram1900_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1900_run32_eq : (box17503_12_gram1900_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram1900_run32 := by decide +kernel

private theorem box17503_12_gram1900_run : box17503_12_gram1899_left.bind (run row17503Orientation.signs 33 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a1938143814081425182a06480a25053a851a850a8918484a1a981a381a08140818031) = box17503_12_gram1900_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a1938143814081425182a06480a25053a851a850a8918484a1a981a381a08140818031 box17503_12_gram1900_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a1938143814081425182a06480a25053a851a8 box17503_12_gram1900_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a19381 box17503_12_gram1900_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094906260524052504292a121a0a2404296 box17503_12_gram1900_run24_eq (box17503_12_gram1900_run32_eq))))

def box17503_12_gram1900 : Tree 11 := .close 33 0x8094906260524052504292a121a0a2404296a285928591a46084a943954354a1938143814081425182a06480a25053a851a850a8918484a1a981a381a08140818031
private theorem box17503_12_gram1900_checked : box17503_12_gram1900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1899_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1900_run (by decide +kernel)

private def box17503_12_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1899_right.bind (run row17503Orientation.signs 8 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a891a851a850a886a791a454a3a94387a184a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_12_gram1901_run0 : Option (Grid 11) := box17503_12_gram1901_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1901_run0_eq : (box17503_12_gram1899_right.bind (run row17503Orientation.signs 8 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a891a851a850a886a791a454a3a94387a184a1a981a38193814381a08140818031)) = box17503_12_gram1901_run0 := by decide +kernel

private def box17503_12_gram1901_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1901_run0.bind (run row17503Orientation.signs 8 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a891a851a850a886a791a454a3a94387a1))).map Grid.toRows)
private def box17503_12_gram1901_run8 : Option (Grid 11) := box17503_12_gram1901_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1901_run8_eq : (box17503_12_gram1901_run0.bind (run row17503Orientation.signs 8 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a891a851a850a886a791a454a3a94387a1)) = box17503_12_gram1901_run8 := by decide +kernel

private def box17503_12_gram1901_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1901_run8.bind (run row17503Orientation.signs 8 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a8))).map Grid.toRows)
private def box17503_12_gram1901_run16 : Option (Grid 11) := box17503_12_gram1901_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1901_run16_eq : (box17503_12_gram1901_run8.bind (run row17503Orientation.signs 8 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a8)) = box17503_12_gram1901_run16 := by decide +kernel

private def box17503_12_gram1901_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1901_run16.bind (run row17503Orientation.signs 8 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a94393814381))).map Grid.toRows)
private def box17503_12_gram1901_run24 : Option (Grid 11) := box17503_12_gram1901_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1901_run24_eq : (box17503_12_gram1901_run16.bind (run row17503Orientation.signs 8 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a94393814381)) = box17503_12_gram1901_run24 := by decide +kernel

private def box17503_12_gram1901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1901_run24.bind (run row17503Orientation.signs 8 0x2096609492a390626052908192313240652093a84296))).map Grid.toRows)
private def box17503_12_gram1901_run32 : Option (Grid 11) := box17503_12_gram1901_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1901_run32_eq : (box17503_12_gram1901_run24.bind (run row17503Orientation.signs 8 0x2096609492a390626052908192313240652093a84296)) = box17503_12_gram1901_run32 := by decide +kernel

private def box17503_12_gram1901_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1901_run32.bind (run row17503Orientation.signs 3 0x2096609492a3))).map Grid.toRows)
private def box17503_12_gram1901_run40 : Option (Grid 11) := box17503_12_gram1901_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1901_run40_eq : (box17503_12_gram1901_run32.bind (run row17503Orientation.signs 3 0x2096609492a3)) = box17503_12_gram1901_run40 := by decide +kernel

private theorem box17503_12_gram1901_run : box17503_12_gram1899_right.bind (run row17503Orientation.signs 43 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a891a851a850a886a791a454a3a94387a184a1a981a38193814381a08140818031) = box17503_12_gram1901_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a891a851a850a886a791a454a3a94387a184a1a981a38193814381a08140818031 box17503_12_gram1901_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a891a851a850a886a791a454a3a94387a1 box17503_12_gram1901_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a8 box17503_12_gram1901_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a94393814381 box17503_12_gram1901_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x2096609492a390626052908192313240652093a84296 box17503_12_gram1901_run32_eq (box17503_12_gram1901_run40_eq)))))

def box17503_12_gram1901 : Tree 11 := .close 43 0x2096609492a390626052908192313240652093a84296a285928591a4608495a3a9439381438140814251903182a06480a250215053a891a851a850a886a791a454a3a94387a184a1a981a38193814381a08140818031
private theorem box17503_12_gram1901_checked : box17503_12_gram1901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1899_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1901_run (by decide +kernel)

def box17503_12_gram1899 : Tree 11 := .split 7 0x9031605291a850a886a784a1a081 1 8 (115346340908974) box17503_12_gram1900 box17503_12_gram1901
private theorem box17503_12_gram1899_checked : box17503_12_gram1899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1895_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1899_run box17503_12_gram1899_left_eq box17503_12_gram1899_right_eq box17503_12_gram1900_checked box17503_12_gram1901_checked

def box17503_12_gram1895 : Tree 11 := .split 6 0x938191a451a454a151a4a031 8 10 (-87961694398549) box17503_12_gram1896 box17503_12_gram1899
private theorem box17503_12_gram1895_checked : box17503_12_gram1895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1894_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1895_run box17503_12_gram1895_left_eq box17503_12_gram1895_right_eq box17503_12_gram1896_checked box17503_12_gram1899_checked

private def box17503_12_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1894_right.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a98193814381a37182a091a850a886a791a4718387a184a140a1a981a271a041a031))).map Grid.toRows)
private def box17503_12_gram1902_run0 : Option (Grid 11) := box17503_12_gram1902_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1902_run0_eq : (box17503_12_gram1894_right.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a98193814381a37182a091a850a886a791a4718387a184a140a1a981a271a041a031)) = box17503_12_gram1902_run0 := by decide +kernel

private def box17503_12_gram1902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1902_run0.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a98193814381a37182a091a850a886a791a4))).map Grid.toRows)
private def box17503_12_gram1902_run8 : Option (Grid 11) := box17503_12_gram1902_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1902_run8_eq : (box17503_12_gram1902_run0.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a98193814381a37182a091a850a886a791a4)) = box17503_12_gram1902_run8 := by decide +kernel

private def box17503_12_gram1902_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1902_run8.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a981))).map Grid.toRows)
private def box17503_12_gram1902_run16 : Option (Grid 11) := box17503_12_gram1902_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1902_run16_eq : (box17503_12_gram1902_run8.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a981)) = box17503_12_gram1902_run16 := by decide +kernel

private def box17503_12_gram1902_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1902_run16.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a9439381))).map Grid.toRows)
private def box17503_12_gram1902_run24 : Option (Grid 11) := box17503_12_gram1902_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1902_run24_eq : (box17503_12_gram1902_run16.bind (run row17503Orientation.signs 8 0xa085504242a04296928595a354a3a9439381)) = box17503_12_gram1902_run24 := by decide +kernel

private def box17503_12_gram1902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1902_run24.bind (run row17503Orientation.signs 1 0xa085))).map Grid.toRows)
private def box17503_12_gram1902_run32 : Option (Grid 11) := box17503_12_gram1902_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1902_run32_eq : (box17503_12_gram1902_run24.bind (run row17503Orientation.signs 1 0xa085)) = box17503_12_gram1902_run32 := by decide +kernel

private theorem box17503_12_gram1902_run : box17503_12_gram1894_right.bind (run row17503Orientation.signs 33 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a98193814381a37182a091a850a886a791a4718387a184a140a1a981a271a041a031) = box17503_12_gram1902_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a98193814381a37182a091a850a886a791a4718387a184a140a1a981a271a041a031 box17503_12_gram1902_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a98193814381a37182a091a850a886a791a4 box17503_12_gram1902_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a981 box17503_12_gram1902_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa085504242a04296928595a354a3a9439381 box17503_12_gram1902_run24_eq (box17503_12_gram1902_run32_eq))))

def box17503_12_gram1902 : Tree 11 := .close 33 0xa085504242a04296928595a354a3a943938182a0648053a8a28591a4a9436052a98193814381a37182a091a850a886a791a4718387a184a140a1a981a271a041a031
private theorem box17503_12_gram1902_checked : box17503_12_gram1902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1894_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1902_run (by decide +kernel)

def box17503_12_gram1894 : Tree 11 := .split 1 0x8031 1 10 (187378836967208) box17503_12_gram1895 box17503_12_gram1902
private theorem box17503_12_gram1894_checked : box17503_12_gram1894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1893_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1894_run box17503_12_gram1894_left_eq box17503_12_gram1894_right_eq box17503_12_gram1895_checked box17503_12_gram1902_checked

private def box17503_12_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1893_right.bind (run row17503Orientation.signs 8 0x6194648091a460528491a94150a85043519891a495a354a354a193814381a371a94191a8519886a791a451a4718387a184a140a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram1903_run0 : Option (Grid 11) := box17503_12_gram1903_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1903_run0_eq : (box17503_12_gram1893_right.bind (run row17503Orientation.signs 8 0x6194648091a460528491a94150a85043519891a495a354a354a193814381a371a94191a8519886a791a451a4718387a184a140a1a981a0818031)) = box17503_12_gram1903_run0 := by decide +kernel

private def box17503_12_gram1903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1903_run0.bind (run row17503Orientation.signs 8 0x6194648091a460528491a94150a85043519891a495a354a354a193814381a371a94191a8519886a791a4))).map Grid.toRows)
private def box17503_12_gram1903_run8 : Option (Grid 11) := box17503_12_gram1903_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1903_run8_eq : (box17503_12_gram1903_run0.bind (run row17503Orientation.signs 8 0x6194648091a460528491a94150a85043519891a495a354a354a193814381a371a94191a8519886a791a4)) = box17503_12_gram1903_run8 := by decide +kernel

private def box17503_12_gram1903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1903_run8.bind (run row17503Orientation.signs 8 0x6194648091a460528491a94150a85043519891a495a354a354a1))).map Grid.toRows)
private def box17503_12_gram1903_run16 : Option (Grid 11) := box17503_12_gram1903_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1903_run16_eq : (box17503_12_gram1903_run8.bind (run row17503Orientation.signs 8 0x6194648091a460528491a94150a85043519891a495a354a354a1)) = box17503_12_gram1903_run16 := by decide +kernel

private def box17503_12_gram1903_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1903_run16.bind (run row17503Orientation.signs 5 0x6194648091a460528491))).map Grid.toRows)
private def box17503_12_gram1903_run24 : Option (Grid 11) := box17503_12_gram1903_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1903_run24_eq : (box17503_12_gram1903_run16.bind (run row17503Orientation.signs 5 0x6194648091a460528491)) = box17503_12_gram1903_run24 := by decide +kernel

private theorem box17503_12_gram1903_run : box17503_12_gram1893_right.bind (run row17503Orientation.signs 29 0x6194648091a460528491a94150a85043519891a495a354a354a193814381a371a94191a8519886a791a451a4718387a184a140a1a981a0818031) = box17503_12_gram1903_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x6194648091a460528491a94150a85043519891a495a354a354a193814381a371a94191a8519886a791a451a4718387a184a140a1a981a0818031 box17503_12_gram1903_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x6194648091a460528491a94150a85043519891a495a354a354a193814381a371a94191a8519886a791a4 box17503_12_gram1903_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x6194648091a460528491a94150a85043519891a495a354a354a1 box17503_12_gram1903_run16_eq (box17503_12_gram1903_run24_eq)))

private def box17503_12_gram1903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1903_run24 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram1903_left : Option (Grid 11) := box17503_12_gram1903_leftRows.map Grid.ofRows
private theorem box17503_12_gram1903_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1903_run24 0 0 1 10 (187378836967208) false = box17503_12_gram1903_left := by decide +kernel

private def box17503_12_gram1903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1903_run24 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram1903_right : Option (Grid 11) := box17503_12_gram1903_rightRows.map Grid.ofRows
private theorem box17503_12_gram1903_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1903_run24 0 0 1 10 (187378836967208) true = box17503_12_gram1903_right := by decide +kernel

private def box17503_12_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1903_left.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a94393814381867191a4619460528491a941648053a850a891a484a140a1a371a941a031))).map Grid.toRows)
private def box17503_12_gram1904_run0 : Option (Grid 11) := box17503_12_gram1904_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1904_run0_eq : (box17503_12_gram1903_left.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a94393814381867191a4619460528491a941648053a850a891a484a140a1a371a941a031)) = box17503_12_gram1904_run0 := by decide +kernel

private def box17503_12_gram1904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1904_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a94393814381867191a4619460528491a9416480))).map Grid.toRows)
private def box17503_12_gram1904_run8 : Option (Grid 11) := box17503_12_gram1904_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1904_run8_eq : (box17503_12_gram1904_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a94393814381867191a4619460528491a9416480)) = box17503_12_gram1904_run8 := by decide +kernel

private def box17503_12_gram1904_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1904_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a9439381))).map Grid.toRows)
private def box17503_12_gram1904_run16 : Option (Grid 11) := box17503_12_gram1904_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1904_run16_eq : (box17503_12_gram1904_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a9439381)) = box17503_12_gram1904_run16 := by decide +kernel

private def box17503_12_gram1904_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1904_run16.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4))).map Grid.toRows)
private def box17503_12_gram1904_run24 : Option (Grid 11) := box17503_12_gram1904_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1904_run24_eq : (box17503_12_gram1904_run16.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4)) = box17503_12_gram1904_run24 := by decide +kernel

private def box17503_12_gram1904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1904_run24.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a2533240))).map Grid.toRows)
private def box17503_12_gram1904_run32 : Option (Grid 11) := box17503_12_gram1904_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1904_run32_eq : (box17503_12_gram1904_run24.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a342a3a2533240)) = box17503_12_gram1904_run32 := by decide +kernel

private theorem box17503_12_gram1904_run : box17503_12_gram1903_left.bind (run row17503Orientation.signs 40 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a94393814381867191a4619460528491a941648053a850a891a484a140a1a371a941a031) = box17503_12_gram1904_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a94393814381867191a4619460528491a941648053a850a891a484a140a1a371a941a031 box17503_12_gram1904_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a94393814381867191a4619460528491a9416480 box17503_12_gram1904_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a9439381 box17503_12_gram1904_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4 box17503_12_gram1904_run24_eq (box17503_12_gram1904_run32_eq))))

def box17503_12_gram1904 : Tree 11 := .close 40 0x312032a9a28521a482a342a3a2533240429692433240429692714251648091a4a9439781938191a451a454a3a94393814381867191a4619460528491a941648053a850a891a484a140a1a371a941a031
private theorem box17503_12_gram1904_checked : box17503_12_gram1904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1903_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1904_run (by decide +kernel)

private def box17503_12_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1903_right.bind (run row17503Orientation.signs 8 0x906260529081927197617261725190316180215091a850a886a7618791a451a4608484a397838673657387a175a184a140a1a981a081a3716371a031))).map Grid.toRows)
private def box17503_12_gram1905_run0 : Option (Grid 11) := box17503_12_gram1905_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1905_run0_eq : (box17503_12_gram1903_right.bind (run row17503Orientation.signs 8 0x906260529081927197617261725190316180215091a850a886a7618791a451a4608484a397838673657387a175a184a140a1a981a081a3716371a031)) = box17503_12_gram1905_run0 := by decide +kernel

private def box17503_12_gram1905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1905_run0.bind (run row17503Orientation.signs 8 0x906260529081927197617261725190316180215091a850a886a7618791a451a4608484a397838673657387a1))).map Grid.toRows)
private def box17503_12_gram1905_run8 : Option (Grid 11) := box17503_12_gram1905_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1905_run8_eq : (box17503_12_gram1905_run0.bind (run row17503Orientation.signs 8 0x906260529081927197617261725190316180215091a850a886a7618791a451a4608484a397838673657387a1)) = box17503_12_gram1905_run8 := by decide +kernel

private def box17503_12_gram1905_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1905_run8.bind (run row17503Orientation.signs 8 0x906260529081927197617261725190316180215091a850a886a76187))).map Grid.toRows)
private def box17503_12_gram1905_run16 : Option (Grid 11) := box17503_12_gram1905_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1905_run16_eq : (box17503_12_gram1905_run8.bind (run row17503Orientation.signs 8 0x906260529081927197617261725190316180215091a850a886a76187)) = box17503_12_gram1905_run16 := by decide +kernel

private def box17503_12_gram1905_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1905_run16.bind (run row17503Orientation.signs 6 0x906260529081927197617261))).map Grid.toRows)
private def box17503_12_gram1905_run24 : Option (Grid 11) := box17503_12_gram1905_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1905_run24_eq : (box17503_12_gram1905_run16.bind (run row17503Orientation.signs 6 0x906260529081927197617261)) = box17503_12_gram1905_run24 := by decide +kernel

private theorem box17503_12_gram1905_run : box17503_12_gram1903_right.bind (run row17503Orientation.signs 30 0x906260529081927197617261725190316180215091a850a886a7618791a451a4608484a397838673657387a175a184a140a1a981a081a3716371a031) = box17503_12_gram1905_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x906260529081927197617261725190316180215091a850a886a7618791a451a4608484a397838673657387a175a184a140a1a981a081a3716371a031 box17503_12_gram1905_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x906260529081927197617261725190316180215091a850a886a7618791a451a4608484a397838673657387a1 box17503_12_gram1905_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x906260529081927197617261725190316180215091a850a886a76187 box17503_12_gram1905_run16_eq (box17503_12_gram1905_run24_eq)))

def box17503_12_gram1905 : Tree 11 := .close 30 0x906260529081927197617261725190316180215091a850a886a7618791a451a4608484a397838673657387a175a184a140a1a981a081a3716371a031
private theorem box17503_12_gram1905_checked : box17503_12_gram1905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1903_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1905_run (by decide +kernel)

def box17503_12_gram1903 : Tree 11 := .split 29 0x6194648091a460528491a94150a85043519891a495a354a354a193814381a371a94191a8519886a791a451a4718387a184a140a1a981a0818031 1 10 (187378836967208) box17503_12_gram1904 box17503_12_gram1905
private theorem box17503_12_gram1903_checked : box17503_12_gram1903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1893_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1903_run box17503_12_gram1903_left_eq box17503_12_gram1903_right_eq box17503_12_gram1904_checked box17503_12_gram1905_checked

def box17503_12_gram1893 : Tree 11 := .split 3 0x53a8a37187a1 1 8 (127412003606019) box17503_12_gram1894 box17503_12_gram1903
theorem box17503_12_gram1893_checked : box17503_12_gram1893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1892_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1893_run box17503_12_gram1893_left_eq box17503_12_gram1893_right_eq box17503_12_gram1894_checked box17503_12_gram1903_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
