module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

/-! # Gram checks for row 30498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram24_left.bind (run row30498Orientation.signs 11 0xa38232a0a38232a0a382a07232a070a2a382a082a072))).map Grid.toRows)
private def box30498_10_gram25_run0 : Option (Grid 12) := box30498_10_gram25_run0Rows.map Grid.ofRows
private theorem box30498_10_gram25_run0_eq : (box30498_10_gram24_left.bind (run row30498Orientation.signs 11 0xa38232a0a38232a0a382a07232a070a2a382a082a072)) = box30498_10_gram25_run0 := by decide +kernel

private theorem box30498_10_gram25_run : box30498_10_gram24_left.bind (run row30498Orientation.signs 11 0xa38232a0a38232a0a382a07232a070a2a382a082a072) = box30498_10_gram25_run0 :=
  box30498_10_gram25_run0_eq

private def box30498_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram25_run0 0 0 5 10 (80078080064923) false).map Grid.toRows)
private def box30498_10_gram25_left : Option (Grid 12) := box30498_10_gram25_leftRows.map Grid.ofRows
private theorem box30498_10_gram25_left_eq : splitChild? row30498Orientation.signs box30498_10_gram25_run0 0 0 5 10 (80078080064923) false = box30498_10_gram25_left := by decide +kernel

private def box30498_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram25_run0 0 0 5 10 (80078080064923) true).map Grid.toRows)
private def box30498_10_gram25_right : Option (Grid 12) := box30498_10_gram25_rightRows.map Grid.ofRows
private theorem box30498_10_gram25_right_eq : splitChild? row30498Orientation.signs box30498_10_gram25_run0 0 0 5 10 (80078080064923) true = box30498_10_gram25_right := by decide +kernel

private def box30498_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram25_left.bind (run row30498Orientation.signs 6 0x65a0608282a050a8b7a5b2a5))).map Grid.toRows)
private def box30498_10_gram26_run0 : Option (Grid 12) := box30498_10_gram26_run0Rows.map Grid.ofRows
private theorem box30498_10_gram26_run0_eq : (box30498_10_gram25_left.bind (run row30498Orientation.signs 6 0x65a0608282a050a8b7a5b2a5)) = box30498_10_gram26_run0 := by decide +kernel

private theorem box30498_10_gram26_run : box30498_10_gram25_left.bind (run row30498Orientation.signs 6 0x65a0608282a050a8b7a5b2a5) = box30498_10_gram26_run0 :=
  box30498_10_gram26_run0_eq

private def box30498_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram26_run0 0 0 2 10 (-103645249932293) false).map Grid.toRows)
private def box30498_10_gram26_left : Option (Grid 12) := box30498_10_gram26_leftRows.map Grid.ofRows
private theorem box30498_10_gram26_left_eq : splitChild? row30498Orientation.signs box30498_10_gram26_run0 0 0 2 10 (-103645249932293) false = box30498_10_gram26_left := by decide +kernel

private def box30498_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram26_run0 0 0 2 10 (-103645249932293) true).map Grid.toRows)
private def box30498_10_gram26_right : Option (Grid 12) := box30498_10_gram26_rightRows.map Grid.ofRows
private theorem box30498_10_gram26_right_eq : splitChild? row30498Orientation.signs box30498_10_gram26_run0 0 0 2 10 (-103645249932293) true = box30498_10_gram26_right := by decide +kernel

private def box30498_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram26_left.bind (run row30498Orientation.signs 14 0x703232a032a7a073a382a03232a0a32032a7a38232a0a382a07232a0))).map Grid.toRows)
private def box30498_10_gram27_run0 : Option (Grid 12) := box30498_10_gram27_run0Rows.map Grid.ofRows
private theorem box30498_10_gram27_run0_eq : (box30498_10_gram26_left.bind (run row30498Orientation.signs 14 0x703232a032a7a073a382a03232a0a32032a7a38232a0a382a07232a0)) = box30498_10_gram27_run0 := by decide +kernel

private theorem box30498_10_gram27_run : box30498_10_gram26_left.bind (run row30498Orientation.signs 14 0x703232a032a7a073a382a03232a0a32032a7a38232a0a382a07232a0) = box30498_10_gram27_run0 :=
  box30498_10_gram27_run0_eq

def box30498_10_gram27 : Tree 12 := .close 14 0x703232a032a7a073a382a03232a0a32032a7a38232a0a382a07232a0
private theorem box30498_10_gram27_checked : box30498_10_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram27_run (by decide +kernel)

private def box30498_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram26_right.bind (run row30498Orientation.signs 32 0x549774a55471549774a55471549774a55471549774a55471549774a55471549774a55471549774a5a19454715497a9759175712095b770a2a0826072b76287627562215050a882a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_10_gram28_run0 : Option (Grid 12) := box30498_10_gram28_run0Rows.map Grid.ofRows
private theorem box30498_10_gram28_run0_eq : (box30498_10_gram26_right.bind (run row30498Orientation.signs 32 0x549774a55471549774a55471549774a55471549774a55471549774a55471549774a55471549774a5a19454715497a9759175712095b770a2a0826072b76287627562215050a882a5b26576a265a250a2a072)) = box30498_10_gram28_run0 := by decide +kernel

private def box30498_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram28_run0.bind (run row30498Orientation.signs 9 0x549774a55471549774a55471549774a55471))).map Grid.toRows)
private def box30498_10_gram28_run32 : Option (Grid 12) := box30498_10_gram28_run32Rows.map Grid.ofRows
private theorem box30498_10_gram28_run32_eq : (box30498_10_gram28_run0.bind (run row30498Orientation.signs 9 0x549774a55471549774a55471549774a55471)) = box30498_10_gram28_run32 := by decide +kernel

private theorem box30498_10_gram28_run : box30498_10_gram26_right.bind (run row30498Orientation.signs 41 0x549774a55471549774a55471549774a55471549774a55471549774a55471549774a55471549774a5a19454715497a9759175712095b770a2a0826072b76287627562215050a882a5b26576a265a250a2a072) = box30498_10_gram28_run32 :=
  run_from_eq row30498Orientation.signs 32 9 0x549774a55471549774a55471549774a55471549774a55471549774a55471549774a55471549774a5a19454715497a9759175712095b770a2a0826072b76287627562215050a882a5b26576a265a250a2a072 box30498_10_gram28_run0_eq (box30498_10_gram28_run32_eq)

private def box30498_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram28_run32 0 0 5 10 (70799353198144) false).map Grid.toRows)
private def box30498_10_gram28_left : Option (Grid 12) := box30498_10_gram28_leftRows.map Grid.ofRows
private theorem box30498_10_gram28_left_eq : splitChild? row30498Orientation.signs box30498_10_gram28_run32 0 0 5 10 (70799353198144) false = box30498_10_gram28_left := by decide +kernel

private def box30498_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram28_run32 0 0 5 10 (70799353198144) true).map Grid.toRows)
private def box30498_10_gram28_right : Option (Grid 12) := box30498_10_gram28_rightRows.map Grid.ofRows
private theorem box30498_10_gram28_right_eq : splitChild? row30498Orientation.signs box30498_10_gram28_run32 0 0 5 10 (70799353198144) true = box30498_10_gram28_right := by decide +kernel

private def box30498_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram28_left.bind (run row30498Orientation.signs 17 0x50a440515041549740a674a56475608275625471405195b754b7b49774a5b76565a2))).map Grid.toRows)
private def box30498_10_gram29_run0 : Option (Grid 12) := box30498_10_gram29_run0Rows.map Grid.ofRows
private theorem box30498_10_gram29_run0_eq : (box30498_10_gram28_left.bind (run row30498Orientation.signs 17 0x50a440515041549740a674a56475608275625471405195b754b7b49774a5b76565a2)) = box30498_10_gram29_run0 := by decide +kernel

private theorem box30498_10_gram29_run : box30498_10_gram28_left.bind (run row30498Orientation.signs 17 0x50a440515041549740a674a56475608275625471405195b754b7b49774a5b76565a2) = box30498_10_gram29_run0 :=
  box30498_10_gram29_run0_eq

def box30498_10_gram29 : Tree 12 := .close 17 0x50a440515041549740a674a56475608275625471405195b754b7b49774a5b76565a2
private theorem box30498_10_gram29_checked : box30498_10_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram29_run (by decide +kernel)

private def box30498_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram28_right.bind (run row30498Orientation.signs 32 0x60b5b0a450a4547140515041ba607120b0a9b497549740a6218674a581a571a56475a17561759075a1b461a4a194a9545471405186a0712095b7b497549774a571a5a975b4756475b175a1759175807370a2a0826082ba62b7627562b0525471215050a895b75497b7a587a574a5b2a582a571a5a175b765b26565a250a25471))).map Grid.toRows)
private def box30498_10_gram30_run0 : Option (Grid 12) := box30498_10_gram30_run0Rows.map Grid.ofRows
private theorem box30498_10_gram30_run0_eq : (box30498_10_gram28_right.bind (run row30498Orientation.signs 32 0x60b5b0a450a4547140515041ba607120b0a9b497549740a6218674a581a571a56475a17561759075a1b461a4a194a9545471405186a0712095b7b497549774a571a5a975b4756475b175a1759175807370a2a0826082ba62b7627562b0525471215050a895b75497b7a587a574a5b2a582a571a5a175b765b26565a250a25471)) = box30498_10_gram30_run0 := by decide +kernel

private def box30498_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram30_run0.bind (run row30498Orientation.signs 32 0x60b5b0a450a4547140515041ba607120b0a9b497549740a6218674a581a571a56475a17561759075a1b461a4a194a9545471405186a0712095b7b497549774a5))).map Grid.toRows)
private def box30498_10_gram30_run32 : Option (Grid 12) := box30498_10_gram30_run32Rows.map Grid.ofRows
private theorem box30498_10_gram30_run32_eq : (box30498_10_gram30_run0.bind (run row30498Orientation.signs 32 0x60b5b0a450a4547140515041ba607120b0a9b497549740a6218674a581a571a56475a17561759075a1b461a4a194a9545471405186a0712095b7b497549774a5)) = box30498_10_gram30_run32 := by decide +kernel

private theorem box30498_10_gram30_run : box30498_10_gram28_right.bind (run row30498Orientation.signs 64 0x60b5b0a450a4547140515041ba607120b0a9b497549740a6218674a581a571a56475a17561759075a1b461a4a194a9545471405186a0712095b7b497549774a571a5a975b4756475b175a1759175807370a2a0826082ba62b7627562b0525471215050a895b75497b7a587a574a5b2a582a571a5a175b765b26565a250a25471) = box30498_10_gram30_run32 :=
  run_from_eq row30498Orientation.signs 32 32 0x60b5b0a450a4547140515041ba607120b0a9b497549740a6218674a581a571a56475a17561759075a1b461a4a194a9545471405186a0712095b7b497549774a571a5a975b4756475b175a1759175807370a2a0826082ba62b7627562b0525471215050a895b75497b7a587a574a5b2a582a571a5a175b765b26565a250a25471 box30498_10_gram30_run0_eq (box30498_10_gram30_run32_eq)

def box30498_10_gram30 : Tree 12 := .close 64 0x60b5b0a450a4547140515041ba607120b0a9b497549740a6218674a581a571a56475a17561759075a1b461a4a194a9545471405186a0712095b7b497549774a571a5a975b4756475b175a1759175807370a2a0826082ba62b7627562b0525471215050a895b75497b7a587a574a5b2a582a571a5a175b765b26565a250a25471
private theorem box30498_10_gram30_checked : box30498_10_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram30_run (by decide +kernel)

def box30498_10_gram28 : Tree 12 := .split 41 0x549774a55471549774a55471549774a55471549774a55471549774a55471549774a55471549774a5a19454715497a9759175712095b770a2a0826072b76287627562215050a882a5b26576a265a250a2a072 5 10 (70799353198144) box30498_10_gram29 box30498_10_gram30
private theorem box30498_10_gram28_checked : box30498_10_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram28_run box30498_10_gram28_left_eq box30498_10_gram28_right_eq box30498_10_gram29_checked box30498_10_gram30_checked

def box30498_10_gram26 : Tree 12 := .split 6 0x65a0608282a050a8b7a5b2a5 2 10 (-103645249932293) box30498_10_gram27 box30498_10_gram28
private theorem box30498_10_gram26_checked : box30498_10_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram26_run box30498_10_gram26_left_eq box30498_10_gram26_right_eq box30498_10_gram27_checked box30498_10_gram28_checked

private def box30498_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram25_right.bind (run row30498Orientation.signs 2 0xb7a5b2a5))).map Grid.toRows)
private def box30498_10_gram31_run0 : Option (Grid 12) := box30498_10_gram31_run0Rows.map Grid.ofRows
private theorem box30498_10_gram31_run0_eq : (box30498_10_gram25_right.bind (run row30498Orientation.signs 2 0xb7a5b2a5)) = box30498_10_gram31_run0 := by decide +kernel

private theorem box30498_10_gram31_run : box30498_10_gram25_right.bind (run row30498Orientation.signs 2 0xb7a5b2a5) = box30498_10_gram31_run0 :=
  box30498_10_gram31_run0_eq

private def box30498_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram31_run0 0 0 2 10 (-103645249932293) false).map Grid.toRows)
private def box30498_10_gram31_left : Option (Grid 12) := box30498_10_gram31_leftRows.map Grid.ofRows
private theorem box30498_10_gram31_left_eq : splitChild? row30498Orientation.signs box30498_10_gram31_run0 0 0 2 10 (-103645249932293) false = box30498_10_gram31_left := by decide +kernel

private def box30498_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram31_run0 0 0 2 10 (-103645249932293) true).map Grid.toRows)
private def box30498_10_gram31_right : Option (Grid 12) := box30498_10_gram31_rightRows.map Grid.ofRows
private theorem box30498_10_gram31_right_eq : splitChild? row30498Orientation.signs box30498_10_gram31_run0 0 0 2 10 (-103645249932293) true = box30498_10_gram31_right := by decide +kernel

private def box30498_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram31_left.bind (run row30498Orientation.signs 32 0x53a953a895b7a9b597b5b79595a4a954a95354a2a3827532547171b032a0ba607520a320712053a850a895b732a742a664a38063a3826382608263726072b762b052703282a032a02150a32050a832a7b2a6b2a576a250a2a382a082a07282a032a0))).map Grid.toRows)
private def box30498_10_gram32_run0 : Option (Grid 12) := box30498_10_gram32_run0Rows.map Grid.ofRows
private theorem box30498_10_gram32_run0_eq : (box30498_10_gram31_left.bind (run row30498Orientation.signs 32 0x53a953a895b7a9b597b5b79595a4a954a95354a2a3827532547171b032a0ba607520a320712053a850a895b732a742a664a38063a3826382608263726072b762b052703282a032a02150a32050a832a7b2a6b2a576a250a2a382a082a07282a032a0)) = box30498_10_gram32_run0 := by decide +kernel

private def box30498_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram32_run0.bind (run row30498Orientation.signs 17 0x53a953a895b7a9b597b5b79595a4a954a95354a2a3827532547171b032a0ba607520))).map Grid.toRows)
private def box30498_10_gram32_run32 : Option (Grid 12) := box30498_10_gram32_run32Rows.map Grid.ofRows
private theorem box30498_10_gram32_run32_eq : (box30498_10_gram32_run0.bind (run row30498Orientation.signs 17 0x53a953a895b7a9b597b5b79595a4a954a95354a2a3827532547171b032a0ba607520)) = box30498_10_gram32_run32 := by decide +kernel

private theorem box30498_10_gram32_run : box30498_10_gram31_left.bind (run row30498Orientation.signs 49 0x53a953a895b7a9b597b5b79595a4a954a95354a2a3827532547171b032a0ba607520a320712053a850a895b732a742a664a38063a3826382608263726072b762b052703282a032a02150a32050a832a7b2a6b2a576a250a2a382a082a07282a032a0) = box30498_10_gram32_run32 :=
  run_from_eq row30498Orientation.signs 32 17 0x53a953a895b7a9b597b5b79595a4a954a95354a2a3827532547171b032a0ba607520a320712053a850a895b732a742a664a38063a3826382608263726072b762b052703282a032a02150a32050a832a7b2a6b2a576a250a2a382a082a07282a032a0 box30498_10_gram32_run0_eq (box30498_10_gram32_run32_eq)

def box30498_10_gram32 : Tree 12 := .close 49 0x53a953a895b7a9b597b5b79595a4a954a95354a2a3827532547171b032a0ba607520a320712053a850a895b732a742a664a38063a3826382608263726072b762b052703282a032a02150a32050a832a7b2a6b2a576a250a2a382a082a07282a032a0
private theorem box30498_10_gram32_checked : box30498_10_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram32_run (by decide +kernel)

private def box30498_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram31_right.bind (run row30498Orientation.signs 12 0x32a76072b862b05286a082a050a876a280a270a250a2a072))).map Grid.toRows)
private def box30498_10_gram33_run0 : Option (Grid 12) := box30498_10_gram33_run0Rows.map Grid.ofRows
private theorem box30498_10_gram33_run0_eq : (box30498_10_gram31_right.bind (run row30498Orientation.signs 12 0x32a76072b862b05286a082a050a876a280a270a250a2a072)) = box30498_10_gram33_run0 := by decide +kernel

private theorem box30498_10_gram33_run : box30498_10_gram31_right.bind (run row30498Orientation.signs 12 0x32a76072b862b05286a082a050a876a280a270a250a2a072) = box30498_10_gram33_run0 :=
  box30498_10_gram33_run0_eq

private def box30498_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram33_run0 0 0 5 10 (89356806931702) false).map Grid.toRows)
private def box30498_10_gram33_left : Option (Grid 12) := box30498_10_gram33_leftRows.map Grid.ofRows
private theorem box30498_10_gram33_left_eq : splitChild? row30498Orientation.signs box30498_10_gram33_run0 0 0 5 10 (89356806931702) false = box30498_10_gram33_left := by decide +kernel

private def box30498_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram33_run0 0 0 5 10 (89356806931702) true).map Grid.toRows)
private def box30498_10_gram33_right : Option (Grid 12) := box30498_10_gram33_rightRows.map Grid.ofRows
private theorem box30498_10_gram33_right_eq : splitChild? row30498Orientation.signs box30498_10_gram33_run0 0 0 5 10 (89356806931702) true = box30498_10_gram33_right := by decide +kernel

private def box30498_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram33_left.bind (run row30498Orientation.signs 11 0x5471712070a2a0826082b7627562215050a865a265a0))).map Grid.toRows)
private def box30498_10_gram34_run0 : Option (Grid 12) := box30498_10_gram34_run0Rows.map Grid.ofRows
private theorem box30498_10_gram34_run0_eq : (box30498_10_gram33_left.bind (run row30498Orientation.signs 11 0x5471712070a2a0826082b7627562215050a865a265a0)) = box30498_10_gram34_run0 := by decide +kernel

private theorem box30498_10_gram34_run : box30498_10_gram33_left.bind (run row30498Orientation.signs 11 0x5471712070a2a0826082b7627562215050a865a265a0) = box30498_10_gram34_run0 :=
  box30498_10_gram34_run0_eq

private def box30498_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram34_run0 0 0 2 10 (-97985283427433) false).map Grid.toRows)
private def box30498_10_gram34_left : Option (Grid 12) := box30498_10_gram34_leftRows.map Grid.ofRows
private theorem box30498_10_gram34_left_eq : splitChild? row30498Orientation.signs box30498_10_gram34_run0 0 0 2 10 (-97985283427433) false = box30498_10_gram34_left := by decide +kernel

private def box30498_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram34_run0 0 0 2 10 (-97985283427433) true).map Grid.toRows)
private def box30498_10_gram34_right : Option (Grid 12) := box30498_10_gram34_rightRows.map Grid.ofRows
private theorem box30498_10_gram34_right_eq : splitChild? row30498Orientation.signs box30498_10_gram34_run0 0 0 2 10 (-97985283427433) true = box30498_10_gram34_right := by decide +kernel

private def box30498_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram34_left.bind (run row30498Orientation.signs 32 0x50a4405150415410549740a674a5647554a2a082608260727562547140517150712050a895b754b7b49742a682a56475b76576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_10_gram35_run0 : Option (Grid 12) := box30498_10_gram35_run0Rows.map Grid.ofRows
private theorem box30498_10_gram35_run0_eq : (box30498_10_gram34_left.bind (run row30498Orientation.signs 32 0x50a4405150415410549740a674a5647554a2a082608260727562547140517150712050a895b754b7b49742a682a56475b76576a275a265a270a250a2a082a072)) = box30498_10_gram35_run0 := by decide +kernel

private theorem box30498_10_gram35_run : box30498_10_gram34_left.bind (run row30498Orientation.signs 32 0x50a4405150415410549740a674a5647554a2a082608260727562547140517150712050a895b754b7b49742a682a56475b76576a275a265a270a250a2a082a072) = box30498_10_gram35_run0 :=
  box30498_10_gram35_run0_eq

def box30498_10_gram35 : Tree 12 := .close 32 0x50a4405150415410549740a674a5647554a2a082608260727562547140517150712050a895b754b7b49742a682a56475b76576a275a265a270a250a2a082a072
private theorem box30498_10_gram35_checked : box30498_10_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram35_run (by decide +kernel)

private def box30498_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram34_right.bind (run row30498Orientation.signs 28 0xa054405150415410549740a674a5a082608260727562547140515041712095b754b7b49740a682a56475b76576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_10_gram36_run0 : Option (Grid 12) := box30498_10_gram36_run0Rows.map Grid.ofRows
private theorem box30498_10_gram36_run0_eq : (box30498_10_gram34_right.bind (run row30498Orientation.signs 28 0xa054405150415410549740a674a5a082608260727562547140515041712095b754b7b49740a682a56475b76576a275a265a270a250a2a072)) = box30498_10_gram36_run0 := by decide +kernel

private theorem box30498_10_gram36_run : box30498_10_gram34_right.bind (run row30498Orientation.signs 28 0xa054405150415410549740a674a5a082608260727562547140515041712095b754b7b49740a682a56475b76576a275a265a270a250a2a072) = box30498_10_gram36_run0 :=
  box30498_10_gram36_run0_eq

def box30498_10_gram36 : Tree 12 := .close 28 0xa054405150415410549740a674a5a082608260727562547140515041712095b754b7b49740a682a56475b76576a275a265a270a250a2a072
private theorem box30498_10_gram36_checked : box30498_10_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram36_run (by decide +kernel)

def box30498_10_gram34 : Tree 12 := .split 11 0x5471712070a2a0826082b7627562215050a865a265a0 2 10 (-97985283427433) box30498_10_gram35 box30498_10_gram36
private theorem box30498_10_gram34_checked : box30498_10_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram34_run box30498_10_gram34_left_eq box30498_10_gram34_right_eq box30498_10_gram35_checked box30498_10_gram36_checked

private def box30498_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram33_right.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954a15470a2a382a0527542504184a064a042a032a0ba60a1507150215075206520541040a664a270a2b052a05260524051504140a642a5807387a284a264a254a2a0826082547171b042a687b582b5b8a542a5647570a2a082547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a5a97565a250a2))).map Grid.toRows)
private def box30498_10_gram37_run0 : Option (Grid 12) := box30498_10_gram37_run0Rows.map Grid.ofRows
private theorem box30498_10_gram37_run0_eq : (box30498_10_gram33_right.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954a15470a2a382a0527542504184a064a042a032a0ba60a1507150215075206520541040a664a270a2b052a05260524051504140a642a5807387a284a264a254a2a0826082547171b042a687b582b5b8a542a5647570a2a082547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a5a97565a250a2)) = box30498_10_gram37_run0 := by decide +kernel

private def box30498_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram37_run0.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954a15470a2a382a0527542504184a064a042a032a0ba60a1507150215075206520541040a664a270a2b052a05260524051504140a642a5807387a284a264a254a2))).map Grid.toRows)
private def box30498_10_gram37_run32 : Option (Grid 12) := box30498_10_gram37_run32Rows.map Grid.ofRows
private theorem box30498_10_gram37_run32_eq : (box30498_10_gram37_run0.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954a15470a2a382a0527542504184a064a042a032a0ba60a1507150215075206520541040a664a270a2b052a05260524051504140a642a5807387a284a264a254a2)) = box30498_10_gram37_run32 := by decide +kernel

private def box30498_10_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram37_run32.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954))).map Grid.toRows)
private def box30498_10_gram37_run64 : Option (Grid 12) := box30498_10_gram37_run64Rows.map Grid.ofRows
private theorem box30498_10_gram37_run64_eq : (box30498_10_gram37_run32.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954)) = box30498_10_gram37_run64 := by decide +kernel

private def box30498_10_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram37_run64.bind (run row30498Orientation.signs 13 0x41b991b7b497b19771b697b5b795b475b175917561a4b7949574))).map Grid.toRows)
private def box30498_10_gram37_run96 : Option (Grid 12) := box30498_10_gram37_run96Rows.map Grid.ofRows
private theorem box30498_10_gram37_run96_eq : (box30498_10_gram37_run64.bind (run row30498Orientation.signs 13 0x41b991b7b497b19771b697b5b795b475b175917561a4b7949574)) = box30498_10_gram37_run96 := by decide +kernel

private theorem box30498_10_gram37_run : box30498_10_gram33_right.bind (run row30498Orientation.signs 109 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954a15470a2a382a0527542504184a064a042a032a0ba60a1507150215075206520541040a664a270a2b052a05260524051504140a642a5807387a284a264a254a2a0826082547171b042a687b582b5b8a542a5647570a2a082547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a5a97565a250a2) = box30498_10_gram37_run96 :=
  run_from_eq row30498Orientation.signs 32 77 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954a15470a2a382a0527542504184a064a042a032a0ba60a1507150215075206520541040a664a270a2b052a05260524051504140a642a5807387a284a264a254a2a0826082547171b042a687b582b5b8a542a5647570a2a082547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a5a97565a250a2 box30498_10_gram37_run0_eq (run_from_eq row30498Orientation.signs 32 45 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954a15470a2a382a0527542504184a064a042a032a0ba60a1507150215075206520541040a664a270a2b052a05260524051504140a642a5807387a284a264a254a2 box30498_10_gram37_run32_eq (run_from_eq row30498Orientation.signs 32 13 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954 box30498_10_gram37_run64_eq (box30498_10_gram37_run96_eq)))

def box30498_10_gram37 : Tree 12 := .close 109 0x41b991b7b497b19771b697b5b795b475b175917561a4b79495749174a154715497837143984275425471b76164a042a0a15031407430712092ba43b995b7b3a792a740a687b592b582b5b8a587a584a5b485b175716561a4a954a15470a2a382a0527542504184a064a042a032a0ba60a1507150215075206520541040a664a270a2b052a05260524051504140a642a5807387a284a264a254a2a0826082547171b042a687b582b5b8a542a5647570a2a082547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a5a97565a250a2
private theorem box30498_10_gram37_checked : box30498_10_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram37_run (by decide +kernel)

def box30498_10_gram33 : Tree 12 := .split 12 0x32a76072b862b05286a082a050a876a280a270a250a2a072 5 10 (89356806931702) box30498_10_gram34 box30498_10_gram37
private theorem box30498_10_gram33_checked : box30498_10_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram33_run box30498_10_gram33_left_eq box30498_10_gram33_right_eq box30498_10_gram34_checked box30498_10_gram37_checked

def box30498_10_gram31 : Tree 12 := .split 2 0xb7a5b2a5 2 10 (-103645249932293) box30498_10_gram32 box30498_10_gram33
private theorem box30498_10_gram31_checked : box30498_10_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram31_run box30498_10_gram31_left_eq box30498_10_gram31_right_eq box30498_10_gram32_checked box30498_10_gram33_checked

def box30498_10_gram25 : Tree 12 := .split 11 0xa38232a0a38232a0a382a07232a070a2a382a082a072 5 10 (80078080064923) box30498_10_gram26 box30498_10_gram31
theorem box30498_10_gram25_checked : box30498_10_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram25_run box30498_10_gram25_left_eq box30498_10_gram25_right_eq box30498_10_gram26_checked box30498_10_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
