module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

/-! # Gram checks for row 30129 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram4_left.bind (run row30129Orientation.signs 1 0x4295))).map Grid.toRows)
private def box30129_14_gram5_run0 : Option (Grid 12) := box30129_14_gram5_run0Rows.map Grid.ofRows
private theorem box30129_14_gram5_run0_eq : (box30129_14_gram4_left.bind (run row30129Orientation.signs 1 0x4295)) = box30129_14_gram5_run0 := by decide +kernel

private theorem box30129_14_gram5_run : box30129_14_gram4_left.bind (run row30129Orientation.signs 1 0x4295) = box30129_14_gram5_run0 :=
  box30129_14_gram5_run0_eq

private def box30129_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram5_run0 0 0 2 8 (-175278183727877) false).map Grid.toRows)
private def box30129_14_gram5_left : Option (Grid 12) := box30129_14_gram5_leftRows.map Grid.ofRows
private theorem box30129_14_gram5_left_eq : splitChild? row30129Orientation.signs box30129_14_gram5_run0 0 0 2 8 (-175278183727877) false = box30129_14_gram5_left := by decide +kernel

private def box30129_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram5_run0 0 0 2 8 (-175278183727877) true).map Grid.toRows)
private def box30129_14_gram5_right : Option (Grid 12) := box30129_14_gram5_rightRows.map Grid.ofRows
private theorem box30129_14_gram5_right_eq : splitChild? row30129Orientation.signs box30129_14_gram5_run0 0 0 2 8 (-175278183727877) true = box30129_14_gram5_right := by decide +kernel

private def box30129_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram5_left.bind (run row30129Orientation.signs 15 0x5491b4859154549191545491915454919154549191545491915454919154))).map Grid.toRows)
private def box30129_14_gram6_run0 : Option (Grid 12) := box30129_14_gram6_run0Rows.map Grid.ofRows
private theorem box30129_14_gram6_run0_eq : (box30129_14_gram5_left.bind (run row30129Orientation.signs 15 0x5491b4859154549191545491915454919154549191545491915454919154)) = box30129_14_gram6_run0 := by decide +kernel

private theorem box30129_14_gram6_run : box30129_14_gram5_left.bind (run row30129Orientation.signs 15 0x5491b4859154549191545491915454919154549191545491915454919154) = box30129_14_gram6_run0 :=
  box30129_14_gram6_run0_eq

private def box30129_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram6_run0 0 0 5 8 (-112293668944570) false).map Grid.toRows)
private def box30129_14_gram6_left : Option (Grid 12) := box30129_14_gram6_leftRows.map Grid.ofRows
private theorem box30129_14_gram6_left_eq : splitChild? row30129Orientation.signs box30129_14_gram6_run0 0 0 5 8 (-112293668944570) false = box30129_14_gram6_left := by decide +kernel

private def box30129_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram6_run0 0 0 5 8 (-112293668944570) true).map Grid.toRows)
private def box30129_14_gram6_right : Option (Grid 12) := box30129_14_gram6_rightRows.map Grid.ofRows
private theorem box30129_14_gram6_right_eq : splitChild? row30129Orientation.signs box30129_14_gram6_run0 0 0 5 8 (-112293668944570) true = box30129_14_gram6_right := by decide +kernel

private def box30129_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram6_left.bind (run row30129Orientation.signs 32 0x86b161202185865260a185ba61ba21baa6b8a2b8a6b586b5a1b5ba85b2656054658286526152a052a0815081408185ba86b564b581b561b5ba85b19465828652805285ba64b8b5a8ba85b485a285b185))).map Grid.toRows)
private def box30129_14_gram7_run0 : Option (Grid 12) := box30129_14_gram7_run0Rows.map Grid.ofRows
private theorem box30129_14_gram7_run0_eq : (box30129_14_gram6_left.bind (run row30129Orientation.signs 32 0x86b161202185865260a185ba61ba21baa6b8a2b8a6b586b5a1b5ba85b2656054658286526152a052a0815081408185ba86b564b581b561b5ba85b19465828652805285ba64b8b5a8ba85b485a285b185)) = box30129_14_gram7_run0 := by decide +kernel

private def box30129_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram7_run0.bind (run row30129Orientation.signs 8 0x86b161202185865260a185ba61ba21ba))).map Grid.toRows)
private def box30129_14_gram7_run32 : Option (Grid 12) := box30129_14_gram7_run32Rows.map Grid.ofRows
private theorem box30129_14_gram7_run32_eq : (box30129_14_gram7_run0.bind (run row30129Orientation.signs 8 0x86b161202185865260a185ba61ba21ba)) = box30129_14_gram7_run32 := by decide +kernel

private theorem box30129_14_gram7_run : box30129_14_gram6_left.bind (run row30129Orientation.signs 40 0x86b161202185865260a185ba61ba21baa6b8a2b8a6b586b5a1b5ba85b2656054658286526152a052a0815081408185ba86b564b581b561b5ba85b19465828652805285ba64b8b5a8ba85b485a285b185) = box30129_14_gram7_run32 :=
  run_from_eq row30129Orientation.signs 32 8 0x86b161202185865260a185ba61ba21baa6b8a2b8a6b586b5a1b5ba85b2656054658286526152a052a0815081408185ba86b564b581b561b5ba85b19465828652805285ba64b8b5a8ba85b485a285b185 box30129_14_gram7_run0_eq (box30129_14_gram7_run32_eq)

def box30129_14_gram7 : Tree 12 := .close 40 0x86b161202185865260a185ba61ba21baa6b8a2b8a6b586b5a1b5ba85b2656054658286526152a052a0815081408185ba86b564b581b561b5ba85b19465828652805285ba64b8b5a8ba85b485a285b185
private theorem box30129_14_gram7_checked : box30129_14_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram7_run (by decide +kernel)

private def box30129_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram6_right.bind (run row30129Orientation.signs 1 0x64b8))).map Grid.toRows)
private def box30129_14_gram8_run0 : Option (Grid 12) := box30129_14_gram8_run0Rows.map Grid.ofRows
private theorem box30129_14_gram8_run0_eq : (box30129_14_gram6_right.bind (run row30129Orientation.signs 1 0x64b8)) = box30129_14_gram8_run0 := by decide +kernel

private theorem box30129_14_gram8_run : box30129_14_gram6_right.bind (run row30129Orientation.signs 1 0x64b8) = box30129_14_gram8_run0 :=
  box30129_14_gram8_run0_eq

private def box30129_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram8_run0 0 0 2 8 (-192303802735192) false).map Grid.toRows)
private def box30129_14_gram8_left : Option (Grid 12) := box30129_14_gram8_leftRows.map Grid.ofRows
private theorem box30129_14_gram8_left_eq : splitChild? row30129Orientation.signs box30129_14_gram8_run0 0 0 2 8 (-192303802735192) false = box30129_14_gram8_left := by decide +kernel

private def box30129_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram8_run0 0 0 2 8 (-192303802735192) true).map Grid.toRows)
private def box30129_14_gram8_right : Option (Grid 12) := box30129_14_gram8_rightRows.map Grid.ofRows
private theorem box30129_14_gram8_right_eq : splitChild? row30129Orientation.signs box30129_14_gram8_run0 0 0 2 8 (-192303802735192) true = box30129_14_gram8_right := by decide +kernel

private def box30129_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram8_left.bind (run row30129Orientation.signs 5 0x86526582865265828652))).map Grid.toRows)
private def box30129_14_gram9_run0 : Option (Grid 12) := box30129_14_gram9_run0Rows.map Grid.ofRows
private theorem box30129_14_gram9_run0_eq : (box30129_14_gram8_left.bind (run row30129Orientation.signs 5 0x86526582865265828652)) = box30129_14_gram9_run0 := by decide +kernel

private theorem box30129_14_gram9_run : box30129_14_gram8_left.bind (run row30129Orientation.signs 5 0x86526582865265828652) = box30129_14_gram9_run0 :=
  box30129_14_gram9_run0_eq

private def box30129_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram9_run0 0 0 5 8 (-99718656973712) false).map Grid.toRows)
private def box30129_14_gram9_left : Option (Grid 12) := box30129_14_gram9_leftRows.map Grid.ofRows
private theorem box30129_14_gram9_left_eq : splitChild? row30129Orientation.signs box30129_14_gram9_run0 0 0 5 8 (-99718656973712) false = box30129_14_gram9_left := by decide +kernel

private def box30129_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram9_run0 0 0 5 8 (-99718656973712) true).map Grid.toRows)
private def box30129_14_gram9_right : Option (Grid 12) := box30129_14_gram9_rightRows.map Grid.ofRows
private theorem box30129_14_gram9_right_eq : splitChild? row30129Orientation.signs box30129_14_gram9_run0 0 0 5 8 (-99718656973712) true = box30129_14_gram9_right := by decide +kernel

private def box30129_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram9_left.bind (run row30129Orientation.signs 5 0x856265b8b5a886b56582))).map Grid.toRows)
private def box30129_14_gram10_run0 : Option (Grid 12) := box30129_14_gram10_run0Rows.map Grid.ofRows
private theorem box30129_14_gram10_run0_eq : (box30129_14_gram9_left.bind (run row30129Orientation.signs 5 0x856265b8b5a886b56582)) = box30129_14_gram10_run0 := by decide +kernel

private theorem box30129_14_gram10_run : box30129_14_gram9_left.bind (run row30129Orientation.signs 5 0x856265b8b5a886b56582) = box30129_14_gram10_run0 :=
  box30129_14_gram10_run0_eq

def box30129_14_gram10 : Tree 12 := .close 5 0x856265b8b5a886b56582
private theorem box30129_14_gram10_checked : box30129_14_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram10_run (by decide +kernel)

private def box30129_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram9_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_14_gram11_run0 : Option (Grid 12) := box30129_14_gram11_run0Rows.map Grid.ofRows
private theorem box30129_14_gram11_run0_eq : (box30129_14_gram9_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_14_gram11_run0 := by decide +kernel

private theorem box30129_14_gram11_run : box30129_14_gram9_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_14_gram11_run0 :=
  box30129_14_gram11_run0_eq

def box30129_14_gram11 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_14_gram11_checked : box30129_14_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram11_run (by decide +kernel)

def box30129_14_gram9 : Tree 12 := .split 5 0x86526582865265828652 5 8 (-99718656973712) box30129_14_gram10 box30129_14_gram11
private theorem box30129_14_gram9_checked : box30129_14_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram9_run box30129_14_gram9_left_eq box30129_14_gram9_right_eq box30129_14_gram10_checked box30129_14_gram11_checked

private def box30129_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram8_right.bind (run row30129Orientation.signs 22 0xa6b886b564b5658286b52194658286529051504164854285a68265828652408142b8b2a8a285b26565828052))).map Grid.toRows)
private def box30129_14_gram12_run0 : Option (Grid 12) := box30129_14_gram12_run0Rows.map Grid.ofRows
private theorem box30129_14_gram12_run0_eq : (box30129_14_gram8_right.bind (run row30129Orientation.signs 22 0xa6b886b564b5658286b52194658286529051504164854285a68265828652408142b8b2a8a285b26565828052)) = box30129_14_gram12_run0 := by decide +kernel

private theorem box30129_14_gram12_run : box30129_14_gram8_right.bind (run row30129Orientation.signs 22 0xa6b886b564b5658286b52194658286529051504164854285a68265828652408142b8b2a8a285b26565828052) = box30129_14_gram12_run0 :=
  box30129_14_gram12_run0_eq

private def box30129_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram12_run0 0 0 5 8 (-99718656973712) false).map Grid.toRows)
private def box30129_14_gram12_left : Option (Grid 12) := box30129_14_gram12_leftRows.map Grid.ofRows
private theorem box30129_14_gram12_left_eq : splitChild? row30129Orientation.signs box30129_14_gram12_run0 0 0 5 8 (-99718656973712) false = box30129_14_gram12_left := by decide +kernel

private def box30129_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram12_run0 0 0 5 8 (-99718656973712) true).map Grid.toRows)
private def box30129_14_gram12_right : Option (Grid 12) := box30129_14_gram12_rightRows.map Grid.ofRows
private theorem box30129_14_gram12_right_eq : splitChild? row30129Orientation.signs box30129_14_gram12_run0 0 0 5 8 (-99718656973712) true = box30129_14_gram12_right := by decide +kernel

private def box30129_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram12_left.bind (run row30129Orientation.signs 32 0x612061b886b58154607360b26582b0627642b051605164b842b874a8b0a8b1a6b28686b5a6856485a46581656054a092a68265828652805290515041502161baa6b864b8a6b586b572a5ba8575a4b194a184a9542154658286526152a0524081b5a8b2a886b5b485a485a2854285b1852185a465815465828052))).map Grid.toRows)
private def box30129_14_gram13_run0 : Option (Grid 12) := box30129_14_gram13_run0Rows.map Grid.ofRows
private theorem box30129_14_gram13_run0_eq : (box30129_14_gram12_left.bind (run row30129Orientation.signs 32 0x612061b886b58154607360b26582b0627642b051605164b842b874a8b0a8b1a6b28686b5a6856485a46581656054a092a68265828652805290515041502161baa6b864b8a6b586b572a5ba8575a4b194a184a9542154658286526152a0524081b5a8b2a886b5b485a485a2854285b1852185a465815465828052)) = box30129_14_gram13_run0 := by decide +kernel

private def box30129_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram13_run0.bind (run row30129Orientation.signs 29 0x612061b886b58154607360b26582b0627642b051605164b842b874a8b0a8b1a6b28686b5a6856485a46581656054a092a6826582865280529051))).map Grid.toRows)
private def box30129_14_gram13_run32 : Option (Grid 12) := box30129_14_gram13_run32Rows.map Grid.ofRows
private theorem box30129_14_gram13_run32_eq : (box30129_14_gram13_run0.bind (run row30129Orientation.signs 29 0x612061b886b58154607360b26582b0627642b051605164b842b874a8b0a8b1a6b28686b5a6856485a46581656054a092a6826582865280529051)) = box30129_14_gram13_run32 := by decide +kernel

private theorem box30129_14_gram13_run : box30129_14_gram12_left.bind (run row30129Orientation.signs 61 0x612061b886b58154607360b26582b0627642b051605164b842b874a8b0a8b1a6b28686b5a6856485a46581656054a092a68265828652805290515041502161baa6b864b8a6b586b572a5ba8575a4b194a184a9542154658286526152a0524081b5a8b2a886b5b485a485a2854285b1852185a465815465828052) = box30129_14_gram13_run32 :=
  run_from_eq row30129Orientation.signs 32 29 0x612061b886b58154607360b26582b0627642b051605164b842b874a8b0a8b1a6b28686b5a6856485a46581656054a092a68265828652805290515041502161baa6b864b8a6b586b572a5ba8575a4b194a184a9542154658286526152a0524081b5a8b2a886b5b485a485a2854285b1852185a465815465828052 box30129_14_gram13_run0_eq (box30129_14_gram13_run32_eq)

def box30129_14_gram13 : Tree 12 := .close 61 0x612061b886b58154607360b26582b0627642b051605164b842b874a8b0a8b1a6b28686b5a6856485a46581656054a092a68265828652805290515041502161baa6b864b8a6b586b572a5ba8575a4b194a184a9542154658286526152a0524081b5a8b2a886b5b485a485a2854285b1852185a465815465828052
private theorem box30129_14_gram13_checked : box30129_14_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram13_run (by decide +kernel)

private def box30129_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram12_right.bind (run row30129Orientation.signs 32 0x10877195758487548154706380628152764260a161ba64b886b587a572a5a685648575a4b194a1842154a092658286526152a0526142a94174a886b5ba85a485a2854285a465))).map Grid.toRows)
private def box30129_14_gram14_run0 : Option (Grid 12) := box30129_14_gram14_run0Rows.map Grid.ofRows
private theorem box30129_14_gram14_run0_eq : (box30129_14_gram12_right.bind (run row30129Orientation.signs 32 0x10877195758487548154706380628152764260a161ba64b886b587a572a5a685648575a4b194a1842154a092658286526152a0526142a94174a886b5ba85a485a2854285a465)) = box30129_14_gram14_run0 := by decide +kernel

private def box30129_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram14_run0.bind (run row30129Orientation.signs 3 0x108771957584))).map Grid.toRows)
private def box30129_14_gram14_run32 : Option (Grid 12) := box30129_14_gram14_run32Rows.map Grid.ofRows
private theorem box30129_14_gram14_run32_eq : (box30129_14_gram14_run0.bind (run row30129Orientation.signs 3 0x108771957584)) = box30129_14_gram14_run32 := by decide +kernel

private theorem box30129_14_gram14_run : box30129_14_gram12_right.bind (run row30129Orientation.signs 35 0x10877195758487548154706380628152764260a161ba64b886b587a572a5a685648575a4b194a1842154a092658286526152a0526142a94174a886b5ba85a485a2854285a465) = box30129_14_gram14_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x10877195758487548154706380628152764260a161ba64b886b587a572a5a685648575a4b194a1842154a092658286526152a0526142a94174a886b5ba85a485a2854285a465 box30129_14_gram14_run0_eq (box30129_14_gram14_run32_eq)

def box30129_14_gram14 : Tree 12 := .close 35 0x10877195758487548154706380628152764260a161ba64b886b587a572a5a685648575a4b194a1842154a092658286526152a0526142a94174a886b5ba85a485a2854285a465
private theorem box30129_14_gram14_checked : box30129_14_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram14_run (by decide +kernel)

def box30129_14_gram12 : Tree 12 := .split 22 0xa6b886b564b5658286b52194658286529051504164854285a68265828652408142b8b2a8a285b26565828052 5 8 (-99718656973712) box30129_14_gram13 box30129_14_gram14
private theorem box30129_14_gram12_checked : box30129_14_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram12_run box30129_14_gram12_left_eq box30129_14_gram12_right_eq box30129_14_gram13_checked box30129_14_gram14_checked

def box30129_14_gram8 : Tree 12 := .split 1 0x64b8 2 8 (-192303802735192) box30129_14_gram9 box30129_14_gram12
private theorem box30129_14_gram8_checked : box30129_14_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram8_run box30129_14_gram8_left_eq box30129_14_gram8_right_eq box30129_14_gram9_checked box30129_14_gram12_checked

def box30129_14_gram6 : Tree 12 := .split 15 0x5491b4859154549191545491915454919154549191545491915454919154 5 8 (-112293668944570) box30129_14_gram7 box30129_14_gram8
private theorem box30129_14_gram6_checked : box30129_14_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram6_run box30129_14_gram6_left_eq box30129_14_gram6_right_eq box30129_14_gram7_checked box30129_14_gram8_checked

private def box30129_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram5_right.bind (run row30129Orientation.signs 22 0x64b87594b194549191545491b485915454919154549191545491915454919154549191545491915454919154))).map Grid.toRows)
private def box30129_14_gram15_run0 : Option (Grid 12) := box30129_14_gram15_run0Rows.map Grid.ofRows
private theorem box30129_14_gram15_run0_eq : (box30129_14_gram5_right.bind (run row30129Orientation.signs 22 0x64b87594b194549191545491b485915454919154549191545491915454919154549191545491915454919154)) = box30129_14_gram15_run0 := by decide +kernel

private theorem box30129_14_gram15_run : box30129_14_gram5_right.bind (run row30129Orientation.signs 22 0x64b87594b194549191545491b485915454919154549191545491915454919154549191545491915454919154) = box30129_14_gram15_run0 :=
  box30129_14_gram15_run0_eq

private def box30129_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram15_run0 0 0 5 8 (-112293668944570) false).map Grid.toRows)
private def box30129_14_gram15_left : Option (Grid 12) := box30129_14_gram15_leftRows.map Grid.ofRows
private theorem box30129_14_gram15_left_eq : splitChild? row30129Orientation.signs box30129_14_gram15_run0 0 0 5 8 (-112293668944570) false = box30129_14_gram15_left := by decide +kernel

private def box30129_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram15_run0 0 0 5 8 (-112293668944570) true).map Grid.toRows)
private def box30129_14_gram15_right : Option (Grid 12) := box30129_14_gram15_rightRows.map Grid.ofRows
private theorem box30129_14_gram15_right_eq : splitChild? row30129Orientation.signs box30129_14_gram15_run0 0 0 5 8 (-112293668944570) true = box30129_14_gram15_right := by decide +kernel

private def box30129_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram15_left.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b521b5b265605460737063605240527642654250b1645142b864b572a57195a285b26575947264b0626152654260326451b2515021321085ba74b942b864b521b5ba85b265b754615276426542b251317085ba74b971b942b861b821b864b581b561b5b7a572a5ba85a285b265b194b754b254658285ba42b8b5a8b2a886b5b2a5ba85b485a285b185b584))).map Grid.toRows)
private def box30129_14_gram16_run0 : Option (Grid 12) := box30129_14_gram16_run0Rows.map Grid.ofRows
private theorem box30129_14_gram16_run0_eq : (box30129_14_gram15_left.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b521b5b265605460737063605240527642654250b1645142b864b572a57195a285b26575947264b0626152654260326451b2515021321085ba74b942b864b521b5ba85b265b754615276426542b251317085ba74b971b942b861b821b864b581b561b5b7a572a5ba85a285b265b194b754b254658285ba42b8b5a8b2a886b5b2a5ba85b485a285b185b584)) = box30129_14_gram16_run0 := by decide +kernel

private def box30129_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram16_run0.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b521b5b265605460737063605240527642654250b1645142b864b572a57195a285b26575947264b0626152654260326451b2515021321085ba74b942b864b521b5ba85b265b75461527642))).map Grid.toRows)
private def box30129_14_gram16_run32 : Option (Grid 12) := box30129_14_gram16_run32Rows.map Grid.ofRows
private theorem box30129_14_gram16_run32_eq : (box30129_14_gram16_run0.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b521b5b265605460737063605240527642654250b1645142b864b572a57195a285b26575947264b0626152654260326451b2515021321085ba74b942b864b521b5ba85b265b75461527642)) = box30129_14_gram16_run32 := by decide +kernel

private def box30129_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram16_run32.bind (run row30129Orientation.signs 12 0x20616021217071206120721061b521b5b265605460737063))).map Grid.toRows)
private def box30129_14_gram16_run64 : Option (Grid 12) := box30129_14_gram16_run64Rows.map Grid.ofRows
private theorem box30129_14_gram16_run64_eq : (box30129_14_gram16_run32.bind (run row30129Orientation.signs 12 0x20616021217071206120721061b521b5b265605460737063)) = box30129_14_gram16_run64 := by decide +kernel

private theorem box30129_14_gram16_run : box30129_14_gram15_left.bind (run row30129Orientation.signs 76 0x20616021217071206120721061b521b5b265605460737063605240527642654250b1645142b864b572a57195a285b26575947264b0626152654260326451b2515021321085ba74b942b864b521b5ba85b265b754615276426542b251317085ba74b971b942b861b821b864b581b561b5b7a572a5ba85a285b265b194b754b254658285ba42b8b5a8b2a886b5b2a5ba85b485a285b185b584) = box30129_14_gram16_run64 :=
  run_from_eq row30129Orientation.signs 32 44 0x20616021217071206120721061b521b5b265605460737063605240527642654250b1645142b864b572a57195a285b26575947264b0626152654260326451b2515021321085ba74b942b864b521b5ba85b265b754615276426542b251317085ba74b971b942b861b821b864b581b561b5b7a572a5ba85a285b265b194b754b254658285ba42b8b5a8b2a886b5b2a5ba85b485a285b185b584 box30129_14_gram16_run0_eq (run_from_eq row30129Orientation.signs 32 12 0x20616021217071206120721061b521b5b265605460737063605240527642654250b1645142b864b572a57195a285b26575947264b0626152654260326451b2515021321085ba74b942b864b521b5ba85b265b75461527642 box30129_14_gram16_run32_eq (box30129_14_gram16_run64_eq))

def box30129_14_gram16 : Tree 12 := .close 76 0x20616021217071206120721061b521b5b265605460737063605240527642654250b1645142b864b572a57195a285b26575947264b0626152654260326451b2515021321085ba74b942b864b521b5ba85b265b754615276426542b251317085ba74b971b942b861b821b864b581b561b5b7a572a5ba85a285b265b194b754b254658285ba42b8b5a8b2a886b5b2a5ba85b485a285b185b584
private theorem box30129_14_gram16_checked : box30129_14_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram16_run (by decide +kernel)

private def box30129_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram15_right.bind (run row30129Orientation.signs 7 0x219442b8b2a8a285b26565828652))).map Grid.toRows)
private def box30129_14_gram17_run0 : Option (Grid 12) := box30129_14_gram17_run0Rows.map Grid.ofRows
private theorem box30129_14_gram17_run0_eq : (box30129_14_gram15_right.bind (run row30129Orientation.signs 7 0x219442b8b2a8a285b26565828652)) = box30129_14_gram17_run0 := by decide +kernel

private theorem box30129_14_gram17_run : box30129_14_gram15_right.bind (run row30129Orientation.signs 7 0x219442b8b2a8a285b26565828652) = box30129_14_gram17_run0 :=
  box30129_14_gram17_run0_eq

private def box30129_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram17_run0 0 0 2 8 (-158252564720562) false).map Grid.toRows)
private def box30129_14_gram17_left : Option (Grid 12) := box30129_14_gram17_leftRows.map Grid.ofRows
private theorem box30129_14_gram17_left_eq : splitChild? row30129Orientation.signs box30129_14_gram17_run0 0 0 2 8 (-158252564720562) false = box30129_14_gram17_left := by decide +kernel

private def box30129_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram17_run0 0 0 2 8 (-158252564720562) true).map Grid.toRows)
private def box30129_14_gram17_right : Option (Grid 12) := box30129_14_gram17_rightRows.map Grid.ofRows
private theorem box30129_14_gram17_right_eq : splitChild? row30129Orientation.signs box30129_14_gram17_run0 0 0 2 8 (-158252564720562) true = box30129_14_gram17_right := by decide +kernel

private def box30129_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram17_left.bind (run row30129Orientation.signs 25 0x605465825041a6b8408161b886b564b5a6858152615280524051502121546582865264854285219442b886b5a68265828652))).map Grid.toRows)
private def box30129_14_gram18_run0 : Option (Grid 12) := box30129_14_gram18_run0Rows.map Grid.ofRows
private theorem box30129_14_gram18_run0_eq : (box30129_14_gram17_left.bind (run row30129Orientation.signs 25 0x605465825041a6b8408161b886b564b5a6858152615280524051502121546582865264854285219442b886b5a68265828652)) = box30129_14_gram18_run0 := by decide +kernel

private theorem box30129_14_gram18_run : box30129_14_gram17_left.bind (run row30129Orientation.signs 25 0x605465825041a6b8408161b886b564b5a6858152615280524051502121546582865264854285219442b886b5a68265828652) = box30129_14_gram18_run0 :=
  box30129_14_gram18_run0_eq

private def box30129_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram18_run0 0 0 5 8 (-99718656973712) false).map Grid.toRows)
private def box30129_14_gram18_left : Option (Grid 12) := box30129_14_gram18_leftRows.map Grid.ofRows
private theorem box30129_14_gram18_left_eq : splitChild? row30129Orientation.signs box30129_14_gram18_run0 0 0 5 8 (-99718656973712) false = box30129_14_gram18_left := by decide +kernel

private def box30129_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram18_run0 0 0 5 8 (-99718656973712) true).map Grid.toRows)
private def box30129_14_gram18_right : Option (Grid 12) := box30129_14_gram18_rightRows.map Grid.ofRows
private theorem box30129_14_gram18_right_eq : splitChild? row30129Orientation.signs box30129_14_gram18_run0 0 0 5 8 (-99718656973712) true = box30129_14_gram18_right := by decide +kernel

private def box30129_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram18_left.bind (run row30129Orientation.signs 32 0x60737642604260a1a07140716451704171206120721064b561b5719575a460547063a6826582406276426451605174a886b564b561b5a485a465b1946582b5a886b564b572a5a685b485a2854285))).map Grid.toRows)
private def box30129_14_gram19_run0 : Option (Grid 12) := box30129_14_gram19_run0Rows.map Grid.ofRows
private theorem box30129_14_gram19_run0_eq : (box30129_14_gram18_left.bind (run row30129Orientation.signs 32 0x60737642604260a1a07140716451704171206120721064b561b5719575a460547063a6826582406276426451605174a886b564b561b5a485a465b1946582b5a886b564b572a5a685b485a2854285)) = box30129_14_gram19_run0 := by decide +kernel

private def box30129_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram19_run0.bind (run row30129Orientation.signs 7 0x60737642604260a1a07140716451))).map Grid.toRows)
private def box30129_14_gram19_run32 : Option (Grid 12) := box30129_14_gram19_run32Rows.map Grid.ofRows
private theorem box30129_14_gram19_run32_eq : (box30129_14_gram19_run0.bind (run row30129Orientation.signs 7 0x60737642604260a1a07140716451)) = box30129_14_gram19_run32 := by decide +kernel

private theorem box30129_14_gram19_run : box30129_14_gram18_left.bind (run row30129Orientation.signs 39 0x60737642604260a1a07140716451704171206120721064b561b5719575a460547063a6826582406276426451605174a886b564b561b5a485a465b1946582b5a886b564b572a5a685b485a2854285) = box30129_14_gram19_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0x60737642604260a1a07140716451704171206120721064b561b5719575a460547063a6826582406276426451605174a886b564b561b5a485a465b1946582b5a886b564b572a5a685b485a2854285 box30129_14_gram19_run0_eq (box30129_14_gram19_run32_eq)

def box30129_14_gram19 : Tree 12 := .close 39 0x60737642604260a1a07140716451704171206120721064b561b5719575a460547063a6826582406276426451605174a886b564b561b5a485a465b1946582b5a886b564b572a5a685b485a2854285
private theorem box30129_14_gram19_checked : box30129_14_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram19_run (by decide +kernel)

private def box30129_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram18_right.bind (run row30129Orientation.signs 32 0x60737642604260a1a0714071645170416120721061baa6b864b886b57195a68575a4a1847254605470636582406286527642654250424081645161ba64b8b4a874a886b572a5ba85a485a2854285a465605465824062865261528052))).map Grid.toRows)
private def box30129_14_gram20_run0 : Option (Grid 12) := box30129_14_gram20_run0Rows.map Grid.ofRows
private theorem box30129_14_gram20_run0_eq : (box30129_14_gram18_right.bind (run row30129Orientation.signs 32 0x60737642604260a1a0714071645170416120721061baa6b864b886b57195a68575a4a1847254605470636582406286527642654250424081645161ba64b8b4a874a886b572a5ba85a485a2854285a465605465824062865261528052)) = box30129_14_gram20_run0 := by decide +kernel

private def box30129_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram20_run0.bind (run row30129Orientation.signs 14 0x60737642604260a1a0714071645170416120721061baa6b864b886b5))).map Grid.toRows)
private def box30129_14_gram20_run32 : Option (Grid 12) := box30129_14_gram20_run32Rows.map Grid.ofRows
private theorem box30129_14_gram20_run32_eq : (box30129_14_gram20_run0.bind (run row30129Orientation.signs 14 0x60737642604260a1a0714071645170416120721061baa6b864b886b5)) = box30129_14_gram20_run32 := by decide +kernel

private theorem box30129_14_gram20_run : box30129_14_gram18_right.bind (run row30129Orientation.signs 46 0x60737642604260a1a0714071645170416120721061baa6b864b886b57195a68575a4a1847254605470636582406286527642654250424081645161ba64b8b4a874a886b572a5ba85a485a2854285a465605465824062865261528052) = box30129_14_gram20_run32 :=
  run_from_eq row30129Orientation.signs 32 14 0x60737642604260a1a0714071645170416120721061baa6b864b886b57195a68575a4a1847254605470636582406286527642654250424081645161ba64b8b4a874a886b572a5ba85a485a2854285a465605465824062865261528052 box30129_14_gram20_run0_eq (box30129_14_gram20_run32_eq)

def box30129_14_gram20 : Tree 12 := .close 46 0x60737642604260a1a0714071645170416120721061baa6b864b886b57195a68575a4a1847254605470636582406286527642654250424081645161ba64b8b4a874a886b572a5ba85a485a2854285a465605465824062865261528052
private theorem box30129_14_gram20_checked : box30129_14_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram20_run (by decide +kernel)

def box30129_14_gram18 : Tree 12 := .split 25 0x605465825041a6b8408161b886b564b5a6858152615280524051502121546582865264854285219442b886b5a68265828652 5 8 (-99718656973712) box30129_14_gram19 box30129_14_gram20
private theorem box30129_14_gram18_checked : box30129_14_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram18_run box30129_14_gram18_left_eq box30129_14_gram18_right_eq box30129_14_gram19_checked box30129_14_gram20_checked

private def box30129_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram17_right.bind (run row30129Orientation.signs 27 0x86b5658286b564b56582408186b56582805286b55092a6826582904186b5658281524051502186b5925421546582428542b886b56582))).map Grid.toRows)
private def box30129_14_gram21_run0 : Option (Grid 12) := box30129_14_gram21_run0Rows.map Grid.ofRows
private theorem box30129_14_gram21_run0_eq : (box30129_14_gram17_right.bind (run row30129Orientation.signs 27 0x86b5658286b564b56582408186b56582805286b55092a6826582904186b5658281524051502186b5925421546582428542b886b56582)) = box30129_14_gram21_run0 := by decide +kernel

private theorem box30129_14_gram21_run : box30129_14_gram17_right.bind (run row30129Orientation.signs 27 0x86b5658286b564b56582408186b56582805286b55092a6826582904186b5658281524051502186b5925421546582428542b886b56582) = box30129_14_gram21_run0 :=
  box30129_14_gram21_run0_eq

private def box30129_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram21_run0 0 0 5 8 (-99718656973712) false).map Grid.toRows)
private def box30129_14_gram21_left : Option (Grid 12) := box30129_14_gram21_leftRows.map Grid.ofRows
private theorem box30129_14_gram21_left_eq : splitChild? row30129Orientation.signs box30129_14_gram21_run0 0 0 5 8 (-99718656973712) false = box30129_14_gram21_left := by decide +kernel

private def box30129_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram21_run0 0 0 5 8 (-99718656973712) true).map Grid.toRows)
private def box30129_14_gram21_right : Option (Grid 12) := box30129_14_gram21_rightRows.map Grid.ofRows
private theorem box30129_14_gram21_right_eq : splitChild? row30129Orientation.signs box30129_14_gram21_run0 0 0 5 8 (-99718656973712) true = box30129_14_gram21_right := by decide +kernel

private def box30129_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram21_left.bind (run row30129Orientation.signs 26 0x217071207210719575a470636052764265426451502174a864b561b5a48521546582a45261b8b5a872a5a2854285b18581526152))).map Grid.toRows)
private def box30129_14_gram22_run0 : Option (Grid 12) := box30129_14_gram22_run0Rows.map Grid.ofRows
private theorem box30129_14_gram22_run0_eq : (box30129_14_gram21_left.bind (run row30129Orientation.signs 26 0x217071207210719575a470636052764265426451502174a864b561b5a48521546582a45261b8b5a872a5a2854285b18581526152)) = box30129_14_gram22_run0 := by decide +kernel

private theorem box30129_14_gram22_run : box30129_14_gram21_left.bind (run row30129Orientation.signs 26 0x217071207210719575a470636052764265426451502174a864b561b5a48521546582a45261b8b5a872a5a2854285b18581526152) = box30129_14_gram22_run0 :=
  box30129_14_gram22_run0_eq

def box30129_14_gram22 : Tree 12 := .close 26 0x217071207210719575a470636052764265426451502174a864b561b5a48521546582a45261b8b5a872a5a2854285b18581526152
private theorem box30129_14_gram22_checked : box30129_14_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram22_run (by decide +kernel)

private def box30129_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram21_right.bind (run row30129Orientation.signs 32 0x10b8b198b0658065819450749854b054605460737063509240926582b062406298528652805260527642654264519041704150217120612074a886b564b57195a485b26575a472a49254215460547063658240628652a452764265424081645161baa6b886b564b572a5ba856485a285428560546582865261528052))).map Grid.toRows)
private def box30129_14_gram23_run0 : Option (Grid 12) := box30129_14_gram23_run0Rows.map Grid.ofRows
private theorem box30129_14_gram23_run0_eq : (box30129_14_gram21_right.bind (run row30129Orientation.signs 32 0x10b8b198b0658065819450749854b054605460737063509240926582b062406298528652805260527642654264519041704150217120612074a886b564b57195a485b26575a472a49254215460547063658240628652a452764265424081645161baa6b886b564b572a5ba856485a285428560546582865261528052)) = box30129_14_gram23_run0 := by decide +kernel

private def box30129_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram23_run0.bind (run row30129Orientation.signs 30 0x10b8b198b0658065819450749854b054605460737063509240926582b062406298528652805260527642654264519041704150217120612074a886b5))).map Grid.toRows)
private def box30129_14_gram23_run32 : Option (Grid 12) := box30129_14_gram23_run32Rows.map Grid.ofRows
private theorem box30129_14_gram23_run32_eq : (box30129_14_gram23_run0.bind (run row30129Orientation.signs 30 0x10b8b198b0658065819450749854b054605460737063509240926582b062406298528652805260527642654264519041704150217120612074a886b5)) = box30129_14_gram23_run32 := by decide +kernel

private theorem box30129_14_gram23_run : box30129_14_gram21_right.bind (run row30129Orientation.signs 62 0x10b8b198b0658065819450749854b054605460737063509240926582b062406298528652805260527642654264519041704150217120612074a886b564b57195a485b26575a472a49254215460547063658240628652a452764265424081645161baa6b886b564b572a5ba856485a285428560546582865261528052) = box30129_14_gram23_run32 :=
  run_from_eq row30129Orientation.signs 32 30 0x10b8b198b0658065819450749854b054605460737063509240926582b062406298528652805260527642654264519041704150217120612074a886b564b57195a485b26575a472a49254215460547063658240628652a452764265424081645161baa6b886b564b572a5ba856485a285428560546582865261528052 box30129_14_gram23_run0_eq (box30129_14_gram23_run32_eq)

def box30129_14_gram23 : Tree 12 := .close 62 0x10b8b198b0658065819450749854b054605460737063509240926582b062406298528652805260527642654264519041704150217120612074a886b564b57195a485b26575a472a49254215460547063658240628652a452764265424081645161baa6b886b564b572a5ba856485a285428560546582865261528052
private theorem box30129_14_gram23_checked : box30129_14_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram23_run (by decide +kernel)

def box30129_14_gram21 : Tree 12 := .split 27 0x86b5658286b564b56582408186b56582805286b55092a6826582904186b5658281524051502186b5925421546582428542b886b56582 5 8 (-99718656973712) box30129_14_gram22 box30129_14_gram23
private theorem box30129_14_gram21_checked : box30129_14_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram21_run box30129_14_gram21_left_eq box30129_14_gram21_right_eq box30129_14_gram22_checked box30129_14_gram23_checked

def box30129_14_gram17 : Tree 12 := .split 7 0x219442b8b2a8a285b26565828652 2 8 (-158252564720562) box30129_14_gram18 box30129_14_gram21
private theorem box30129_14_gram17_checked : box30129_14_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram17_run box30129_14_gram17_left_eq box30129_14_gram17_right_eq box30129_14_gram18_checked box30129_14_gram21_checked

def box30129_14_gram15 : Tree 12 := .split 22 0x64b87594b194549191545491b485915454919154549191545491915454919154549191545491915454919154 5 8 (-112293668944570) box30129_14_gram16 box30129_14_gram17
private theorem box30129_14_gram15_checked : box30129_14_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram15_run box30129_14_gram15_left_eq box30129_14_gram15_right_eq box30129_14_gram16_checked box30129_14_gram17_checked

def box30129_14_gram5 : Tree 12 := .split 1 0x4295 2 8 (-175278183727877) box30129_14_gram6 box30129_14_gram15
theorem box30129_14_gram5_checked : box30129_14_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram5_run box30129_14_gram5_left_eq box30129_14_gram5_right_eq box30129_14_gram6_checked box30129_14_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
