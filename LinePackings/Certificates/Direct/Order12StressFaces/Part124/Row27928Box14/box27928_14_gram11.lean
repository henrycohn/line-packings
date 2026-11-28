module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds

/-! # Gram checks for row 27928 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_14_gram11_run : box27928_14_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_14_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_14_gram3_right

private def box27928_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram3_right 0 0 1 9 (53503242677639) false).map Grid.toRows)
private def box27928_14_gram11_left : Option (Grid 12) := box27928_14_gram11_leftRows.map Grid.ofRows
private theorem box27928_14_gram11_left_eq : splitChild? row27928Orientation.signs box27928_14_gram3_right 0 0 1 9 (53503242677639) false = box27928_14_gram11_left := by decide +kernel

private def box27928_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram3_right 0 0 1 9 (53503242677639) true).map Grid.toRows)
private def box27928_14_gram11_right : Option (Grid 12) := box27928_14_gram11_rightRows.map Grid.ofRows
private theorem box27928_14_gram11_right_eq : splitChild? row27928Orientation.signs box27928_14_gram3_right 0 0 1 9 (53503242677639) true = box27928_14_gram11_right := by decide +kernel

private def box27928_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram11_left.bind (run row27928Orientation.signs 1 0x8193))).map Grid.toRows)
private def box27928_14_gram12_run0 : Option (Grid 12) := box27928_14_gram12_run0Rows.map Grid.ofRows
private theorem box27928_14_gram12_run0_eq : (box27928_14_gram11_left.bind (run row27928Orientation.signs 1 0x8193)) = box27928_14_gram12_run0 := by decide +kernel

private theorem box27928_14_gram12_run : box27928_14_gram11_left.bind (run row27928Orientation.signs 1 0x8193) = box27928_14_gram12_run0 :=
  box27928_14_gram12_run0_eq

private def box27928_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram12_run0 0 0 1 6 (80661896910702) false).map Grid.toRows)
private def box27928_14_gram12_left : Option (Grid 12) := box27928_14_gram12_leftRows.map Grid.ofRows
private theorem box27928_14_gram12_left_eq : splitChild? row27928Orientation.signs box27928_14_gram12_run0 0 0 1 6 (80661896910702) false = box27928_14_gram12_left := by decide +kernel

private def box27928_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram12_run0 0 0 1 6 (80661896910702) true).map Grid.toRows)
private def box27928_14_gram12_right : Option (Grid 12) := box27928_14_gram12_rightRows.map Grid.ofRows
private theorem box27928_14_gram12_right_eq : splitChild? row27928Orientation.signs box27928_14_gram12_run0 0 0 1 6 (80661896910702) true = box27928_14_gram12_right := by decide +kernel

private def box27928_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram12_left.bind (run row27928Orientation.signs 32 0xb698b398b196b986b9838163869150616031b698b398b986b98363b8b698b398b986b98381638691b698b398b986b983b698b398b986b983816363b8b698b398b986b9838691b698b398b9838163b65363a9b398b98394a1a39163b8b398a196b986b68585638691))).map Grid.toRows)
private def box27928_14_gram13_run0 : Option (Grid 12) := box27928_14_gram13_run0Rows.map Grid.ofRows
private theorem box27928_14_gram13_run0_eq : (box27928_14_gram12_left.bind (run row27928Orientation.signs 32 0xb698b398b196b986b9838163869150616031b698b398b986b98363b8b698b398b986b98381638691b698b398b986b983b698b398b986b983816363b8b698b398b986b9838691b698b398b9838163b65363a9b398b98394a1a39163b8b398a196b986b68585638691)) = box27928_14_gram13_run0 := by decide +kernel

private def box27928_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram13_run0.bind (run row27928Orientation.signs 20 0xb698b398b196b986b9838163869150616031b698b398b986b98363b8b698b398b986b98381638691))).map Grid.toRows)
private def box27928_14_gram13_run32 : Option (Grid 12) := box27928_14_gram13_run32Rows.map Grid.ofRows
private theorem box27928_14_gram13_run32_eq : (box27928_14_gram13_run0.bind (run row27928Orientation.signs 20 0xb698b398b196b986b9838163869150616031b698b398b986b98363b8b698b398b986b98381638691)) = box27928_14_gram13_run32 := by decide +kernel

private theorem box27928_14_gram13_run : box27928_14_gram12_left.bind (run row27928Orientation.signs 52 0xb698b398b196b986b9838163869150616031b698b398b986b98363b8b698b398b986b98381638691b698b398b986b983b698b398b986b983816363b8b698b398b986b9838691b698b398b9838163b65363a9b398b98394a1a39163b8b398a196b986b68585638691) = box27928_14_gram13_run32 :=
  run_from_eq row27928Orientation.signs 32 20 0xb698b398b196b986b9838163869150616031b698b398b986b98363b8b698b398b986b98381638691b698b398b986b983b698b398b986b983816363b8b698b398b986b9838691b698b398b9838163b65363a9b398b98394a1a39163b8b398a196b986b68585638691 box27928_14_gram13_run0_eq (box27928_14_gram13_run32_eq)

private def box27928_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram13_run32 0 0 1 9 (43110380754156) false).map Grid.toRows)
private def box27928_14_gram13_left : Option (Grid 12) := box27928_14_gram13_leftRows.map Grid.ofRows
private theorem box27928_14_gram13_left_eq : splitChild? row27928Orientation.signs box27928_14_gram13_run32 0 0 1 9 (43110380754156) false = box27928_14_gram13_left := by decide +kernel

private def box27928_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram13_run32 0 0 1 9 (43110380754156) true).map Grid.toRows)
private def box27928_14_gram13_right : Option (Grid 12) := box27928_14_gram13_rightRows.map Grid.ofRows
private theorem box27928_14_gram13_right_eq : splitChild? row27928Orientation.signs box27928_14_gram13_run32 0 0 1 9 (43110380754156) true = box27928_14_gram13_right := by decide +kernel

private def box27928_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram13_left.bind (run row27928Orientation.signs 6 0x63b8b398b986b65386916391))).map Grid.toRows)
private def box27928_14_gram14_run0 : Option (Grid 12) := box27928_14_gram14_run0Rows.map Grid.ofRows
private theorem box27928_14_gram14_run0_eq : (box27928_14_gram13_left.bind (run row27928Orientation.signs 6 0x63b8b398b986b65386916391)) = box27928_14_gram14_run0 := by decide +kernel

private theorem box27928_14_gram14_run : box27928_14_gram13_left.bind (run row27928Orientation.signs 6 0x63b8b398b986b65386916391) = box27928_14_gram14_run0 :=
  box27928_14_gram14_run0_eq

def box27928_14_gram14 : Tree 12 := .close 6 0x63b8b398b986b65386916391
private theorem box27928_14_gram14_checked : box27928_14_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram14_run (by decide +kernel)

private def box27928_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram13_right.bind (run row27928Orientation.signs 24 0x642042b74091b261603194a0b490b29063b8b986b983b083608394a1869164914291a09180914091b051a03190312190))).map Grid.toRows)
private def box27928_14_gram15_run0 : Option (Grid 12) := box27928_14_gram15_run0Rows.map Grid.ofRows
private theorem box27928_14_gram15_run0_eq : (box27928_14_gram13_right.bind (run row27928Orientation.signs 24 0x642042b74091b261603194a0b490b29063b8b986b983b083608394a1869164914291a09180914091b051a03190312190)) = box27928_14_gram15_run0 := by decide +kernel

private theorem box27928_14_gram15_run : box27928_14_gram13_right.bind (run row27928Orientation.signs 24 0x642042b74091b261603194a0b490b29063b8b986b983b083608394a1869164914291a09180914091b051a03190312190) = box27928_14_gram15_run0 :=
  box27928_14_gram15_run0_eq

def box27928_14_gram15 : Tree 12 := .close 24 0x642042b74091b261603194a0b490b29063b8b986b983b083608394a1869164914291a09180914091b051a03190312190
private theorem box27928_14_gram15_checked : box27928_14_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram15_run (by decide +kernel)

def box27928_14_gram13 : Tree 12 := .split 52 0xb698b398b196b986b9838163869150616031b698b398b986b98363b8b698b398b986b98381638691b698b398b986b983b698b398b986b983816363b8b698b398b986b9838691b698b398b9838163b65363a9b398b98394a1a39163b8b398a196b986b68585638691 1 9 (43110380754156) box27928_14_gram14 box27928_14_gram15
private theorem box27928_14_gram13_checked : box27928_14_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram13_run box27928_14_gram13_left_eq box27928_14_gram13_right_eq box27928_14_gram14_checked box27928_14_gram15_checked

private def box27928_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram12_right.bind (run row27928Orientation.signs 11 0xb398b983b398b983b398b983b398b953956195215261))).map Grid.toRows)
private def box27928_14_gram16_run0 : Option (Grid 12) := box27928_14_gram16_run0Rows.map Grid.ofRows
private theorem box27928_14_gram16_run0_eq : (box27928_14_gram12_right.bind (run row27928Orientation.signs 11 0xb398b983b398b983b398b983b398b953956195215261)) = box27928_14_gram16_run0 := by decide +kernel

private theorem box27928_14_gram16_run : box27928_14_gram12_right.bind (run row27928Orientation.signs 11 0xb398b983b398b983b398b983b398b953956195215261) = box27928_14_gram16_run0 :=
  box27928_14_gram16_run0_eq

private def box27928_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram16_run0 0 0 1 9 (43110380754156) false).map Grid.toRows)
private def box27928_14_gram16_left : Option (Grid 12) := box27928_14_gram16_leftRows.map Grid.ofRows
private theorem box27928_14_gram16_left_eq : splitChild? row27928Orientation.signs box27928_14_gram16_run0 0 0 1 9 (43110380754156) false = box27928_14_gram16_left := by decide +kernel

private def box27928_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram16_run0 0 0 1 9 (43110380754156) true).map Grid.toRows)
private def box27928_14_gram16_right : Option (Grid 12) := box27928_14_gram16_rightRows.map Grid.ofRows
private theorem box27928_14_gram16_right_eq : splitChild? row27928Orientation.signs box27928_14_gram16_run0 0 0 1 9 (43110380754156) true = box27928_14_gram16_right := by decide +kernel

private def box27928_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram16_left.bind (run row27928Orientation.signs 32 0xb1a4ba93b983ba53b472a391b291b398b19842b7a396b196a196b9866193b983b263b653b691b491b291429163a963b8b398b198b196b986b98394a1b6918691a39132912190b398b198ba96a196b6958193b983b953b653639195619031))).map Grid.toRows)
private def box27928_14_gram17_run0 : Option (Grid 12) := box27928_14_gram17_run0Rows.map Grid.ofRows
private theorem box27928_14_gram17_run0_eq : (box27928_14_gram16_left.bind (run row27928Orientation.signs 32 0xb1a4ba93b983ba53b472a391b291b398b19842b7a396b196a196b9866193b983b263b653b691b491b291429163a963b8b398b198b196b986b98394a1b6918691a39132912190b398b198ba96a196b6958193b983b953b653639195619031)) = box27928_14_gram17_run0 := by decide +kernel

private def box27928_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram17_run0.bind (run row27928Orientation.signs 15 0xb1a4ba93b983ba53b472a391b291b398b19842b7a396b196a196b9866193))).map Grid.toRows)
private def box27928_14_gram17_run32 : Option (Grid 12) := box27928_14_gram17_run32Rows.map Grid.ofRows
private theorem box27928_14_gram17_run32_eq : (box27928_14_gram17_run0.bind (run row27928Orientation.signs 15 0xb1a4ba93b983ba53b472a391b291b398b19842b7a396b196a196b9866193)) = box27928_14_gram17_run32 := by decide +kernel

private theorem box27928_14_gram17_run : box27928_14_gram16_left.bind (run row27928Orientation.signs 47 0xb1a4ba93b983ba53b472a391b291b398b19842b7a396b196a196b9866193b983b263b653b691b491b291429163a963b8b398b198b196b986b98394a1b6918691a39132912190b398b198ba96a196b6958193b983b953b653639195619031) = box27928_14_gram17_run32 :=
  run_from_eq row27928Orientation.signs 32 15 0xb1a4ba93b983ba53b472a391b291b398b19842b7a396b196a196b9866193b983b263b653b691b491b291429163a963b8b398b198b196b986b98394a1b6918691a39132912190b398b198ba96a196b6958193b983b953b653639195619031 box27928_14_gram17_run0_eq (box27928_14_gram17_run32_eq)

def box27928_14_gram17 : Tree 12 := .close 47 0xb1a4ba93b983ba53b472a391b291b398b19842b7a396b196a196b9866193b983b263b653b691b491b291429163a963b8b398b198b196b986b98394a1b6918691a39132912190b398b198ba96a196b6958193b983b953b653639195619031
private theorem box27928_14_gram17_checked : box27928_14_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram17_run (by decide +kernel)

private def box27928_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram16_right.bind (run row27928Orientation.signs 19 0xb398a296b986b695b983908394a18691a2918091b398a196b1658193b9539561926190312190))).map Grid.toRows)
private def box27928_14_gram18_run0 : Option (Grid 12) := box27928_14_gram18_run0Rows.map Grid.ofRows
private theorem box27928_14_gram18_run0_eq : (box27928_14_gram16_right.bind (run row27928Orientation.signs 19 0xb398a296b986b695b983908394a18691a2918091b398a196b1658193b9539561926190312190)) = box27928_14_gram18_run0 := by decide +kernel

private theorem box27928_14_gram18_run : box27928_14_gram16_right.bind (run row27928Orientation.signs 19 0xb398a296b986b695b983908394a18691a2918091b398a196b1658193b9539561926190312190) = box27928_14_gram18_run0 :=
  box27928_14_gram18_run0_eq

private def box27928_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram18_run0 0 0 1 6 (89309152686034) false).map Grid.toRows)
private def box27928_14_gram18_left : Option (Grid 12) := box27928_14_gram18_leftRows.map Grid.ofRows
private theorem box27928_14_gram18_left_eq : splitChild? row27928Orientation.signs box27928_14_gram18_run0 0 0 1 6 (89309152686034) false = box27928_14_gram18_left := by decide +kernel

private def box27928_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram18_run0 0 0 1 6 (89309152686034) true).map Grid.toRows)
private def box27928_14_gram18_right : Option (Grid 12) := box27928_14_gram18_rightRows.map Grid.ofRows
private theorem box27928_14_gram18_right_eq : splitChild? row27928Orientation.signs box27928_14_gram18_run0 0 0 1 6 (89309152686034) true = box27928_14_gram18_right := by decide +kernel

private def box27928_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram18_left.bind (run row27928Orientation.signs 32 0x42b7b472429194a0b490b29042b7b496b986b695b983b25394a16491a09140915361b261b061603194a063b8b398a196b986b186b695b983b0836083b953a062869163918091609140919561526132612190))).map Grid.toRows)
private def box27928_14_gram19_run0 : Option (Grid 12) := box27928_14_gram19_run0Rows.map Grid.ofRows
private theorem box27928_14_gram19_run0_eq : (box27928_14_gram18_left.bind (run row27928Orientation.signs 32 0x42b7b472429194a0b490b29042b7b496b986b695b983b25394a16491a09140915361b261b061603194a063b8b398a196b986b186b695b983b0836083b953a062869163918091609140919561526132612190)) = box27928_14_gram19_run0 := by decide +kernel

private def box27928_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram19_run0.bind (run row27928Orientation.signs 9 0x42b7b472429194a0b490b29042b7b496b986))).map Grid.toRows)
private def box27928_14_gram19_run32 : Option (Grid 12) := box27928_14_gram19_run32Rows.map Grid.ofRows
private theorem box27928_14_gram19_run32_eq : (box27928_14_gram19_run0.bind (run row27928Orientation.signs 9 0x42b7b472429194a0b490b29042b7b496b986)) = box27928_14_gram19_run32 := by decide +kernel

private theorem box27928_14_gram19_run : box27928_14_gram18_left.bind (run row27928Orientation.signs 41 0x42b7b472429194a0b490b29042b7b496b986b695b983b25394a16491a09140915361b261b061603194a063b8b398a196b986b186b695b983b0836083b953a062869163918091609140919561526132612190) = box27928_14_gram19_run32 :=
  run_from_eq row27928Orientation.signs 32 9 0x42b7b472429194a0b490b29042b7b496b986b695b983b25394a16491a09140915361b261b061603194a063b8b398a196b986b186b695b983b0836083b953a062869163918091609140919561526132612190 box27928_14_gram19_run0_eq (box27928_14_gram19_run32_eq)

def box27928_14_gram19 : Tree 12 := .close 41 0x42b7b472429194a0b490b29042b7b496b986b695b983b25394a16491a09140915361b261b061603194a063b8b398a196b986b186b695b983b0836083b953a062869163918091609140919561526132612190
private theorem box27928_14_gram19_checked : box27928_14_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram19_run (by decide +kernel)

private def box27928_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram18_right.bind (run row27928Orientation.signs 31 0x642042b7b25340915361b490b398b98394a14091b06194a0a196b386b186b695b165b983b083b953a0628691649163916091409195615261326160312190))).map Grid.toRows)
private def box27928_14_gram20_run0 : Option (Grid 12) := box27928_14_gram20_run0Rows.map Grid.ofRows
private theorem box27928_14_gram20_run0_eq : (box27928_14_gram18_right.bind (run row27928Orientation.signs 31 0x642042b7b25340915361b490b398b98394a14091b06194a0a196b386b186b695b165b983b083b953a0628691649163916091409195615261326160312190)) = box27928_14_gram20_run0 := by decide +kernel

private theorem box27928_14_gram20_run : box27928_14_gram18_right.bind (run row27928Orientation.signs 31 0x642042b7b25340915361b490b398b98394a14091b06194a0a196b386b186b695b165b983b083b953a0628691649163916091409195615261326160312190) = box27928_14_gram20_run0 :=
  box27928_14_gram20_run0_eq

def box27928_14_gram20 : Tree 12 := .close 31 0x642042b7b25340915361b490b398b98394a14091b06194a0a196b386b186b695b165b983b083b953a0628691649163916091409195615261326160312190
private theorem box27928_14_gram20_checked : box27928_14_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram20_run (by decide +kernel)

def box27928_14_gram18 : Tree 12 := .split 19 0xb398a296b986b695b983908394a18691a2918091b398a196b1658193b9539561926190312190 1 6 (89309152686034) box27928_14_gram19 box27928_14_gram20
private theorem box27928_14_gram18_checked : box27928_14_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram18_run box27928_14_gram18_left_eq box27928_14_gram18_right_eq box27928_14_gram19_checked box27928_14_gram20_checked

def box27928_14_gram16 : Tree 12 := .split 11 0xb398b983b398b983b398b983b398b953956195215261 1 9 (43110380754156) box27928_14_gram17 box27928_14_gram18
private theorem box27928_14_gram16_checked : box27928_14_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram16_run box27928_14_gram16_left_eq box27928_14_gram16_right_eq box27928_14_gram17_checked box27928_14_gram18_checked

def box27928_14_gram12 : Tree 12 := .split 1 0x8193 1 6 (80661896910702) box27928_14_gram13 box27928_14_gram16
private theorem box27928_14_gram12_checked : box27928_14_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram12_run box27928_14_gram12_left_eq box27928_14_gram12_right_eq box27928_14_gram13_checked box27928_14_gram16_checked

private def box27928_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram11_right.bind (run row27928Orientation.signs 14 0x95218410a0915261a062a29160912190a19681936083869180919031))).map Grid.toRows)
private def box27928_14_gram21_run0 : Option (Grid 12) := box27928_14_gram21_run0Rows.map Grid.ofRows
private theorem box27928_14_gram21_run0_eq : (box27928_14_gram11_right.bind (run row27928Orientation.signs 14 0x95218410a0915261a062a29160912190a19681936083869180919031)) = box27928_14_gram21_run0 := by decide +kernel

private theorem box27928_14_gram21_run : box27928_14_gram11_right.bind (run row27928Orientation.signs 14 0x95218410a0915261a062a29160912190a19681936083869180919031) = box27928_14_gram21_run0 :=
  box27928_14_gram21_run0_eq

private def box27928_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram21_run0 0 0 1 6 (80661896910702) false).map Grid.toRows)
private def box27928_14_gram21_left : Option (Grid 12) := box27928_14_gram21_leftRows.map Grid.ofRows
private theorem box27928_14_gram21_left_eq : splitChild? row27928Orientation.signs box27928_14_gram21_run0 0 0 1 6 (80661896910702) false = box27928_14_gram21_left := by decide +kernel

private def box27928_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram21_run0 0 0 1 6 (80661896910702) true).map Grid.toRows)
private def box27928_14_gram21_right : Option (Grid 12) := box27928_14_gram21_rightRows.map Grid.ofRows
private theorem box27928_14_gram21_right_eq : splitChild? row27928Orientation.signs box27928_14_gram21_run0 0 0 1 6 (80661896910702) true = box27928_14_gram21_right := by decide +kernel

private def box27928_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram21_left.bind (run row27928Orientation.signs 12 0x8493a0624391409194a18561a296a1968691609192616031))).map Grid.toRows)
private def box27928_14_gram22_run0 : Option (Grid 12) := box27928_14_gram22_run0Rows.map Grid.ofRows
private theorem box27928_14_gram22_run0_eq : (box27928_14_gram21_left.bind (run row27928Orientation.signs 12 0x8493a0624391409194a18561a296a1968691609192616031)) = box27928_14_gram22_run0 := by decide +kernel

private theorem box27928_14_gram22_run : box27928_14_gram21_left.bind (run row27928Orientation.signs 12 0x8493a0624391409194a18561a296a1968691609192616031) = box27928_14_gram22_run0 :=
  box27928_14_gram22_run0_eq

private def box27928_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram22_run0 0 0 1 9 (63896104601122) false).map Grid.toRows)
private def box27928_14_gram22_left : Option (Grid 12) := box27928_14_gram22_leftRows.map Grid.ofRows
private theorem box27928_14_gram22_left_eq : splitChild? row27928Orientation.signs box27928_14_gram22_run0 0 0 1 9 (63896104601122) false = box27928_14_gram22_left := by decide +kernel

private def box27928_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram22_run0 0 0 1 9 (63896104601122) true).map Grid.toRows)
private def box27928_14_gram22_right : Option (Grid 12) := box27928_14_gram22_rightRows.map Grid.ofRows
private theorem box27928_14_gram22_right_eq : splitChild? row27928Orientation.signs box27928_14_gram22_run0 0 0 1 9 (63896104601122) true = box27928_14_gram22_right := by decide +kernel

private def box27928_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram22_left.bind (run row27928Orientation.signs 32 0x10939062604242916091409121909240942042b7b2749083649142918091409194a0b490b2902190b986b695b983b0839083a091809140919261b05194a021909510b398b986b186b695b9839083a091809140919261506194a09510b398b986b695b98390838691a091809160914091506194a02190b398a196b986b6858193908360838563a062869163918091609140919561903194a0))).map Grid.toRows)
private def box27928_14_gram23_run0 : Option (Grid 12) := box27928_14_gram23_run0Rows.map Grid.ofRows
private theorem box27928_14_gram23_run0_eq : (box27928_14_gram22_left.bind (run row27928Orientation.signs 32 0x10939062604242916091409121909240942042b7b2749083649142918091409194a0b490b2902190b986b695b983b0839083a091809140919261b05194a021909510b398b986b186b695b9839083a091809140919261506194a09510b398b986b695b98390838691a091809160914091506194a02190b398a196b986b6858193908360838563a062869163918091609140919561903194a0)) = box27928_14_gram23_run0 := by decide +kernel

private def box27928_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram23_run0.bind (run row27928Orientation.signs 32 0x10939062604242916091409121909240942042b7b2749083649142918091409194a0b490b2902190b986b695b983b0839083a091809140919261b05194a021909510b398b986b186b695b9839083a0918091409192615061))).map Grid.toRows)
private def box27928_14_gram23_run32 : Option (Grid 12) := box27928_14_gram23_run32Rows.map Grid.ofRows
private theorem box27928_14_gram23_run32_eq : (box27928_14_gram23_run0.bind (run row27928Orientation.signs 32 0x10939062604242916091409121909240942042b7b2749083649142918091409194a0b490b2902190b986b695b983b0839083a091809140919261b05194a021909510b398b986b186b695b9839083a0918091409192615061)) = box27928_14_gram23_run32 := by decide +kernel

private def box27928_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram23_run32.bind (run row27928Orientation.signs 12 0x10939062604242916091409121909240942042b7b2749083))).map Grid.toRows)
private def box27928_14_gram23_run64 : Option (Grid 12) := box27928_14_gram23_run64Rows.map Grid.ofRows
private theorem box27928_14_gram23_run64_eq : (box27928_14_gram23_run32.bind (run row27928Orientation.signs 12 0x10939062604242916091409121909240942042b7b2749083)) = box27928_14_gram23_run64 := by decide +kernel

private theorem box27928_14_gram23_run : box27928_14_gram22_left.bind (run row27928Orientation.signs 76 0x10939062604242916091409121909240942042b7b2749083649142918091409194a0b490b2902190b986b695b983b0839083a091809140919261b05194a021909510b398b986b186b695b9839083a091809140919261506194a09510b398b986b695b98390838691a091809160914091506194a02190b398a196b986b6858193908360838563a062869163918091609140919561903194a0) = box27928_14_gram23_run64 :=
  run_from_eq row27928Orientation.signs 32 44 0x10939062604242916091409121909240942042b7b2749083649142918091409194a0b490b2902190b986b695b983b0839083a091809140919261b05194a021909510b398b986b186b695b9839083a091809140919261506194a09510b398b986b695b98390838691a091809160914091506194a02190b398a196b986b6858193908360838563a062869163918091609140919561903194a0 box27928_14_gram23_run0_eq (run_from_eq row27928Orientation.signs 32 12 0x10939062604242916091409121909240942042b7b2749083649142918091409194a0b490b2902190b986b695b983b0839083a091809140919261b05194a021909510b398b986b186b695b9839083a0918091409192615061 box27928_14_gram23_run32_eq (box27928_14_gram23_run64_eq))

def box27928_14_gram23 : Tree 12 := .close 76 0x10939062604242916091409121909240942042b7b2749083649142918091409194a0b490b2902190b986b695b983b0839083a091809140919261b05194a021909510b398b986b186b695b9839083a091809140919261506194a09510b398b986b695b98390838691a091809160914091506194a02190b398a196b986b6858193908360838563a062869163918091609140919561903194a0
private theorem box27928_14_gram23_checked : box27928_14_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram23_run (by decide +kernel)

private def box27928_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram22_right.bind (run row27928Orientation.signs 32 0x827484728491829142919481219092408240942084b74287874284914291409184b742b7b283874294a0b490b94084b742b7b386b6958764b983b283a0627642849164918291b05194a0b4902190a296b986b386b186b0a5b695b983a06242913291409192618261326194a02190a296b986b386b685a062409185619261852194a02190b398a296ba8686918291a0918091409192615261506194a02190a596a1968193b083a06263916091409195619261903194a02190))).map Grid.toRows)
private def box27928_14_gram24_run0 : Option (Grid 12) := box27928_14_gram24_run0Rows.map Grid.ofRows
private theorem box27928_14_gram24_run0_eq : (box27928_14_gram22_right.bind (run row27928Orientation.signs 32 0x827484728491829142919481219092408240942084b74287874284914291409184b742b7b283874294a0b490b94084b742b7b386b6958764b983b283a0627642849164918291b05194a0b4902190a296b986b386b186b0a5b695b983a06242913291409192618261326194a02190a296b986b386b685a062409185619261852194a02190b398a296ba8686918291a0918091409192615261506194a02190a596a1968193b083a06263916091409195619261903194a02190)) = box27928_14_gram24_run0 := by decide +kernel

private def box27928_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram24_run0.bind (run row27928Orientation.signs 32 0x827484728491829142919481219092408240942084b74287874284914291409184b742b7b283874294a0b490b94084b742b7b386b6958764b983b283a0627642849164918291b05194a0b4902190a296b986b386b186b0a5b695b983a06242913291409192618261326194a02190a296b986b386b685a062))).map Grid.toRows)
private def box27928_14_gram24_run32 : Option (Grid 12) := box27928_14_gram24_run32Rows.map Grid.ofRows
private theorem box27928_14_gram24_run32_eq : (box27928_14_gram24_run0.bind (run row27928Orientation.signs 32 0x827484728491829142919481219092408240942084b74287874284914291409184b742b7b283874294a0b490b94084b742b7b386b6958764b983b283a0627642849164918291b05194a0b4902190a296b986b386b186b0a5b695b983a06242913291409192618261326194a02190a296b986b386b685a062)) = box27928_14_gram24_run32 := by decide +kernel

private def box27928_14_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram24_run32.bind (run row27928Orientation.signs 28 0x827484728491829142919481219092408240942084b74287874284914291409184b742b7b283874294a0b490b94084b742b7b386b6958764))).map Grid.toRows)
private def box27928_14_gram24_run64 : Option (Grid 12) := box27928_14_gram24_run64Rows.map Grid.ofRows
private theorem box27928_14_gram24_run64_eq : (box27928_14_gram24_run32.bind (run row27928Orientation.signs 28 0x827484728491829142919481219092408240942084b74287874284914291409184b742b7b283874294a0b490b94084b742b7b386b6958764)) = box27928_14_gram24_run64 := by decide +kernel

private theorem box27928_14_gram24_run : box27928_14_gram22_right.bind (run row27928Orientation.signs 92 0x827484728491829142919481219092408240942084b74287874284914291409184b742b7b283874294a0b490b94084b742b7b386b6958764b983b283a0627642849164918291b05194a0b4902190a296b986b386b186b0a5b695b983a06242913291409192618261326194a02190a296b986b386b685a062409185619261852194a02190b398a296ba8686918291a0918091409192615261506194a02190a596a1968193b083a06263916091409195619261903194a02190) = box27928_14_gram24_run64 :=
  run_from_eq row27928Orientation.signs 32 60 0x827484728491829142919481219092408240942084b74287874284914291409184b742b7b283874294a0b490b94084b742b7b386b6958764b983b283a0627642849164918291b05194a0b4902190a296b986b386b186b0a5b695b983a06242913291409192618261326194a02190a296b986b386b685a062409185619261852194a02190b398a296ba8686918291a0918091409192615261506194a02190a596a1968193b083a06263916091409195619261903194a02190 box27928_14_gram24_run0_eq (run_from_eq row27928Orientation.signs 32 28 0x827484728491829142919481219092408240942084b74287874284914291409184b742b7b283874294a0b490b94084b742b7b386b6958764b983b283a0627642849164918291b05194a0b4902190a296b986b386b186b0a5b695b983a06242913291409192618261326194a02190a296b986b386b685a062 box27928_14_gram24_run32_eq (box27928_14_gram24_run64_eq))

def box27928_14_gram24 : Tree 12 := .close 92 0x827484728491829142919481219092408240942084b74287874284914291409184b742b7b283874294a0b490b94084b742b7b386b6958764b983b283a0627642849164918291b05194a0b4902190a296b986b386b186b0a5b695b983a06242913291409192618261326194a02190a296b986b386b685a062409185619261852194a02190b398a296ba8686918291a0918091409192615261506194a02190a596a1968193b083a06263916091409195619261903194a02190
private theorem box27928_14_gram24_checked : box27928_14_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram24_run (by decide +kernel)

def box27928_14_gram22 : Tree 12 := .split 12 0x8493a0624391409194a18561a296a1968691609192616031 1 9 (63896104601122) box27928_14_gram23 box27928_14_gram24
private theorem box27928_14_gram22_checked : box27928_14_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram22_run box27928_14_gram22_left_eq box27928_14_gram22_right_eq box27928_14_gram23_checked box27928_14_gram24_checked

private def box27928_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram21_right.bind (run row27928Orientation.signs 19 0x409194a08463a0626491439194a094a6a296b165a06286916391a29160914361926164316031))).map Grid.toRows)
private def box27928_14_gram25_run0 : Option (Grid 12) := box27928_14_gram25_run0Rows.map Grid.ofRows
private theorem box27928_14_gram25_run0_eq : (box27928_14_gram21_right.bind (run row27928Orientation.signs 19 0x409194a08463a0626491439194a094a6a296b165a06286916391a29160914361926164316031)) = box27928_14_gram25_run0 := by decide +kernel

private theorem box27928_14_gram25_run : box27928_14_gram21_right.bind (run row27928Orientation.signs 19 0x409194a08463a0626491439194a094a6a296b165a06286916391a29160914361926164316031) = box27928_14_gram25_run0 :=
  box27928_14_gram25_run0_eq

private def box27928_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram25_run0 0 0 1 9 (63896104601122) false).map Grid.toRows)
private def box27928_14_gram25_left : Option (Grid 12) := box27928_14_gram25_leftRows.map Grid.ofRows
private theorem box27928_14_gram25_left_eq : splitChild? row27928Orientation.signs box27928_14_gram25_run0 0 0 1 9 (63896104601122) false = box27928_14_gram25_left := by decide +kernel

private def box27928_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram25_run0 0 0 1 9 (63896104601122) true).map Grid.toRows)
private def box27928_14_gram25_right : Option (Grid 12) := box27928_14_gram25_rightRows.map Grid.ofRows
private theorem box27928_14_gram25_right_eq : splitChild? row27928Orientation.signs box27928_14_gram25_run0 0 0 1 9 (63896104601122) true = box27928_14_gram25_right := by decide +kernel

private def box27928_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram25_left.bind (run row27928Orientation.signs 32 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b061506194a0b49021909510a296b386b186b0a5b685b983b08390836083a062809160914091856192615061852194a02190a296ba86b386b685908360835263a062869182913291a09180916091409185619261852194a02190b398a596a296a196819390835263b953a062869163918291329180916091409195619261903194a02190))).map Grid.toRows)
private def box27928_14_gram26_run0 : Option (Grid 12) := box27928_14_gram26_run0Rows.map Grid.ofRows
private theorem box27928_14_gram26_run0_eq : (box27928_14_gram25_left.bind (run row27928Orientation.signs 32 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b061506194a0b49021909510a296b386b186b0a5b685b983b08390836083a062809160914091856192615061852194a02190a296ba86b386b685908360835263a062869182913291a09180916091409185619261852194a02190b398a596a296a196819390835263b953a062869163918291329180916091409195619261903194a02190)) = box27928_14_gram26_run0 := by decide +kernel

private def box27928_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram26_run0.bind (run row27928Orientation.signs 32 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b061506194a0b49021909510a296b386b186b0a5b685b983b08390836083a062809160914091856192615061852194a02190a296ba86b386b685908360835263a0628691))).map Grid.toRows)
private def box27928_14_gram26_run32 : Option (Grid 12) := box27928_14_gram26_run32Rows.map Grid.ofRows
private theorem box27928_14_gram26_run32_eq : (box27928_14_gram26_run0.bind (run row27928Orientation.signs 32 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b061506194a0b49021909510a296b386b186b0a5b685b983b08390836083a062809160914091856192615061852194a02190a296ba86b386b685908360835263a0628691)) = box27928_14_gram26_run32 := by decide +kernel

private def box27928_14_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram26_run32.bind (run row27928Orientation.signs 32 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b0615061))).map Grid.toRows)
private def box27928_14_gram26_run64 : Option (Grid 12) := box27928_14_gram26_run64Rows.map Grid.ofRows
private theorem box27928_14_gram26_run64_eq : (box27928_14_gram26_run32.bind (run row27928Orientation.signs 32 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b0615061)) = box27928_14_gram26_run64 := by decide +kernel

private def box27928_14_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram26_run64.bind (run row27928Orientation.signs 32 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a091))).map Grid.toRows)
private def box27928_14_gram26_run96 : Option (Grid 12) := box27928_14_gram26_run96Rows.map Grid.ofRows
private theorem box27928_14_gram26_run96_eq : (box27928_14_gram26_run64.bind (run row27928Orientation.signs 32 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a091)) = box27928_14_gram26_run96 := by decide +kernel

private def box27928_14_gram26_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram26_run96.bind (run row27928Orientation.signs 32 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b083))).map Grid.toRows)
private def box27928_14_gram26_run128 : Option (Grid 12) := box27928_14_gram26_run128Rows.map Grid.ofRows
private theorem box27928_14_gram26_run128_eq : (box27928_14_gram26_run96.bind (run row27928Orientation.signs 32 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b083)) = box27928_14_gram26_run128 := by decide +kernel

private def box27928_14_gram26_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram26_run128.bind (run row27928Orientation.signs 9 0xb094b084b983b472b9428491429140919481))).map Grid.toRows)
private def box27928_14_gram26_run160 : Option (Grid 12) := box27928_14_gram26_run160Rows.map Grid.ofRows
private theorem box27928_14_gram26_run160_eq : (box27928_14_gram26_run128.bind (run row27928Orientation.signs 9 0xb094b084b983b472b9428491429140919481)) = box27928_14_gram26_run160 := by decide +kernel

private theorem box27928_14_gram26_run : box27928_14_gram25_left.bind (run row27928Orientation.signs 169 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b061506194a0b49021909510a296b386b186b0a5b685b983b08390836083a062809160914091856192615061852194a02190a296ba86b386b685908360835263a062869182913291a09180916091409185619261852194a02190b398a596a296a196819390835263b953a062869163918291329180916091409195619261903194a02190) = box27928_14_gram26_run160 :=
  run_from_eq row27928Orientation.signs 32 137 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b061506194a0b49021909510a296b386b186b0a5b685b983b08390836083a062809160914091856192615061852194a02190a296ba86b386b685908360835263a062869182913291a09180916091409185619261852194a02190b398a596a296a196819390835263b953a062869163918291329180916091409195619261903194a02190 box27928_14_gram26_run0_eq (run_from_eq row27928Orientation.signs 32 105 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b061506194a0b49021909510a296b386b186b0a5b685b983b08390836083a062809160914091856192615061852194a02190a296ba86b386b685908360835263a0628691 box27928_14_gram26_run32_eq (run_from_eq row27928Orientation.signs 32 73 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b0615061 box27928_14_gram26_run64_eq (run_from_eq row27928Orientation.signs 32 41 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a091 box27928_14_gram26_run96_eq (run_from_eq row27928Orientation.signs 32 9 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b083 box27928_14_gram26_run128_eq (box27928_14_gram26_run160_eq)))))

def box27928_14_gram26 : Tree 12 := .close 169 0xb094b084b983b472b9428491429140919481b4902190b940942084b742b7b386b695b274b983b2839083b082b47287428491829142913291809194a0b4902190951084b742b7b386b695b274b983b283b0839083b082b472a062874284918291429180916091409192613261506194a0b4902190951042b7b386b695b274b983b283b08390836083a062829142913291a09180916091409194a0b4902190951042b7a296b386b6958764b983b283b08390836083a062764284916491829142913291a09180916091409192613261b061506194a0b49021909510a296b386b186b0a5b685b983b08390836083a062809160914091856192615061852194a02190a296ba86b386b685908360835263a062869182913291a09180916091409185619261852194a02190b398a596a296a196819390835263b953a062869163918291329180916091409195619261903194a02190
private theorem box27928_14_gram26_checked : box27928_14_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram26_run (by decide +kernel)

private def box27928_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram25_right.bind (run row27928Orientation.signs 32 0x847687b575b37632753284916491856186218521532194a021903210b386b68587647364b3827382a0627642869184916491439182914291329140918561926152618621852194a021903210a296219681935263a06286916391829132916091409194619261903194a02190))).map Grid.toRows)
private def box27928_14_gram27_run0 : Option (Grid 12) := box27928_14_gram27_run0Rows.map Grid.ofRows
private theorem box27928_14_gram27_run0_eq : (box27928_14_gram25_right.bind (run row27928Orientation.signs 32 0x847687b575b37632753284916491856186218521532194a021903210b386b68587647364b3827382a0627642869184916491439182914291329140918561926152618621852194a021903210a296219681935263a06286916391829132916091409194619261903194a02190)) = box27928_14_gram27_run0 := by decide +kernel

private def box27928_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram27_run0.bind (run row27928Orientation.signs 22 0x847687b575b37632753284916491856186218521532194a021903210b386b68587647364b3827382a0627642))).map Grid.toRows)
private def box27928_14_gram27_run32 : Option (Grid 12) := box27928_14_gram27_run32Rows.map Grid.ofRows
private theorem box27928_14_gram27_run32_eq : (box27928_14_gram27_run0.bind (run row27928Orientation.signs 22 0x847687b575b37632753284916491856186218521532194a021903210b386b68587647364b3827382a0627642)) = box27928_14_gram27_run32 := by decide +kernel

private theorem box27928_14_gram27_run : box27928_14_gram25_right.bind (run row27928Orientation.signs 54 0x847687b575b37632753284916491856186218521532194a021903210b386b68587647364b3827382a0627642869184916491439182914291329140918561926152618621852194a021903210a296219681935263a06286916391829132916091409194619261903194a02190) = box27928_14_gram27_run32 :=
  run_from_eq row27928Orientation.signs 32 22 0x847687b575b37632753284916491856186218521532194a021903210b386b68587647364b3827382a0627642869184916491439182914291329140918561926152618621852194a021903210a296219681935263a06286916391829132916091409194619261903194a02190 box27928_14_gram27_run0_eq (box27928_14_gram27_run32_eq)

def box27928_14_gram27 : Tree 12 := .close 54 0x847687b575b37632753284916491856186218521532194a021903210b386b68587647364b3827382a0627642869184916491439182914291329140918561926152618621852194a021903210a296219681935263a06286916391829132916091409194619261903194a02190
private theorem box27928_14_gram27_checked : box27928_14_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram27_run (by decide +kernel)

def box27928_14_gram25 : Tree 12 := .split 19 0x409194a08463a0626491439194a094a6a296b165a06286916391a29160914361926164316031 1 9 (63896104601122) box27928_14_gram26 box27928_14_gram27
private theorem box27928_14_gram25_checked : box27928_14_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram25_run box27928_14_gram25_left_eq box27928_14_gram25_right_eq box27928_14_gram26_checked box27928_14_gram27_checked

def box27928_14_gram21 : Tree 12 := .split 14 0x95218410a0915261a062a29160912190a19681936083869180919031 1 6 (80661896910702) box27928_14_gram22 box27928_14_gram25
private theorem box27928_14_gram21_checked : box27928_14_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram21_run box27928_14_gram21_left_eq box27928_14_gram21_right_eq box27928_14_gram22_checked box27928_14_gram25_checked

def box27928_14_gram11 : Tree 12 := .split 0 0x0 1 9 (53503242677639) box27928_14_gram12 box27928_14_gram21
theorem box27928_14_gram11_checked : box27928_14_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram11_run box27928_14_gram11_left_eq box27928_14_gram11_right_eq box27928_14_gram12_checked box27928_14_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
