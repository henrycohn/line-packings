module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds

/-! # Gram checks for row 27928 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram11_left.bind (run row27928Orientation.signs 1 0x8193))).map Grid.toRows)
private def box27928_15_gram12_run0 : Option (Grid 12) := box27928_15_gram12_run0Rows.map Grid.ofRows
private theorem box27928_15_gram12_run0_eq : (box27928_15_gram11_left.bind (run row27928Orientation.signs 1 0x8193)) = box27928_15_gram12_run0 := by decide +kernel

private theorem box27928_15_gram12_run : box27928_15_gram11_left.bind (run row27928Orientation.signs 1 0x8193) = box27928_15_gram12_run0 :=
  box27928_15_gram12_run0_eq

private def box27928_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram12_run0 0 0 1 6 (81703806508560) false).map Grid.toRows)
private def box27928_15_gram12_left : Option (Grid 12) := box27928_15_gram12_leftRows.map Grid.ofRows
private theorem box27928_15_gram12_left_eq : splitChild? row27928Orientation.signs box27928_15_gram12_run0 0 0 1 6 (81703806508560) false = box27928_15_gram12_left := by decide +kernel

private def box27928_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram12_run0 0 0 1 6 (81703806508560) true).map Grid.toRows)
private def box27928_15_gram12_right : Option (Grid 12) := box27928_15_gram12_rightRows.map Grid.ofRows
private theorem box27928_15_gram12_right_eq : splitChild? row27928Orientation.signs box27928_15_gram12_run0 0 0 1 6 (81703806508560) true = box27928_15_gram12_right := by decide +kernel

private def box27928_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram12_left.bind (run row27928Orientation.signs 32 0x63b8b698b398b986b9838691b698b398b986b983b698b398b986b9838163869163b8b398b986b695b9838163b6539561951063a994a1a3915061603163b8b398a196b986b68585638691))).map Grid.toRows)
private def box27928_15_gram13_run0 : Option (Grid 12) := box27928_15_gram13_run0Rows.map Grid.ofRows
private theorem box27928_15_gram13_run0_eq : (box27928_15_gram12_left.bind (run row27928Orientation.signs 32 0x63b8b698b398b986b9838691b698b398b986b983b698b398b986b9838163869163b8b398b986b695b9838163b6539561951063a994a1a3915061603163b8b398a196b986b68585638691)) = box27928_15_gram13_run0 := by decide +kernel

private def box27928_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram13_run0.bind (run row27928Orientation.signs 5 0x63b8b698b398b986b983))).map Grid.toRows)
private def box27928_15_gram13_run32 : Option (Grid 12) := box27928_15_gram13_run32Rows.map Grid.ofRows
private theorem box27928_15_gram13_run32_eq : (box27928_15_gram13_run0.bind (run row27928Orientation.signs 5 0x63b8b698b398b986b983)) = box27928_15_gram13_run32 := by decide +kernel

private theorem box27928_15_gram13_run : box27928_15_gram12_left.bind (run row27928Orientation.signs 37 0x63b8b698b398b986b9838691b698b398b986b983b698b398b986b9838163869163b8b398b986b695b9838163b6539561951063a994a1a3915061603163b8b398a196b986b68585638691) = box27928_15_gram13_run32 :=
  run_from_eq row27928Orientation.signs 32 5 0x63b8b698b398b986b9838691b698b398b986b983b698b398b986b9838163869163b8b398b986b695b9838163b6539561951063a994a1a3915061603163b8b398a196b986b68585638691 box27928_15_gram13_run0_eq (box27928_15_gram13_run32_eq)

private def box27928_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram13_run32 0 0 1 9 (44022928444318) false).map Grid.toRows)
private def box27928_15_gram13_left : Option (Grid 12) := box27928_15_gram13_leftRows.map Grid.ofRows
private theorem box27928_15_gram13_left_eq : splitChild? row27928Orientation.signs box27928_15_gram13_run32 0 0 1 9 (44022928444318) false = box27928_15_gram13_left := by decide +kernel

private def box27928_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram13_run32 0 0 1 9 (44022928444318) true).map Grid.toRows)
private def box27928_15_gram13_right : Option (Grid 12) := box27928_15_gram13_rightRows.map Grid.ofRows
private theorem box27928_15_gram13_right_eq : splitChild? row27928Orientation.signs box27928_15_gram13_run32 0 0 1 9 (44022928444318) true = box27928_15_gram13_right := by decide +kernel

private def box27928_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram13_left.bind (run row27928Orientation.signs 5 0x916363b8b65386916391))).map Grid.toRows)
private def box27928_15_gram14_run0 : Option (Grid 12) := box27928_15_gram14_run0Rows.map Grid.ofRows
private theorem box27928_15_gram14_run0_eq : (box27928_15_gram13_left.bind (run row27928Orientation.signs 5 0x916363b8b65386916391)) = box27928_15_gram14_run0 := by decide +kernel

private theorem box27928_15_gram14_run : box27928_15_gram13_left.bind (run row27928Orientation.signs 5 0x916363b8b65386916391) = box27928_15_gram14_run0 :=
  box27928_15_gram14_run0_eq

def box27928_15_gram14 : Tree 12 := .close 5 0x916363b8b65386916391
private theorem box27928_15_gram14_checked : box27928_15_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box27928_15_gram14_run (by decide +kernel)

private def box27928_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram13_right.bind (run row27928Orientation.signs 32 0x642042b74091b261603194a0b490b29063b8b986b983b0839083b65394a186916491a09180914091b05194a063a9b698b398b196a196b9868193b9838691a3914291a09140915061a03190316031))).map Grid.toRows)
private def box27928_15_gram15_run0 : Option (Grid 12) := box27928_15_gram15_run0Rows.map Grid.ofRows
private theorem box27928_15_gram15_run0_eq : (box27928_15_gram13_right.bind (run row27928Orientation.signs 32 0x642042b74091b261603194a0b490b29063b8b986b983b0839083b65394a186916491a09180914091b05194a063a9b698b398b196a196b9868193b9838691a3914291a09140915061a03190316031)) = box27928_15_gram15_run0 := by decide +kernel

private def box27928_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram15_run0.bind (run row27928Orientation.signs 7 0x642042b74091b261603194a0b490))).map Grid.toRows)
private def box27928_15_gram15_run32 : Option (Grid 12) := box27928_15_gram15_run32Rows.map Grid.ofRows
private theorem box27928_15_gram15_run32_eq : (box27928_15_gram15_run0.bind (run row27928Orientation.signs 7 0x642042b74091b261603194a0b490)) = box27928_15_gram15_run32 := by decide +kernel

private theorem box27928_15_gram15_run : box27928_15_gram13_right.bind (run row27928Orientation.signs 39 0x642042b74091b261603194a0b490b29063b8b986b983b0839083b65394a186916491a09180914091b05194a063a9b698b398b196a196b9868193b9838691a3914291a09140915061a03190316031) = box27928_15_gram15_run32 :=
  run_from_eq row27928Orientation.signs 32 7 0x642042b74091b261603194a0b490b29063b8b986b983b0839083b65394a186916491a09180914091b05194a063a9b698b398b196a196b9868193b9838691a3914291a09140915061a03190316031 box27928_15_gram15_run0_eq (box27928_15_gram15_run32_eq)

def box27928_15_gram15 : Tree 12 := .close 39 0x642042b74091b261603194a0b490b29063b8b986b983b0839083b65394a186916491a09180914091b05194a063a9b698b398b196a196b9868193b9838691a3914291a09140915061a03190316031
private theorem box27928_15_gram15_checked : box27928_15_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram15_run (by decide +kernel)

def box27928_15_gram13 : Tree 12 := .split 37 0x63b8b698b398b986b9838691b698b398b986b983b698b398b986b9838163869163b8b398b986b695b9838163b6539561951063a994a1a3915061603163b8b398a196b986b68585638691 1 9 (44022928444318) box27928_15_gram14 box27928_15_gram15
private theorem box27928_15_gram13_checked : box27928_15_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram13_run box27928_15_gram13_left_eq box27928_15_gram13_right_eq box27928_15_gram14_checked box27928_15_gram15_checked

private def box27928_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram12_right.bind (run row27928Orientation.signs 9 0xb398b983b398b983b398b953956195215261))).map Grid.toRows)
private def box27928_15_gram16_run0 : Option (Grid 12) := box27928_15_gram16_run0Rows.map Grid.ofRows
private theorem box27928_15_gram16_run0_eq : (box27928_15_gram12_right.bind (run row27928Orientation.signs 9 0xb398b983b398b983b398b953956195215261)) = box27928_15_gram16_run0 := by decide +kernel

private theorem box27928_15_gram16_run : box27928_15_gram12_right.bind (run row27928Orientation.signs 9 0xb398b983b398b983b398b953956195215261) = box27928_15_gram16_run0 :=
  box27928_15_gram16_run0_eq

private def box27928_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram16_run0 0 0 1 9 (44022928444318) false).map Grid.toRows)
private def box27928_15_gram16_left : Option (Grid 12) := box27928_15_gram16_leftRows.map Grid.ofRows
private theorem box27928_15_gram16_left_eq : splitChild? row27928Orientation.signs box27928_15_gram16_run0 0 0 1 9 (44022928444318) false = box27928_15_gram16_left := by decide +kernel

private def box27928_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram16_run0 0 0 1 9 (44022928444318) true).map Grid.toRows)
private def box27928_15_gram16_right : Option (Grid 12) := box27928_15_gram16_rightRows.map Grid.ofRows
private theorem box27928_15_gram16_right_eq : splitChild? row27928Orientation.signs box27928_15_gram16_run0 0 0 1 9 (44022928444318) true = box27928_15_gram16_right := by decide +kernel

private def box27928_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram16_left.bind (run row27928Orientation.signs 32 0x642042b7b274b4916491b291603163b8b198b196b986b983b653b6914291409163a9b398b986b98394a1b6918691a3912190b398b198a196b6958193b983b95395619031))).map Grid.toRows)
private def box27928_15_gram17_run0 : Option (Grid 12) := box27928_15_gram17_run0Rows.map Grid.ofRows
private theorem box27928_15_gram17_run0_eq : (box27928_15_gram16_left.bind (run row27928Orientation.signs 32 0x642042b7b274b4916491b291603163b8b198b196b986b983b653b6914291409163a9b398b986b98394a1b6918691a3912190b398b198a196b6958193b983b95395619031)) = box27928_15_gram17_run0 := by decide +kernel

private def box27928_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram17_run0.bind (run row27928Orientation.signs 2 0x642042b7))).map Grid.toRows)
private def box27928_15_gram17_run32 : Option (Grid 12) := box27928_15_gram17_run32Rows.map Grid.ofRows
private theorem box27928_15_gram17_run32_eq : (box27928_15_gram17_run0.bind (run row27928Orientation.signs 2 0x642042b7)) = box27928_15_gram17_run32 := by decide +kernel

private theorem box27928_15_gram17_run : box27928_15_gram16_left.bind (run row27928Orientation.signs 34 0x642042b7b274b4916491b291603163b8b198b196b986b983b653b6914291409163a9b398b986b98394a1b6918691a3912190b398b198a196b6958193b983b95395619031) = box27928_15_gram17_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0x642042b7b274b4916491b291603163b8b198b196b986b983b653b6914291409163a9b398b986b98394a1b6918691a3912190b398b198a196b6958193b983b95395619031 box27928_15_gram17_run0_eq (box27928_15_gram17_run32_eq)

def box27928_15_gram17 : Tree 12 := .close 34 0x642042b7b274b4916491b291603163b8b198b196b986b983b653b6914291409163a9b398b986b98394a1b6918691a3912190b398b198a196b6958193b983b95395619031
private theorem box27928_15_gram17_checked : box27928_15_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box27928_15_gram17_run (by decide +kernel)

private def box27928_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram16_right.bind (run row27928Orientation.signs 32 0xb398b986b695b983b398a296b986b695b9832190b398b986b695b9839083809192612190b398b986b695b98390838091b398b986b695b98390838091b398b986b983908394a18691a2918091b398a196b695b1658193b983b95395619031))).map Grid.toRows)
private def box27928_15_gram18_run0 : Option (Grid 12) := box27928_15_gram18_run0Rows.map Grid.ofRows
private theorem box27928_15_gram18_run0_eq : (box27928_15_gram16_right.bind (run row27928Orientation.signs 32 0xb398b986b695b983b398a296b986b695b9832190b398b986b695b9839083809192612190b398b986b695b98390838091b398b986b695b98390838091b398b986b983908394a18691a2918091b398a196b695b1658193b983b95395619031)) = box27928_15_gram18_run0 := by decide +kernel

private def box27928_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram18_run0.bind (run row27928Orientation.signs 15 0xb398b986b695b983b398a296b986b695b9832190b398b986b695b9839083))).map Grid.toRows)
private def box27928_15_gram18_run32 : Option (Grid 12) := box27928_15_gram18_run32Rows.map Grid.ofRows
private theorem box27928_15_gram18_run32_eq : (box27928_15_gram18_run0.bind (run row27928Orientation.signs 15 0xb398b986b695b983b398a296b986b695b9832190b398b986b695b9839083)) = box27928_15_gram18_run32 := by decide +kernel

private theorem box27928_15_gram18_run : box27928_15_gram16_right.bind (run row27928Orientation.signs 47 0xb398b986b695b983b398a296b986b695b9832190b398b986b695b9839083809192612190b398b986b695b98390838091b398b986b695b98390838091b398b986b983908394a18691a2918091b398a196b695b1658193b983b95395619031) = box27928_15_gram18_run32 :=
  run_from_eq row27928Orientation.signs 32 15 0xb398b986b695b983b398a296b986b695b9832190b398b986b695b9839083809192612190b398b986b695b98390838091b398b986b695b98390838091b398b986b983908394a18691a2918091b398a196b695b1658193b983b95395619031 box27928_15_gram18_run0_eq (box27928_15_gram18_run32_eq)

private def box27928_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram18_run32 0 0 1 6 (90341712267720) false).map Grid.toRows)
private def box27928_15_gram18_left : Option (Grid 12) := box27928_15_gram18_leftRows.map Grid.ofRows
private theorem box27928_15_gram18_left_eq : splitChild? row27928Orientation.signs box27928_15_gram18_run32 0 0 1 6 (90341712267720) false = box27928_15_gram18_left := by decide +kernel

private def box27928_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram18_run32 0 0 1 6 (90341712267720) true).map Grid.toRows)
private def box27928_15_gram18_right : Option (Grid 12) := box27928_15_gram18_rightRows.map Grid.ofRows
private theorem box27928_15_gram18_right_eq : splitChild? row27928Orientation.signs box27928_15_gram18_run32 0 0 1 6 (90341712267720) true = box27928_15_gram18_right := by decide +kernel

private def box27928_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram18_left.bind (run row27928Orientation.signs 30 0x6421642042b7b27442914091b490b290b98394a14091b061603194a063b8b398a196b186b695b983b0836083b953a062869164916391609140919561))).map Grid.toRows)
private def box27928_15_gram19_run0 : Option (Grid 12) := box27928_15_gram19_run0Rows.map Grid.ofRows
private theorem box27928_15_gram19_run0_eq : (box27928_15_gram18_left.bind (run row27928Orientation.signs 30 0x6421642042b7b27442914091b490b290b98394a14091b061603194a063b8b398a196b186b695b983b0836083b953a062869164916391609140919561)) = box27928_15_gram19_run0 := by decide +kernel

private theorem box27928_15_gram19_run : box27928_15_gram18_left.bind (run row27928Orientation.signs 30 0x6421642042b7b27442914091b490b290b98394a14091b061603194a063b8b398a196b186b695b983b0836083b953a062869164916391609140919561) = box27928_15_gram19_run0 :=
  box27928_15_gram19_run0_eq

def box27928_15_gram19 : Tree 12 := .close 30 0x6421642042b7b27442914091b490b290b98394a14091b061603194a063b8b398a196b186b695b983b0836083b953a062869164916391609140919561
private theorem box27928_15_gram19_checked : box27928_15_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box27928_15_gram19_run (by decide +kernel)

private def box27928_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram18_right.bind (run row27928Orientation.signs 32 0x4063406260426491439142914091942194a0942042b7b253b49142914091536163a9b398b186b695b98394a1a391a091b3985296a196b165b983b953a0628691609195614361926152613261))).map Grid.toRows)
private def box27928_15_gram20_run0 : Option (Grid 12) := box27928_15_gram20_run0Rows.map Grid.ofRows
private theorem box27928_15_gram20_run0_eq : (box27928_15_gram18_right.bind (run row27928Orientation.signs 32 0x4063406260426491439142914091942194a0942042b7b253b49142914091536163a9b398b186b695b98394a1a391a091b3985296a196b165b983b953a0628691609195614361926152613261)) = box27928_15_gram20_run0 := by decide +kernel

private def box27928_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram20_run0.bind (run row27928Orientation.signs 6 0x406340626042649143914291))).map Grid.toRows)
private def box27928_15_gram20_run32 : Option (Grid 12) := box27928_15_gram20_run32Rows.map Grid.ofRows
private theorem box27928_15_gram20_run32_eq : (box27928_15_gram20_run0.bind (run row27928Orientation.signs 6 0x406340626042649143914291)) = box27928_15_gram20_run32 := by decide +kernel

private theorem box27928_15_gram20_run : box27928_15_gram18_right.bind (run row27928Orientation.signs 38 0x4063406260426491439142914091942194a0942042b7b253b49142914091536163a9b398b186b695b98394a1a391a091b3985296a196b165b983b953a0628691609195614361926152613261) = box27928_15_gram20_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0x4063406260426491439142914091942194a0942042b7b253b49142914091536163a9b398b186b695b98394a1a391a091b3985296a196b165b983b953a0628691609195614361926152613261 box27928_15_gram20_run0_eq (box27928_15_gram20_run32_eq)

def box27928_15_gram20 : Tree 12 := .close 38 0x4063406260426491439142914091942194a0942042b7b253b49142914091536163a9b398b186b695b98394a1a391a091b3985296a196b165b983b953a0628691609195614361926152613261
private theorem box27928_15_gram20_checked : box27928_15_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram20_run (by decide +kernel)

def box27928_15_gram18 : Tree 12 := .split 47 0xb398b986b695b983b398a296b986b695b9832190b398b986b695b9839083809192612190b398b986b695b98390838091b398b986b695b98390838091b398b986b983908394a18691a2918091b398a196b695b1658193b983b95395619031 1 6 (90341712267720) box27928_15_gram19 box27928_15_gram20
private theorem box27928_15_gram18_checked : box27928_15_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box27928_15_gram18_run box27928_15_gram18_left_eq box27928_15_gram18_right_eq box27928_15_gram19_checked box27928_15_gram20_checked

def box27928_15_gram16 : Tree 12 := .split 9 0xb398b983b398b983b398b953956195215261 1 9 (44022928444318) box27928_15_gram17 box27928_15_gram18
private theorem box27928_15_gram16_checked : box27928_15_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27928_15_gram16_run box27928_15_gram16_left_eq box27928_15_gram16_right_eq box27928_15_gram17_checked box27928_15_gram18_checked

def box27928_15_gram12 : Tree 12 := .split 1 0x8193 1 6 (81703806508560) box27928_15_gram13 box27928_15_gram16
theorem box27928_15_gram12_checked : box27928_15_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram12_run box27928_15_gram12_left_eq box27928_15_gram12_right_eq box27928_15_gram13_checked box27928_15_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
