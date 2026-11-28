module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds

/-! # Gram checks for row 30300 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram60_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
private def box30300_0_gram92_run0 : Option (Grid 12) := box30300_0_gram92_run0Rows.map Grid.ofRows
private theorem box30300_0_gram92_run0_eq : (box30300_0_gram60_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_0_gram92_run0 := by decide +kernel

private theorem box30300_0_gram92_run : box30300_0_gram60_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_0_gram92_run0 :=
  box30300_0_gram92_run0_eq

private def box30300_0_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram92_run0 0 0 5 6 (109565641975001) false).map Grid.toRows)
private def box30300_0_gram92_left : Option (Grid 12) := box30300_0_gram92_leftRows.map Grid.ofRows
private theorem box30300_0_gram92_left_eq : splitChild? row30300Orientation.signs box30300_0_gram92_run0 0 0 5 6 (109565641975001) false = box30300_0_gram92_left := by decide +kernel

private def box30300_0_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram92_run0 0 0 5 6 (109565641975001) true).map Grid.toRows)
private def box30300_0_gram92_right : Option (Grid 12) := box30300_0_gram92_rightRows.map Grid.ofRows
private theorem box30300_0_gram92_right_eq : splitChild? row30300Orientation.signs box30300_0_gram92_run0 0 0 5 6 (109565641975001) true = box30300_0_gram92_right := by decide +kernel

private def box30300_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram92_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
private def box30300_0_gram93_run0 : Option (Grid 12) := box30300_0_gram93_run0Rows.map Grid.ofRows
private theorem box30300_0_gram93_run0_eq : (box30300_0_gram92_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_0_gram93_run0 := by decide +kernel

private theorem box30300_0_gram93_run : box30300_0_gram92_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_0_gram93_run0 :=
  box30300_0_gram93_run0_eq

private def box30300_0_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram93_run0 0 0 4 5 (125538168776237) false).map Grid.toRows)
private def box30300_0_gram93_left : Option (Grid 12) := box30300_0_gram93_leftRows.map Grid.ofRows
private theorem box30300_0_gram93_left_eq : splitChild? row30300Orientation.signs box30300_0_gram93_run0 0 0 4 5 (125538168776237) false = box30300_0_gram93_left := by decide +kernel

private def box30300_0_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram93_run0 0 0 4 5 (125538168776237) true).map Grid.toRows)
private def box30300_0_gram93_right : Option (Grid 12) := box30300_0_gram93_rightRows.map Grid.ofRows
private theorem box30300_0_gram93_right_eq : splitChild? row30300Orientation.signs box30300_0_gram93_run0 0 0 4 5 (125538168776237) true = box30300_0_gram93_right := by decide +kernel

private def box30300_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram93_left.bind (run row30300Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30300_0_gram94_run0 : Option (Grid 12) := box30300_0_gram94_run0Rows.map Grid.ofRows
private theorem box30300_0_gram94_run0_eq : (box30300_0_gram93_left.bind (run row30300Orientation.signs 2 0xb1949154)) = box30300_0_gram94_run0 := by decide +kernel

private theorem box30300_0_gram94_run : box30300_0_gram93_left.bind (run row30300Orientation.signs 2 0xb1949154) = box30300_0_gram94_run0 :=
  box30300_0_gram94_run0_eq

private def box30300_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram94_run0 0 0 5 6 (93573014658152) false).map Grid.toRows)
private def box30300_0_gram94_left : Option (Grid 12) := box30300_0_gram94_leftRows.map Grid.ofRows
private theorem box30300_0_gram94_left_eq : splitChild? row30300Orientation.signs box30300_0_gram94_run0 0 0 5 6 (93573014658152) false = box30300_0_gram94_left := by decide +kernel

private def box30300_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram94_run0 0 0 5 6 (93573014658152) true).map Grid.toRows)
private def box30300_0_gram94_right : Option (Grid 12) := box30300_0_gram94_rightRows.map Grid.ofRows
private theorem box30300_0_gram94_right_eq : splitChild? row30300Orientation.signs box30300_0_gram94_run0 0 0 5 6 (93573014658152) true = box30300_0_gram94_right := by decide +kernel

private def box30300_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram94_left.bind (run row30300Orientation.signs 4 0xa94293b8a265b361))).map Grid.toRows)
private def box30300_0_gram95_run0 : Option (Grid 12) := box30300_0_gram95_run0Rows.map Grid.ofRows
private theorem box30300_0_gram95_run0_eq : (box30300_0_gram94_left.bind (run row30300Orientation.signs 4 0xa94293b8a265b361)) = box30300_0_gram95_run0 := by decide +kernel

private theorem box30300_0_gram95_run : box30300_0_gram94_left.bind (run row30300Orientation.signs 4 0xa94293b8a265b361) = box30300_0_gram95_run0 :=
  box30300_0_gram95_run0_eq

private def box30300_0_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram95_run0 0 0 4 5 (117210883667957) false).map Grid.toRows)
private def box30300_0_gram95_left : Option (Grid 12) := box30300_0_gram95_leftRows.map Grid.ofRows
private theorem box30300_0_gram95_left_eq : splitChild? row30300Orientation.signs box30300_0_gram95_run0 0 0 4 5 (117210883667957) false = box30300_0_gram95_left := by decide +kernel

private def box30300_0_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram95_run0 0 0 4 5 (117210883667957) true).map Grid.toRows)
private def box30300_0_gram95_right : Option (Grid 12) := box30300_0_gram95_rightRows.map Grid.ofRows
private theorem box30300_0_gram95_right_eq : splitChild? row30300Orientation.signs box30300_0_gram95_run0 0 0 4 5 (117210883667957) true = box30300_0_gram95_right := by decide +kernel

private def box30300_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram95_left.bind (run row30300Orientation.signs 21 0x63a8a361312093a7a195216561848154a6b1a361a9413120a19581952165b19421948564a95496549154))).map Grid.toRows)
private def box30300_0_gram96_run0 : Option (Grid 12) := box30300_0_gram96_run0Rows.map Grid.ofRows
private theorem box30300_0_gram96_run0_eq : (box30300_0_gram95_left.bind (run row30300Orientation.signs 21 0x63a8a361312093a7a195216561848154a6b1a361a9413120a19581952165b19421948564a95496549154)) = box30300_0_gram96_run0 := by decide +kernel

private theorem box30300_0_gram96_run : box30300_0_gram95_left.bind (run row30300Orientation.signs 21 0x63a8a361312093a7a195216561848154a6b1a361a9413120a19581952165b19421948564a95496549154) = box30300_0_gram96_run0 :=
  box30300_0_gram96_run0_eq

private def box30300_0_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram96_run0 0 0 5 6 (85576700999728) false).map Grid.toRows)
private def box30300_0_gram96_left : Option (Grid 12) := box30300_0_gram96_leftRows.map Grid.ofRows
private theorem box30300_0_gram96_left_eq : splitChild? row30300Orientation.signs box30300_0_gram96_run0 0 0 5 6 (85576700999728) false = box30300_0_gram96_left := by decide +kernel

private def box30300_0_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram96_run0 0 0 5 6 (85576700999728) true).map Grid.toRows)
private def box30300_0_gram96_right : Option (Grid 12) := box30300_0_gram96_rightRows.map Grid.ofRows
private theorem box30300_0_gram96_right_eq : splitChild? row30300Orientation.signs box30300_0_gram96_run0 0 0 5 6 (85576700999728) true = box30300_0_gram96_right := by decide +kernel

private def box30300_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram96_left.bind (run row30300Orientation.signs 20 0x32103298319893b7b3a797b53165ba61b361a3619361925153a8b598826561949864856496549651))).map Grid.toRows)
private def box30300_0_gram97_run0 : Option (Grid 12) := box30300_0_gram97_run0Rows.map Grid.ofRows
private theorem box30300_0_gram97_run0_eq : (box30300_0_gram96_left.bind (run row30300Orientation.signs 20 0x32103298319893b7b3a797b53165ba61b361a3619361925153a8b598826561949864856496549651)) = box30300_0_gram97_run0 := by decide +kernel

private theorem box30300_0_gram97_run : box30300_0_gram96_left.bind (run row30300Orientation.signs 20 0x32103298319893b7b3a797b53165ba61b361a3619361925153a8b598826561949864856496549651) = box30300_0_gram97_run0 :=
  box30300_0_gram97_run0_eq

def box30300_0_gram97 : Tree 12 := .close 20 0x32103298319893b7b3a797b53165ba61b361a3619361925153a8b598826561949864856496549651
private theorem box30300_0_gram97_checked : box30300_0_gram97.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram96_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram97_run (by decide +kernel)

private def box30300_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram96_right.bind (run row30300Orientation.signs 32 0xa973a953938253629842a3429732976192514251a94171303120321063a85398319893b7b3a797b58195a265216575a431a461849854815472634382a6b176a1b361a36193613120321075ba63a853a872a8b598319671a5a19574658265b1652165619498648564a65496544392ba619361a941))).map Grid.toRows)
private def box30300_0_gram98_run0 : Option (Grid 12) := box30300_0_gram98_run0Rows.map Grid.ofRows
private theorem box30300_0_gram98_run0_eq : (box30300_0_gram96_right.bind (run row30300Orientation.signs 32 0xa973a953938253629842a3429732976192514251a94171303120321063a85398319893b7b3a797b58195a265216575a431a461849854815472634382a6b176a1b361a36193613120321075ba63a853a872a8b598319671a5a19574658265b1652165619498648564a65496544392ba619361a941)) = box30300_0_gram98_run0 := by decide +kernel

private def box30300_0_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram98_run0.bind (run row30300Orientation.signs 26 0xa973a953938253629842a3429732976192514251a94171303120321063a85398319893b7b3a797b58195a265216575a431a46184))).map Grid.toRows)
private def box30300_0_gram98_run32 : Option (Grid 12) := box30300_0_gram98_run32Rows.map Grid.ofRows
private theorem box30300_0_gram98_run32_eq : (box30300_0_gram98_run0.bind (run row30300Orientation.signs 26 0xa973a953938253629842a3429732976192514251a94171303120321063a85398319893b7b3a797b58195a265216575a431a46184)) = box30300_0_gram98_run32 := by decide +kernel

private theorem box30300_0_gram98_run : box30300_0_gram96_right.bind (run row30300Orientation.signs 58 0xa973a953938253629842a3429732976192514251a94171303120321063a85398319893b7b3a797b58195a265216575a431a461849854815472634382a6b176a1b361a36193613120321075ba63a853a872a8b598319671a5a19574658265b1652165619498648564a65496544392ba619361a941) = box30300_0_gram98_run32 :=
  run_from_eq row30300Orientation.signs 32 26 0xa973a953938253629842a3429732976192514251a94171303120321063a85398319893b7b3a797b58195a265216575a431a461849854815472634382a6b176a1b361a36193613120321075ba63a853a872a8b598319671a5a19574658265b1652165619498648564a65496544392ba619361a941 box30300_0_gram98_run0_eq (box30300_0_gram98_run32_eq)

def box30300_0_gram98 : Tree 12 := .close 58 0xa973a953938253629842a3429732976192514251a94171303120321063a85398319893b7b3a797b58195a265216575a431a461849854815472634382a6b176a1b361a36193613120321075ba63a853a872a8b598319671a5a19574658265b1652165619498648564a65496544392ba619361a941
private theorem box30300_0_gram98_checked : box30300_0_gram98.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram96_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram98_run (by decide +kernel)

def box30300_0_gram96 : Tree 12 := .split 21 0x63a8a361312093a7a195216561848154a6b1a361a9413120a19581952165b19421948564a95496549154 5 6 (85576700999728) box30300_0_gram97 box30300_0_gram98
private theorem box30300_0_gram96_checked : box30300_0_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram95_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram96_run box30300_0_gram96_left_eq box30300_0_gram96_right_eq box30300_0_gram97_checked box30300_0_gram98_checked

private def box30300_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram95_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b531a44382b361a3613240312075ba63a8b598216575a461843184816498544392a6b1ba61a361936140513120a1958195928574658265b1652165b194619421948564a954a654965491545042))).map Grid.toRows)
private def box30300_0_gram99_run0 : Option (Grid 12) := box30300_0_gram99_run0Rows.map Grid.ofRows
private theorem box30300_0_gram99_run0_eq : (box30300_0_gram95_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b531a44382b361a3613240312075ba63a8b598216575a461843184816498544392a6b1ba61a361936140513120a1958195928574658265b1652165b194619421948564a954a654965491545042)) = box30300_0_gram99_run0 := by decide +kernel

private def box30300_0_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram99_run0.bind (run row30300Orientation.signs 12 0x32103298319893b7b3a797b531a44382b361a36132403120))).map Grid.toRows)
private def box30300_0_gram99_run32 : Option (Grid 12) := box30300_0_gram99_run32Rows.map Grid.ofRows
private theorem box30300_0_gram99_run32_eq : (box30300_0_gram99_run0.bind (run row30300Orientation.signs 12 0x32103298319893b7b3a797b531a44382b361a36132403120)) = box30300_0_gram99_run32 := by decide +kernel

private theorem box30300_0_gram99_run : box30300_0_gram95_right.bind (run row30300Orientation.signs 44 0x32103298319893b7b3a797b531a44382b361a3613240312075ba63a8b598216575a461843184816498544392a6b1ba61a361936140513120a1958195928574658265b1652165b194619421948564a954a654965491545042) = box30300_0_gram99_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x32103298319893b7b3a797b531a44382b361a3613240312075ba63a8b598216575a461843184816498544392a6b1ba61a361936140513120a1958195928574658265b1652165b194619421948564a954a654965491545042 box30300_0_gram99_run0_eq (box30300_0_gram99_run32_eq)

def box30300_0_gram99 : Tree 12 := .close 44 0x32103298319893b7b3a797b531a44382b361a3613240312075ba63a8b598216575a461843184816498544392a6b1ba61a361936140513120a1958195928574658265b1652165b194619421948564a954a654965491545042
private theorem box30300_0_gram99_checked : box30300_0_gram99.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram95_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram99_run (by decide +kernel)

def box30300_0_gram95 : Tree 12 := .split 4 0xa94293b8a265b361 4 5 (117210883667957) box30300_0_gram96 box30300_0_gram99
private theorem box30300_0_gram95_checked : box30300_0_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram94_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram95_run box30300_0_gram95_left_eq box30300_0_gram95_right_eq box30300_0_gram96_checked box30300_0_gram99_checked

private def box30300_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram94_right.bind (run row30300Orientation.signs 32 0x32103298319893b73196b37697b5984276a1b3619361312075bab59893b797b571a5a1959285216575a4b194619421946184b864a9548154a9429842ba61b36175ba93b8b598ba868195a9859285b865b4657465a2658265b1659864b5648564a6549654))).map Grid.toRows)
private def box30300_0_gram100_run0 : Option (Grid 12) := box30300_0_gram100_run0Rows.map Grid.ofRows
private theorem box30300_0_gram100_run0_eq : (box30300_0_gram94_right.bind (run row30300Orientation.signs 32 0x32103298319893b73196b37697b5984276a1b3619361312075bab59893b797b571a5a1959285216575a4b194619421946184b864a9548154a9429842ba61b36175ba93b8b598ba868195a9859285b865b4657465a2658265b1659864b5648564a6549654)) = box30300_0_gram100_run0 := by decide +kernel

private def box30300_0_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram100_run0.bind (run row30300Orientation.signs 18 0x32103298319893b73196b37697b5984276a1b3619361312075bab59893b797b571a5a195))).map Grid.toRows)
private def box30300_0_gram100_run32 : Option (Grid 12) := box30300_0_gram100_run32Rows.map Grid.ofRows
private theorem box30300_0_gram100_run32_eq : (box30300_0_gram100_run0.bind (run row30300Orientation.signs 18 0x32103298319893b73196b37697b5984276a1b3619361312075bab59893b797b571a5a195)) = box30300_0_gram100_run32 := by decide +kernel

private theorem box30300_0_gram100_run : box30300_0_gram94_right.bind (run row30300Orientation.signs 50 0x32103298319893b73196b37697b5984276a1b3619361312075bab59893b797b571a5a1959285216575a4b194619421946184b864a9548154a9429842ba61b36175ba93b8b598ba868195a9859285b865b4657465a2658265b1659864b5648564a6549654) = box30300_0_gram100_run32 :=
  run_from_eq row30300Orientation.signs 32 18 0x32103298319893b73196b37697b5984276a1b3619361312075bab59893b797b571a5a1959285216575a4b194619421946184b864a9548154a9429842ba61b36175ba93b8b598ba868195a9859285b865b4657465a2658265b1659864b5648564a6549654 box30300_0_gram100_run0_eq (box30300_0_gram100_run32_eq)

def box30300_0_gram100 : Tree 12 := .close 50 0x32103298319893b73196b37697b5984276a1b3619361312075bab59893b797b571a5a1959285216575a4b194619421946184b864a9548154a9429842ba61b36175ba93b8b598ba868195a9859285b865b4657465a2658265b1659864b5648564a6549654
private theorem box30300_0_gram100_checked : box30300_0_gram100.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram94_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram100_run (by decide +kernel)

def box30300_0_gram94 : Tree 12 := .split 2 0xb1949154 5 6 (93573014658152) box30300_0_gram95 box30300_0_gram100
private theorem box30300_0_gram94_checked : box30300_0_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram93_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram94_run box30300_0_gram94_left_eq box30300_0_gram94_right_eq box30300_0_gram95_checked box30300_0_gram100_checked

private def box30300_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram93_right.bind (run row30300Orientation.signs 32 0x32103298319893b73196b37697b576b576a5819575a498429342b3619361312075ba93b8b59892854285ba65b86574658265b1652165b1946194219465849864b5648564a65496549154))).map Grid.toRows)
private def box30300_0_gram101_run0 : Option (Grid 12) := box30300_0_gram101_run0Rows.map Grid.ofRows
private theorem box30300_0_gram101_run0_eq : (box30300_0_gram93_right.bind (run row30300Orientation.signs 32 0x32103298319893b73196b37697b576b576a5819575a498429342b3619361312075ba93b8b59892854285ba65b86574658265b1652165b1946194219465849864b5648564a65496549154)) = box30300_0_gram101_run0 := by decide +kernel

private def box30300_0_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram101_run0.bind (run row30300Orientation.signs 5 0x32103298319893b73196))).map Grid.toRows)
private def box30300_0_gram101_run32 : Option (Grid 12) := box30300_0_gram101_run32Rows.map Grid.ofRows
private theorem box30300_0_gram101_run32_eq : (box30300_0_gram101_run0.bind (run row30300Orientation.signs 5 0x32103298319893b73196)) = box30300_0_gram101_run32 := by decide +kernel

private theorem box30300_0_gram101_run : box30300_0_gram93_right.bind (run row30300Orientation.signs 37 0x32103298319893b73196b37697b576b576a5819575a498429342b3619361312075ba93b8b59892854285ba65b86574658265b1652165b1946194219465849864b5648564a65496549154) = box30300_0_gram101_run32 :=
  run_from_eq row30300Orientation.signs 32 5 0x32103298319893b73196b37697b576b576a5819575a498429342b3619361312075ba93b8b59892854285ba65b86574658265b1652165b1946194219465849864b5648564a65496549154 box30300_0_gram101_run0_eq (box30300_0_gram101_run32_eq)

def box30300_0_gram101 : Tree 12 := .close 37 0x32103298319893b73196b37697b576b576a5819575a498429342b3619361312075ba93b8b59892854285ba65b86574658265b1652165b1946194219465849864b5648564a65496549154
private theorem box30300_0_gram101_checked : box30300_0_gram101.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram93_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram101_run (by decide +kernel)

def box30300_0_gram93 : Tree 12 := .split 1 0x5486 4 5 (125538168776237) box30300_0_gram94 box30300_0_gram101
private theorem box30300_0_gram93_checked : box30300_0_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram92_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram93_run box30300_0_gram93_left_eq box30300_0_gram93_right_eq box30300_0_gram94_checked box30300_0_gram101_checked

private def box30300_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram92_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_0_gram102_run0 : Option (Grid 12) := box30300_0_gram102_run0Rows.map Grid.ofRows
private theorem box30300_0_gram102_run0_eq : (box30300_0_gram92_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_0_gram102_run0 := by decide +kernel

private theorem box30300_0_gram102_run : box30300_0_gram92_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_0_gram102_run0 :=
  box30300_0_gram102_run0_eq

def box30300_0_gram102 : Tree 12 := .close 1 0x6054
private theorem box30300_0_gram102_checked : box30300_0_gram102.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram92_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram102_run (by decide +kernel)

def box30300_0_gram92 : Tree 12 := .split 2 0xb465a654 5 6 (109565641975001) box30300_0_gram93 box30300_0_gram102
theorem box30300_0_gram92_checked : box30300_0_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram60_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram92_run box30300_0_gram92_left_eq box30300_0_gram92_right_eq box30300_0_gram93_checked box30300_0_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
