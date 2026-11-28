module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2831_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_31_gram2832_run0 : Option (Grid 12) := box27686_31_gram2832_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2832_run0_eq : (box27686_31_gram2831_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_31_gram2832_run0 := by decide +kernel

private theorem box27686_31_gram2832_run : box27686_31_gram2831_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_31_gram2832_run0 :=
  box27686_31_gram2832_run0_eq

private def box27686_31_gram2832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2832_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram2832_left : Option (Grid 12) := box27686_31_gram2832_leftRows.map Grid.ofRows
private theorem box27686_31_gram2832_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2832_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram2832_left := by decide +kernel

private def box27686_31_gram2832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2832_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram2832_right : Option (Grid 12) := box27686_31_gram2832_rightRows.map Grid.ofRows
private theorem box27686_31_gram2832_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2832_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram2832_right := by decide +kernel

private def box27686_31_gram2833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2832_left.bind (run row27686Orientation.signs 11 0x76536372403187a375a1a471a3716371437197317031))).map Grid.toRows)
private def box27686_31_gram2833_run0 : Option (Grid 12) := box27686_31_gram2833_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2833_run0_eq : (box27686_31_gram2832_left.bind (run row27686Orientation.signs 11 0x76536372403187a375a1a471a3716371437197317031)) = box27686_31_gram2833_run0 := by decide +kernel

private theorem box27686_31_gram2833_run : box27686_31_gram2832_left.bind (run row27686Orientation.signs 11 0x76536372403187a375a1a471a3716371437197317031) = box27686_31_gram2833_run0 :=
  box27686_31_gram2833_run0_eq

private def box27686_31_gram2833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2833_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2833_left : Option (Grid 12) := box27686_31_gram2833_leftRows.map Grid.ofRows
private theorem box27686_31_gram2833_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2833_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2833_left := by decide +kernel

private def box27686_31_gram2833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2833_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2833_right : Option (Grid 12) := box27686_31_gram2833_rightRows.map Grid.ofRows
private theorem box27686_31_gram2833_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2833_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2833_right := by decide +kernel

private def box27686_31_gram2834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2833_left.bind (run row27686Orientation.signs 28 0x81939840807387a18471819363529840974084935273217380739043847140313270984084a787a3807391436372a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2834_run0 : Option (Grid 12) := box27686_31_gram2834_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2834_run0_eq : (box27686_31_gram2833_left.bind (run row27686Orientation.signs 28 0x81939840807387a18471819363529840974084935273217380739043847140313270984084a787a3807391436372a3715371437170313270)) = box27686_31_gram2834_run0 := by decide +kernel

private theorem box27686_31_gram2834_run : box27686_31_gram2833_left.bind (run row27686Orientation.signs 28 0x81939840807387a18471819363529840974084935273217380739043847140313270984084a787a3807391436372a3715371437170313270) = box27686_31_gram2834_run0 :=
  box27686_31_gram2834_run0_eq

private def box27686_31_gram2834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2834_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2834_left : Option (Grid 12) := box27686_31_gram2834_leftRows.map Grid.ofRows
private theorem box27686_31_gram2834_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2834_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2834_left := by decide +kernel

private def box27686_31_gram2834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2834_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2834_right : Option (Grid 12) := box27686_31_gram2834_rightRows.map Grid.ofRows
private theorem box27686_31_gram2834_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2834_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2834_right := by decide +kernel

private def box27686_31_gram2835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2834_left.bind (run row27686Orientation.signs 32 0x5296967595627632957163a996b8a621862186b996b861a598a396a392a3819352739173a65363525371862192a0a94061a5a675a9839783a27382735273a073a65387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2835_run0 : Option (Grid 12) := box27686_31_gram2835_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2835_run0_eq : (box27686_31_gram2834_left.bind (run row27686Orientation.signs 32 0x5296967595627632957163a996b8a621862186b996b861a598a396a392a3819352739173a65363525371862192a0a94061a5a675a9839783a27382735273a073a65387a175a182a1a471a371)) = box27686_31_gram2835_run0 := by decide +kernel

private def box27686_31_gram2835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2835_run0.bind (run row27686Orientation.signs 6 0x5296967595627632957163a9))).map Grid.toRows)
private def box27686_31_gram2835_run32 : Option (Grid 12) := box27686_31_gram2835_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2835_run32_eq : (box27686_31_gram2835_run0.bind (run row27686Orientation.signs 6 0x5296967595627632957163a9)) = box27686_31_gram2835_run32 := by decide +kernel

private theorem box27686_31_gram2835_run : box27686_31_gram2834_left.bind (run row27686Orientation.signs 38 0x5296967595627632957163a996b8a621862186b996b861a598a396a392a3819352739173a65363525371862192a0a94061a5a675a9839783a27382735273a073a65387a175a182a1a471a371) = box27686_31_gram2835_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x5296967595627632957163a996b8a621862186b996b861a598a396a392a3819352739173a65363525371862192a0a94061a5a675a9839783a27382735273a073a65387a175a182a1a471a371 box27686_31_gram2835_run0_eq (box27686_31_gram2835_run32_eq)

def box27686_31_gram2835 : Tree 12 := .close 38 0x5296967595627632957163a996b8a621862186b996b861a598a396a392a3819352739173a65363525371862192a0a94061a5a675a9839783a27382735273a073a65387a175a182a1a471a371
private theorem box27686_31_gram2835_checked : box27686_31_gram2835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2834_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2835_run (by decide +kernel)

private def box27686_31_gram2836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2834_right.bind (run row27686Orientation.signs 32 0x98b698a3967186217621a94086b996b8617598a39783827387a19671a051503186217621a940974061a58193978382735073a65376539143904363525371984043a787a3a9835273a07375a184a1a471a371))).map Grid.toRows)
private def box27686_31_gram2836_run0 : Option (Grid 12) := box27686_31_gram2836_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2836_run0_eq : (box27686_31_gram2834_right.bind (run row27686Orientation.signs 32 0x98b698a3967186217621a94086b996b8617598a39783827387a19671a051503186217621a940974061a58193978382735073a65376539143904363525371984043a787a3a9835273a07375a184a1a471a371)) = box27686_31_gram2836_run0 := by decide +kernel

private def box27686_31_gram2836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2836_run0.bind (run row27686Orientation.signs 9 0x98b698a3967186217621a94086b996b86175))).map Grid.toRows)
private def box27686_31_gram2836_run32 : Option (Grid 12) := box27686_31_gram2836_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2836_run32_eq : (box27686_31_gram2836_run0.bind (run row27686Orientation.signs 9 0x98b698a3967186217621a94086b996b86175)) = box27686_31_gram2836_run32 := by decide +kernel

private theorem box27686_31_gram2836_run : box27686_31_gram2834_right.bind (run row27686Orientation.signs 41 0x98b698a3967186217621a94086b996b8617598a39783827387a19671a051503186217621a940974061a58193978382735073a65376539143904363525371984043a787a3a9835273a07375a184a1a471a371) = box27686_31_gram2836_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b698a3967186217621a94086b996b8617598a39783827387a19671a051503186217621a940974061a58193978382735073a65376539143904363525371984043a787a3a9835273a07375a184a1a471a371 box27686_31_gram2836_run0_eq (box27686_31_gram2836_run32_eq)

def box27686_31_gram2836 : Tree 12 := .close 41 0x98b698a3967186217621a94086b996b8617598a39783827387a19671a051503186217621a940974061a58193978382735073a65376539143904363525371984043a787a3a9835273a07375a184a1a471a371
private theorem box27686_31_gram2836_checked : box27686_31_gram2836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2834_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2836_run (by decide +kernel)

def box27686_31_gram2834 : Tree 12 := .split 28 0x81939840807387a18471819363529840974084935273217380739043847140313270984084a787a3807391436372a3715371437170313270 1 10 (125664754436259) box27686_31_gram2835 box27686_31_gram2836
private theorem box27686_31_gram2834_checked : box27686_31_gram2834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2833_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2834_run box27686_31_gram2834_left_eq box27686_31_gram2834_right_eq box27686_31_gram2835_checked box27686_31_gram2836_checked

private def box27686_31_gram2837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2833_right.bind (run row27686Orientation.signs 23 0x98408471807387a1819398408493217380739043637284713270984084a787a380739143a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram2837_run0 : Option (Grid 12) := box27686_31_gram2837_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2837_run0_eq : (box27686_31_gram2833_right.bind (run row27686Orientation.signs 23 0x98408471807387a1819398408493217380739043637284713270984084a787a380739143a3716371537143717031)) = box27686_31_gram2837_run0 := by decide +kernel

private theorem box27686_31_gram2837_run : box27686_31_gram2833_right.bind (run row27686Orientation.signs 23 0x98408471807387a1819398408493217380739043637284713270984084a787a380739143a3716371537143717031) = box27686_31_gram2837_run0 :=
  box27686_31_gram2837_run0_eq

private def box27686_31_gram2837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2837_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2837_left : Option (Grid 12) := box27686_31_gram2837_leftRows.map Grid.ofRows
private theorem box27686_31_gram2837_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2837_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2837_left := by decide +kernel

private def box27686_31_gram2837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2837_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2837_right : Option (Grid 12) := box27686_31_gram2837_rightRows.map Grid.ofRows
private theorem box27686_31_gram2837_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2837_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2837_right := by decide +kernel

private def box27686_31_gram2838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2837_left.bind (run row27686Orientation.signs 32 0x8162826186b996b8617581939173967186217621984086b996b861a5917498a396a3978382738073635287a184a1a6218621a940974061a58193a273827352739173a65376539143904363525371403132a0984043a7a67597835273a073807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2838_run0 : Option (Grid 12) := box27686_31_gram2838_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2838_run0_eq : (box27686_31_gram2837_left.bind (run row27686Orientation.signs 32 0x8162826186b996b8617581939173967186217621984086b996b861a5917498a396a3978382738073635287a184a1a6218621a940974061a58193a273827352739173a65376539143904363525371403132a0984043a7a67597835273a073807387a175a182a1a471a371)) = box27686_31_gram2838_run0 := by decide +kernel

private def box27686_31_gram2838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2838_run0.bind (run row27686Orientation.signs 21 0x8162826186b996b8617581939173967186217621984086b996b861a5917498a396a39783827380736352))).map Grid.toRows)
private def box27686_31_gram2838_run32 : Option (Grid 12) := box27686_31_gram2838_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2838_run32_eq : (box27686_31_gram2838_run0.bind (run row27686Orientation.signs 21 0x8162826186b996b8617581939173967186217621984086b996b861a5917498a396a39783827380736352)) = box27686_31_gram2838_run32 := by decide +kernel

private theorem box27686_31_gram2838_run : box27686_31_gram2837_left.bind (run row27686Orientation.signs 53 0x8162826186b996b8617581939173967186217621984086b996b861a5917498a396a3978382738073635287a184a1a6218621a940974061a58193a273827352739173a65376539143904363525371403132a0984043a7a67597835273a073807387a175a182a1a471a371) = box27686_31_gram2838_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x8162826186b996b8617581939173967186217621984086b996b861a5917498a396a3978382738073635287a184a1a6218621a940974061a58193a273827352739173a65376539143904363525371403132a0984043a7a67597835273a073807387a175a182a1a471a371 box27686_31_gram2838_run0_eq (box27686_31_gram2838_run32_eq)

def box27686_31_gram2838 : Tree 12 := .close 53 0x8162826186b996b8617581939173967186217621984086b996b861a5917498a396a3978382738073635287a184a1a6218621a940974061a58193a273827352739173a65376539143904363525371403132a0984043a7a67597835273a073807387a175a182a1a471a371
private theorem box27686_31_gram2838_checked : box27686_31_gram2838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2837_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2838_run (by decide +kernel)

private def box27686_31_gram2839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2837_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175967195718621762186b996b861a598a396a397838273635287a1a6218621a940974061a58193a27382735273a65376539143904363525371403132a043a7a675a9835273a07375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2839_run0 : Option (Grid 12) := box27686_31_gram2839_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2839_run0_eq : (box27686_31_gram2837_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175967195718621762186b996b861a598a396a397838273635287a1a6218621a940974061a58193a27382735273a65376539143904363525371403132a043a7a675a9835273a07375a182a1a471a371)) = box27686_31_gram2839_run0 := by decide +kernel

private def box27686_31_gram2839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2839_run0.bind (run row27686Orientation.signs 13 0x826186b996b898b696756175967195718621762186b996b861a5))).map Grid.toRows)
private def box27686_31_gram2839_run32 : Option (Grid 12) := box27686_31_gram2839_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2839_run32_eq : (box27686_31_gram2839_run0.bind (run row27686Orientation.signs 13 0x826186b996b898b696756175967195718621762186b996b861a5)) = box27686_31_gram2839_run32 := by decide +kernel

private theorem box27686_31_gram2839_run : box27686_31_gram2837_right.bind (run row27686Orientation.signs 45 0x826186b996b898b696756175967195718621762186b996b861a598a396a397838273635287a1a6218621a940974061a58193a27382735273a65376539143904363525371403132a043a7a675a9835273a07375a182a1a471a371) = box27686_31_gram2839_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x826186b996b898b696756175967195718621762186b996b861a598a396a397838273635287a1a6218621a940974061a58193a27382735273a65376539143904363525371403132a043a7a675a9835273a07375a182a1a471a371 box27686_31_gram2839_run0_eq (box27686_31_gram2839_run32_eq)

def box27686_31_gram2839 : Tree 12 := .close 45 0x826186b996b898b696756175967195718621762186b996b861a598a396a397838273635287a1a6218621a940974061a58193a27382735273a65376539143904363525371403132a043a7a675a9835273a07375a182a1a471a371
private theorem box27686_31_gram2839_checked : box27686_31_gram2839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2837_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2839_run (by decide +kernel)

def box27686_31_gram2837 : Tree 12 := .split 23 0x98408471807387a1819398408493217380739043637284713270984084a787a380739143a3716371537143717031 1 10 (125664754436259) box27686_31_gram2838 box27686_31_gram2839
private theorem box27686_31_gram2837_checked : box27686_31_gram2837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2833_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2837_run box27686_31_gram2837_left_eq box27686_31_gram2837_right_eq box27686_31_gram2838_checked box27686_31_gram2839_checked

def box27686_31_gram2833 : Tree 12 := .split 11 0x76536372403187a375a1a471a3716371437197317031 3 7 (63243988010995) box27686_31_gram2834 box27686_31_gram2837
private theorem box27686_31_gram2833_checked : box27686_31_gram2833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2832_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2833_run box27686_31_gram2833_left_eq box27686_31_gram2833_right_eq box27686_31_gram2834_checked box27686_31_gram2837_checked

private def box27686_31_gram2840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2832_right.bind (run row27686Orientation.signs 9 0x63727051503132705073537175a1a4717031))).map Grid.toRows)
private def box27686_31_gram2840_run0 : Option (Grid 12) := box27686_31_gram2840_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2840_run0_eq : (box27686_31_gram2832_right.bind (run row27686Orientation.signs 9 0x63727051503132705073537175a1a4717031)) = box27686_31_gram2840_run0 := by decide +kernel

private theorem box27686_31_gram2840_run : box27686_31_gram2832_right.bind (run row27686Orientation.signs 9 0x63727051503132705073537175a1a4717031) = box27686_31_gram2840_run0 :=
  box27686_31_gram2840_run0_eq

private def box27686_31_gram2840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2840_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2840_left : Option (Grid 12) := box27686_31_gram2840_leftRows.map Grid.ofRows
private theorem box27686_31_gram2840_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2840_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2840_left := by decide +kernel

private def box27686_31_gram2840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2840_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2840_right : Option (Grid 12) := box27686_31_gram2840_rightRows.map Grid.ofRows
private theorem box27686_31_gram2840_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2840_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2840_right := by decide +kernel

private def box27686_31_gram2841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2840_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b6967182618621762186b996b861758193967186217621984084a7617576216175807387a1762161a58193a621984061a584938273217382a19731a62184a03270984084a761a5a2732173a0738073a6537653914390436352705150314031327043a787a35273a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2841_run0 : Option (Grid 12) := box27686_31_gram2841_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2841_run0_eq : (box27686_31_gram2840_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b6967182618621762186b996b861758193967186217621984084a7617576216175807387a1762161a58193a621984061a584938273217382a19731a62184a03270984084a761a5a2732173a0738073a6537653914390436352705150314031327043a787a35273a3715371437170313270)) = box27686_31_gram2841_run0 := by decide +kernel

private def box27686_31_gram2841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2841_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b6967182618621762186b996b861758193967186217621984084a7617576216175807387a1762161a58193a621984061a5))).map Grid.toRows)
private def box27686_31_gram2841_run32 : Option (Grid 12) := box27686_31_gram2841_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2841_run32_eq : (box27686_31_gram2841_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b6967182618621762186b996b861758193967186217621984084a7617576216175807387a1762161a58193a621984061a5)) = box27686_31_gram2841_run32 := by decide +kernel

private def box27686_31_gram2841_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2841_run32.bind (run row27686Orientation.signs 3 0x409884a798b6))).map Grid.toRows)
private def box27686_31_gram2841_run64 : Option (Grid 12) := box27686_31_gram2841_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2841_run64_eq : (box27686_31_gram2841_run32.bind (run row27686Orientation.signs 3 0x409884a798b6)) = box27686_31_gram2841_run64 := by decide +kernel

private theorem box27686_31_gram2841_run : box27686_31_gram2840_left.bind (run row27686Orientation.signs 67 0x409884a798b687a3a38287328261862186b996b898b6967182618621762186b996b861758193967186217621984084a7617576216175807387a1762161a58193a621984061a584938273217382a19731a62184a03270984084a761a5a2732173a0738073a6537653914390436352705150314031327043a787a35273a3715371437170313270) = box27686_31_gram2841_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x409884a798b687a3a38287328261862186b996b898b6967182618621762186b996b861758193967186217621984084a7617576216175807387a1762161a58193a621984061a584938273217382a19731a62184a03270984084a761a5a2732173a0738073a6537653914390436352705150314031327043a787a35273a3715371437170313270 box27686_31_gram2841_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x409884a798b687a3a38287328261862186b996b898b6967182618621762186b996b861758193967186217621984084a7617576216175807387a1762161a58193a621984061a5 box27686_31_gram2841_run32_eq (box27686_31_gram2841_run64_eq))

def box27686_31_gram2841 : Tree 12 := .close 67 0x409884a798b687a3a38287328261862186b996b898b6967182618621762186b996b861758193967186217621984084a7617576216175807387a1762161a58193a621984061a584938273217382a19731a62184a03270984084a761a5a2732173a0738073a6537653914390436352705150314031327043a787a35273a3715371437170313270
private theorem box27686_31_gram2841_checked : box27686_31_gram2841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2840_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2841_run (by decide +kernel)

private def box27686_31_gram2842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2840_right.bind (run row27686Orientation.signs 18 0x84718193984084a021738073914390434031327084a743a787a3a073a072a37143717031))).map Grid.toRows)
private def box27686_31_gram2842_run0 : Option (Grid 12) := box27686_31_gram2842_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2842_run0_eq : (box27686_31_gram2840_right.bind (run row27686Orientation.signs 18 0x84718193984084a021738073914390434031327084a743a787a3a073a072a37143717031)) = box27686_31_gram2842_run0 := by decide +kernel

private theorem box27686_31_gram2842_run : box27686_31_gram2840_right.bind (run row27686Orientation.signs 18 0x84718193984084a021738073914390434031327084a743a787a3a073a072a37143717031) = box27686_31_gram2842_run0 :=
  box27686_31_gram2842_run0_eq

private def box27686_31_gram2842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2842_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2842_left : Option (Grid 12) := box27686_31_gram2842_leftRows.map Grid.ofRows
private theorem box27686_31_gram2842_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2842_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2842_left := by decide +kernel

private def box27686_31_gram2842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2842_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2842_right : Option (Grid 12) := box27686_31_gram2842_rightRows.map Grid.ofRows
private theorem box27686_31_gram2842_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2842_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2842_right := by decide +kernel

private def box27686_31_gram2843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2842_left.bind (run row27686Orientation.signs 32 0x98b698a3967186217621a94086b996b8617598a397838273a07387a19671a05170519731503186217621a94061a58193a6537653914363525371984043a7a98382735273a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_31_gram2843_run0 : Option (Grid 12) := box27686_31_gram2843_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2843_run0_eq : (box27686_31_gram2842_left.bind (run row27686Orientation.signs 32 0x98b698a3967186217621a94086b996b8617598a397838273a07387a19671a05170519731503186217621a94061a58193a6537653914363525371984043a7a98382735273a073807387a175a184a1a471a371)) = box27686_31_gram2843_run0 := by decide +kernel

private def box27686_31_gram2843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2843_run0.bind (run row27686Orientation.signs 9 0x98b698a3967186217621a94086b996b86175))).map Grid.toRows)
private def box27686_31_gram2843_run32 : Option (Grid 12) := box27686_31_gram2843_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2843_run32_eq : (box27686_31_gram2843_run0.bind (run row27686Orientation.signs 9 0x98b698a3967186217621a94086b996b86175)) = box27686_31_gram2843_run32 := by decide +kernel

private theorem box27686_31_gram2843_run : box27686_31_gram2842_left.bind (run row27686Orientation.signs 41 0x98b698a3967186217621a94086b996b8617598a397838273a07387a19671a05170519731503186217621a94061a58193a6537653914363525371984043a7a98382735273a073807387a175a184a1a471a371) = box27686_31_gram2843_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b698a3967186217621a94086b996b8617598a397838273a07387a19671a05170519731503186217621a94061a58193a6537653914363525371984043a7a98382735273a073807387a175a184a1a471a371 box27686_31_gram2843_run0_eq (box27686_31_gram2843_run32_eq)

def box27686_31_gram2843 : Tree 12 := .close 41 0x98b698a3967186217621a94086b996b8617598a397838273a07387a19671a05170519731503186217621a94061a58193a6537653914363525371984043a7a98382735273a073807387a175a184a1a471a371
private theorem box27686_31_gram2843_checked : box27686_31_gram2843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2842_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2843_run (by decide +kernel)

private def box27686_31_gram2844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2842_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b89675617582732173807387a1967195719731862176213270984061a58493819382738073a6537653954391439043635284715371705195414031984043a787a3527387a175a184a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2844_run0 : Option (Grid 12) := box27686_31_gram2844_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2844_run0_eq : (box27686_31_gram2842_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b89675617582732173807387a1967195719731862176213270984061a58493819382738073a6537653954391439043635284715371705195414031984043a787a3527387a175a184a154a182a1a471a371)) = box27686_31_gram2844_run0 := by decide +kernel

private def box27686_31_gram2844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2844_run0.bind (run row27686Orientation.signs 16 0x409898b6967184718621762186b996b89675617582732173807387a196719571))).map Grid.toRows)
private def box27686_31_gram2844_run32 : Option (Grid 12) := box27686_31_gram2844_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2844_run32_eq : (box27686_31_gram2844_run0.bind (run row27686Orientation.signs 16 0x409898b6967184718621762186b996b89675617582732173807387a196719571)) = box27686_31_gram2844_run32 := by decide +kernel

private theorem box27686_31_gram2844_run : box27686_31_gram2842_right.bind (run row27686Orientation.signs 48 0x409898b6967184718621762186b996b89675617582732173807387a1967195719731862176213270984061a58493819382738073a6537653954391439043635284715371705195414031984043a787a3527387a175a184a154a182a1a471a371) = box27686_31_gram2844_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409898b6967184718621762186b996b89675617582732173807387a1967195719731862176213270984061a58493819382738073a6537653954391439043635284715371705195414031984043a787a3527387a175a184a154a182a1a471a371 box27686_31_gram2844_run0_eq (box27686_31_gram2844_run32_eq)

def box27686_31_gram2844 : Tree 12 := .close 48 0x409898b6967184718621762186b996b89675617582732173807387a1967195719731862176213270984061a58493819382738073a6537653954391439043635284715371705195414031984043a787a3527387a175a184a154a182a1a471a371
private theorem box27686_31_gram2844_checked : box27686_31_gram2844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2842_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2844_run (by decide +kernel)

def box27686_31_gram2842 : Tree 12 := .split 18 0x84718193984084a021738073914390434031327084a743a787a3a073a072a37143717031 1 10 (125664754436259) box27686_31_gram2843 box27686_31_gram2844
private theorem box27686_31_gram2842_checked : box27686_31_gram2842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2840_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2842_run box27686_31_gram2842_left_eq box27686_31_gram2842_right_eq box27686_31_gram2843_checked box27686_31_gram2844_checked

def box27686_31_gram2840 : Tree 12 := .split 9 0x63727051503132705073537175a1a4717031 3 7 (63243988010995) box27686_31_gram2841 box27686_31_gram2842
private theorem box27686_31_gram2840_checked : box27686_31_gram2840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2832_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2840_run box27686_31_gram2840_left_eq box27686_31_gram2840_right_eq box27686_31_gram2841_checked box27686_31_gram2842_checked

def box27686_31_gram2832 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-63048999460579) box27686_31_gram2833 box27686_31_gram2840
theorem box27686_31_gram2832_checked : box27686_31_gram2832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2831_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2832_run box27686_31_gram2832_left_eq box27686_31_gram2832_right_eq box27686_31_gram2833_checked box27686_31_gram2840_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
