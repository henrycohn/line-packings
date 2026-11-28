module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1675_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_23_gram1676_run0 : Option (Grid 12) := box27686_23_gram1676_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1676_run0_eq : (box27686_23_gram1675_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_23_gram1676_run0 := by decide +kernel

private theorem box27686_23_gram1676_run : box27686_23_gram1675_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_23_gram1676_run0 :=
  box27686_23_gram1676_run0_eq

private def box27686_23_gram1676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1676_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1676_left : Option (Grid 12) := box27686_23_gram1676_leftRows.map Grid.ofRows
private theorem box27686_23_gram1676_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1676_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1676_left := by decide +kernel

private def box27686_23_gram1676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1676_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1676_right : Option (Grid 12) := box27686_23_gram1676_rightRows.map Grid.ofRows
private theorem box27686_23_gram1676_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1676_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1676_right := by decide +kernel

private def box27686_23_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1676_left.bind (run row27686Orientation.signs 7 0x9140637240313270914343717031))).map Grid.toRows)
private def box27686_23_gram1677_run0 : Option (Grid 12) := box27686_23_gram1677_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1677_run0_eq : (box27686_23_gram1676_left.bind (run row27686Orientation.signs 7 0x9140637240313270914343717031)) = box27686_23_gram1677_run0 := by decide +kernel

private theorem box27686_23_gram1677_run : box27686_23_gram1676_left.bind (run row27686Orientation.signs 7 0x9140637240313270914343717031) = box27686_23_gram1677_run0 :=
  box27686_23_gram1677_run0_eq

private def box27686_23_gram1677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1677_run0 0 0 1 10 (128228193209665) false).map Grid.toRows)
private def box27686_23_gram1677_left : Option (Grid 12) := box27686_23_gram1677_leftRows.map Grid.ofRows
private theorem box27686_23_gram1677_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1677_run0 0 0 1 10 (128228193209665) false = box27686_23_gram1677_left := by decide +kernel

private def box27686_23_gram1677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1677_run0 0 0 1 10 (128228193209665) true).map Grid.toRows)
private def box27686_23_gram1677_right : Option (Grid 12) := box27686_23_gram1677_rightRows.map Grid.ofRows
private theorem box27686_23_gram1677_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1677_run0 0 0 1 10 (128228193209665) true = box27686_23_gram1677_right := by decide +kernel

private def box27686_23_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1677_left.bind (run row27686Orientation.signs 32 0x8193807387a1984081938073847187419840807387a18471819387a198a381939840807387a184718741819387a19840819380737653635284718741984081938471a94098408493a98352738173a0738073a051705150313270984087a3847153717051a341504184a787a380a3a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1678_run0 : Option (Grid 12) := box27686_23_gram1678_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1678_run0_eq : (box27686_23_gram1677_left.bind (run row27686Orientation.signs 32 0x8193807387a1984081938073847187419840807387a18471819387a198a381939840807387a184718741819387a19840819380737653635284718741984081938471a94098408493a98352738173a0738073a051705150313270984087a3847153717051a341504184a787a380a3a07387a175a154a1a471a371)) = box27686_23_gram1678_run0 := by decide +kernel

private def box27686_23_gram1678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1678_run0.bind (run row27686Orientation.signs 29 0x8193807387a1984081938073847187419840807387a18471819387a198a381939840807387a184718741819387a1984081938073765363528471))).map Grid.toRows)
private def box27686_23_gram1678_run32 : Option (Grid 12) := box27686_23_gram1678_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1678_run32_eq : (box27686_23_gram1678_run0.bind (run row27686Orientation.signs 29 0x8193807387a1984081938073847187419840807387a18471819387a198a381939840807387a184718741819387a1984081938073765363528471)) = box27686_23_gram1678_run32 := by decide +kernel

private theorem box27686_23_gram1678_run : box27686_23_gram1677_left.bind (run row27686Orientation.signs 61 0x8193807387a1984081938073847187419840807387a18471819387a198a381939840807387a184718741819387a19840819380737653635284718741984081938471a94098408493a98352738173a0738073a051705150313270984087a3847153717051a341504184a787a380a3a07387a175a154a1a471a371) = box27686_23_gram1678_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x8193807387a1984081938073847187419840807387a18471819387a198a381939840807387a184718741819387a19840819380737653635284718741984081938471a94098408493a98352738173a0738073a051705150313270984087a3847153717051a341504184a787a380a3a07387a175a154a1a471a371 box27686_23_gram1678_run0_eq (box27686_23_gram1678_run32_eq)

private def box27686_23_gram1678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1678_run32 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1678_left : Option (Grid 12) := box27686_23_gram1678_leftRows.map Grid.ofRows
private theorem box27686_23_gram1678_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1678_run32 0 0 3 7 (48432733406125) false = box27686_23_gram1678_left := by decide +kernel

private def box27686_23_gram1678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1678_run32 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1678_right : Option (Grid 12) := box27686_23_gram1678_rightRows.map Grid.ofRows
private theorem box27686_23_gram1678_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1678_run32 0 0 3 7 (48432733406125) true = box27686_23_gram1678_right := by decide +kernel

private def box27686_23_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1678_left.bind (run row27686Orientation.signs 32 0x529696a5a6935273956263529671957192a03270a9409740914063b996b8b39861a598a392a397835273a0739043705150314031a62186213270a94061a598a38193a983a27382732173a073a65391439043635287a1a371537143718741703132709840))).map Grid.toRows)
private def box27686_23_gram1679_run0 : Option (Grid 12) := box27686_23_gram1679_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1679_run0_eq : (box27686_23_gram1678_left.bind (run row27686Orientation.signs 32 0x529696a5a6935273956263529671957192a03270a9409740914063b996b8b39861a598a392a397835273a0739043705150314031a62186213270a94061a598a38193a983a27382732173a073a65391439043635287a1a371537143718741703132709840)) = box27686_23_gram1679_run0 := by decide +kernel

private def box27686_23_gram1679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1679_run0.bind (run row27686Orientation.signs 18 0x529696a5a6935273956263529671957192a03270a9409740914063b996b8b39861a598a3))).map Grid.toRows)
private def box27686_23_gram1679_run32 : Option (Grid 12) := box27686_23_gram1679_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1679_run32_eq : (box27686_23_gram1679_run0.bind (run row27686Orientation.signs 18 0x529696a5a6935273956263529671957192a03270a9409740914063b996b8b39861a598a3)) = box27686_23_gram1679_run32 := by decide +kernel

private theorem box27686_23_gram1679_run : box27686_23_gram1678_left.bind (run row27686Orientation.signs 50 0x529696a5a6935273956263529671957192a03270a9409740914063b996b8b39861a598a392a397835273a0739043705150314031a62186213270a94061a598a38193a983a27382732173a073a65391439043635287a1a371537143718741703132709840) = box27686_23_gram1679_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x529696a5a6935273956263529671957192a03270a9409740914063b996b8b39861a598a392a397835273a0739043705150314031a62186213270a94061a598a38193a983a27382732173a073a65391439043635287a1a371537143718741703132709840 box27686_23_gram1679_run0_eq (box27686_23_gram1679_run32_eq)

def box27686_23_gram1679 : Tree 12 := .close 50 0x529696a5a6935273956263529671957192a03270a9409740914063b996b8b39861a598a392a397835273a0739043705150314031a62186213270a94061a598a38193a983a27382732173a073a65391439043635287a1a371537143718741703132709840
private theorem box27686_23_gram1679_checked : box27686_23_gram1679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1678_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1679_run (by decide +kernel)

private def box27686_23_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1678_right.bind (run row27686Orientation.signs 32 0x98b6967597837692956287a1967195718621762198409740914096b861a598a392a381939783a27382735273917321738073904376928471874197314031a621862192a03270a94061a598a387a392a38493a9839783a27382732173a073a6539143904363528471a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1680_run0 : Option (Grid 12) := box27686_23_gram1680_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1680_run0_eq : (box27686_23_gram1678_right.bind (run row27686Orientation.signs 32 0x98b6967597837692956287a1967195718621762198409740914096b861a598a392a381939783a27382735273917321738073904376928471874197314031a621862192a03270a94061a598a387a392a38493a9839783a27382732173a073a6539143904363528471a3715371437170313270)) = box27686_23_gram1680_run0 := by decide +kernel

private def box27686_23_gram1680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1680_run0.bind (run row27686Orientation.signs 25 0x98b6967597837692956287a1967195718621762198409740914096b861a598a392a381939783a27382735273917321738073))).map Grid.toRows)
private def box27686_23_gram1680_run32 : Option (Grid 12) := box27686_23_gram1680_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1680_run32_eq : (box27686_23_gram1680_run0.bind (run row27686Orientation.signs 25 0x98b6967597837692956287a1967195718621762198409740914096b861a598a392a381939783a27382735273917321738073)) = box27686_23_gram1680_run32 := by decide +kernel

private theorem box27686_23_gram1680_run : box27686_23_gram1678_right.bind (run row27686Orientation.signs 57 0x98b6967597837692956287a1967195718621762198409740914096b861a598a392a381939783a27382735273917321738073904376928471874197314031a621862192a03270a94061a598a387a392a38493a9839783a27382732173a073a6539143904363528471a3715371437170313270) = box27686_23_gram1680_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b6967597837692956287a1967195718621762198409740914096b861a598a392a381939783a27382735273917321738073904376928471874197314031a621862192a03270a94061a598a387a392a38493a9839783a27382732173a073a6539143904363528471a3715371437170313270 box27686_23_gram1680_run0_eq (box27686_23_gram1680_run32_eq)

def box27686_23_gram1680 : Tree 12 := .close 57 0x98b6967597837692956287a1967195718621762198409740914096b861a598a392a381939783a27382735273917321738073904376928471874197314031a621862192a03270a94061a598a387a392a38493a9839783a27382732173a073a6539143904363528471a3715371437170313270
private theorem box27686_23_gram1680_checked : box27686_23_gram1680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1678_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1680_run (by decide +kernel)

def box27686_23_gram1678 : Tree 12 := .split 61 0x8193807387a1984081938073847187419840807387a18471819387a198a381939840807387a184718741819387a19840819380737653635284718741984081938471a94098408493a98352738173a0738073a051705150313270984087a3847153717051a341504184a787a380a3a07387a175a154a1a471a371 3 7 (48432733406125) box27686_23_gram1679 box27686_23_gram1680
private theorem box27686_23_gram1678_checked : box27686_23_gram1678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1677_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1678_run box27686_23_gram1678_left_eq box27686_23_gram1678_right_eq box27686_23_gram1679_checked box27686_23_gram1680_checked

private def box27686_23_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1677_right.bind (run row27686Orientation.signs 9 0x984052738073537184a787a375a1a471a371))).map Grid.toRows)
private def box27686_23_gram1681_run0 : Option (Grid 12) := box27686_23_gram1681_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1681_run0_eq : (box27686_23_gram1677_right.bind (run row27686Orientation.signs 9 0x984052738073537184a787a375a1a471a371)) = box27686_23_gram1681_run0 := by decide +kernel

private theorem box27686_23_gram1681_run : box27686_23_gram1677_right.bind (run row27686Orientation.signs 9 0x984052738073537184a787a375a1a471a371) = box27686_23_gram1681_run0 :=
  box27686_23_gram1681_run0_eq

private def box27686_23_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1681_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1681_left : Option (Grid 12) := box27686_23_gram1681_leftRows.map Grid.ofRows
private theorem box27686_23_gram1681_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1681_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1681_left := by decide +kernel

private def box27686_23_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1681_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1681_right : Option (Grid 12) := box27686_23_gram1681_rightRows.map Grid.ofRows
private theorem box27686_23_gram1681_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1681_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1681_right := by decide +kernel

private def box27686_23_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1681_left.bind (run row27686Orientation.signs 32 0x409898b6807387a196718471862176219840974096b861a581938471a62186219840914061a584939783a273827381732173807376539143904387a182a184714031a6213270984084a743a761a587a38493a2732173a6536352a37153714371973170313270))).map Grid.toRows)
private def box27686_23_gram1682_run0 : Option (Grid 12) := box27686_23_gram1682_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1682_run0_eq : (box27686_23_gram1681_left.bind (run row27686Orientation.signs 32 0x409898b6807387a196718471862176219840974096b861a581938471a62186219840914061a584939783a273827381732173807376539143904387a182a184714031a6213270984084a743a761a587a38493a2732173a6536352a37153714371973170313270)) = box27686_23_gram1682_run0 := by decide +kernel

private def box27686_23_gram1682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1682_run0.bind (run row27686Orientation.signs 19 0x409898b6807387a196718471862176219840974096b861a581938471a62186219840914061a5))).map Grid.toRows)
private def box27686_23_gram1682_run32 : Option (Grid 12) := box27686_23_gram1682_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1682_run32_eq : (box27686_23_gram1682_run0.bind (run row27686Orientation.signs 19 0x409898b6807387a196718471862176219840974096b861a581938471a62186219840914061a5)) = box27686_23_gram1682_run32 := by decide +kernel

private theorem box27686_23_gram1682_run : box27686_23_gram1681_left.bind (run row27686Orientation.signs 51 0x409898b6807387a196718471862176219840974096b861a581938471a62186219840914061a584939783a273827381732173807376539143904387a182a184714031a6213270984084a743a761a587a38493a2732173a6536352a37153714371973170313270) = box27686_23_gram1682_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409898b6807387a196718471862176219840974096b861a581938471a62186219840914061a584939783a273827381732173807376539143904387a182a184714031a6213270984084a743a761a587a38493a2732173a6536352a37153714371973170313270 box27686_23_gram1682_run0_eq (box27686_23_gram1682_run32_eq)

def box27686_23_gram1682 : Tree 12 := .close 51 0x409898b6807387a196718471862176219840974096b861a581938471a62186219840914061a584939783a273827381732173807376539143904387a182a184714031a6213270984084a743a761a587a38493a2732173a6536352a37153714371973170313270
private theorem box27686_23_gram1682_checked : box27686_23_gram1682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1681_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1682_run (by decide +kernel)

private def box27686_23_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1681_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762196b861a58193a621862198409740914061a584939783a27382738173217380739143904382a1847197414031a6213270984084a743a761a587a38493a2732173a65376536352a371537170313270))).map Grid.toRows)
private def box27686_23_gram1683_run0 : Option (Grid 12) := box27686_23_gram1683_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1683_run0_eq : (box27686_23_gram1681_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762196b861a58193a621862198409740914061a584939783a27382738173217380739143904382a1847197414031a6213270984084a743a761a587a38493a2732173a65376536352a371537170313270)) = box27686_23_gram1683_run0 := by decide +kernel

private def box27686_23_gram1683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1683_run0.bind (run row27686Orientation.signs 13 0x409898b6967184718621762196b861a58193a621862198409740))).map Grid.toRows)
private def box27686_23_gram1683_run32 : Option (Grid 12) := box27686_23_gram1683_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1683_run32_eq : (box27686_23_gram1683_run0.bind (run row27686Orientation.signs 13 0x409898b6967184718621762196b861a58193a621862198409740)) = box27686_23_gram1683_run32 := by decide +kernel

private theorem box27686_23_gram1683_run : box27686_23_gram1681_right.bind (run row27686Orientation.signs 45 0x409898b6967184718621762196b861a58193a621862198409740914061a584939783a27382738173217380739143904382a1847197414031a6213270984084a743a761a587a38493a2732173a65376536352a371537170313270) = box27686_23_gram1683_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b6967184718621762196b861a58193a621862198409740914061a584939783a27382738173217380739143904382a1847197414031a6213270984084a743a761a587a38493a2732173a65376536352a371537170313270 box27686_23_gram1683_run0_eq (box27686_23_gram1683_run32_eq)

def box27686_23_gram1683 : Tree 12 := .close 45 0x409898b6967184718621762196b861a58193a621862198409740914061a584939783a27382738173217380739143904382a1847197414031a6213270984084a743a761a587a38493a2732173a65376536352a371537170313270
private theorem box27686_23_gram1683_checked : box27686_23_gram1683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1681_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1683_run (by decide +kernel)

def box27686_23_gram1681 : Tree 12 := .split 9 0x984052738073537184a787a375a1a471a371 3 7 (48432733406125) box27686_23_gram1682 box27686_23_gram1683
private theorem box27686_23_gram1681_checked : box27686_23_gram1681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1677_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1681_run box27686_23_gram1681_left_eq box27686_23_gram1681_right_eq box27686_23_gram1682_checked box27686_23_gram1683_checked

def box27686_23_gram1677 : Tree 12 := .split 7 0x9140637240313270914343717031 1 10 (128228193209665) box27686_23_gram1678 box27686_23_gram1681
private theorem box27686_23_gram1677_checked : box27686_23_gram1677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1676_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1677_run box27686_23_gram1677_left_eq box27686_23_gram1677_right_eq box27686_23_gram1678_checked box27686_23_gram1681_checked

private def box27686_23_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1676_right.bind (run row27686Orientation.signs 5 0x63724031327043717031))).map Grid.toRows)
private def box27686_23_gram1684_run0 : Option (Grid 12) := box27686_23_gram1684_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1684_run0_eq : (box27686_23_gram1676_right.bind (run row27686Orientation.signs 5 0x63724031327043717031)) = box27686_23_gram1684_run0 := by decide +kernel

private theorem box27686_23_gram1684_run : box27686_23_gram1676_right.bind (run row27686Orientation.signs 5 0x63724031327043717031) = box27686_23_gram1684_run0 :=
  box27686_23_gram1684_run0_eq

private def box27686_23_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1684_run0 0 0 1 10 (128228193209665) false).map Grid.toRows)
private def box27686_23_gram1684_left : Option (Grid 12) := box27686_23_gram1684_leftRows.map Grid.ofRows
private theorem box27686_23_gram1684_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1684_run0 0 0 1 10 (128228193209665) false = box27686_23_gram1684_left := by decide +kernel

private def box27686_23_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1684_run0 0 0 1 10 (128228193209665) true).map Grid.toRows)
private def box27686_23_gram1684_right : Option (Grid 12) := box27686_23_gram1684_rightRows.map Grid.ofRows
private theorem box27686_23_gram1684_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1684_run0 0 0 1 10 (128228193209665) true = box27686_23_gram1684_right := by decide +kernel

private def box27686_23_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1684_left.bind (run row27686Orientation.signs 16 0x84717051984084a7527381738073507387a18173537187a387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1685_run0 : Option (Grid 12) := box27686_23_gram1685_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1685_run0_eq : (box27686_23_gram1684_left.bind (run row27686Orientation.signs 16 0x84717051984084a7527381738073507387a18173537187a387a175a1a471a371)) = box27686_23_gram1685_run0 := by decide +kernel

private theorem box27686_23_gram1685_run : box27686_23_gram1684_left.bind (run row27686Orientation.signs 16 0x84717051984084a7527381738073507387a18173537187a387a175a1a471a371) = box27686_23_gram1685_run0 :=
  box27686_23_gram1685_run0_eq

private def box27686_23_gram1685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1685_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1685_left : Option (Grid 12) := box27686_23_gram1685_leftRows.map Grid.ofRows
private theorem box27686_23_gram1685_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1685_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1685_left := by decide +kernel

private def box27686_23_gram1685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1685_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1685_right : Option (Grid 12) := box27686_23_gram1685_rightRows.map Grid.ofRows
private theorem box27686_23_gram1685_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1685_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1685_right := by decide +kernel

private def box27686_23_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1685_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621762198409140321096b861a5849397838273527381732173807376539143847197314031a62186213270984043a761a587a382a38493a2738273817321738073a653914390436352a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1686_run0 : Option (Grid 12) := box27686_23_gram1686_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1686_run0_eq : (box27686_23_gram1685_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621762198409140321096b861a5849397838273527381732173807376539143847197314031a62186213270984043a761a587a382a38493a2738273817321738073a653914390436352a3715371437170313270)) = box27686_23_gram1686_run0 := by decide +kernel

private def box27686_23_gram1686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1686_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6635296718621762198409140321096b861a5849397838273))).map Grid.toRows)
private def box27686_23_gram1686_run32 : Option (Grid 12) := box27686_23_gram1686_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1686_run32_eq : (box27686_23_gram1686_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6635296718621762198409140321096b861a5849397838273)) = box27686_23_gram1686_run32 := by decide +kernel

private theorem box27686_23_gram1686_run : box27686_23_gram1685_left.bind (run row27686Orientation.signs 48 0x63b996b8b39898b6635296718621762198409140321096b861a5849397838273527381732173807376539143847197314031a62186213270984043a761a587a382a38493a2738273817321738073a653914390436352a3715371437170313270) = box27686_23_gram1686_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b6635296718621762198409140321096b861a5849397838273527381732173807376539143847197314031a62186213270984043a761a587a382a38493a2738273817321738073a653914390436352a3715371437170313270 box27686_23_gram1686_run0_eq (box27686_23_gram1686_run32_eq)

def box27686_23_gram1686 : Tree 12 := .close 48 0x63b996b8b39898b6635296718621762198409140321096b861a5849397838273527381732173807376539143847197314031a62186213270984043a761a587a382a38493a2738273817321738073a653914390436352a3715371437170313270
private theorem box27686_23_gram1686_checked : box27686_23_gram1686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1685_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1686_run (by decide +kernel)

private def box27686_23_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1685_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671973186217621984096b861a5978382738173217380738471a62186213270984061a587a382a38493a273827321738073a6537653914390436352a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1687_run0 : Option (Grid 12) := box27686_23_gram1687_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1687_run0_eq : (box27686_23_gram1685_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671973186217621984096b861a5978382738173217380738471a62186213270984061a587a382a38493a273827321738073a6537653914390436352a3715371437170313270)) = box27686_23_gram1687_run0 := by decide +kernel

private def box27686_23_gram1687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1687_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b66375967197318621))).map Grid.toRows)
private def box27686_23_gram1687_run32 : Option (Grid 12) := box27686_23_gram1687_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1687_run32_eq : (box27686_23_gram1687_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b66375967197318621)) = box27686_23_gram1687_run32 := by decide +kernel

private theorem box27686_23_gram1687_run : box27686_23_gram1685_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b663759671973186217621984096b861a5978382738173217380738471a62186213270984061a587a382a38493a273827321738073a6537653914390436352a3715371437170313270) = box27686_23_gram1687_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b663759671973186217621984096b861a5978382738173217380738471a62186213270984061a587a382a38493a273827321738073a6537653914390436352a3715371437170313270 box27686_23_gram1687_run0_eq (box27686_23_gram1687_run32_eq)

def box27686_23_gram1687 : Tree 12 := .close 40 0x63b996b8b39898b663759671973186217621984096b861a5978382738173217380738471a62186213270984061a587a382a38493a273827321738073a6537653914390436352a3715371437170313270
private theorem box27686_23_gram1687_checked : box27686_23_gram1687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1685_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1687_run (by decide +kernel)

def box27686_23_gram1685 : Tree 12 := .split 16 0x84717051984084a7527381738073507387a18173537187a387a175a1a471a371 3 7 (48432733406125) box27686_23_gram1686 box27686_23_gram1687
private theorem box27686_23_gram1685_checked : box27686_23_gram1685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1684_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1685_run box27686_23_gram1685_left_eq box27686_23_gram1685_right_eq box27686_23_gram1686_checked box27686_23_gram1687_checked

private def box27686_23_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1684_right.bind (run row27686Orientation.signs 32 0x617576216175762161a5217376536352a621327061a5a273527321737051a621327061a5a27321735073a65363527051503132705273537170515041403143a787a175a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1688_run0 : Option (Grid 12) := box27686_23_gram1688_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1688_run0_eq : (box27686_23_gram1684_right.bind (run row27686Orientation.signs 32 0x617576216175762161a5217376536352a621327061a5a273527321737051a621327061a5a27321735073a65363527051503132705273537170515041403143a787a175a154a1a471a371)) = box27686_23_gram1688_run0 := by decide +kernel

private def box27686_23_gram1688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1688_run0.bind (run row27686Orientation.signs 5 0x617576216175762161a5))).map Grid.toRows)
private def box27686_23_gram1688_run32 : Option (Grid 12) := box27686_23_gram1688_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1688_run32_eq : (box27686_23_gram1688_run0.bind (run row27686Orientation.signs 5 0x617576216175762161a5)) = box27686_23_gram1688_run32 := by decide +kernel

private theorem box27686_23_gram1688_run : box27686_23_gram1684_right.bind (run row27686Orientation.signs 37 0x617576216175762161a5217376536352a621327061a5a273527321737051a621327061a5a27321735073a65363527051503132705273537170515041403143a787a175a154a1a471a371) = box27686_23_gram1688_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x617576216175762161a5217376536352a621327061a5a273527321737051a621327061a5a27321735073a65363527051503132705273537170515041403143a787a175a154a1a471a371 box27686_23_gram1688_run0_eq (box27686_23_gram1688_run32_eq)

private def box27686_23_gram1688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1688_run32 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1688_left : Option (Grid 12) := box27686_23_gram1688_leftRows.map Grid.ofRows
private theorem box27686_23_gram1688_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1688_run32 0 0 3 7 (48432733406125) false = box27686_23_gram1688_left := by decide +kernel

private def box27686_23_gram1688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1688_run32 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1688_right : Option (Grid 12) := box27686_23_gram1688_rightRows.map Grid.ofRows
private theorem box27686_23_gram1688_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1688_run32 0 0 3 7 (48432733406125) true = box27686_23_gram1688_right := by decide +kernel

private def box27686_23_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1688_left.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914086b961a5849382738173217380739143904382a19671705197314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a37153714371703176213270))).map Grid.toRows)
private def box27686_23_gram1689_run0 : Option (Grid 12) := box27686_23_gram1689_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1689_run0_eq : (box27686_23_gram1688_left.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914086b961a5849382738173217380739143904382a19671705197314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a37153714371703176213270)) = box27686_23_gram1689_run0 := by decide +kernel

private def box27686_23_gram1689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1689_run0.bind (run row27686Orientation.signs 14 0x86b996b898b696719731862176219840914086b961a5849382738173))).map Grid.toRows)
private def box27686_23_gram1689_run32 : Option (Grid 12) := box27686_23_gram1689_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1689_run32_eq : (box27686_23_gram1689_run0.bind (run row27686Orientation.signs 14 0x86b996b898b696719731862176219840914086b961a5849382738173)) = box27686_23_gram1689_run32 := by decide +kernel

private theorem box27686_23_gram1689_run : box27686_23_gram1688_left.bind (run row27686Orientation.signs 46 0x86b996b898b696719731862176219840914086b961a5849382738173217380739143904382a19671705197314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a37153714371703176213270) = box27686_23_gram1689_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b696719731862176219840914086b961a5849382738173217380739143904382a19671705197314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a37153714371703176213270 box27686_23_gram1689_run0_eq (box27686_23_gram1689_run32_eq)

def box27686_23_gram1689 : Tree 12 := .close 46 0x86b996b898b696719731862176219840914086b961a5849382738173217380739143904382a19671705197314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a37153714371703176213270
private theorem box27686_23_gram1689_checked : box27686_23_gram1689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1688_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1689_run (by decide +kernel)

private def box27686_23_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1688_right.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914086b961a5849382738173217380739143904382a1967197314031a621762132709840914084a743a787a380a3a2732173a073807391439043a3714371))).map Grid.toRows)
private def box27686_23_gram1690_run0 : Option (Grid 12) := box27686_23_gram1690_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1690_run0_eq : (box27686_23_gram1688_right.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914086b961a5849382738173217380739143904382a1967197314031a621762132709840914084a743a787a380a3a2732173a073807391439043a3714371)) = box27686_23_gram1690_run0 := by decide +kernel

private def box27686_23_gram1690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1690_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69671973186217621))).map Grid.toRows)
private def box27686_23_gram1690_run32 : Option (Grid 12) := box27686_23_gram1690_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1690_run32_eq : (box27686_23_gram1690_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69671973186217621)) = box27686_23_gram1690_run32 := by decide +kernel

private theorem box27686_23_gram1690_run : box27686_23_gram1688_right.bind (run row27686Orientation.signs 39 0x86b996b898b696719731862176219840914086b961a5849382738173217380739143904382a1967197314031a621762132709840914084a743a787a380a3a2732173a073807391439043a3714371) = box27686_23_gram1690_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696719731862176219840914086b961a5849382738173217380739143904382a1967197314031a621762132709840914084a743a787a380a3a2732173a073807391439043a3714371 box27686_23_gram1690_run0_eq (box27686_23_gram1690_run32_eq)

def box27686_23_gram1690 : Tree 12 := .close 39 0x86b996b898b696719731862176219840914086b961a5849382738173217380739143904382a1967197314031a621762132709840914084a743a787a380a3a2732173a073807391439043a3714371
private theorem box27686_23_gram1690_checked : box27686_23_gram1690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1688_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1690_run (by decide +kernel)

def box27686_23_gram1688 : Tree 12 := .split 37 0x617576216175762161a5217376536352a621327061a5a273527321737051a621327061a5a27321735073a65363527051503132705273537170515041403143a787a175a154a1a471a371 3 7 (48432733406125) box27686_23_gram1689 box27686_23_gram1690
private theorem box27686_23_gram1688_checked : box27686_23_gram1688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1684_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1688_run box27686_23_gram1688_left_eq box27686_23_gram1688_right_eq box27686_23_gram1689_checked box27686_23_gram1690_checked

def box27686_23_gram1684 : Tree 12 := .split 5 0x63724031327043717031 1 10 (128228193209665) box27686_23_gram1685 box27686_23_gram1688
private theorem box27686_23_gram1684_checked : box27686_23_gram1684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1676_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1684_run box27686_23_gram1684_left_eq box27686_23_gram1684_right_eq box27686_23_gram1685_checked box27686_23_gram1688_checked

def box27686_23_gram1676 : Tree 12 := .split 2 0x92303270 1 7 (-60200440474821) box27686_23_gram1677 box27686_23_gram1684
theorem box27686_23_gram1676_checked : box27686_23_gram1676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1675_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1676_run box27686_23_gram1676_left_eq box27686_23_gram1676_right_eq box27686_23_gram1677_checked box27686_23_gram1684_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
