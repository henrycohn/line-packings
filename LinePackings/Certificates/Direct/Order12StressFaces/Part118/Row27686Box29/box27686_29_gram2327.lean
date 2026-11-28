module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2326_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_29_gram2327_run0 : Option (Grid 12) := box27686_29_gram2327_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2327_run0_eq : (box27686_29_gram2326_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_29_gram2327_run0 := by decide +kernel

private theorem box27686_29_gram2327_run : box27686_29_gram2326_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_29_gram2327_run0 :=
  box27686_29_gram2327_run0_eq

private def box27686_29_gram2327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2327_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2327_left : Option (Grid 12) := box27686_29_gram2327_leftRows.map Grid.ofRows
private theorem box27686_29_gram2327_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2327_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2327_left := by decide +kernel

private def box27686_29_gram2327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2327_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2327_right : Option (Grid 12) := box27686_29_gram2327_rightRows.map Grid.ofRows
private theorem box27686_29_gram2327_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2327_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2327_right := by decide +kernel

private def box27686_29_gram2328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2327_left.bind (run row27686Orientation.signs 21 0x98408073847181737051504150316372547153714031327084a7a67587a375a1a471a371637143717031))).map Grid.toRows)
private def box27686_29_gram2328_run0 : Option (Grid 12) := box27686_29_gram2328_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2328_run0_eq : (box27686_29_gram2327_left.bind (run row27686Orientation.signs 21 0x98408073847181737051504150316372547153714031327084a7a67587a375a1a471a371637143717031)) = box27686_29_gram2328_run0 := by decide +kernel

private theorem box27686_29_gram2328_run : box27686_29_gram2327_left.bind (run row27686Orientation.signs 21 0x98408073847181737051504150316372547153714031327084a7a67587a375a1a471a371637143717031) = box27686_29_gram2328_run0 :=
  box27686_29_gram2328_run0_eq

private def box27686_29_gram2328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2328_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2328_left : Option (Grid 12) := box27686_29_gram2328_leftRows.map Grid.ofRows
private theorem box27686_29_gram2328_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2328_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2328_left := by decide +kernel

private def box27686_29_gram2328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2328_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2328_right : Option (Grid 12) := box27686_29_gram2328_rightRows.map Grid.ofRows
private theorem box27686_29_gram2328_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2328_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2328_right := by decide +kernel

private def box27686_29_gram2329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2328_left.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b861a59671a6218621762198409740914086b996b861a596a390a3a273827381732173635287a196718471a62186213270a940984061a59783a2738273527381732173a0738073a65376539043635287a18471705197314031327087a38493a9835273817350739143a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2329_run0 : Option (Grid 12) := box27686_29_gram2329_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2329_run0_eq : (box27686_29_gram2328_left.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b861a59671a6218621762198409740914086b996b861a596a390a3a273827381732173635287a196718471a62186213270a940984061a59783a2738273527381732173a0738073a65376539043635287a18471705197314031327087a38493a9835273817350739143a3715371437170313270)) = box27686_29_gram2329_run0 := by decide +kernel

private def box27686_29_gram2329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2329_run0.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b861a59671a6218621762198409740914086b996b861a596a390a3a273827381732173635287a196718471a62186213270a940))).map Grid.toRows)
private def box27686_29_gram2329_run32 : Option (Grid 12) := box27686_29_gram2329_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2329_run32_eq : (box27686_29_gram2329_run0.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b861a59671a6218621762198409740914086b996b861a596a390a3a273827381732173635287a196718471a62186213270a940)) = box27686_29_gram2329_run32 := by decide +kernel

private def box27686_29_gram2329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2329_run32.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_29_gram2329_run64 : Option (Grid 12) := box27686_29_gram2329_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2329_run64_eq : (box27686_29_gram2329_run32.bind (run row27686Orientation.signs 1 0x4098)) = box27686_29_gram2329_run64 := by decide +kernel

private theorem box27686_29_gram2329_run : box27686_29_gram2328_left.bind (run row27686Orientation.signs 65 0x409898b6967184718621762186b996b861a59671a6218621762198409740914086b996b861a596a390a3a273827381732173635287a196718471a62186213270a940984061a59783a2738273527381732173a0738073a65376539043635287a18471705197314031327087a38493a9835273817350739143a3715371437170313270) = box27686_29_gram2329_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x409898b6967184718621762186b996b861a59671a6218621762198409740914086b996b861a596a390a3a273827381732173635287a196718471a62186213270a940984061a59783a2738273527381732173a0738073a65376539043635287a18471705197314031327087a38493a9835273817350739143a3715371437170313270 box27686_29_gram2329_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x409898b6967184718621762186b996b861a59671a6218621762198409740914086b996b861a596a390a3a273827381732173635287a196718471a62186213270a940 box27686_29_gram2329_run32_eq (box27686_29_gram2329_run64_eq))

def box27686_29_gram2329 : Tree 12 := .close 65 0x409898b6967184718621762186b996b861a59671a6218621762198409740914086b996b861a596a390a3a273827381732173635287a196718471a62186213270a940984061a59783a2738273527381732173a0738073a65376539043635287a18471705197314031327087a38493a9835273817350739143a3715371437170313270
private theorem box27686_29_gram2329_checked : box27686_29_gram2329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2328_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2329_run (by decide +kernel)

private def box27686_29_gram2330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2328_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b861a59671a6218621762161a58193a27382732173a621327098409740914061a59783a27321738073a65376539043635287a18471705197314031327087a384935273817350739143a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2330_run0 : Option (Grid 12) := box27686_29_gram2330_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2330_run0_eq : (box27686_29_gram2328_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b861a59671a6218621762161a58193a27382732173a621327098409740914061a59783a27321738073a65376539043635287a18471705197314031327087a384935273817350739143a3715371437170313270)) = box27686_29_gram2330_run0 := by decide +kernel

private def box27686_29_gram2330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2330_run0.bind (run row27686Orientation.signs 17 0x409898b6967184718621762186b996b861a59671a6218621762161a58193a2738273))).map Grid.toRows)
private def box27686_29_gram2330_run32 : Option (Grid 12) := box27686_29_gram2330_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2330_run32_eq : (box27686_29_gram2330_run0.bind (run row27686Orientation.signs 17 0x409898b6967184718621762186b996b861a59671a6218621762161a58193a2738273)) = box27686_29_gram2330_run32 := by decide +kernel

private theorem box27686_29_gram2330_run : box27686_29_gram2328_right.bind (run row27686Orientation.signs 49 0x409898b6967184718621762186b996b861a59671a6218621762161a58193a27382732173a621327098409740914061a59783a27321738073a65376539043635287a18471705197314031327087a384935273817350739143a3715371437170313270) = box27686_29_gram2330_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x409898b6967184718621762186b996b861a59671a6218621762161a58193a27382732173a621327098409740914061a59783a27321738073a65376539043635287a18471705197314031327087a384935273817350739143a3715371437170313270 box27686_29_gram2330_run0_eq (box27686_29_gram2330_run32_eq)

def box27686_29_gram2330 : Tree 12 := .close 49 0x409898b6967184718621762186b996b861a59671a6218621762161a58193a27382732173a621327098409740914061a59783a27321738073a65376539043635287a18471705197314031327087a384935273817350739143a3715371437170313270
private theorem box27686_29_gram2330_checked : box27686_29_gram2330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2328_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2330_run (by decide +kernel)

def box27686_29_gram2328 : Tree 12 := .split 21 0x98408073847181737051504150316372547153714031327084a7a67587a375a1a471a371637143717031 3 7 (39001679325525) box27686_29_gram2329 box27686_29_gram2330
private theorem box27686_29_gram2328_checked : box27686_29_gram2328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2327_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2328_run box27686_29_gram2328_left_eq box27686_29_gram2328_right_eq box27686_29_gram2329_checked box27686_29_gram2330_checked

private def box27686_29_gram2331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2327_right.bind (run row27686Orientation.signs 6 0x6372327087a175a1a4717031))).map Grid.toRows)
private def box27686_29_gram2331_run0 : Option (Grid 12) := box27686_29_gram2331_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2331_run0_eq : (box27686_29_gram2327_right.bind (run row27686Orientation.signs 6 0x6372327087a175a1a4717031)) = box27686_29_gram2331_run0 := by decide +kernel

private theorem box27686_29_gram2331_run : box27686_29_gram2327_right.bind (run row27686Orientation.signs 6 0x6372327087a175a1a4717031) = box27686_29_gram2331_run0 :=
  box27686_29_gram2331_run0_eq

private def box27686_29_gram2331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2331_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2331_left : Option (Grid 12) := box27686_29_gram2331_leftRows.map Grid.ofRows
private theorem box27686_29_gram2331_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2331_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2331_left := by decide +kernel

private def box27686_29_gram2331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2331_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2331_right : Option (Grid 12) := box27686_29_gram2331_rightRows.map Grid.ofRows
private theorem box27686_29_gram2331_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2331_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2331_right := by decide +kernel

private def box27686_29_gram2332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2331_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a582738173217387a19671a621862176219840321061a58493a2738273217384719731a62198409140321061a5a273817321738073a65376539143904363524031327084a743a787a35273a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2332_run0 : Option (Grid 12) := box27686_29_gram2332_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2332_run0_eq : (box27686_29_gram2331_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a582738173217387a19671a621862176219840321061a58493a2738273217384719731a62198409140321061a5a273817321738073a65376539143904363524031327084a743a787a35273a3715371437170313270)) = box27686_29_gram2332_run0 := by decide +kernel

private def box27686_29_gram2332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2332_run0.bind (run row27686Orientation.signs 19 0x86b996b898b696718621762186b996b861a582738173217387a19671a6218621762198403210))).map Grid.toRows)
private def box27686_29_gram2332_run32 : Option (Grid 12) := box27686_29_gram2332_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2332_run32_eq : (box27686_29_gram2332_run0.bind (run row27686Orientation.signs 19 0x86b996b898b696718621762186b996b861a582738173217387a19671a6218621762198403210)) = box27686_29_gram2332_run32 := by decide +kernel

private theorem box27686_29_gram2332_run : box27686_29_gram2331_left.bind (run row27686Orientation.signs 51 0x86b996b898b696718621762186b996b861a582738173217387a19671a621862176219840321061a58493a2738273217384719731a62198409140321061a5a273817321738073a65376539143904363524031327084a743a787a35273a3715371437170313270) = box27686_29_gram2332_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b696718621762186b996b861a582738173217387a19671a621862176219840321061a58493a2738273217384719731a62198409140321061a5a273817321738073a65376539143904363524031327084a743a787a35273a3715371437170313270 box27686_29_gram2332_run0_eq (box27686_29_gram2332_run32_eq)

def box27686_29_gram2332 : Tree 12 := .close 51 0x86b996b898b696718621762186b996b861a582738173217387a19671a621862176219840321061a58493a2738273217384719731a62198409140321061a5a273817321738073a65376539143904363524031327084a743a787a35273a3715371437170313270
private theorem box27686_29_gram2332_checked : box27686_29_gram2332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2331_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2332_run (by decide +kernel)

private def box27686_29_gram2333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2331_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596718261a62186217621984086b996b861a596718471a62186217621984061a584938273817387a184719731a6219840914061a5a273817321738073a65376539143904363524031327084a743a787a35273a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2333_run0 : Option (Grid 12) := box27686_29_gram2333_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2333_run0_eq : (box27686_29_gram2331_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596718261a62186217621984086b996b861a596718471a62186217621984061a584938273817387a184719731a6219840914061a5a273817321738073a65376539143904363524031327084a743a787a35273a3715371437170313270)) = box27686_29_gram2333_run0 := by decide +kernel

private def box27686_29_gram2333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2333_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b661a596718261a62186217621984086b996b861a596718471a62186217621))).map Grid.toRows)
private def box27686_29_gram2333_run32 : Option (Grid 12) := box27686_29_gram2333_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2333_run32_eq : (box27686_29_gram2333_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b661a596718261a62186217621984086b996b861a596718471a62186217621)) = box27686_29_gram2333_run32 := by decide +kernel

private theorem box27686_29_gram2333_run : box27686_29_gram2331_right.bind (run row27686Orientation.signs 51 0x862186b996b898b661a596718261a62186217621984086b996b861a596718471a62186217621984061a584938273817387a184719731a6219840914061a5a273817321738073a65376539143904363524031327084a743a787a35273a3715371437170313270) = box27686_29_gram2333_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x862186b996b898b661a596718261a62186217621984086b996b861a596718471a62186217621984061a584938273817387a184719731a6219840914061a5a273817321738073a65376539143904363524031327084a743a787a35273a3715371437170313270 box27686_29_gram2333_run0_eq (box27686_29_gram2333_run32_eq)

def box27686_29_gram2333 : Tree 12 := .close 51 0x862186b996b898b661a596718261a62186217621984086b996b861a596718471a62186217621984061a584938273817387a184719731a6219840914061a5a273817321738073a65376539143904363524031327084a743a787a35273a3715371437170313270
private theorem box27686_29_gram2333_checked : box27686_29_gram2333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2331_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2333_run (by decide +kernel)

def box27686_29_gram2331 : Tree 12 := .split 6 0x6372327087a175a1a4717031 3 7 (39001679325525) box27686_29_gram2332 box27686_29_gram2333
private theorem box27686_29_gram2331_checked : box27686_29_gram2331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2327_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2331_run box27686_29_gram2331_left_eq box27686_29_gram2331_right_eq box27686_29_gram2332_checked box27686_29_gram2333_checked

def box27686_29_gram2327 : Tree 12 := .split 1 0x87a1 1 7 (-62419363790849) box27686_29_gram2328 box27686_29_gram2331
theorem box27686_29_gram2327_checked : box27686_29_gram2327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2326_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2327_run box27686_29_gram2327_left_eq box27686_29_gram2327_right_eq box27686_29_gram2328_checked box27686_29_gram2331_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
