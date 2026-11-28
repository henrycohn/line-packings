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
private def box27686_31_gram3194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3164_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_31_gram3194_run0 : Option (Grid 12) := box27686_31_gram3194_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3194_run0_eq : (box27686_31_gram3164_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_31_gram3194_run0 := by decide +kernel

private theorem box27686_31_gram3194_run : box27686_31_gram3164_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_31_gram3194_run0 :=
  box27686_31_gram3194_run0_eq

private def box27686_31_gram3194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3194_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram3194_left : Option (Grid 12) := box27686_31_gram3194_leftRows.map Grid.ofRows
private theorem box27686_31_gram3194_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3194_run0 0 0 1 10 (131267027983804) false = box27686_31_gram3194_left := by decide +kernel

private def box27686_31_gram3194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3194_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram3194_right : Option (Grid 12) := box27686_31_gram3194_rightRows.map Grid.ofRows
private theorem box27686_31_gram3194_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3194_run0 0 0 1 10 (131267027983804) true = box27686_31_gram3194_right := by decide +kernel

private def box27686_31_gram3195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3194_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_31_gram3195_run0 : Option (Grid 12) := box27686_31_gram3195_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3195_run0_eq : (box27686_31_gram3194_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_31_gram3195_run0 := by decide +kernel

private theorem box27686_31_gram3195_run : box27686_31_gram3194_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_31_gram3195_run0 :=
  box27686_31_gram3195_run0_eq

private def box27686_31_gram3195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3195_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3195_left : Option (Grid 12) := box27686_31_gram3195_leftRows.map Grid.ofRows
private theorem box27686_31_gram3195_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3195_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram3195_left := by decide +kernel

private def box27686_31_gram3195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3195_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3195_right : Option (Grid 12) := box27686_31_gram3195_rightRows.map Grid.ofRows
private theorem box27686_31_gram3195_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3195_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram3195_right := by decide +kernel

private def box27686_31_gram3196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3195_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371))).map Grid.toRows)
private def box27686_31_gram3196_run0 : Option (Grid 12) := box27686_31_gram3196_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3196_run0_eq : (box27686_31_gram3195_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371)) = box27686_31_gram3196_run0 := by decide +kernel

private theorem box27686_31_gram3196_run : box27686_31_gram3195_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371) = box27686_31_gram3196_run0 :=
  box27686_31_gram3196_run0_eq

private def box27686_31_gram3196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3196_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram3196_left : Option (Grid 12) := box27686_31_gram3196_leftRows.map Grid.ofRows
private theorem box27686_31_gram3196_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3196_run0 0 0 3 7 (86676767153146) false = box27686_31_gram3196_left := by decide +kernel

private def box27686_31_gram3196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3196_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram3196_right : Option (Grid 12) := box27686_31_gram3196_rightRows.map Grid.ofRows
private theorem box27686_31_gram3196_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3196_run0 0 0 3 7 (86676767153146) true = box27686_31_gram3196_right := by decide +kernel

private def box27686_31_gram3197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3196_left.bind (run row27686Orientation.signs 9 0x21736372327076536372a072537143717031))).map Grid.toRows)
private def box27686_31_gram3197_run0 : Option (Grid 12) := box27686_31_gram3197_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3197_run0_eq : (box27686_31_gram3196_left.bind (run row27686Orientation.signs 9 0x21736372327076536372a072537143717031)) = box27686_31_gram3197_run0 := by decide +kernel

private theorem box27686_31_gram3197_run : box27686_31_gram3196_left.bind (run row27686Orientation.signs 9 0x21736372327076536372a072537143717031) = box27686_31_gram3197_run0 :=
  box27686_31_gram3197_run0_eq

private def box27686_31_gram3197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3197_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3197_left : Option (Grid 12) := box27686_31_gram3197_leftRows.map Grid.ofRows
private theorem box27686_31_gram3197_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3197_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3197_left := by decide +kernel

private def box27686_31_gram3197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3197_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3197_right : Option (Grid 12) := box27686_31_gram3197_rightRows.map Grid.ofRows
private theorem box27686_31_gram3197_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3197_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3197_right := by decide +kernel

private def box27686_31_gram3198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3197_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b896756175827381732173807387a195718621762184a03270984061758273a0517051954197315031762184a061a58173a0738073a6537653914363525371403184a743a787a3527375a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3198_run0 : Option (Grid 12) := box27686_31_gram3198_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3198_run0_eq : (box27686_31_gram3197_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b896756175827381732173807387a195718621762184a03270984061758273a0517051954197315031762184a061a58173a0738073a6537653914363525371403184a743a787a3527375a154a182a1a471a371)) = box27686_31_gram3198_run0 := by decide +kernel

private def box27686_31_gram3198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3198_run0.bind (run row27686Orientation.signs 18 0x86b996b898b6967186217621984086b996b896756175827381732173807387a195718621))).map Grid.toRows)
private def box27686_31_gram3198_run32 : Option (Grid 12) := box27686_31_gram3198_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3198_run32_eq : (box27686_31_gram3198_run0.bind (run row27686Orientation.signs 18 0x86b996b898b6967186217621984086b996b896756175827381732173807387a195718621)) = box27686_31_gram3198_run32 := by decide +kernel

private theorem box27686_31_gram3198_run : box27686_31_gram3197_left.bind (run row27686Orientation.signs 50 0x86b996b898b6967186217621984086b996b896756175827381732173807387a195718621762184a03270984061758273a0517051954197315031762184a061a58173a0738073a6537653914363525371403184a743a787a3527375a154a182a1a471a371) = box27686_31_gram3198_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b996b898b6967186217621984086b996b896756175827381732173807387a195718621762184a03270984061758273a0517051954197315031762184a061a58173a0738073a6537653914363525371403184a743a787a3527375a154a182a1a471a371 box27686_31_gram3198_run0_eq (box27686_31_gram3198_run32_eq)

def box27686_31_gram3198 : Tree 12 := .close 50 0x86b996b898b6967186217621984086b996b896756175827381732173807387a195718621762184a03270984061758273a0517051954197315031762184a061a58173a0738073a6537653914363525371403184a743a787a3527375a154a182a1a471a371
private theorem box27686_31_gram3198_checked : box27686_31_gram3198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3197_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3198_run (by decide +kernel)

private def box27686_31_gram3199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3197_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175817387a1967186217621984086b996b89675617595718621762184a021a09840617581738073975387a1a05195415031762184a0974021a761a58493a273827381738073a6537653914363525371403143a732a787a35273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3199_run0 : Option (Grid 12) := box27686_31_gram3199_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3199_run0_eq : (box27686_31_gram3197_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175817387a1967186217621984086b996b89675617595718621762184a021a09840617581738073975387a1a05195415031762184a0974021a761a58493a273827381738073a6537653914363525371403143a732a787a35273a07375a154a182a1a471a371)) = box27686_31_gram3199_run0 := by decide +kernel

private def box27686_31_gram3199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3199_run0.bind (run row27686Orientation.signs 23 0x826186b996b898b66175817387a1967186217621984086b996b89675617595718621762184a021a0984061758173))).map Grid.toRows)
private def box27686_31_gram3199_run32 : Option (Grid 12) := box27686_31_gram3199_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3199_run32_eq : (box27686_31_gram3199_run0.bind (run row27686Orientation.signs 23 0x826186b996b898b66175817387a1967186217621984086b996b89675617595718621762184a021a0984061758173)) = box27686_31_gram3199_run32 := by decide +kernel

private theorem box27686_31_gram3199_run : box27686_31_gram3197_right.bind (run row27686Orientation.signs 55 0x826186b996b898b66175817387a1967186217621984086b996b89675617595718621762184a021a09840617581738073975387a1a05195415031762184a0974021a761a58493a273827381738073a6537653914363525371403143a732a787a35273a07375a154a182a1a471a371) = box27686_31_gram3199_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x826186b996b898b66175817387a1967186217621984086b996b89675617595718621762184a021a09840617581738073975387a1a05195415031762184a0974021a761a58493a273827381738073a6537653914363525371403143a732a787a35273a07375a154a182a1a471a371 box27686_31_gram3199_run0_eq (box27686_31_gram3199_run32_eq)

def box27686_31_gram3199 : Tree 12 := .close 55 0x826186b996b898b66175817387a1967186217621984086b996b89675617595718621762184a021a09840617581738073975387a1a05195415031762184a0974021a761a58493a273827381738073a6537653914363525371403143a732a787a35273a07375a154a182a1a471a371
private theorem box27686_31_gram3199_checked : box27686_31_gram3199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3197_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3199_run (by decide +kernel)

def box27686_31_gram3197 : Tree 12 := .split 9 0x21736372327076536372a072537143717031 1 10 (125664754436259) box27686_31_gram3198 box27686_31_gram3199
private theorem box27686_31_gram3197_checked : box27686_31_gram3197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3196_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3197_run box27686_31_gram3197_left_eq box27686_31_gram3197_right_eq box27686_31_gram3198_checked box27686_31_gram3199_checked

private def box27686_31_gram3200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3196_right.bind (run row27686Orientation.signs 11 0x21736372327032a776536372a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram3200_run0 : Option (Grid 12) := box27686_31_gram3200_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3200_run0_eq : (box27686_31_gram3196_right.bind (run row27686Orientation.signs 11 0x21736372327032a776536372a072a371537143717031)) = box27686_31_gram3200_run0 := by decide +kernel

private theorem box27686_31_gram3200_run : box27686_31_gram3196_right.bind (run row27686Orientation.signs 11 0x21736372327032a776536372a072a371537143717031) = box27686_31_gram3200_run0 :=
  box27686_31_gram3200_run0_eq

private def box27686_31_gram3200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3200_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3200_left : Option (Grid 12) := box27686_31_gram3200_leftRows.map Grid.ofRows
private theorem box27686_31_gram3200_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3200_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3200_left := by decide +kernel

private def box27686_31_gram3200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3200_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3200_right : Option (Grid 12) := box27686_31_gram3200_rightRows.map Grid.ofRows
private theorem box27686_31_gram3200_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3200_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3200_right := by decide +kernel

private def box27686_31_gram3201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3200_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984086b996b8967561758621762184a021a09840617581738073975387a19571a05195415031762184a0974061a584938273817380739753a65376539143635253719541403121a043a787a3a2735273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3201_run0 : Option (Grid 12) := box27686_31_gram3201_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3201_run0_eq : (box27686_31_gram3200_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984086b996b8967561758621762184a021a09840617581738073975387a19571a05195415031762184a0974061a584938273817380739753a65376539143635253719541403121a043a787a3a2735273a07375a154a182a1a471a371)) = box27686_31_gram3201_run0 := by decide +kernel

private def box27686_31_gram3201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3201_run0.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69671867163717621984086b996b8967561758621762184a021a098406175817380739753))).map Grid.toRows)
private def box27686_31_gram3201_run32 : Option (Grid 12) := box27686_31_gram3201_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3201_run32_eq : (box27686_31_gram3201_run0.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69671867163717621984086b996b8967561758621762184a021a098406175817380739753)) = box27686_31_gram3201_run32 := by decide +kernel

private theorem box27686_31_gram3201_run : box27686_31_gram3200_left.bind (run row27686Orientation.signs 54 0x63b996b8b39898b69671867163717621984086b996b8967561758621762184a021a09840617581738073975387a19571a05195415031762184a0974061a584938273817380739753a65376539143635253719541403121a043a787a3a2735273a07375a154a182a1a471a371) = box27686_31_gram3201_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63b996b8b39898b69671867163717621984086b996b8967561758621762184a021a09840617581738073975387a19571a05195415031762184a0974061a584938273817380739753a65376539143635253719541403121a043a787a3a2735273a07375a154a182a1a471a371 box27686_31_gram3201_run0_eq (box27686_31_gram3201_run32_eq)

def box27686_31_gram3201 : Tree 12 := .close 54 0x63b996b8b39898b69671867163717621984086b996b8967561758621762184a021a09840617581738073975387a19571a05195415031762184a0974061a584938273817380739753a65376539143635253719541403121a043a787a3a2735273a07375a154a182a1a471a371
private theorem box27686_31_gram3201_checked : box27686_31_gram3201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3200_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3201_run (by decide +kernel)

private def box27686_31_gram3202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3200_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b898b696756175817387a19571862176219840617597539541762184a0974021a761a58493a273827381738073a65376539143635253714031213043a732a787a35273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3202_run0 : Option (Grid 12) := box27686_31_gram3202_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3202_run0_eq : (box27686_31_gram3200_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b898b696756175817387a19571862176219840617597539541762184a0974021a761a58493a273827381738073a65376539143635253714031213043a732a787a35273a07375a154a182a1a471a371)) = box27686_31_gram3202_run0 := by decide +kernel

private def box27686_31_gram3202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3202_run0.bind (run row27686Orientation.signs 14 0x96b898b696718671762186b996b898b696756175817387a195718621))).map Grid.toRows)
private def box27686_31_gram3202_run32 : Option (Grid 12) := box27686_31_gram3202_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3202_run32_eq : (box27686_31_gram3202_run0.bind (run row27686Orientation.signs 14 0x96b898b696718671762186b996b898b696756175817387a195718621)) = box27686_31_gram3202_run32 := by decide +kernel

private theorem box27686_31_gram3202_run : box27686_31_gram3200_right.bind (run row27686Orientation.signs 46 0x96b898b696718671762186b996b898b696756175817387a19571862176219840617597539541762184a0974021a761a58493a273827381738073a65376539143635253714031213043a732a787a35273a07375a154a182a1a471a371) = box27686_31_gram3202_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b696718671762186b996b898b696756175817387a19571862176219840617597539541762184a0974021a761a58493a273827381738073a65376539143635253714031213043a732a787a35273a07375a154a182a1a471a371 box27686_31_gram3202_run0_eq (box27686_31_gram3202_run32_eq)

def box27686_31_gram3202 : Tree 12 := .close 46 0x96b898b696718671762186b996b898b696756175817387a19571862176219840617597539541762184a0974021a761a58493a273827381738073a65376539143635253714031213043a732a787a35273a07375a154a182a1a471a371
private theorem box27686_31_gram3202_checked : box27686_31_gram3202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3200_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3202_run (by decide +kernel)

def box27686_31_gram3200 : Tree 12 := .split 11 0x21736372327032a776536372a072a371537143717031 1 10 (125664754436259) box27686_31_gram3201 box27686_31_gram3202
private theorem box27686_31_gram3200_checked : box27686_31_gram3200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3196_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3200_run box27686_31_gram3200_left_eq box27686_31_gram3200_right_eq box27686_31_gram3201_checked box27686_31_gram3202_checked

def box27686_31_gram3196 : Tree 12 := .split 5 0x43a7507375a1a471a371 3 7 (86676767153146) box27686_31_gram3197 box27686_31_gram3200
private theorem box27686_31_gram3196_checked : box27686_31_gram3196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3195_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3196_run box27686_31_gram3196_left_eq box27686_31_gram3196_right_eq box27686_31_gram3197_checked box27686_31_gram3200_checked

private def box27686_31_gram3203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3195_right.bind (run row27686Orientation.signs 5 0x75a1a471547176517031))).map Grid.toRows)
private def box27686_31_gram3203_run0 : Option (Grid 12) := box27686_31_gram3203_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3203_run0_eq : (box27686_31_gram3195_right.bind (run row27686Orientation.signs 5 0x75a1a471547176517031)) = box27686_31_gram3203_run0 := by decide +kernel

private theorem box27686_31_gram3203_run : box27686_31_gram3195_right.bind (run row27686Orientation.signs 5 0x75a1a471547176517031) = box27686_31_gram3203_run0 :=
  box27686_31_gram3203_run0_eq

private def box27686_31_gram3203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3203_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram3203_left : Option (Grid 12) := box27686_31_gram3203_leftRows.map Grid.ofRows
private theorem box27686_31_gram3203_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3203_run0 0 0 3 7 (86676767153146) false = box27686_31_gram3203_left := by decide +kernel

private def box27686_31_gram3203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3203_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram3203_right : Option (Grid 12) := box27686_31_gram3203_rightRows.map Grid.ofRows
private theorem box27686_31_gram3203_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3203_run0 0 0 3 7 (86676767153146) true = box27686_31_gram3203_right := by decide +kernel

private def box27686_31_gram3204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3203_left.bind (run row27686Orientation.signs 32 0x762161752173762132a06175a2732173762132a021a7974061a5a2738173a65376539143635240515031327043a732a787a352732173a07350736372a072a371537170313270))).map Grid.toRows)
private def box27686_31_gram3204_run0 : Option (Grid 12) := box27686_31_gram3204_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3204_run0_eq : (box27686_31_gram3203_left.bind (run row27686Orientation.signs 32 0x762161752173762132a06175a2732173762132a021a7974061a5a2738173a65376539143635240515031327043a732a787a352732173a07350736372a072a371537170313270)) = box27686_31_gram3204_run0 := by decide +kernel

private def box27686_31_gram3204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3204_run0.bind (run row27686Orientation.signs 3 0x762161752173))).map Grid.toRows)
private def box27686_31_gram3204_run32 : Option (Grid 12) := box27686_31_gram3204_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3204_run32_eq : (box27686_31_gram3204_run0.bind (run row27686Orientation.signs 3 0x762161752173)) = box27686_31_gram3204_run32 := by decide +kernel

private theorem box27686_31_gram3204_run : box27686_31_gram3203_left.bind (run row27686Orientation.signs 35 0x762161752173762132a06175a2732173762132a021a7974061a5a2738173a65376539143635240515031327043a732a787a352732173a07350736372a072a371537170313270) = box27686_31_gram3204_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x762161752173762132a06175a2732173762132a021a7974061a5a2738173a65376539143635240515031327043a732a787a352732173a07350736372a072a371537170313270 box27686_31_gram3204_run0_eq (box27686_31_gram3204_run32_eq)

private def box27686_31_gram3204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3204_run32 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3204_left : Option (Grid 12) := box27686_31_gram3204_leftRows.map Grid.ofRows
private theorem box27686_31_gram3204_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3204_run32 0 0 1 10 (125664754436259) false = box27686_31_gram3204_left := by decide +kernel

private def box27686_31_gram3204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3204_run32 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3204_right : Option (Grid 12) := box27686_31_gram3204_rightRows.map Grid.ofRows
private theorem box27686_31_gram3204_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3204_run32 0 0 1 10 (125664754436259) true = box27686_31_gram3204_right := by decide +kernel

private def box27686_31_gram3205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3204_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675867176219840974086b996b898b696756175827384a18671405195415031762198a084a032a0a94096b884a721a798b696756175a2738173217380739753914387a18671537140519541762198a032a0a94043a7617587a3a2738173a073807387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram3205_run0 : Option (Grid 12) := box27686_31_gram3205_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3205_run0_eq : (box27686_31_gram3204_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675867176219840974086b996b898b696756175827384a18671405195415031762198a084a032a0a94096b884a721a798b696756175a2738173217380739753914387a18671537140519541762198a032a0a94043a7617587a3a2738173a073807387a175a154a150a1a471a371)) = box27686_31_gram3205_run0 := by decide +kernel

private def box27686_31_gram3205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3205_run0.bind (run row27686Orientation.signs 27 0x826186b996b898b69675867176219840974086b996b898b696756175827384a18671405195415031762198a084a032a0a94096b884a7))).map Grid.toRows)
private def box27686_31_gram3205_run32 : Option (Grid 12) := box27686_31_gram3205_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3205_run32_eq : (box27686_31_gram3205_run0.bind (run row27686Orientation.signs 27 0x826186b996b898b69675867176219840974086b996b898b696756175827384a18671405195415031762198a084a032a0a94096b884a7)) = box27686_31_gram3205_run32 := by decide +kernel

private theorem box27686_31_gram3205_run : box27686_31_gram3204_left.bind (run row27686Orientation.signs 59 0x826186b996b898b69675867176219840974086b996b898b696756175827384a18671405195415031762198a084a032a0a94096b884a721a798b696756175a2738173217380739753914387a18671537140519541762198a032a0a94043a7617587a3a2738173a073807387a175a154a150a1a471a371) = box27686_31_gram3205_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x826186b996b898b69675867176219840974086b996b898b696756175827384a18671405195415031762198a084a032a0a94096b884a721a798b696756175a2738173217380739753914387a18671537140519541762198a032a0a94043a7617587a3a2738173a073807387a175a154a150a1a471a371 box27686_31_gram3205_run0_eq (box27686_31_gram3205_run32_eq)

def box27686_31_gram3205 : Tree 12 := .close 59 0x826186b996b898b69675867176219840974086b996b898b696756175827384a18671405195415031762198a084a032a0a94096b884a721a798b696756175a2738173217380739753914387a18671537140519541762198a032a0a94043a7617587a3a2738173a073807387a175a154a150a1a471a371
private theorem box27686_31_gram3205_checked : box27686_31_gram3205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3204_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3205_run (by decide +kernel)

private def box27686_31_gram3206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3204_right.bind (run row27686Orientation.signs 32 0x1083807381a280a270a2a082813282612130321086b996b821a798b696756175a2738273817380739753867153719541762198a032a0a940213032a721a7617587a3a2738173a073807387a175a154a1a371))).map Grid.toRows)
private def box27686_31_gram3206_run0 : Option (Grid 12) := box27686_31_gram3206_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3206_run0_eq : (box27686_31_gram3204_right.bind (run row27686Orientation.signs 32 0x1083807381a280a270a2a082813282612130321086b996b821a798b696756175a2738273817380739753867153719541762198a032a0a940213032a721a7617587a3a2738173a073807387a175a154a1a371)) = box27686_31_gram3206_run0 := by decide +kernel

private def box27686_31_gram3206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3206_run0.bind (run row27686Orientation.signs 9 0x1083807381a280a270a2a082813282612130))).map Grid.toRows)
private def box27686_31_gram3206_run32 : Option (Grid 12) := box27686_31_gram3206_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3206_run32_eq : (box27686_31_gram3206_run0.bind (run row27686Orientation.signs 9 0x1083807381a280a270a2a082813282612130)) = box27686_31_gram3206_run32 := by decide +kernel

private theorem box27686_31_gram3206_run : box27686_31_gram3204_right.bind (run row27686Orientation.signs 41 0x1083807381a280a270a2a082813282612130321086b996b821a798b696756175a2738273817380739753867153719541762198a032a0a940213032a721a7617587a3a2738173a073807387a175a154a1a371) = box27686_31_gram3206_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x1083807381a280a270a2a082813282612130321086b996b821a798b696756175a2738273817380739753867153719541762198a032a0a940213032a721a7617587a3a2738173a073807387a175a154a1a371 box27686_31_gram3206_run0_eq (box27686_31_gram3206_run32_eq)

def box27686_31_gram3206 : Tree 12 := .close 41 0x1083807381a280a270a2a082813282612130321086b996b821a798b696756175a2738273817380739753867153719541762198a032a0a940213032a721a7617587a3a2738173a073807387a175a154a1a371
private theorem box27686_31_gram3206_checked : box27686_31_gram3206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3204_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3206_run (by decide +kernel)

def box27686_31_gram3204 : Tree 12 := .split 35 0x762161752173762132a06175a2732173762132a021a7974061a5a2738173a65376539143635240515031327043a732a787a352732173a07350736372a072a371537170313270 1 10 (125664754436259) box27686_31_gram3205 box27686_31_gram3206
private theorem box27686_31_gram3204_checked : box27686_31_gram3204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3203_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3204_run box27686_31_gram3204_left_eq box27686_31_gram3204_right_eq box27686_31_gram3205_checked box27686_31_gram3206_checked

private def box27686_31_gram3207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3203_right.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b682a3a2738173a3828732967186718261762186b996b898b686b996b898b66175967186717621213096b821a798b696756175a2738621762198a032a0a9409740213082a721a76175a273827381738073975387a140519541762132a0213021a761a5a2738173a65376539143635287a150a1503132a043a732a787a3a2735273a07350736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram3207_run0 : Option (Grid 12) := box27686_31_gram3207_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3207_run0_eq : (box27686_31_gram3203_right.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b682a3a2738173a3828732967186718261762186b996b898b686b996b898b66175967186717621213096b821a798b696756175a2738621762198a032a0a9409740213082a721a76175a273827381738073975387a140519541762132a0213021a761a5a2738173a65376539143635287a150a1503132a043a732a787a3a2735273a07350736372a072a3715371437170313270)) = box27686_31_gram3207_run0 := by decide +kernel

private def box27686_31_gram3207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3207_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b682a3a2738173a3828732967186718261762186b996b898b686b996b898b66175967186717621213096b821a798b696756175a2738621762198a032a0a9409740213082a721a76175a2738273817380739753))).map Grid.toRows)
private def box27686_31_gram3207_run32 : Option (Grid 12) := box27686_31_gram3207_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3207_run32_eq : (box27686_31_gram3207_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b682a3a2738173a3828732967186718261762186b996b898b686b996b898b66175967186717621213096b821a798b696756175a2738621762198a032a0a9409740213082a721a76175a2738273817380739753)) = box27686_31_gram3207_run32 := by decide +kernel

private def box27686_31_gram3207_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3207_run32.bind (run row27686Orientation.signs 16 0x8621213086b996b832a721a798b682a3a2738173a38287329671867182617621))).map Grid.toRows)
private def box27686_31_gram3207_run64 : Option (Grid 12) := box27686_31_gram3207_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3207_run64_eq : (box27686_31_gram3207_run32.bind (run row27686Orientation.signs 16 0x8621213086b996b832a721a798b682a3a2738173a38287329671867182617621)) = box27686_31_gram3207_run64 := by decide +kernel

private theorem box27686_31_gram3207_run : box27686_31_gram3203_right.bind (run row27686Orientation.signs 80 0x8621213086b996b832a721a798b682a3a2738173a3828732967186718261762186b996b898b686b996b898b66175967186717621213096b821a798b696756175a2738621762198a032a0a9409740213082a721a76175a273827381738073975387a140519541762132a0213021a761a5a2738173a65376539143635287a150a1503132a043a732a787a3a2735273a07350736372a072a3715371437170313270) = box27686_31_gram3207_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x8621213086b996b832a721a798b682a3a2738173a3828732967186718261762186b996b898b686b996b898b66175967186717621213096b821a798b696756175a2738621762198a032a0a9409740213082a721a76175a273827381738073975387a140519541762132a0213021a761a5a2738173a65376539143635287a150a1503132a043a732a787a3a2735273a07350736372a072a3715371437170313270 box27686_31_gram3207_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x8621213086b996b832a721a798b682a3a2738173a3828732967186718261762186b996b898b686b996b898b66175967186717621213096b821a798b696756175a2738621762198a032a0a9409740213082a721a76175a2738273817380739753 box27686_31_gram3207_run32_eq (box27686_31_gram3207_run64_eq))

def box27686_31_gram3207 : Tree 12 := .close 80 0x8621213086b996b832a721a798b682a3a2738173a3828732967186718261762186b996b898b686b996b898b66175967186717621213096b821a798b696756175a2738621762198a032a0a9409740213082a721a76175a273827381738073975387a140519541762132a0213021a761a5a2738173a65376539143635287a150a1503132a043a732a787a3a2735273a07350736372a072a3715371437170313270
private theorem box27686_31_gram3207_checked : box27686_31_gram3207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3203_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3207_run (by decide +kernel)

def box27686_31_gram3203 : Tree 12 := .split 5 0x75a1a471547176517031 3 7 (86676767153146) box27686_31_gram3204 box27686_31_gram3207
private theorem box27686_31_gram3203_checked : box27686_31_gram3203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3195_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3203_run box27686_31_gram3203_left_eq box27686_31_gram3203_right_eq box27686_31_gram3204_checked box27686_31_gram3207_checked

def box27686_31_gram3195 : Tree 12 := .split 1 0x54a1 1 7 (-41300402572187) box27686_31_gram3196 box27686_31_gram3203
private theorem box27686_31_gram3195_checked : box27686_31_gram3195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3194_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3195_run box27686_31_gram3195_left_eq box27686_31_gram3195_right_eq box27686_31_gram3196_checked box27686_31_gram3203_checked

private def box27686_31_gram3208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3194_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_31_gram3208_run0 : Option (Grid 12) := box27686_31_gram3208_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3208_run0_eq : (box27686_31_gram3194_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_31_gram3208_run0 := by decide +kernel

private theorem box27686_31_gram3208_run : box27686_31_gram3194_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_31_gram3208_run0 :=
  box27686_31_gram3208_run0_eq

private def box27686_31_gram3208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3208_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3208_left : Option (Grid 12) := box27686_31_gram3208_leftRows.map Grid.ofRows
private theorem box27686_31_gram3208_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3208_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram3208_left := by decide +kernel

private def box27686_31_gram3208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3208_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3208_right : Option (Grid 12) := box27686_31_gram3208_rightRows.map Grid.ofRows
private theorem box27686_31_gram3208_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3208_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram3208_right := by decide +kernel

private def box27686_31_gram3209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3208_left.bind (run row27686Orientation.signs 9 0x7653547132a75073637275a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram3209_run0 : Option (Grid 12) := box27686_31_gram3209_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3209_run0_eq : (box27686_31_gram3208_left.bind (run row27686Orientation.signs 9 0x7653547132a75073637275a1a471a3717031)) = box27686_31_gram3209_run0 := by decide +kernel

private theorem box27686_31_gram3209_run : box27686_31_gram3208_left.bind (run row27686Orientation.signs 9 0x7653547132a75073637275a1a471a3717031) = box27686_31_gram3209_run0 :=
  box27686_31_gram3209_run0_eq

private def box27686_31_gram3209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3209_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram3209_left : Option (Grid 12) := box27686_31_gram3209_leftRows.map Grid.ofRows
private theorem box27686_31_gram3209_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3209_run0 0 0 3 7 (86676767153146) false = box27686_31_gram3209_left := by decide +kernel

private def box27686_31_gram3209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3209_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram3209_right : Option (Grid 12) := box27686_31_gram3209_rightRows.map Grid.ofRows
private theorem box27686_31_gram3209_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3209_run0 0 0 3 7 (86676767153146) true = box27686_31_gram3209_right := by decide +kernel

private def box27686_31_gram3210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3209_left.bind (run row27686Orientation.signs 32 0x762132a021306175a2738273762132a09740213021a7a273765363526152a0519541503140313270213032a787a3527391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram3210_run0 : Option (Grid 12) := box27686_31_gram3210_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3210_run0_eq : (box27686_31_gram3209_left.bind (run row27686Orientation.signs 32 0x762132a021306175a2738273762132a09740213021a7a273765363526152a0519541503140313270213032a787a3527391436372a072a3715371437170313270)) = box27686_31_gram3210_run0 := by decide +kernel

private theorem box27686_31_gram3210_run : box27686_31_gram3209_left.bind (run row27686Orientation.signs 32 0x762132a021306175a2738273762132a09740213021a7a273765363526152a0519541503140313270213032a787a3527391436372a072a3715371437170313270) = box27686_31_gram3210_run0 :=
  box27686_31_gram3210_run0_eq

private def box27686_31_gram3210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3210_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3210_left : Option (Grid 12) := box27686_31_gram3210_leftRows.map Grid.ofRows
private theorem box27686_31_gram3210_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3210_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3210_left := by decide +kernel

private def box27686_31_gram3210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3210_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3210_right : Option (Grid 12) := box27686_31_gram3210_rightRows.map Grid.ofRows
private theorem box27686_31_gram3210_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3210_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3210_right := by decide +kernel

private def box27686_31_gram3211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3210_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198a0213086b996b898b6617582738173807382a196718621762198a032a0a94021a7617587a382a380a3a2738073975387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3211_run0 : Option (Grid 12) := box27686_31_gram3211_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3211_run0_eq : (box27686_31_gram3210_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198a0213086b996b898b6617582738173807382a196718621762198a032a0a94021a7617587a382a380a3a2738073975387a175a182a1a471a371a051)) = box27686_31_gram3211_run0 := by decide +kernel

private def box27686_31_gram3211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3211_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_31_gram3211_run32 : Option (Grid 12) := box27686_31_gram3211_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3211_run32_eq : (box27686_31_gram3211_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_31_gram3211_run32 := by decide +kernel

private theorem box27686_31_gram3211_run : box27686_31_gram3210_left.bind (run row27686Orientation.signs 36 0x86b996b898b696718621762198a0213086b996b898b6617582738173807382a196718621762198a032a0a94021a7617587a382a380a3a2738073975387a175a182a1a471a371a051) = box27686_31_gram3211_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696718621762198a0213086b996b898b6617582738173807382a196718621762198a032a0a94021a7617587a382a380a3a2738073975387a175a182a1a471a371a051 box27686_31_gram3211_run0_eq (box27686_31_gram3211_run32_eq)

def box27686_31_gram3211 : Tree 12 := .close 36 0x86b996b898b696718621762198a0213086b996b898b6617582738173807382a196718621762198a032a0a94021a7617587a382a380a3a2738073975387a175a182a1a471a371a051
private theorem box27686_31_gram3211_checked : box27686_31_gram3211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3210_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3211_run (by decide +kernel)

private def box27686_31_gram3212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3210_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a386a3a372a6218621a321632198a0a9402130321021a761a580a3a2738273a073a3727032a671762132a02130321032a721a7617587a3a273807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3212_run0 : Option (Grid 12) := box27686_31_gram3212_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3212_run0_eq : (box27686_31_gram3210_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a386a3a372a6218621a321632198a0a9402130321021a761a580a3a2738273a073a3727032a671762132a02130321032a721a7617587a3a273807387a175a1a471a371a051)) = box27686_31_gram3212_run0 := by decide +kernel

private def box27686_31_gram3212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3212_run0.bind (run row27686Orientation.signs 6 0x63a996b898b696a386a3a372))).map Grid.toRows)
private def box27686_31_gram3212_run32 : Option (Grid 12) := box27686_31_gram3212_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3212_run32_eq : (box27686_31_gram3212_run0.bind (run row27686Orientation.signs 6 0x63a996b898b696a386a3a372)) = box27686_31_gram3212_run32 := by decide +kernel

private theorem box27686_31_gram3212_run : box27686_31_gram3210_right.bind (run row27686Orientation.signs 38 0x63a996b898b696a386a3a372a6218621a321632198a0a9402130321021a761a580a3a2738273a073a3727032a671762132a02130321032a721a7617587a3a273807387a175a1a471a371a051) = box27686_31_gram3212_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63a996b898b696a386a3a372a6218621a321632198a0a9402130321021a761a580a3a2738273a073a3727032a671762132a02130321032a721a7617587a3a273807387a175a1a471a371a051 box27686_31_gram3212_run0_eq (box27686_31_gram3212_run32_eq)

def box27686_31_gram3212 : Tree 12 := .close 38 0x63a996b898b696a386a3a372a6218621a321632198a0a9402130321021a761a580a3a2738273a073a3727032a671762132a02130321032a721a7617587a3a273807387a175a1a471a371a051
private theorem box27686_31_gram3212_checked : box27686_31_gram3212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3210_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3212_run (by decide +kernel)

def box27686_31_gram3210 : Tree 12 := .split 32 0x762132a021306175a2738273762132a09740213021a7a273765363526152a0519541503140313270213032a787a3527391436372a072a3715371437170313270 1 10 (136869301531349) box27686_31_gram3211 box27686_31_gram3212
private theorem box27686_31_gram3210_checked : box27686_31_gram3210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3209_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3210_run box27686_31_gram3210_left_eq box27686_31_gram3210_right_eq box27686_31_gram3211_checked box27686_31_gram3212_checked

private def box27686_31_gram3213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3209_right.bind (run row27686Orientation.signs 32 0x816281328261326186b963b996b8b39898b6862198a086b996b898b661a58073a671967182618621762198a0213086b996b821a798b661a587a382a3a2738073a372a67196718621762198a032a0213021a761a587a382a3a27382738073a37282a1a671762132a0213021a7617587a3a273a372762132a0213021a76175a273a372762132a0a9409740213021a7a2739753765363526152a0519541503140313270213032a7527391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram3213_run0 : Option (Grid 12) := box27686_31_gram3213_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3213_run0_eq : (box27686_31_gram3209_right.bind (run row27686Orientation.signs 32 0x816281328261326186b963b996b8b39898b6862198a086b996b898b661a58073a671967182618621762198a0213086b996b821a798b661a587a382a3a2738073a372a67196718621762198a032a0213021a761a587a382a3a27382738073a37282a1a671762132a0213021a7617587a3a273a372762132a0213021a76175a273a372762132a0a9409740213021a7a2739753765363526152a0519541503140313270213032a7527391436372a072a3715371437170313270)) = box27686_31_gram3213_run0 := by decide +kernel

private def box27686_31_gram3213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3213_run0.bind (run row27686Orientation.signs 32 0x816281328261326186b963b996b8b39898b6862198a086b996b898b661a58073a671967182618621762198a0213086b996b821a798b661a587a382a3a2738073a372a67196718621762198a032a0213021a761a587a382a3a27382738073a37282a1a671762132a0213021a7617587a3a273a372762132a0))).map Grid.toRows)
private def box27686_31_gram3213_run32 : Option (Grid 12) := box27686_31_gram3213_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3213_run32_eq : (box27686_31_gram3213_run0.bind (run row27686Orientation.signs 32 0x816281328261326186b963b996b8b39898b6862198a086b996b898b661a58073a671967182618621762198a0213086b996b821a798b661a587a382a3a2738073a372a67196718621762198a032a0213021a761a587a382a3a27382738073a37282a1a671762132a0213021a7617587a3a273a372762132a0)) = box27686_31_gram3213_run32 := by decide +kernel

private def box27686_31_gram3213_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3213_run32.bind (run row27686Orientation.signs 28 0x816281328261326186b963b996b8b39898b6862198a086b996b898b661a58073a671967182618621762198a0213086b996b821a798b661a5))).map Grid.toRows)
private def box27686_31_gram3213_run64 : Option (Grid 12) := box27686_31_gram3213_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3213_run64_eq : (box27686_31_gram3213_run32.bind (run row27686Orientation.signs 28 0x816281328261326186b963b996b8b39898b6862198a086b996b898b661a58073a671967182618621762198a0213086b996b821a798b661a5)) = box27686_31_gram3213_run64 := by decide +kernel

private theorem box27686_31_gram3213_run : box27686_31_gram3209_right.bind (run row27686Orientation.signs 92 0x816281328261326186b963b996b8b39898b6862198a086b996b898b661a58073a671967182618621762198a0213086b996b821a798b661a587a382a3a2738073a372a67196718621762198a032a0213021a761a587a382a3a27382738073a37282a1a671762132a0213021a7617587a3a273a372762132a0213021a76175a273a372762132a0a9409740213021a7a2739753765363526152a0519541503140313270213032a7527391436372a072a3715371437170313270) = box27686_31_gram3213_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x816281328261326186b963b996b8b39898b6862198a086b996b898b661a58073a671967182618621762198a0213086b996b821a798b661a587a382a3a2738073a372a67196718621762198a032a0213021a761a587a382a3a27382738073a37282a1a671762132a0213021a7617587a3a273a372762132a0213021a76175a273a372762132a0a9409740213021a7a2739753765363526152a0519541503140313270213032a7527391436372a072a3715371437170313270 box27686_31_gram3213_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x816281328261326186b963b996b8b39898b6862198a086b996b898b661a58073a671967182618621762198a0213086b996b821a798b661a587a382a3a2738073a372a67196718621762198a032a0213021a761a587a382a3a27382738073a37282a1a671762132a0213021a7617587a3a273a372762132a0 box27686_31_gram3213_run32_eq (box27686_31_gram3213_run64_eq))

def box27686_31_gram3213 : Tree 12 := .close 92 0x816281328261326186b963b996b8b39898b6862198a086b996b898b661a58073a671967182618621762198a0213086b996b821a798b661a587a382a3a2738073a372a67196718621762198a032a0213021a761a587a382a3a27382738073a37282a1a671762132a0213021a7617587a3a273a372762132a0213021a76175a273a372762132a0a9409740213021a7a2739753765363526152a0519541503140313270213032a7527391436372a072a3715371437170313270
private theorem box27686_31_gram3213_checked : box27686_31_gram3213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3209_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3213_run (by decide +kernel)

def box27686_31_gram3209 : Tree 12 := .split 9 0x7653547132a75073637275a1a471a3717031 3 7 (86676767153146) box27686_31_gram3210 box27686_31_gram3213
private theorem box27686_31_gram3209_checked : box27686_31_gram3209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3208_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3209_run box27686_31_gram3209_left_eq box27686_31_gram3209_right_eq box27686_31_gram3210_checked box27686_31_gram3213_checked

private def box27686_31_gram3214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3208_right.bind (run row27686Orientation.signs 27 0x32a7a3212130321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_31_gram3214_run0 : Option (Grid 12) := box27686_31_gram3214_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3214_run0_eq : (box27686_31_gram3208_right.bind (run row27686Orientation.signs 27 0x32a7a3212130321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031)) = box27686_31_gram3214_run0 := by decide +kernel

private theorem box27686_31_gram3214_run : box27686_31_gram3208_right.bind (run row27686Orientation.signs 27 0x32a7a3212130321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031) = box27686_31_gram3214_run0 :=
  box27686_31_gram3214_run0_eq

def box27686_31_gram3214 : Tree 12 := .close 27 0x32a7a3212130321032a721a7a273a372a271a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031
private theorem box27686_31_gram3214_checked : box27686_31_gram3214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3208_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3214_run (by decide +kernel)

def box27686_31_gram3208 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-41300402572187) box27686_31_gram3209 box27686_31_gram3214
private theorem box27686_31_gram3208_checked : box27686_31_gram3208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3194_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3208_run box27686_31_gram3208_left_eq box27686_31_gram3208_right_eq box27686_31_gram3209_checked box27686_31_gram3214_checked

def box27686_31_gram3194 : Tree 12 := .split 2 0x32707031 1 10 (131267027983804) box27686_31_gram3195 box27686_31_gram3208
theorem box27686_31_gram3194_checked : box27686_31_gram3194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3164_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3194_run box27686_31_gram3194_left_eq box27686_31_gram3194_right_eq box27686_31_gram3195_checked box27686_31_gram3208_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
