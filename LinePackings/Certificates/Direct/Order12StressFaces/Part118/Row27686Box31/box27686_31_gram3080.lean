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
private theorem box27686_31_gram3080_run : box27686_31_gram3048_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3048_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3048_right

private def box27686_31_gram3080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3048_right 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram3080_left : Option (Grid 12) := box27686_31_gram3080_leftRows.map Grid.ofRows
private theorem box27686_31_gram3080_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3048_right 0 0 1 7 (-95671894793167) false = box27686_31_gram3080_left := by decide +kernel

private def box27686_31_gram3080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3048_right 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram3080_right : Option (Grid 12) := box27686_31_gram3080_rightRows.map Grid.ofRows
private theorem box27686_31_gram3080_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3048_right 0 0 1 7 (-95671894793167) true = box27686_31_gram3080_right := by decide +kernel

private def box27686_31_gram3081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3080_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_31_gram3081_run0 : Option (Grid 12) := box27686_31_gram3081_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3081_run0_eq : (box27686_31_gram3080_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_31_gram3081_run0 := by decide +kernel

private theorem box27686_31_gram3081_run : box27686_31_gram3080_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_31_gram3081_run0 :=
  box27686_31_gram3081_run0_eq

def box27686_31_gram3081 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_31_gram3081_checked : box27686_31_gram3081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3080_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3081_run (by decide +kernel)

private def box27686_31_gram3082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3080_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
private def box27686_31_gram3082_run0 : Option (Grid 12) := box27686_31_gram3082_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3082_run0_eq : (box27686_31_gram3080_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_31_gram3082_run0 := by decide +kernel

private theorem box27686_31_gram3082_run : box27686_31_gram3080_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_31_gram3082_run0 :=
  box27686_31_gram3082_run0_eq

private def box27686_31_gram3082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3082_run0 0 0 3 7 (80818572367608) false).map Grid.toRows)
private def box27686_31_gram3082_left : Option (Grid 12) := box27686_31_gram3082_leftRows.map Grid.ofRows
private theorem box27686_31_gram3082_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3082_run0 0 0 3 7 (80818572367608) false = box27686_31_gram3082_left := by decide +kernel

private def box27686_31_gram3082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3082_run0 0 0 3 7 (80818572367608) true).map Grid.toRows)
private def box27686_31_gram3082_right : Option (Grid 12) := box27686_31_gram3082_rightRows.map Grid.ofRows
private theorem box27686_31_gram3082_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3082_run0 0 0 3 7 (80818572367608) true = box27686_31_gram3082_right := by decide +kernel

private theorem box27686_31_gram3083_run : box27686_31_gram3082_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3082_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3082_left

private def box27686_31_gram3083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3082_left 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram3083_left : Option (Grid 12) := box27686_31_gram3083_leftRows.map Grid.ofRows
private theorem box27686_31_gram3083_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3082_left 0 0 1 10 (153676122173985) false = box27686_31_gram3083_left := by decide +kernel

private def box27686_31_gram3083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3082_left 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram3083_right : Option (Grid 12) := box27686_31_gram3083_rightRows.map Grid.ofRows
private theorem box27686_31_gram3083_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3082_left 0 0 1 10 (153676122173985) true = box27686_31_gram3083_right := by decide +kernel

private def box27686_31_gram3084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3083_left.bind (run row27686Orientation.signs 3 0x5073537175a1))).map Grid.toRows)
private def box27686_31_gram3084_run0 : Option (Grid 12) := box27686_31_gram3084_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3084_run0_eq : (box27686_31_gram3083_left.bind (run row27686Orientation.signs 3 0x5073537175a1)) = box27686_31_gram3084_run0 := by decide +kernel

private theorem box27686_31_gram3084_run : box27686_31_gram3083_left.bind (run row27686Orientation.signs 3 0x5073537175a1) = box27686_31_gram3084_run0 :=
  box27686_31_gram3084_run0_eq

private def box27686_31_gram3084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3084_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram3084_left : Option (Grid 12) := box27686_31_gram3084_leftRows.map Grid.ofRows
private theorem box27686_31_gram3084_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3084_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram3084_left := by decide +kernel

private def box27686_31_gram3084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3084_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram3084_right : Option (Grid 12) := box27686_31_gram3084_rightRows.map Grid.ofRows
private theorem box27686_31_gram3084_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3084_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram3084_right := by decide +kernel

private def box27686_31_gram3085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3084_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_31_gram3085_run0 : Option (Grid 12) := box27686_31_gram3085_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3085_run0_eq : (box27686_31_gram3084_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_31_gram3085_run0 := by decide +kernel

private theorem box27686_31_gram3085_run : box27686_31_gram3084_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_31_gram3085_run0 :=
  box27686_31_gram3085_run0_eq

def box27686_31_gram3085 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_31_gram3085_checked : box27686_31_gram3085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3084_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3085_run (by decide +kernel)

private def box27686_31_gram3086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3084_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031))).map Grid.toRows)
private def box27686_31_gram3086_run0 : Option (Grid 12) := box27686_31_gram3086_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3086_run0_eq : (box27686_31_gram3084_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031)) = box27686_31_gram3086_run0 := by decide +kernel

private theorem box27686_31_gram3086_run : box27686_31_gram3084_right.bind (run row27686Orientation.signs 9 0x7653637270515031327075a1a47153717031) = box27686_31_gram3086_run0 :=
  box27686_31_gram3086_run0_eq

private def box27686_31_gram3086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3086_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3086_left : Option (Grid 12) := box27686_31_gram3086_leftRows.map Grid.ofRows
private theorem box27686_31_gram3086_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3086_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3086_left := by decide +kernel

private def box27686_31_gram3086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3086_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3086_right : Option (Grid 12) := box27686_31_gram3086_rightRows.map Grid.ofRows
private theorem box27686_31_gram3086_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3086_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3086_right := by decide +kernel

private def box27686_31_gram3087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3086_left.bind (run row27686Orientation.signs 11 0x50314031327043a787a321736372a371537170313270))).map Grid.toRows)
private def box27686_31_gram3087_run0 : Option (Grid 12) := box27686_31_gram3087_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3087_run0_eq : (box27686_31_gram3086_left.bind (run row27686Orientation.signs 11 0x50314031327043a787a321736372a371537170313270)) = box27686_31_gram3087_run0 := by decide +kernel

private theorem box27686_31_gram3087_run : box27686_31_gram3086_left.bind (run row27686Orientation.signs 11 0x50314031327043a787a321736372a371537170313270) = box27686_31_gram3087_run0 :=
  box27686_31_gram3087_run0_eq

private def box27686_31_gram3087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3087_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram3087_left : Option (Grid 12) := box27686_31_gram3087_leftRows.map Grid.ofRows
private theorem box27686_31_gram3087_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3087_run0 0 0 1 10 (148073848626440) false = box27686_31_gram3087_left := by decide +kernel

private def box27686_31_gram3087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3087_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram3087_right : Option (Grid 12) := box27686_31_gram3087_rightRows.map Grid.ofRows
private theorem box27686_31_gram3087_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3087_run0 0 0 1 10 (148073848626440) true = box27686_31_gram3087_right := by decide +kernel

private def box27686_31_gram3088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3087_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a62186217621974086b996b898b661a596714031a62186217621974086b961a5967590439571a621762121a0617581939873a2738273954391439571a051a34154315031762121a03270974043a761a587a3a273a653765391439043635253717051a3414031984084a743a787a35273807375a154a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3088_run0 : Option (Grid 12) := box27686_31_gram3088_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3088_run0_eq : (box27686_31_gram3087_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a62186217621974086b996b898b661a596714031a62186217621974086b961a5967590439571a621762121a0617581939873a2738273954391439571a051a34154315031762121a03270974043a761a587a3a273a653765391439043635253717051a3414031984084a743a787a35273807375a154a1a471a371a051)) = box27686_31_gram3088_run0 := by decide +kernel

private def box27686_31_gram3088_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3088_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a62186217621974086b996b898b661a596714031a62186217621974086b961a5967590439571a621762121a0617581939873a2738273954391439571))).map Grid.toRows)
private def box27686_31_gram3088_run32 : Option (Grid 12) := box27686_31_gram3088_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3088_run32_eq : (box27686_31_gram3088_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a62186217621974086b996b898b661a596714031a62186217621974086b961a5967590439571a621762121a0617581939873a2738273954391439571)) = box27686_31_gram3088_run32 := by decide +kernel

private def box27686_31_gram3088_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3088_run32.bind (run row27686Orientation.signs 4 0x869186b996b898b6))).map Grid.toRows)
private def box27686_31_gram3088_run64 : Option (Grid 12) := box27686_31_gram3088_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3088_run64_eq : (box27686_31_gram3088_run32.bind (run row27686Orientation.signs 4 0x869186b996b898b6)) = box27686_31_gram3088_run64 := by decide +kernel

private theorem box27686_31_gram3088_run : box27686_31_gram3087_left.bind (run row27686Orientation.signs 68 0x869186b996b898b661a59671a62186217621974086b996b898b661a596714031a62186217621974086b961a5967590439571a621762121a0617581939873a2738273954391439571a051a34154315031762121a03270974043a761a587a3a273a653765391439043635253717051a3414031984084a743a787a35273807375a154a1a471a371a051) = box27686_31_gram3088_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x869186b996b898b661a59671a62186217621974086b996b898b661a596714031a62186217621974086b961a5967590439571a621762121a0617581939873a2738273954391439571a051a34154315031762121a03270974043a761a587a3a273a653765391439043635253717051a3414031984084a743a787a35273807375a154a1a471a371a051 box27686_31_gram3088_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x869186b996b898b661a59671a62186217621974086b996b898b661a596714031a62186217621974086b961a5967590439571a621762121a0617581939873a2738273954391439571 box27686_31_gram3088_run32_eq (box27686_31_gram3088_run64_eq))

def box27686_31_gram3088 : Tree 12 := .close 68 0x869186b996b898b661a59671a62186217621974086b996b898b661a596714031a62186217621974086b961a5967590439571a621762121a0617581939873a2738273954391439571a051a34154315031762121a03270974043a761a587a3a273a653765391439043635253717051a3414031984084a743a787a35273807375a154a1a471a371a051
private theorem box27686_31_gram3088_checked : box27686_31_gram3088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3087_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3088_run (by decide +kernel)

private def box27686_31_gram3089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3087_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a58273807398439671a6218621762132a021a086b984a761a5967597548193a273827398439543914387a1a621762132a021a0974084a743a7617587a38193a2739843914387a19571a451a051a341543150314031762121a03270974084a743a761a587a384938193a273a073a65376539143904363525371a4517051a3415431403132a0984084a743a7a2735273807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3089_run0 : Option (Grid 12) := box27686_31_gram3089_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3089_run0_eq : (box27686_31_gram3087_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a58273807398439671a6218621762132a021a086b984a761a5967597548193a273827398439543914387a1a621762132a021a0974084a743a7617587a38193a2739843914387a19571a451a051a341543150314031762121a03270974084a743a761a587a384938193a273a073a65376539143904363525371a4517051a3415431403132a0984084a743a7a2735273807387a175a154a1a471a371a051)) = box27686_31_gram3089_run0 := by decide +kernel

private def box27686_31_gram3089_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3089_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a58273807398439671a6218621762132a021a086b984a761a5967597548193a273827398439543914387a1a621762132a021a0974084a743a7617587a38193a2739843914387a19571a451a051a341543150314031762121a032709740))).map Grid.toRows)
private def box27686_31_gram3089_run32 : Option (Grid 12) := box27686_31_gram3089_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3089_run32_eq : (box27686_31_gram3089_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a58273807398439671a6218621762132a021a086b984a761a5967597548193a273827398439543914387a1a621762132a021a0974084a743a7617587a38193a2739843914387a19571a451a051a341543150314031762121a032709740)) = box27686_31_gram3089_run32 := by decide +kernel

private def box27686_31_gram3089_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3089_run32.bind (run row27686Orientation.signs 24 0x60828072607276816081826186b996b898b661a58273807398439671a6218621762132a021a086b984a761a596759754))).map Grid.toRows)
private def box27686_31_gram3089_run64 : Option (Grid 12) := box27686_31_gram3089_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3089_run64_eq : (box27686_31_gram3089_run32.bind (run row27686Orientation.signs 24 0x60828072607276816081826186b996b898b661a58273807398439671a6218621762132a021a086b984a761a596759754)) = box27686_31_gram3089_run64 := by decide +kernel

private theorem box27686_31_gram3089_run : box27686_31_gram3087_right.bind (run row27686Orientation.signs 88 0x60828072607276816081826186b996b898b661a58273807398439671a6218621762132a021a086b984a761a5967597548193a273827398439543914387a1a621762132a021a0974084a743a7617587a38193a2739843914387a19571a451a051a341543150314031762121a03270974084a743a761a587a384938193a273a073a65376539143904363525371a4517051a3415431403132a0984084a743a7a2735273807387a175a154a1a471a371a051) = box27686_31_gram3089_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x60828072607276816081826186b996b898b661a58273807398439671a6218621762132a021a086b984a761a5967597548193a273827398439543914387a1a621762132a021a0974084a743a7617587a38193a2739843914387a19571a451a051a341543150314031762121a03270974084a743a761a587a384938193a273a073a65376539143904363525371a4517051a3415431403132a0984084a743a7a2735273807387a175a154a1a471a371a051 box27686_31_gram3089_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x60828072607276816081826186b996b898b661a58273807398439671a6218621762132a021a086b984a761a5967597548193a273827398439543914387a1a621762132a021a0974084a743a7617587a38193a2739843914387a19571a451a051a341543150314031762121a032709740 box27686_31_gram3089_run32_eq (box27686_31_gram3089_run64_eq))

def box27686_31_gram3089 : Tree 12 := .close 88 0x60828072607276816081826186b996b898b661a58273807398439671a6218621762132a021a086b984a761a5967597548193a273827398439543914387a1a621762132a021a0974084a743a7617587a38193a2739843914387a19571a451a051a341543150314031762121a03270974084a743a761a587a384938193a273a073a65376539143904363525371a4517051a3415431403132a0984084a743a7a2735273807387a175a154a1a471a371a051
private theorem box27686_31_gram3089_checked : box27686_31_gram3089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3087_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3089_run (by decide +kernel)

def box27686_31_gram3087 : Tree 12 := .split 11 0x50314031327043a787a321736372a371537170313270 1 10 (148073848626440) box27686_31_gram3088 box27686_31_gram3089
private theorem box27686_31_gram3087_checked : box27686_31_gram3087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3086_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3087_run box27686_31_gram3087_left_eq box27686_31_gram3087_right_eq box27686_31_gram3088_checked box27686_31_gram3089_checked

private def box27686_31_gram3090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3086_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b193819398439671862186b996b8b39884a798b661a5819387328261a621862186b996b898b6819396718621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974084a743a761a58273807391439043a45154314031a621213043a7617587a3a27361527632a451a35154313270213043a7527376536372a3716371537132717051753170313270))).map Grid.toRows)
private def box27686_31_gram3090_run0 : Option (Grid 12) := box27686_31_gram3090_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3090_run0_eq : (box27686_31_gram3086_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b193819398439671862186b996b8b39884a798b661a5819387328261a621862186b996b898b6819396718621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974084a743a761a58273807391439043a45154314031a621213043a7617587a3a27361527632a451a35154313270213043a7527376536372a3716371537132717051753170313270)) = box27686_31_gram3090_run0 := by decide +kernel

private def box27686_31_gram3090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3090_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6b193819398439671862186b996b8b39884a798b661a5819387328261a621862186b996b898b6819396718621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974084a743a761a5))).map Grid.toRows)
private def box27686_31_gram3090_run32 : Option (Grid 12) := box27686_31_gram3090_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3090_run32_eq : (box27686_31_gram3090_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6b193819398439671862186b996b8b39884a798b661a5819387328261a621862186b996b898b6819396718621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974084a743a761a5)) = box27686_31_gram3090_run32 := by decide +kernel

private def box27686_31_gram3090_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3090_run32.bind (run row27686Orientation.signs 18 0x61b8b19898b6b193819398439671862186b996b8b39884a798b661a5819387328261a621))).map Grid.toRows)
private def box27686_31_gram3090_run64 : Option (Grid 12) := box27686_31_gram3090_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3090_run64_eq : (box27686_31_gram3090_run32.bind (run row27686Orientation.signs 18 0x61b8b19898b6b193819398439671862186b996b8b39884a798b661a5819387328261a621)) = box27686_31_gram3090_run64 := by decide +kernel

private theorem box27686_31_gram3090_run : box27686_31_gram3086_right.bind (run row27686Orientation.signs 82 0x61b8b19898b6b193819398439671862186b996b8b39884a798b661a5819387328261a621862186b996b898b6819396718621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974084a743a761a58273807391439043a45154314031a621213043a7617587a3a27361527632a451a35154313270213043a7527376536372a3716371537132717051753170313270) = box27686_31_gram3090_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x61b8b19898b6b193819398439671862186b996b8b39884a798b661a5819387328261a621862186b996b898b6819396718621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974084a743a761a58273807391439043a45154314031a621213043a7617587a3a27361527632a451a35154313270213043a7527376536372a3716371537132717051753170313270 box27686_31_gram3090_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x61b8b19898b6b193819398439671862186b996b8b39884a798b661a5819387328261a621862186b996b898b6819396718621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974084a743a761a5 box27686_31_gram3090_run32_eq (box27686_31_gram3090_run64_eq))

def box27686_31_gram3090 : Tree 12 := .close 82 0x61b8b19898b6b193819398439671862186b996b8b39884a798b661a5819387328261a621862186b996b898b6819396718621762186b998b661a598739671a62186217621974086b961a5819398739143904396714031a62176219840974084a743a761a58273807391439043a45154314031a621213043a7617587a3a27361527632a451a35154313270213043a7527376536372a3716371537132717051753170313270
private theorem box27686_31_gram3090_checked : box27686_31_gram3090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3086_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3090_run (by decide +kernel)

def box27686_31_gram3086 : Tree 12 := .split 9 0x7653637270515031327075a1a47153717031 3 7 (74960377582070) box27686_31_gram3087 box27686_31_gram3090
private theorem box27686_31_gram3086_checked : box27686_31_gram3086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3084_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3086_run box27686_31_gram3086_left_eq box27686_31_gram3086_right_eq box27686_31_gram3087_checked box27686_31_gram3090_checked

def box27686_31_gram3084 : Tree 12 := .split 3 0x5073537175a1 1 7 (-84797596348971) box27686_31_gram3085 box27686_31_gram3086
private theorem box27686_31_gram3084_checked : box27686_31_gram3084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3083_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3084_run box27686_31_gram3084_left_eq box27686_31_gram3084_right_eq box27686_31_gram3085_checked box27686_31_gram3086_checked

private def box27686_31_gram3091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3083_right.bind (run row27686Orientation.signs 7 0xa273a351a05150315073537175a1))).map Grid.toRows)
private def box27686_31_gram3091_run0 : Option (Grid 12) := box27686_31_gram3091_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3091_run0_eq : (box27686_31_gram3083_right.bind (run row27686Orientation.signs 7 0xa273a351a05150315073537175a1)) = box27686_31_gram3091_run0 := by decide +kernel

private theorem box27686_31_gram3091_run : box27686_31_gram3083_right.bind (run row27686Orientation.signs 7 0xa273a351a05150315073537175a1) = box27686_31_gram3091_run0 :=
  box27686_31_gram3091_run0_eq

private def box27686_31_gram3091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3091_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram3091_left : Option (Grid 12) := box27686_31_gram3091_leftRows.map Grid.ofRows
private theorem box27686_31_gram3091_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3091_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram3091_left := by decide +kernel

private def box27686_31_gram3091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3091_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram3091_right : Option (Grid 12) := box27686_31_gram3091_rightRows.map Grid.ofRows
private theorem box27686_31_gram3091_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3091_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram3091_right := by decide +kernel

private def box27686_31_gram3092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3091_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_31_gram3092_run0 : Option (Grid 12) := box27686_31_gram3092_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3092_run0_eq : (box27686_31_gram3091_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_31_gram3092_run0 := by decide +kernel

private theorem box27686_31_gram3092_run : box27686_31_gram3091_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_31_gram3092_run0 :=
  box27686_31_gram3092_run0_eq

def box27686_31_gram3092 : Tree 12 := .close 2 0xa1757531
private theorem box27686_31_gram3092_checked : box27686_31_gram3092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3091_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3092_run (by decide +kernel)

private def box27686_31_gram3093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3091_right.bind (run row27686Orientation.signs 32 0x61a5a273a62132a0213061a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a62161a5a621213061a5a653635232a0a94032a7a27352736372a351a05150314031327043a7765363725371a4517051543132a043a7a675a27375a1a471703132a0))).map Grid.toRows)
private def box27686_31_gram3093_run0 : Option (Grid 12) := box27686_31_gram3093_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3093_run0_eq : (box27686_31_gram3091_right.bind (run row27686Orientation.signs 32 0x61a5a273a62132a0213061a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a62161a5a621213061a5a653635232a0a94032a7a27352736372a351a05150314031327043a7765363725371a4517051543132a043a7a675a27375a1a471703132a0)) = box27686_31_gram3093_run0 := by decide +kernel

private def box27686_31_gram3093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3093_run0.bind (run row27686Orientation.signs 22 0x61a5a273a62132a0213061a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a621))).map Grid.toRows)
private def box27686_31_gram3093_run32 : Option (Grid 12) := box27686_31_gram3093_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3093_run32_eq : (box27686_31_gram3093_run0.bind (run row27686Orientation.signs 22 0x61a5a273a62132a0213061a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a621)) = box27686_31_gram3093_run32 := by decide +kernel

private theorem box27686_31_gram3093_run : box27686_31_gram3091_right.bind (run row27686Orientation.signs 54 0x61a5a273a62132a0213061a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a62161a5a621213061a5a653635232a0a94032a7a27352736372a351a05150314031327043a7765363725371a4517051543132a043a7a675a27375a1a471703132a0) = box27686_31_gram3093_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x61a5a273a62132a0213061a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a62161a5a621213061a5a653635232a0a94032a7a27352736372a351a05150314031327043a7765363725371a4517051543132a043a7a675a27375a1a471703132a0 box27686_31_gram3093_run0_eq (box27686_31_gram3093_run32_eq)

private def box27686_31_gram3093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3093_run32 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3093_left : Option (Grid 12) := box27686_31_gram3093_leftRows.map Grid.ofRows
private theorem box27686_31_gram3093_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3093_run32 0 0 3 7 (74960377582070) false = box27686_31_gram3093_left := by decide +kernel

private def box27686_31_gram3093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3093_run32 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3093_right : Option (Grid 12) := box27686_31_gram3093_rightRows.map Grid.ofRows
private theorem box27686_31_gram3093_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3093_run32 0 0 3 7 (74960377582070) true = box27686_31_gram3093_right := by decide +kernel

private def box27686_31_gram3094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3093_left.bind (run row27686Orientation.signs 32 0x98739863637276819761762132a086b963a996b898b661a5637581939873a27321739671a6218621762132a0a940974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a621762132a098409740213084a743a761a587a3a273a07380739143537143717031a62132a02130))).map Grid.toRows)
private def box27686_31_gram3094_run0 : Option (Grid 12) := box27686_31_gram3094_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3094_run0_eq : (box27686_31_gram3093_left.bind (run row27686Orientation.signs 32 0x98739863637276819761762132a086b963a996b898b661a5637581939873a27321739671a6218621762132a0a940974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a621762132a098409740213084a743a761a587a3a273a07380739143537143717031a62132a02130)) = box27686_31_gram3094_run0 := by decide +kernel

private def box27686_31_gram3094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3094_run0.bind (run row27686Orientation.signs 32 0x98739863637276819761762132a086b963a996b898b661a5637581939873a27321739671a6218621762132a0a940974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a3))).map Grid.toRows)
private def box27686_31_gram3094_run32 : Option (Grid 12) := box27686_31_gram3094_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3094_run32_eq : (box27686_31_gram3094_run0.bind (run row27686Orientation.signs 32 0x98739863637276819761762132a086b963a996b898b661a5637581939873a27321739671a6218621762132a0a940974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a3)) = box27686_31_gram3094_run32 := by decide +kernel

private def box27686_31_gram3094_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3094_run32.bind (run row27686Orientation.signs 15 0x98739863637276819761762132a086b963a996b898b661a5637581939873))).map Grid.toRows)
private def box27686_31_gram3094_run64 : Option (Grid 12) := box27686_31_gram3094_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3094_run64_eq : (box27686_31_gram3094_run32.bind (run row27686Orientation.signs 15 0x98739863637276819761762132a086b963a996b898b661a5637581939873)) = box27686_31_gram3094_run64 := by decide +kernel

private theorem box27686_31_gram3094_run : box27686_31_gram3093_left.bind (run row27686Orientation.signs 79 0x98739863637276819761762132a086b963a996b898b661a5637581939873a27321739671a6218621762132a0a940974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a621762132a098409740213084a743a761a587a3a273a07380739143537143717031a62132a02130) = box27686_31_gram3094_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x98739863637276819761762132a086b963a996b898b661a5637581939873a27321739671a6218621762132a0a940974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a621762132a098409740213084a743a761a587a3a273a07380739143537143717031a62132a02130 box27686_31_gram3094_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x98739863637276819761762132a086b963a996b898b661a5637581939873a27321739671a6218621762132a0a940974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a3 box27686_31_gram3094_run32_eq (box27686_31_gram3094_run64_eq))

def box27686_31_gram3094 : Tree 12 := .close 79 0x98739863637276819761762132a086b963a996b898b661a5637581939873a27321739671a6218621762132a0a940974086b996b898b661a581939873a273827321739143904396714031a6218621762132a0974086b943a732a761a587a381939873a27382732173914390439671a451a35154314031a621762132a098409740213084a743a761a587a3a273a07380739143537143717031a62132a02130
private theorem box27686_31_gram3094_checked : box27686_31_gram3094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3093_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3094_run (by decide +kernel)

private def box27686_31_gram3095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3093_right.bind (run row27686Orientation.signs 32 0x927197619261963163a996b898b661a56375987391439671a621862176219740213086b943a732a761a59675975487a375a392a390a381939873a2738273954391439571a451a35154314031a621762132a0a94098409740213084a743a732a787a3a273a07380739143547153713271705175317031))).map Grid.toRows)
private def box27686_31_gram3095_run0 : Option (Grid 12) := box27686_31_gram3095_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3095_run0_eq : (box27686_31_gram3093_right.bind (run row27686Orientation.signs 32 0x927197619261963163a996b898b661a56375987391439671a621862176219740213086b943a732a761a59675975487a375a392a390a381939873a2738273954391439571a451a35154314031a621762132a0a94098409740213084a743a732a787a3a273a07380739143547153713271705175317031)) = box27686_31_gram3095_run0 := by decide +kernel

private def box27686_31_gram3095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3095_run0.bind (run row27686Orientation.signs 27 0x927197619261963163a996b898b661a56375987391439671a621862176219740213086b943a732a761a59675975487a375a392a390a3))).map Grid.toRows)
private def box27686_31_gram3095_run32 : Option (Grid 12) := box27686_31_gram3095_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3095_run32_eq : (box27686_31_gram3095_run0.bind (run row27686Orientation.signs 27 0x927197619261963163a996b898b661a56375987391439671a621862176219740213086b943a732a761a59675975487a375a392a390a3)) = box27686_31_gram3095_run32 := by decide +kernel

private theorem box27686_31_gram3095_run : box27686_31_gram3093_right.bind (run row27686Orientation.signs 59 0x927197619261963163a996b898b661a56375987391439671a621862176219740213086b943a732a761a59675975487a375a392a390a381939873a2738273954391439571a451a35154314031a621762132a0a94098409740213084a743a732a787a3a273a07380739143547153713271705175317031) = box27686_31_gram3095_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x927197619261963163a996b898b661a56375987391439671a621862176219740213086b943a732a761a59675975487a375a392a390a381939873a2738273954391439571a451a35154314031a621762132a0a94098409740213084a743a732a787a3a273a07380739143547153713271705175317031 box27686_31_gram3095_run0_eq (box27686_31_gram3095_run32_eq)

def box27686_31_gram3095 : Tree 12 := .close 59 0x927197619261963163a996b898b661a56375987391439671a621862176219740213086b943a732a761a59675975487a375a392a390a381939873a2738273954391439571a451a35154314031a621762132a0a94098409740213084a743a732a787a3a273a07380739143547153713271705175317031
private theorem box27686_31_gram3095_checked : box27686_31_gram3095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3093_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3095_run (by decide +kernel)

def box27686_31_gram3093 : Tree 12 := .split 54 0x61a5a273a62132a0213061a590a3a273a62132a0a940213061a590a3a273a62132a0a94061a590a3a273a62161a5a621213061a5a653635232a0a94032a7a27352736372a351a05150314031327043a7765363725371a4517051543132a043a7a675a27375a1a471703132a0 3 7 (74960377582070) box27686_31_gram3094 box27686_31_gram3095
private theorem box27686_31_gram3093_checked : box27686_31_gram3093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3091_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3093_run box27686_31_gram3093_left_eq box27686_31_gram3093_right_eq box27686_31_gram3094_checked box27686_31_gram3095_checked

def box27686_31_gram3091 : Tree 12 := .split 7 0xa273a351a05150315073537175a1 1 7 (-84797596348971) box27686_31_gram3092 box27686_31_gram3093
private theorem box27686_31_gram3091_checked : box27686_31_gram3091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3083_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3091_run box27686_31_gram3091_left_eq box27686_31_gram3091_right_eq box27686_31_gram3092_checked box27686_31_gram3093_checked

def box27686_31_gram3083 : Tree 12 := .split 0 0x0 1 10 (153676122173985) box27686_31_gram3084 box27686_31_gram3091
private theorem box27686_31_gram3083_checked : box27686_31_gram3083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3082_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3083_run box27686_31_gram3083_left_eq box27686_31_gram3083_right_eq box27686_31_gram3084_checked box27686_31_gram3091_checked

private def box27686_31_gram3096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3082_right.bind (run row27686Orientation.signs 4 0x71a5753171a57531))).map Grid.toRows)
private def box27686_31_gram3096_run0 : Option (Grid 12) := box27686_31_gram3096_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3096_run0_eq : (box27686_31_gram3082_right.bind (run row27686Orientation.signs 4 0x71a5753171a57531)) = box27686_31_gram3096_run0 := by decide +kernel

private theorem box27686_31_gram3096_run : box27686_31_gram3082_right.bind (run row27686Orientation.signs 4 0x71a5753171a57531) = box27686_31_gram3096_run0 :=
  box27686_31_gram3096_run0_eq

def box27686_31_gram3096 : Tree 12 := .close 4 0x71a5753171a57531
private theorem box27686_31_gram3096_checked : box27686_31_gram3096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3082_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3096_run (by decide +kernel)

def box27686_31_gram3082 : Tree 12 := .split 1 0x9731 3 7 (80818572367608) box27686_31_gram3083 box27686_31_gram3096
private theorem box27686_31_gram3082_checked : box27686_31_gram3082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3080_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3082_run box27686_31_gram3082_left_eq box27686_31_gram3082_right_eq box27686_31_gram3083_checked box27686_31_gram3096_checked

def box27686_31_gram3080 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram3081 box27686_31_gram3082
theorem box27686_31_gram3080_checked : box27686_31_gram3080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3048_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3080_run box27686_31_gram3080_left_eq box27686_31_gram3080_right_eq box27686_31_gram3081_checked box27686_31_gram3082_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
