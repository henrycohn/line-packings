module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram913_left.bind (run row27686Orientation.signs 4 0x2173213032707031))).map Grid.toRows)
private def box27686_18_gram914_run0 : Option (Grid 12) := box27686_18_gram914_run0Rows.map Grid.ofRows
private theorem box27686_18_gram914_run0_eq : (box27686_18_gram913_left.bind (run row27686Orientation.signs 4 0x2173213032707031)) = box27686_18_gram914_run0 := by decide +kernel

private theorem box27686_18_gram914_run : box27686_18_gram913_left.bind (run row27686Orientation.signs 4 0x2173213032707031) = box27686_18_gram914_run0 :=
  box27686_18_gram914_run0_eq

private def box27686_18_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram914_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram914_left : Option (Grid 12) := box27686_18_gram914_leftRows.map Grid.ofRows
private theorem box27686_18_gram914_left_eq : splitChild? row27686Orientation.signs box27686_18_gram914_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram914_left := by decide +kernel

private def box27686_18_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram914_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram914_right : Option (Grid 12) := box27686_18_gram914_rightRows.map Grid.ofRows
private theorem box27686_18_gram914_right_eq : splitChild? row27686Orientation.signs box27686_18_gram914_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram914_right := by decide +kernel

private def box27686_18_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram914_left.bind (run row27686Orientation.signs 11 0x40312173437132706320321043a76072a471a3717031))).map Grid.toRows)
private def box27686_18_gram915_run0 : Option (Grid 12) := box27686_18_gram915_run0Rows.map Grid.ofRows
private theorem box27686_18_gram915_run0_eq : (box27686_18_gram914_left.bind (run row27686Orientation.signs 11 0x40312173437132706320321043a76072a471a3717031)) = box27686_18_gram915_run0 := by decide +kernel

private theorem box27686_18_gram915_run : box27686_18_gram914_left.bind (run row27686Orientation.signs 11 0x40312173437132706320321043a76072a471a3717031) = box27686_18_gram915_run0 :=
  box27686_18_gram915_run0_eq

private def box27686_18_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram915_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram915_left : Option (Grid 12) := box27686_18_gram915_leftRows.map Grid.ofRows
private theorem box27686_18_gram915_left_eq : splitChild? row27686Orientation.signs box27686_18_gram915_run0 0 0 1 10 (103808708221115) false = box27686_18_gram915_left := by decide +kernel

private def box27686_18_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram915_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram915_right : Option (Grid 12) := box27686_18_gram915_rightRows.map Grid.ofRows
private theorem box27686_18_gram915_right_eq : splitChild? row27686Orientation.signs box27686_18_gram915_run0 0 0 1 10 (103808708221115) true = box27686_18_gram915_right := by decide +kernel

private def box27686_18_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram915_left.bind (run row27686Orientation.signs 32 0x719676956175976576329671973163b996b8b398619786756175917497839173763287a195718571984063b996b8b398847195419731862198408193978382739173807387a18471917481939783917387a161a59174819397839173a6537653635287a19174819397835273917387a1854153419840917484939783817387a184a154715371984084a78173807387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram916_run0 : Option (Grid 12) := box27686_18_gram916_run0Rows.map Grid.ofRows
private theorem box27686_18_gram916_run0_eq : (box27686_18_gram915_left.bind (run row27686Orientation.signs 32 0x719676956175976576329671973163b996b8b398619786756175917497839173763287a195718571984063b996b8b398847195419731862198408193978382739173807387a18471917481939783917387a161a59174819397839173a6537653635287a19174819397835273917387a1854153419840917484939783817387a184a154715371984084a78173807387a175a1a471a371)) = box27686_18_gram916_run0 := by decide +kernel

private def box27686_18_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram916_run0.bind (run row27686Orientation.signs 32 0x719676956175976576329671973163b996b8b398619786756175917497839173763287a195718571984063b996b8b398847195419731862198408193978382739173807387a18471917481939783917387a161a59174))).map Grid.toRows)
private def box27686_18_gram916_run32 : Option (Grid 12) := box27686_18_gram916_run32Rows.map Grid.ofRows
private theorem box27686_18_gram916_run32_eq : (box27686_18_gram916_run0.bind (run row27686Orientation.signs 32 0x719676956175976576329671973163b996b8b398619786756175917497839173763287a195718571984063b996b8b398847195419731862198408193978382739173807387a18471917481939783917387a161a59174)) = box27686_18_gram916_run32 := by decide +kernel

private def box27686_18_gram916_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram916_run32.bind (run row27686Orientation.signs 11 0x719676956175976576329671973163b996b8b3986197))).map Grid.toRows)
private def box27686_18_gram916_run64 : Option (Grid 12) := box27686_18_gram916_run64Rows.map Grid.ofRows
private theorem box27686_18_gram916_run64_eq : (box27686_18_gram916_run32.bind (run row27686Orientation.signs 11 0x719676956175976576329671973163b996b8b3986197)) = box27686_18_gram916_run64 := by decide +kernel

private theorem box27686_18_gram916_run : box27686_18_gram915_left.bind (run row27686Orientation.signs 75 0x719676956175976576329671973163b996b8b398619786756175917497839173763287a195718571984063b996b8b398847195419731862198408193978382739173807387a18471917481939783917387a161a59174819397839173a6537653635287a19174819397835273917387a1854153419840917484939783817387a184a154715371984084a78173807387a175a1a471a371) = box27686_18_gram916_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x719676956175976576329671973163b996b8b398619786756175917497839173763287a195718571984063b996b8b398847195419731862198408193978382739173807387a18471917481939783917387a161a59174819397839173a6537653635287a19174819397835273917387a1854153419840917484939783817387a184a154715371984084a78173807387a175a1a471a371 box27686_18_gram916_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x719676956175976576329671973163b996b8b398619786756175917497839173763287a195718571984063b996b8b398847195419731862198408193978382739173807387a18471917481939783917387a161a59174 box27686_18_gram916_run32_eq (box27686_18_gram916_run64_eq))

def box27686_18_gram916 : Tree 12 := .close 75 0x719676956175976576329671973163b996b8b398619786756175917497839173763287a195718571984063b996b8b398847195419731862198408193978382739173807387a18471917481939783917387a161a59174819397839173a6537653635287a19174819397835273917387a1854153419840917484939783817387a184a154715371984084a78173807387a175a1a471a371
private theorem box27686_18_gram916_checked : box27686_18_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram915_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram916_run (by decide +kernel)

private def box27686_18_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram915_right.bind (run row27686Orientation.signs 13 0x817387a15273817353415471537184a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram917_run0 : Option (Grid 12) := box27686_18_gram917_run0Rows.map Grid.ofRows
private theorem box27686_18_gram917_run0_eq : (box27686_18_gram915_right.bind (run row27686Orientation.signs 13 0x817387a15273817353415471537184a787a387a175a1a471a371)) = box27686_18_gram917_run0 := by decide +kernel

private theorem box27686_18_gram917_run : box27686_18_gram915_right.bind (run row27686Orientation.signs 13 0x817387a15273817353415471537184a787a387a175a1a471a371) = box27686_18_gram917_run0 :=
  box27686_18_gram917_run0_eq

private def box27686_18_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram917_run0 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram917_left : Option (Grid 12) := box27686_18_gram917_leftRows.map Grid.ofRows
private theorem box27686_18_gram917_left_eq : splitChild? row27686Orientation.signs box27686_18_gram917_run0 0 0 3 7 (70345649908121) false = box27686_18_gram917_left := by decide +kernel

private def box27686_18_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram917_run0 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram917_right : Option (Grid 12) := box27686_18_gram917_rightRows.map Grid.ofRows
private theorem box27686_18_gram917_right_eq : splitChild? row27686Orientation.signs box27686_18_gram917_run0 0 0 3 7 (70345649908121) true = box27686_18_gram917_right := by decide +kernel

private def box27686_18_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram917_left.bind (run row27686Orientation.signs 32 0x98b69671867197317621984096b86175849321738073914387a18471862176219840321061a58273817321738073a6537653635287a184a1a371537143713270))).map Grid.toRows)
private def box27686_18_gram918_run0 : Option (Grid 12) := box27686_18_gram918_run0Rows.map Grid.ofRows
private theorem box27686_18_gram918_run0_eq : (box27686_18_gram917_left.bind (run row27686Orientation.signs 32 0x98b69671867197317621984096b86175849321738073914387a18471862176219840321061a58273817321738073a6537653635287a184a1a371537143713270)) = box27686_18_gram918_run0 := by decide +kernel

private theorem box27686_18_gram918_run : box27686_18_gram917_left.bind (run row27686Orientation.signs 32 0x98b69671867197317621984096b86175849321738073914387a18471862176219840321061a58273817321738073a6537653635287a184a1a371537143713270) = box27686_18_gram918_run0 :=
  box27686_18_gram918_run0_eq

def box27686_18_gram918 : Tree 12 := .close 32 0x98b69671867197317621984096b86175849321738073914387a18471862176219840321061a58273817321738073a6537653635287a184a1a371537143713270
private theorem box27686_18_gram918_checked : box27686_18_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram917_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram918_run (by decide +kernel)

private def box27686_18_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram917_right.bind (run row27686Orientation.signs 32 0x98b69671867197317621984096b8617584938193978321734031862176213270984043a761a58273817321738073a65376539143635287a184a1a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram919_run0 : Option (Grid 12) := box27686_18_gram919_run0Rows.map Grid.ofRows
private theorem box27686_18_gram919_run0_eq : (box27686_18_gram917_right.bind (run row27686Orientation.signs 32 0x98b69671867197317621984096b8617584938193978321734031862176213270984043a761a58273817321738073a65376539143635287a184a1a3715371437170313270)) = box27686_18_gram919_run0 := by decide +kernel

private def box27686_18_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram919_run0.bind (run row27686Orientation.signs 2 0x98b69671))).map Grid.toRows)
private def box27686_18_gram919_run32 : Option (Grid 12) := box27686_18_gram919_run32Rows.map Grid.ofRows
private theorem box27686_18_gram919_run32_eq : (box27686_18_gram919_run0.bind (run row27686Orientation.signs 2 0x98b69671)) = box27686_18_gram919_run32 := by decide +kernel

private theorem box27686_18_gram919_run : box27686_18_gram917_right.bind (run row27686Orientation.signs 34 0x98b69671867197317621984096b8617584938193978321734031862176213270984043a761a58273817321738073a65376539143635287a184a1a3715371437170313270) = box27686_18_gram919_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b69671867197317621984096b8617584938193978321734031862176213270984043a761a58273817321738073a65376539143635287a184a1a3715371437170313270 box27686_18_gram919_run0_eq (box27686_18_gram919_run32_eq)

def box27686_18_gram919 : Tree 12 := .close 34 0x98b69671867197317621984096b8617584938193978321734031862176213270984043a761a58273817321738073a65376539143635287a184a1a3715371437170313270
private theorem box27686_18_gram919_checked : box27686_18_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram917_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram919_run (by decide +kernel)

def box27686_18_gram917 : Tree 12 := .split 13 0x817387a15273817353415471537184a787a387a175a1a471a371 3 7 (70345649908121) box27686_18_gram918 box27686_18_gram919
private theorem box27686_18_gram917_checked : box27686_18_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram915_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram917_run box27686_18_gram917_left_eq box27686_18_gram917_right_eq box27686_18_gram918_checked box27686_18_gram919_checked

def box27686_18_gram915 : Tree 12 := .split 11 0x40312173437132706320321043a76072a471a3717031 1 10 (103808708221115) box27686_18_gram916 box27686_18_gram917
private theorem box27686_18_gram915_checked : box27686_18_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram914_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram915_run box27686_18_gram915_left_eq box27686_18_gram915_right_eq box27686_18_gram916_checked box27686_18_gram917_checked

private def box27686_18_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram914_right.bind (run row27686Orientation.signs 22 0x817387a121303210817387a1213032108173537121306320321087a32173607287a175a1a371437170313210))).map Grid.toRows)
private def box27686_18_gram920_run0 : Option (Grid 12) := box27686_18_gram920_run0Rows.map Grid.ofRows
private theorem box27686_18_gram920_run0_eq : (box27686_18_gram914_right.bind (run row27686Orientation.signs 22 0x817387a121303210817387a1213032108173537121306320321087a32173607287a175a1a371437170313210)) = box27686_18_gram920_run0 := by decide +kernel

private theorem box27686_18_gram920_run : box27686_18_gram914_right.bind (run row27686Orientation.signs 22 0x817387a121303210817387a1213032108173537121306320321087a32173607287a175a1a371437170313210) = box27686_18_gram920_run0 :=
  box27686_18_gram920_run0_eq

private def box27686_18_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram920_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram920_left : Option (Grid 12) := box27686_18_gram920_leftRows.map Grid.ofRows
private theorem box27686_18_gram920_left_eq : splitChild? row27686Orientation.signs box27686_18_gram920_run0 0 0 1 10 (103808708221115) false = box27686_18_gram920_left := by decide +kernel

private def box27686_18_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram920_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram920_right : Option (Grid 12) := box27686_18_gram920_rightRows.map Grid.ofRows
private theorem box27686_18_gram920_right_eq : splitChild? row27686Orientation.signs box27686_18_gram920_run0 0 0 1 10 (103808708221115) true = box27686_18_gram920_right := by decide +kernel

private def box27686_18_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram920_left.bind (run row27686Orientation.signs 32 0x96809860964086b996b898b664a5607276816081a6719671867164717621984096b861a56175978381738073a681867176219840a685617587a184a186718571762161a581738073a65376539143635287a15371403184a743a75273817387a175a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram921_run0 : Option (Grid 12) := box27686_18_gram921_run0Rows.map Grid.ofRows
private theorem box27686_18_gram921_run0_eq : (box27686_18_gram920_left.bind (run row27686Orientation.signs 32 0x96809860964086b996b898b664a5607276816081a6719671867164717621984096b861a56175978381738073a681867176219840a685617587a184a186718571762161a581738073a65376539143635287a15371403184a743a75273817387a175a154a1a471a371)) = box27686_18_gram921_run0 := by decide +kernel

private def box27686_18_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram921_run0.bind (run row27686Orientation.signs 20 0x96809860964086b996b898b664a5607276816081a6719671867164717621984096b861a561759783))).map Grid.toRows)
private def box27686_18_gram921_run32 : Option (Grid 12) := box27686_18_gram921_run32Rows.map Grid.ofRows
private theorem box27686_18_gram921_run32_eq : (box27686_18_gram921_run0.bind (run row27686Orientation.signs 20 0x96809860964086b996b898b664a5607276816081a6719671867164717621984096b861a561759783)) = box27686_18_gram921_run32 := by decide +kernel

private theorem box27686_18_gram921_run : box27686_18_gram920_left.bind (run row27686Orientation.signs 52 0x96809860964086b996b898b664a5607276816081a6719671867164717621984096b861a56175978381738073a681867176219840a685617587a184a186718571762161a581738073a65376539143635287a15371403184a743a75273817387a175a154a1a471a371) = box27686_18_gram921_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96809860964086b996b898b664a5607276816081a6719671867164717621984096b861a56175978381738073a681867176219840a685617587a184a186718571762161a581738073a65376539143635287a15371403184a743a75273817387a175a154a1a471a371 box27686_18_gram921_run0_eq (box27686_18_gram921_run32_eq)

def box27686_18_gram921 : Tree 12 := .close 52 0x96809860964086b996b898b664a5607276816081a6719671867164717621984096b861a56175978381738073a681867176219840a685617587a184a186718571762161a581738073a65376539143635287a15371403184a743a75273817387a175a154a1a471a371
private theorem box27686_18_gram921_checked : box27686_18_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram920_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram921_run (by decide +kernel)

private def box27686_18_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram920_right.bind (run row27686Orientation.signs 32 0x8641649086b960a996b898b684a164a1a681967186716471984096b898b6a685617585738173807387a184a19671867185417621984096b86175a974978381739753607287a184a18671847195417621984061a581738073a65376539143635287a184a15371403184a743a752738173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram922_run0 : Option (Grid 12) := box27686_18_gram922_run0Rows.map Grid.ofRows
private theorem box27686_18_gram922_run0_eq : (box27686_18_gram920_right.bind (run row27686Orientation.signs 32 0x8641649086b960a996b898b684a164a1a681967186716471984096b898b6a685617585738173807387a184a19671867185417621984096b86175a974978381739753607287a184a18671847195417621984061a581738073a65376539143635287a184a15371403184a743a752738173a07387a175a154a1a471a371)) = box27686_18_gram922_run0 := by decide +kernel

private def box27686_18_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram922_run0.bind (run row27686Orientation.signs 30 0x8641649086b960a996b898b684a164a1a681967186716471984096b898b6a685617585738173807387a184a19671867185417621984096b86175a974))).map Grid.toRows)
private def box27686_18_gram922_run32 : Option (Grid 12) := box27686_18_gram922_run32Rows.map Grid.ofRows
private theorem box27686_18_gram922_run32_eq : (box27686_18_gram922_run0.bind (run row27686Orientation.signs 30 0x8641649086b960a996b898b684a164a1a681967186716471984096b898b6a685617585738173807387a184a19671867185417621984096b86175a974)) = box27686_18_gram922_run32 := by decide +kernel

private theorem box27686_18_gram922_run : box27686_18_gram920_right.bind (run row27686Orientation.signs 62 0x8641649086b960a996b898b684a164a1a681967186716471984096b898b6a685617585738173807387a184a19671867185417621984096b86175a974978381739753607287a184a18671847195417621984061a581738073a65376539143635287a184a15371403184a743a752738173a07387a175a154a1a471a371) = box27686_18_gram922_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x8641649086b960a996b898b684a164a1a681967186716471984096b898b6a685617585738173807387a184a19671867185417621984096b86175a974978381739753607287a184a18671847195417621984061a581738073a65376539143635287a184a15371403184a743a752738173a07387a175a154a1a471a371 box27686_18_gram922_run0_eq (box27686_18_gram922_run32_eq)

def box27686_18_gram922 : Tree 12 := .close 62 0x8641649086b960a996b898b684a164a1a681967186716471984096b898b6a685617585738173807387a184a19671867185417621984096b86175a974978381739753607287a184a18671847195417621984061a581738073a65376539143635287a184a15371403184a743a752738173a07387a175a154a1a471a371
private theorem box27686_18_gram922_checked : box27686_18_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram920_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram922_run (by decide +kernel)

def box27686_18_gram920 : Tree 12 := .split 22 0x817387a121303210817387a1213032108173537121306320321087a32173607287a175a1a371437170313210 1 10 (103808708221115) box27686_18_gram921 box27686_18_gram922
private theorem box27686_18_gram920_checked : box27686_18_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram914_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram920_run box27686_18_gram920_left_eq box27686_18_gram920_right_eq box27686_18_gram921_checked box27686_18_gram922_checked

def box27686_18_gram914 : Tree 12 := .split 4 0x2173213032707031 1 7 (-34816164198943) box27686_18_gram915 box27686_18_gram920
theorem box27686_18_gram914_checked : box27686_18_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram913_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram914_run box27686_18_gram914_left_eq box27686_18_gram914_right_eq box27686_18_gram915_checked box27686_18_gram920_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
