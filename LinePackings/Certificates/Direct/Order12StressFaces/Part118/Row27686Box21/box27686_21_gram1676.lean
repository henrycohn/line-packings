module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1646_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_21_gram1676_run0 : Option (Grid 12) := box27686_21_gram1676_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1676_run0_eq : (box27686_21_gram1646_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_21_gram1676_run0 := by decide +kernel

private theorem box27686_21_gram1676_run : box27686_21_gram1646_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_21_gram1676_run0 :=
  box27686_21_gram1676_run0_eq

private def box27686_21_gram1676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1676_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram1676_left : Option (Grid 12) := box27686_21_gram1676_leftRows.map Grid.ofRows
private theorem box27686_21_gram1676_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1676_run0 0 0 3 7 (77331724767431) false = box27686_21_gram1676_left := by decide +kernel

private def box27686_21_gram1676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1676_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram1676_right : Option (Grid 12) := box27686_21_gram1676_rightRows.map Grid.ofRows
private theorem box27686_21_gram1676_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1676_run0 0 0 3 7 (77331724767431) true = box27686_21_gram1676_right := by decide +kernel

private def box27686_21_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1676_left.bind (run row27686Orientation.signs 4 0x923043a7a3713270))).map Grid.toRows)
private def box27686_21_gram1677_run0 : Option (Grid 12) := box27686_21_gram1677_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1677_run0_eq : (box27686_21_gram1676_left.bind (run row27686Orientation.signs 4 0x923043a7a3713270)) = box27686_21_gram1677_run0 := by decide +kernel

private theorem box27686_21_gram1677_run : box27686_21_gram1676_left.bind (run row27686Orientation.signs 4 0x923043a7a3713270) = box27686_21_gram1677_run0 :=
  box27686_21_gram1677_run0_eq

private def box27686_21_gram1677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1677_run0 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1677_left : Option (Grid 12) := box27686_21_gram1677_leftRows.map Grid.ofRows
private theorem box27686_21_gram1677_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1677_run0 0 0 1 7 (-59244553927813) false = box27686_21_gram1677_left := by decide +kernel

private def box27686_21_gram1677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1677_run0 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1677_right : Option (Grid 12) := box27686_21_gram1677_rightRows.map Grid.ofRows
private theorem box27686_21_gram1677_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1677_run0 0 0 1 7 (-59244553927813) true = box27686_21_gram1677_right := by decide +kernel

private def box27686_21_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1677_left.bind (run row27686Orientation.signs 7 0x765363723270507375a143717031))).map Grid.toRows)
private def box27686_21_gram1678_run0 : Option (Grid 12) := box27686_21_gram1678_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1678_run0_eq : (box27686_21_gram1677_left.bind (run row27686Orientation.signs 7 0x765363723270507375a143717031)) = box27686_21_gram1678_run0 := by decide +kernel

private theorem box27686_21_gram1678_run : box27686_21_gram1677_left.bind (run row27686Orientation.signs 7 0x765363723270507375a143717031) = box27686_21_gram1678_run0 :=
  box27686_21_gram1678_run0_eq

private def box27686_21_gram1678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1678_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1678_left : Option (Grid 12) := box27686_21_gram1678_leftRows.map Grid.ofRows
private theorem box27686_21_gram1678_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1678_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1678_left := by decide +kernel

private def box27686_21_gram1678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1678_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1678_right : Option (Grid 12) := box27686_21_gram1678_rightRows.map Grid.ofRows
private theorem box27686_21_gram1678_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1678_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1678_right := by decide +kernel

private def box27686_21_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1678_left.bind (run row27686Orientation.signs 3 0x75a182a1a471))).map Grid.toRows)
private def box27686_21_gram1679_run0 : Option (Grid 12) := box27686_21_gram1679_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1679_run0_eq : (box27686_21_gram1678_left.bind (run row27686Orientation.signs 3 0x75a182a1a471)) = box27686_21_gram1679_run0 := by decide +kernel

private theorem box27686_21_gram1679_run : box27686_21_gram1678_left.bind (run row27686Orientation.signs 3 0x75a182a1a471) = box27686_21_gram1679_run0 :=
  box27686_21_gram1679_run0_eq

private def box27686_21_gram1679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1679_run0 0 0 3 7 (71398999615279) false).map Grid.toRows)
private def box27686_21_gram1679_left : Option (Grid 12) := box27686_21_gram1679_leftRows.map Grid.ofRows
private theorem box27686_21_gram1679_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1679_run0 0 0 3 7 (71398999615279) false = box27686_21_gram1679_left := by decide +kernel

private def box27686_21_gram1679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1679_run0 0 0 3 7 (71398999615279) true).map Grid.toRows)
private def box27686_21_gram1679_right : Option (Grid 12) := box27686_21_gram1679_rightRows.map Grid.ofRows
private theorem box27686_21_gram1679_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1679_run0 0 0 3 7 (71398999615279) true = box27686_21_gram1679_right := by decide +kernel

private def box27686_21_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1679_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a59671a62186217621984086b984a761a587a19671a621762161a581939731a621984061a5a273827321738073a65376539143904363524031327084a743a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_21_gram1680_run0 : Option (Grid 12) := box27686_21_gram1680_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1680_run0_eq : (box27686_21_gram1679_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a59671a62186217621984086b984a761a587a19671a621762161a581939731a621984061a5a273827321738073a65376539143904363524031327084a743a787a352736372a371537170313270)) = box27686_21_gram1680_run0 := by decide +kernel

private def box27686_21_gram1680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1680_run0.bind (run row27686Orientation.signs 14 0xa283a273a382826186b996b898b661a59671a62186217621984086b9))).map Grid.toRows)
private def box27686_21_gram1680_run32 : Option (Grid 12) := box27686_21_gram1680_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1680_run32_eq : (box27686_21_gram1680_run0.bind (run row27686Orientation.signs 14 0xa283a273a382826186b996b898b661a59671a62186217621984086b9)) = box27686_21_gram1680_run32 := by decide +kernel

private theorem box27686_21_gram1680_run : box27686_21_gram1679_left.bind (run row27686Orientation.signs 46 0xa283a273a382826186b996b898b661a59671a62186217621984086b984a761a587a19671a621762161a581939731a621984061a5a273827321738073a65376539143904363524031327084a743a787a352736372a371537170313270) = box27686_21_gram1680_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa283a273a382826186b996b898b661a59671a62186217621984086b984a761a587a19671a621762161a581939731a621984061a5a273827321738073a65376539143904363524031327084a743a787a352736372a371537170313270 box27686_21_gram1680_run0_eq (box27686_21_gram1680_run32_eq)

def box27686_21_gram1680 : Tree 12 := .close 46 0xa283a273a382826186b996b898b661a59671a62186217621984086b984a761a587a19671a621762161a581939731a621984061a5a273827321738073a65376539143904363524031327084a743a787a352736372a371537170313270
private theorem box27686_21_gram1680_checked : box27686_21_gram1680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1679_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1680_run (by decide +kernel)

private def box27686_21_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1679_right.bind (run row27686Orientation.signs 32 0xa283826186b996b898b69671862186b96175819396717621984084a761a5a621974061a5a273827321738073a65376539143904363524031327043a732a787a352736372a371537197317031))).map Grid.toRows)
private def box27686_21_gram1681_run0 : Option (Grid 12) := box27686_21_gram1681_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1681_run0_eq : (box27686_21_gram1679_right.bind (run row27686Orientation.signs 32 0xa283826186b996b898b69671862186b96175819396717621984084a761a5a621974061a5a273827321738073a65376539143904363524031327043a732a787a352736372a371537197317031)) = box27686_21_gram1681_run0 := by decide +kernel

private def box27686_21_gram1681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1681_run0.bind (run row27686Orientation.signs 6 0xa283826186b996b898b69671))).map Grid.toRows)
private def box27686_21_gram1681_run32 : Option (Grid 12) := box27686_21_gram1681_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1681_run32_eq : (box27686_21_gram1681_run0.bind (run row27686Orientation.signs 6 0xa283826186b996b898b69671)) = box27686_21_gram1681_run32 := by decide +kernel

private theorem box27686_21_gram1681_run : box27686_21_gram1679_right.bind (run row27686Orientation.signs 38 0xa283826186b996b898b69671862186b96175819396717621984084a761a5a621974061a5a273827321738073a65376539143904363524031327043a732a787a352736372a371537197317031) = box27686_21_gram1681_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa283826186b996b898b69671862186b96175819396717621984084a761a5a621974061a5a273827321738073a65376539143904363524031327043a732a787a352736372a371537197317031 box27686_21_gram1681_run0_eq (box27686_21_gram1681_run32_eq)

def box27686_21_gram1681 : Tree 12 := .close 38 0xa283826186b996b898b69671862186b96175819396717621984084a761a5a621974061a5a273827321738073a65376539143904363524031327043a732a787a352736372a371537197317031
private theorem box27686_21_gram1681_checked : box27686_21_gram1681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1679_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1681_run (by decide +kernel)

def box27686_21_gram1679 : Tree 12 := .split 3 0x75a182a1a471 3 7 (71398999615279) box27686_21_gram1680 box27686_21_gram1681
private theorem box27686_21_gram1679_checked : box27686_21_gram1679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1678_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1679_run box27686_21_gram1679_left_eq box27686_21_gram1679_right_eq box27686_21_gram1680_checked box27686_21_gram1681_checked

private def box27686_21_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1678_right.bind (run row27686Orientation.signs 32 0x617576216175762161a5a62161a5a621213021a761a5a273a653765363523270a940984080a3807370a2a0515031a2735273914363725371403184a743a732a7a67587a387a175a1a471a371))).map Grid.toRows)
private def box27686_21_gram1682_run0 : Option (Grid 12) := box27686_21_gram1682_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1682_run0_eq : (box27686_21_gram1678_right.bind (run row27686Orientation.signs 32 0x617576216175762161a5a62161a5a621213021a761a5a273a653765363523270a940984080a3807370a2a0515031a2735273914363725371403184a743a732a7a67587a387a175a1a471a371)) = box27686_21_gram1682_run0 := by decide +kernel

private def box27686_21_gram1682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1682_run0.bind (run row27686Orientation.signs 6 0x617576216175762161a5a621))).map Grid.toRows)
private def box27686_21_gram1682_run32 : Option (Grid 12) := box27686_21_gram1682_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1682_run32_eq : (box27686_21_gram1682_run0.bind (run row27686Orientation.signs 6 0x617576216175762161a5a621)) = box27686_21_gram1682_run32 := by decide +kernel

private theorem box27686_21_gram1682_run : box27686_21_gram1678_right.bind (run row27686Orientation.signs 38 0x617576216175762161a5a62161a5a621213021a761a5a273a653765363523270a940984080a3807370a2a0515031a2735273914363725371403184a743a732a7a67587a387a175a1a471a371) = box27686_21_gram1682_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x617576216175762161a5a62161a5a621213021a761a5a273a653765363523270a940984080a3807370a2a0515031a2735273914363725371403184a743a732a7a67587a387a175a1a471a371 box27686_21_gram1682_run0_eq (box27686_21_gram1682_run32_eq)

private def box27686_21_gram1682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1682_run32 0 0 3 7 (71398999615279) false).map Grid.toRows)
private def box27686_21_gram1682_left : Option (Grid 12) := box27686_21_gram1682_leftRows.map Grid.ofRows
private theorem box27686_21_gram1682_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1682_run32 0 0 3 7 (71398999615279) false = box27686_21_gram1682_left := by decide +kernel

private def box27686_21_gram1682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1682_run32 0 0 3 7 (71398999615279) true).map Grid.toRows)
private def box27686_21_gram1682_right : Option (Grid 12) := box27686_21_gram1682_rightRows.map Grid.ofRows
private theorem box27686_21_gram1682_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1682_run32 0 0 3 7 (71398999615279) true = box27686_21_gram1682_right := by decide +kernel

private def box27686_21_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1682_left.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a6218621762198409740213086b921a761a5a27382738073914390439671a6217621327098409740213084a743a732a721a797a387a3a27391439043a371437170313270))).map Grid.toRows)
private def box27686_21_gram1683_run0 : Option (Grid 12) := box27686_21_gram1683_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1683_run0_eq : (box27686_21_gram1682_left.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a6218621762198409740213086b921a761a5a27382738073914390439671a6217621327098409740213084a743a732a721a797a387a3a27391439043a371437170313270)) = box27686_21_gram1683_run0 := by decide +kernel

private def box27686_21_gram1683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1683_run0.bind (run row27686Orientation.signs 7 0x976196b898b661a59671a6218621))).map Grid.toRows)
private def box27686_21_gram1683_run32 : Option (Grid 12) := box27686_21_gram1683_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1683_run32_eq : (box27686_21_gram1683_run0.bind (run row27686Orientation.signs 7 0x976196b898b661a59671a6218621)) = box27686_21_gram1683_run32 := by decide +kernel

private theorem box27686_21_gram1683_run : box27686_21_gram1682_left.bind (run row27686Orientation.signs 39 0x976196b898b661a59671a6218621762198409740213086b921a761a5a27382738073914390439671a6217621327098409740213084a743a732a721a797a387a3a27391439043a371437170313270) = box27686_21_gram1683_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x976196b898b661a59671a6218621762198409740213086b921a761a5a27382738073914390439671a6217621327098409740213084a743a732a721a797a387a3a27391439043a371437170313270 box27686_21_gram1683_run0_eq (box27686_21_gram1683_run32_eq)

def box27686_21_gram1683 : Tree 12 := .close 39 0x976196b898b661a59671a6218621762198409740213086b921a761a5a27382738073914390439671a6217621327098409740213084a743a732a721a797a387a3a27391439043a371437170313270
private theorem box27686_21_gram1683_checked : box27686_21_gram1683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1682_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1683_run (by decide +kernel)

private def box27686_21_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1682_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198409740213086b921a798b661a5a2738273807391439043a67196714031a62186217621327098409740213086b984a743a732a721a7617587a3a27382738073914390439671a37143719731703176213270))).map Grid.toRows)
private def box27686_21_gram1684_run0 : Option (Grid 12) := box27686_21_gram1684_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1684_run0_eq : (box27686_21_gram1682_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198409740213086b921a798b661a5a2738273807391439043a67196714031a62186217621327098409740213086b984a743a732a721a7617587a3a27382738073914390439671a37143719731703176213270)) = box27686_21_gram1684_run0 := by decide +kernel

private def box27686_21_gram1684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1684_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6637596718621762198409740213086b921a798b661a5a2738273))).map Grid.toRows)
private def box27686_21_gram1684_run32 : Option (Grid 12) := box27686_21_gram1684_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1684_run32_eq : (box27686_21_gram1684_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6637596718621762198409740213086b921a798b661a5a2738273)) = box27686_21_gram1684_run32 := by decide +kernel

private theorem box27686_21_gram1684_run : box27686_21_gram1682_right.bind (run row27686Orientation.signs 49 0x63b996b8b39898b6637596718621762198409740213086b921a798b661a5a2738273807391439043a67196714031a62186217621327098409740213086b984a743a732a721a7617587a3a27382738073914390439671a37143719731703176213270) = box27686_21_gram1684_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b6637596718621762198409740213086b921a798b661a5a2738273807391439043a67196714031a62186217621327098409740213086b984a743a732a721a7617587a3a27382738073914390439671a37143719731703176213270 box27686_21_gram1684_run0_eq (box27686_21_gram1684_run32_eq)

def box27686_21_gram1684 : Tree 12 := .close 49 0x63b996b8b39898b6637596718621762198409740213086b921a798b661a5a2738273807391439043a67196714031a62186217621327098409740213086b984a743a732a721a7617587a3a27382738073914390439671a37143719731703176213270
private theorem box27686_21_gram1684_checked : box27686_21_gram1684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1682_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1684_run (by decide +kernel)

def box27686_21_gram1682 : Tree 12 := .split 38 0x617576216175762161a5a62161a5a621213021a761a5a273a653765363523270a940984080a3807370a2a0515031a2735273914363725371403184a743a732a7a67587a387a175a1a471a371 3 7 (71398999615279) box27686_21_gram1683 box27686_21_gram1684
private theorem box27686_21_gram1682_checked : box27686_21_gram1682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1678_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1682_run box27686_21_gram1682_left_eq box27686_21_gram1682_right_eq box27686_21_gram1683_checked box27686_21_gram1684_checked

def box27686_21_gram1678 : Tree 12 := .split 7 0x765363723270507375a143717031 1 10 (150695091889019) box27686_21_gram1679 box27686_21_gram1682
private theorem box27686_21_gram1678_checked : box27686_21_gram1678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1677_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1678_run box27686_21_gram1678_left_eq box27686_21_gram1678_right_eq box27686_21_gram1679_checked box27686_21_gram1682_checked

private def box27686_21_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1677_right.bind (run row27686Orientation.signs 12 0x637232a0a2737653637253713270a073a07275a1a3717031))).map Grid.toRows)
private def box27686_21_gram1685_run0 : Option (Grid 12) := box27686_21_gram1685_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1685_run0_eq : (box27686_21_gram1677_right.bind (run row27686Orientation.signs 12 0x637232a0a2737653637253713270a073a07275a1a3717031)) = box27686_21_gram1685_run0 := by decide +kernel

private theorem box27686_21_gram1685_run : box27686_21_gram1677_right.bind (run row27686Orientation.signs 12 0x637232a0a2737653637253713270a073a07275a1a3717031) = box27686_21_gram1685_run0 :=
  box27686_21_gram1685_run0_eq

private def box27686_21_gram1685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1685_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1685_left : Option (Grid 12) := box27686_21_gram1685_leftRows.map Grid.ofRows
private theorem box27686_21_gram1685_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1685_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1685_left := by decide +kernel

private def box27686_21_gram1685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1685_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1685_right : Option (Grid 12) := box27686_21_gram1685_rightRows.map Grid.ofRows
private theorem box27686_21_gram1685_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1685_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1685_right := by decide +kernel

private def box27686_21_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1685_left.bind (run row27686Orientation.signs 32 0x6175762132a06175762161a5a273217376536352a62132a021a761a5a2735273a0515031a62121a761a521735073a6536352537132a0a273527375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1686_run0 : Option (Grid 12) := box27686_21_gram1686_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1686_run0_eq : (box27686_21_gram1685_left.bind (run row27686Orientation.signs 32 0x6175762132a06175762161a5a273217376536352a62132a021a761a5a2735273a0515031a62121a761a521735073a6536352537132a0a273527375a1a471a371)) = box27686_21_gram1686_run0 := by decide +kernel

private theorem box27686_21_gram1686_run : box27686_21_gram1685_left.bind (run row27686Orientation.signs 32 0x6175762132a06175762161a5a273217376536352a62132a021a761a5a2735273a0515031a62121a761a521735073a6536352537132a0a273527375a1a471a371) = box27686_21_gram1686_run0 :=
  box27686_21_gram1686_run0_eq

private def box27686_21_gram1686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1686_run0 0 0 3 7 (71398999615279) false).map Grid.toRows)
private def box27686_21_gram1686_left : Option (Grid 12) := box27686_21_gram1686_leftRows.map Grid.ofRows
private theorem box27686_21_gram1686_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1686_run0 0 0 3 7 (71398999615279) false = box27686_21_gram1686_left := by decide +kernel

private def box27686_21_gram1686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1686_run0 0 0 3 7 (71398999615279) true).map Grid.toRows)
private def box27686_21_gram1686_right : Option (Grid 12) := box27686_21_gram1686_rightRows.map Grid.ofRows
private theorem box27686_21_gram1686_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1686_run0 0 0 3 7 (71398999615279) true = box27686_21_gram1686_right := by decide +kernel

private def box27686_21_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1686_left.bind (run row27686Orientation.signs 32 0x81b6b1a6ba96ba8696a3ba93b193a673a653a382b16276328261862186b963b996b8b39898b6b29661a5967163718261a6218621762132a086b921a798b661a5a2738273217382a196719731a6218621762198a092a032a0a94021a76175a2738273217380739143904382a1a05150314031762132a043a732a721a787a3a2732173a072a371537143717031))).map Grid.toRows)
private def box27686_21_gram1687_run0 : Option (Grid 12) := box27686_21_gram1687_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1687_run0_eq : (box27686_21_gram1686_left.bind (run row27686Orientation.signs 32 0x81b6b1a6ba96ba8696a3ba93b193a673a653a382b16276328261862186b963b996b8b39898b6b29661a5967163718261a6218621762132a086b921a798b661a5a2738273217382a196719731a6218621762198a092a032a0a94021a76175a2738273217380739143904382a1a05150314031762132a043a732a721a787a3a2732173a072a371537143717031)) = box27686_21_gram1687_run0 := by decide +kernel

private def box27686_21_gram1687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1687_run0.bind (run row27686Orientation.signs 32 0x81b6b1a6ba96ba8696a3ba93b193a673a653a382b16276328261862186b963b996b8b39898b6b29661a5967163718261a6218621762132a086b921a798b661a5a2738273217382a196719731))).map Grid.toRows)
private def box27686_21_gram1687_run32 : Option (Grid 12) := box27686_21_gram1687_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1687_run32_eq : (box27686_21_gram1687_run0.bind (run row27686Orientation.signs 32 0x81b6b1a6ba96ba8696a3ba93b193a673a653a382b16276328261862186b963b996b8b39898b6b29661a5967163718261a6218621762132a086b921a798b661a5a2738273217382a196719731)) = box27686_21_gram1687_run32 := by decide +kernel

private def box27686_21_gram1687_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1687_run32.bind (run row27686Orientation.signs 6 0x81b6b1a6ba96ba8696a3ba93))).map Grid.toRows)
private def box27686_21_gram1687_run64 : Option (Grid 12) := box27686_21_gram1687_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1687_run64_eq : (box27686_21_gram1687_run32.bind (run row27686Orientation.signs 6 0x81b6b1a6ba96ba8696a3ba93)) = box27686_21_gram1687_run64 := by decide +kernel

private theorem box27686_21_gram1687_run : box27686_21_gram1686_left.bind (run row27686Orientation.signs 70 0x81b6b1a6ba96ba8696a3ba93b193a673a653a382b16276328261862186b963b996b8b39898b6b29661a5967163718261a6218621762132a086b921a798b661a5a2738273217382a196719731a6218621762198a092a032a0a94021a76175a2738273217380739143904382a1a05150314031762132a043a732a721a787a3a2732173a072a371537143717031) = box27686_21_gram1687_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x81b6b1a6ba96ba8696a3ba93b193a673a653a382b16276328261862186b963b996b8b39898b6b29661a5967163718261a6218621762132a086b921a798b661a5a2738273217382a196719731a6218621762198a092a032a0a94021a76175a2738273217380739143904382a1a05150314031762132a043a732a721a787a3a2732173a072a371537143717031 box27686_21_gram1687_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x81b6b1a6ba96ba8696a3ba93b193a673a653a382b16276328261862186b963b996b8b39898b6b29661a5967163718261a6218621762132a086b921a798b661a5a2738273217382a196719731 box27686_21_gram1687_run32_eq (box27686_21_gram1687_run64_eq))

def box27686_21_gram1687 : Tree 12 := .close 70 0x81b6b1a6ba96ba8696a3ba93b193a673a653a382b16276328261862186b963b996b8b39898b6b29661a5967163718261a6218621762132a086b921a798b661a5a2738273217382a196719731a6218621762198a092a032a0a94021a76175a2738273217380739143904382a1a05150314031762132a043a732a721a787a3a2732173a072a371537143717031
private theorem box27686_21_gram1687_checked : box27686_21_gram1687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1686_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1687_run (by decide +kernel)

private def box27686_21_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1686_right.bind (run row27686Orientation.signs 32 0x218682a3a2738173a382a37287328671826182a032a0213086b921a798b661a587a380a3a273a372a671967197318621762198a032a0a9409740213021a761a5a273827380739143904382a1a671a05150314031762132a0213043a732a787a3a072a371537143717031))).map Grid.toRows)
private def box27686_21_gram1688_run0 : Option (Grid 12) := box27686_21_gram1688_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1688_run0_eq : (box27686_21_gram1686_right.bind (run row27686Orientation.signs 32 0x218682a3a2738173a382a37287328671826182a032a0213086b921a798b661a587a380a3a273a372a671967197318621762198a032a0a9409740213021a761a5a273827380739143904382a1a671a05150314031762132a0213043a732a787a3a072a371537143717031)) = box27686_21_gram1688_run0 := by decide +kernel

private def box27686_21_gram1688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1688_run0.bind (run row27686Orientation.signs 21 0x218682a3a2738173a382a37287328671826182a032a0213086b921a798b661a587a380a3a273a372a671))).map Grid.toRows)
private def box27686_21_gram1688_run32 : Option (Grid 12) := box27686_21_gram1688_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1688_run32_eq : (box27686_21_gram1688_run0.bind (run row27686Orientation.signs 21 0x218682a3a2738173a382a37287328671826182a032a0213086b921a798b661a587a380a3a273a372a671)) = box27686_21_gram1688_run32 := by decide +kernel

private theorem box27686_21_gram1688_run : box27686_21_gram1686_right.bind (run row27686Orientation.signs 53 0x218682a3a2738173a382a37287328671826182a032a0213086b921a798b661a587a380a3a273a372a671967197318621762198a032a0a9409740213021a761a5a273827380739143904382a1a671a05150314031762132a0213043a732a787a3a072a371537143717031) = box27686_21_gram1688_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x218682a3a2738173a382a37287328671826182a032a0213086b921a798b661a587a380a3a273a372a671967197318621762198a032a0a9409740213021a761a5a273827380739143904382a1a671a05150314031762132a0213043a732a787a3a072a371537143717031 box27686_21_gram1688_run0_eq (box27686_21_gram1688_run32_eq)

def box27686_21_gram1688 : Tree 12 := .close 53 0x218682a3a2738173a382a37287328671826182a032a0213086b921a798b661a587a380a3a273a372a671967197318621762198a032a0a9409740213021a761a5a273827380739143904382a1a671a05150314031762132a0213043a732a787a3a072a371537143717031
private theorem box27686_21_gram1688_checked : box27686_21_gram1688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1686_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1688_run (by decide +kernel)

def box27686_21_gram1686 : Tree 12 := .split 32 0x6175762132a06175762161a5a273217376536352a62132a021a761a5a2735273a0515031a62121a761a521735073a6536352537132a0a273527375a1a471a371 3 7 (71398999615279) box27686_21_gram1687 box27686_21_gram1688
private theorem box27686_21_gram1686_checked : box27686_21_gram1686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1685_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1686_run box27686_21_gram1686_left_eq box27686_21_gram1686_right_eq box27686_21_gram1687_checked box27686_21_gram1688_checked

private def box27686_21_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1685_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a371))).map Grid.toRows)
private def box27686_21_gram1689_run0 : Option (Grid 12) := box27686_21_gram1689_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1689_run0_eq : (box27686_21_gram1685_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a371)) = box27686_21_gram1689_run0 := by decide +kernel

private theorem box27686_21_gram1689_run : box27686_21_gram1685_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a371) = box27686_21_gram1689_run0 :=
  box27686_21_gram1689_run0_eq

def box27686_21_gram1689 : Tree 12 := .close 16 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a371
private theorem box27686_21_gram1689_checked : box27686_21_gram1689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1685_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1689_run (by decide +kernel)

def box27686_21_gram1685 : Tree 12 := .split 12 0x637232a0a2737653637253713270a073a07275a1a3717031 1 10 (150695091889019) box27686_21_gram1686 box27686_21_gram1689
private theorem box27686_21_gram1685_checked : box27686_21_gram1685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1677_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1685_run box27686_21_gram1685_left_eq box27686_21_gram1685_right_eq box27686_21_gram1686_checked box27686_21_gram1689_checked

def box27686_21_gram1677 : Tree 12 := .split 4 0x923043a7a3713270 1 7 (-59244553927813) box27686_21_gram1678 box27686_21_gram1685
private theorem box27686_21_gram1677_checked : box27686_21_gram1677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1676_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1677_run box27686_21_gram1677_left_eq box27686_21_gram1677_right_eq box27686_21_gram1678_checked box27686_21_gram1685_checked

private theorem box27686_21_gram1690_run : box27686_21_gram1676_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1676_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1676_right

private def box27686_21_gram1690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1676_right 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1690_left : Option (Grid 12) := box27686_21_gram1690_leftRows.map Grid.ofRows
private theorem box27686_21_gram1690_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1676_right 0 0 1 7 (-59244553927813) false = box27686_21_gram1690_left := by decide +kernel

private def box27686_21_gram1690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1676_right 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1690_right : Option (Grid 12) := box27686_21_gram1690_rightRows.map Grid.ofRows
private theorem box27686_21_gram1690_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1676_right 0 0 1 7 (-59244553927813) true = box27686_21_gram1690_right := by decide +kernel

private def box27686_21_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1690_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031))).map Grid.toRows)
private def box27686_21_gram1691_run0 : Option (Grid 12) := box27686_21_gram1691_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1691_run0_eq : (box27686_21_gram1690_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031)) = box27686_21_gram1691_run0 := by decide +kernel

private theorem box27686_21_gram1691_run : box27686_21_gram1690_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031) = box27686_21_gram1691_run0 :=
  box27686_21_gram1691_run0_eq

private def box27686_21_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1691_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1691_left : Option (Grid 12) := box27686_21_gram1691_leftRows.map Grid.ofRows
private theorem box27686_21_gram1691_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1691_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1691_left := by decide +kernel

private def box27686_21_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1691_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1691_right : Option (Grid 12) := box27686_21_gram1691_rightRows.map Grid.ofRows
private theorem box27686_21_gram1691_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1691_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1691_right := by decide +kernel

private def box27686_21_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1691_left.bind (run row27686Orientation.signs 3 0x705175a1a471))).map Grid.toRows)
private def box27686_21_gram1692_run0 : Option (Grid 12) := box27686_21_gram1692_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1692_run0_eq : (box27686_21_gram1691_left.bind (run row27686Orientation.signs 3 0x705175a1a471)) = box27686_21_gram1692_run0 := by decide +kernel

private theorem box27686_21_gram1692_run : box27686_21_gram1691_left.bind (run row27686Orientation.signs 3 0x705175a1a471) = box27686_21_gram1692_run0 :=
  box27686_21_gram1692_run0_eq

private def box27686_21_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1692_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1692_left : Option (Grid 12) := box27686_21_gram1692_leftRows.map Grid.ofRows
private theorem box27686_21_gram1692_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1692_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1692_left := by decide +kernel

private def box27686_21_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1692_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1692_right : Option (Grid 12) := box27686_21_gram1692_rightRows.map Grid.ofRows
private theorem box27686_21_gram1692_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1692_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1692_right := by decide +kernel

private def box27686_21_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1692_left.bind (run row27686Orientation.signs 32 0x819798b687a3a382873296718261862186b996b898b661a59671a6218621762186b99675617581939571762198409740213061a5a27382738073a65376539143904363524031327084a743a732a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_21_gram1693_run0 : Option (Grid 12) := box27686_21_gram1693_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1693_run0_eq : (box27686_21_gram1692_left.bind (run row27686Orientation.signs 32 0x819798b687a3a382873296718261862186b996b898b661a59671a6218621762186b99675617581939571762198409740213061a5a27382738073a65376539143904363524031327084a743a732a787a352736372a371537170313270)) = box27686_21_gram1693_run0 := by decide +kernel

private def box27686_21_gram1693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1693_run0.bind (run row27686Orientation.signs 14 0x819798b687a3a382873296718261862186b996b898b661a59671a621))).map Grid.toRows)
private def box27686_21_gram1693_run32 : Option (Grid 12) := box27686_21_gram1693_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1693_run32_eq : (box27686_21_gram1693_run0.bind (run row27686Orientation.signs 14 0x819798b687a3a382873296718261862186b996b898b661a59671a621)) = box27686_21_gram1693_run32 := by decide +kernel

private theorem box27686_21_gram1693_run : box27686_21_gram1692_left.bind (run row27686Orientation.signs 46 0x819798b687a3a382873296718261862186b996b898b661a59671a6218621762186b99675617581939571762198409740213061a5a27382738073a65376539143904363524031327084a743a732a787a352736372a371537170313270) = box27686_21_gram1693_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x819798b687a3a382873296718261862186b996b898b661a59671a6218621762186b99675617581939571762198409740213061a5a27382738073a65376539143904363524031327084a743a732a787a352736372a371537170313270 box27686_21_gram1693_run0_eq (box27686_21_gram1693_run32_eq)

def box27686_21_gram1693 : Tree 12 := .close 46 0x819798b687a3a382873296718261862186b996b898b661a59671a6218621762186b99675617581939571762198409740213061a5a27382738073a65376539143904363524031327084a743a732a787a352736372a371537170313270
private theorem box27686_21_gram1693_checked : box27686_21_gram1693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1692_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1693_run (by decide +kernel)

private def box27686_21_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1692_right.bind (run row27686Orientation.signs 32 0x976196b898b661a5a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a6537653914390436352a05150314031327084a743a732a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_21_gram1694_run0 : Option (Grid 12) := box27686_21_gram1694_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1694_run0_eq : (box27686_21_gram1692_right.bind (run row27686Orientation.signs 32 0x976196b898b661a5a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a6537653914390436352a05150314031327084a743a732a787a352736372a371537170313270)) = box27686_21_gram1694_run0 := by decide +kernel

private def box27686_21_gram1694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1694_run0.bind (run row27686Orientation.signs 10 0x976196b898b661a5a671967186217621984086b9))).map Grid.toRows)
private def box27686_21_gram1694_run32 : Option (Grid 12) := box27686_21_gram1694_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1694_run32_eq : (box27686_21_gram1694_run0.bind (run row27686Orientation.signs 10 0x976196b898b661a5a671967186217621984086b9)) = box27686_21_gram1694_run32 := by decide +kernel

private theorem box27686_21_gram1694_run : box27686_21_gram1692_right.bind (run row27686Orientation.signs 42 0x976196b898b661a5a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a6537653914390436352a05150314031327084a743a732a787a352736372a371537170313270) = box27686_21_gram1694_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x976196b898b661a5a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a6537653914390436352a05150314031327084a743a732a787a352736372a371537170313270 box27686_21_gram1694_run0_eq (box27686_21_gram1694_run32_eq)

def box27686_21_gram1694 : Tree 12 := .close 42 0x976196b898b661a5a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a6537653914390436352a05150314031327084a743a732a787a352736372a371537170313270
private theorem box27686_21_gram1694_checked : box27686_21_gram1694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1692_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1694_run (by decide +kernel)

def box27686_21_gram1692 : Tree 12 := .split 3 0x705175a1a471 3 7 (83264449919583) box27686_21_gram1693 box27686_21_gram1694
private theorem box27686_21_gram1692_checked : box27686_21_gram1692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1691_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1692_run box27686_21_gram1692_left_eq box27686_21_gram1692_right_eq box27686_21_gram1693_checked box27686_21_gram1694_checked

private def box27686_21_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1691_right.bind (run row27686Orientation.signs 32 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b998b661a570a2a6719671862176219740213086b921a798b661a5a273827370a2a67196718621762132709740213021a761a5a273827370a2a671a621762132709840213032a761a580a3a273807370a2a351a0515031a6213270632061a5a2739143537170514031a621213084a743a732a761a5a675a27387a175a1a471a371))).map Grid.toRows)
private def box27686_21_gram1695_run0 : Option (Grid 12) := box27686_21_gram1695_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1695_run0_eq : (box27686_21_gram1691_right.bind (run row27686Orientation.signs 32 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b998b661a570a2a6719671862176219740213086b921a798b661a5a273827370a2a67196718621762132709740213021a761a5a273827370a2a671a621762132709840213032a761a580a3a273807370a2a351a0515031a6213270632061a5a2739143537170514031a621213084a743a732a761a5a675a27387a175a1a471a371)) = box27686_21_gram1695_run0 := by decide +kernel

private def box27686_21_gram1695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1695_run0.bind (run row27686Orientation.signs 32 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b998b661a570a2a6719671862176219740213086b921a798b661a5a273827370a2a67196718621762132709740213021a761a5a273827370a2a671a62176213270))).map Grid.toRows)
private def box27686_21_gram1695_run32 : Option (Grid 12) := box27686_21_gram1695_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1695_run32_eq : (box27686_21_gram1695_run0.bind (run row27686Orientation.signs 32 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b998b661a570a2a6719671862176219740213086b921a798b661a5a273827370a2a67196718621762132709740213021a761a5a273827370a2a671a62176213270)) = box27686_21_gram1695_run32 := by decide +kernel

private def box27686_21_gram1695_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1695_run32.bind (run row27686Orientation.signs 32 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b9))).map Grid.toRows)
private def box27686_21_gram1695_run64 : Option (Grid 12) := box27686_21_gram1695_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1695_run64_eq : (box27686_21_gram1695_run32.bind (run row27686Orientation.signs 32 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b9)) = box27686_21_gram1695_run64 := by decide +kernel

private def box27686_21_gram1695_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1695_run64.bind (run row27686Orientation.signs 11 0x409884a798b6908386739863876380a2826196319840))).map Grid.toRows)
private def box27686_21_gram1695_run96 : Option (Grid 12) := box27686_21_gram1695_run96Rows.map Grid.ofRows
private theorem box27686_21_gram1695_run96_eq : (box27686_21_gram1695_run64.bind (run row27686Orientation.signs 11 0x409884a798b6908386739863876380a2826196319840)) = box27686_21_gram1695_run96 := by decide +kernel

private theorem box27686_21_gram1695_run : box27686_21_gram1691_right.bind (run row27686Orientation.signs 107 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b998b661a570a2a6719671862176219740213086b921a798b661a5a273827370a2a67196718621762132709740213021a761a5a273827370a2a671a621762132709840213032a761a580a3a273807370a2a351a0515031a6213270632061a5a2739143537170514031a621213084a743a732a761a5a675a27387a175a1a471a371) = box27686_21_gram1695_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b998b661a570a2a6719671862176219740213086b921a798b661a5a273827370a2a67196718621762132709740213021a761a5a273827370a2a671a621762132709840213032a761a580a3a273807370a2a351a0515031a6213270632061a5a2739143537170514031a621213084a743a732a761a5a675a27387a175a1a471a371 box27686_21_gram1695_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b998b661a570a2a6719671862176219740213086b921a798b661a5a273827370a2a67196718621762132709740213021a761a5a273827370a2a671a62176213270 box27686_21_gram1695_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b9 box27686_21_gram1695_run64_eq (box27686_21_gram1695_run96_eq)))

def box27686_21_gram1695 : Tree 12 := .close 107 0x409884a798b6908386739863876380a282619631984086b963b996b884a798b6b3a6637596718761a6218621762163219840213086b9b39884a721a798b661a5a27382738073a67196718761862176213270974086b998b661a570a2a6719671862176219740213086b921a798b661a5a273827370a2a67196718621762132709740213021a761a5a273827370a2a671a621762132709840213032a761a580a3a273807370a2a351a0515031a6213270632061a5a2739143537170514031a621213084a743a732a761a5a675a27387a175a1a471a371
private theorem box27686_21_gram1695_checked : box27686_21_gram1695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1691_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1695_run (by decide +kernel)

def box27686_21_gram1691 : Tree 12 := .split 10 0x50315371327032a7507375a1a371437197317031 1 10 (150695091889019) box27686_21_gram1692 box27686_21_gram1695
private theorem box27686_21_gram1691_checked : box27686_21_gram1691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1690_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1691_run box27686_21_gram1691_left_eq box27686_21_gram1691_right_eq box27686_21_gram1692_checked box27686_21_gram1695_checked

private def box27686_21_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1690_right.bind (run row27686Orientation.signs 12 0x2130765363725371327032a7a0735073a07275a1a3717031))).map Grid.toRows)
private def box27686_21_gram1696_run0 : Option (Grid 12) := box27686_21_gram1696_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1696_run0_eq : (box27686_21_gram1690_right.bind (run row27686Orientation.signs 12 0x2130765363725371327032a7a0735073a07275a1a3717031)) = box27686_21_gram1696_run0 := by decide +kernel

private theorem box27686_21_gram1696_run : box27686_21_gram1690_right.bind (run row27686Orientation.signs 12 0x2130765363725371327032a7a0735073a07275a1a3717031) = box27686_21_gram1696_run0 :=
  box27686_21_gram1696_run0_eq

private def box27686_21_gram1696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1696_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1696_left : Option (Grid 12) := box27686_21_gram1696_leftRows.map Grid.ofRows
private theorem box27686_21_gram1696_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1696_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1696_left := by decide +kernel

private def box27686_21_gram1696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1696_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1696_right : Option (Grid 12) := box27686_21_gram1696_rightRows.map Grid.ofRows
private theorem box27686_21_gram1696_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1696_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1696_right := by decide +kernel

private def box27686_21_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1696_left.bind (run row27686Orientation.signs 12 0x5273327070a2a05150316372537132a0a27375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1697_run0 : Option (Grid 12) := box27686_21_gram1697_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1697_run0_eq : (box27686_21_gram1696_left.bind (run row27686Orientation.signs 12 0x5273327070a2a05150316372537132a0a27375a1a471a371)) = box27686_21_gram1697_run0 := by decide +kernel

private theorem box27686_21_gram1697_run : box27686_21_gram1696_left.bind (run row27686Orientation.signs 12 0x5273327070a2a05150316372537132a0a27375a1a471a371) = box27686_21_gram1697_run0 :=
  box27686_21_gram1697_run0_eq

private def box27686_21_gram1697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1697_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1697_left : Option (Grid 12) := box27686_21_gram1697_leftRows.map Grid.ofRows
private theorem box27686_21_gram1697_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1697_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1697_left := by decide +kernel

private def box27686_21_gram1697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1697_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1697_right : Option (Grid 12) := box27686_21_gram1697_rightRows.map Grid.ofRows
private theorem box27686_21_gram1697_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1697_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1697_right := by decide +kernel

private def box27686_21_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1697_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186719731762198a0a9409740213021a7617587a380a3a2739143a3724031762132a0213043a732a721a761a5a273a6537653a0726352a371537170313270))).map Grid.toRows)
private def box27686_21_gram1698_run0 : Option (Grid 12) := box27686_21_gram1698_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1698_run0_eq : (box27686_21_gram1697_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186719731762198a0a9409740213021a7617587a380a3a2739143a3724031762132a0213043a732a721a761a5a273a6537653a0726352a371537170313270)) = box27686_21_gram1698_run0 := by decide +kernel

private def box27686_21_gram1698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1698_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_21_gram1698_run32 : Option (Grid 12) := box27686_21_gram1698_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1698_run32_eq : (box27686_21_gram1698_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_21_gram1698_run32 := by decide +kernel

private theorem box27686_21_gram1698_run : box27686_21_gram1697_left.bind (run row27686Orientation.signs 35 0x86b996b898b6967186719731762198a0a9409740213021a7617587a380a3a2739143a3724031762132a0213043a732a721a761a5a273a6537653a0726352a371537170313270) = box27686_21_gram1698_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b6967186719731762198a0a9409740213021a7617587a380a3a2739143a3724031762132a0213043a732a721a761a5a273a6537653a0726352a371537170313270 box27686_21_gram1698_run0_eq (box27686_21_gram1698_run32_eq)

def box27686_21_gram1698 : Tree 12 := .close 35 0x86b996b898b6967186719731762198a0a9409740213021a7617587a380a3a2739143a3724031762132a0213043a732a721a761a5a273a6537653a0726352a371537170313270
private theorem box27686_21_gram1698_checked : box27686_21_gram1698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1697_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1698_run (by decide +kernel)

private def box27686_21_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1697_right.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a380a3a6738573a0738073a472a3727032967142317621a3216321984097402130321084a743a742a721a7617587a3a27380739143a3724031762132a0213043a732a721a761a5a273a6537653a0726352a371537197317031))).map Grid.toRows)
private def box27686_21_gram1699_run0 : Option (Grid 12) := box27686_21_gram1699_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1699_run0_eq : (box27686_21_gram1697_right.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a380a3a6738573a0738073a472a3727032967142317621a3216321984097402130321084a743a742a721a7617587a3a27380739143a3724031762132a0213043a732a721a761a5a273a6537653a0726352a371537197317031)) = box27686_21_gram1699_run0 := by decide +kernel

private def box27686_21_gram1699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1699_run0.bind (run row27686Orientation.signs 18 0x409884a798b686a587a385a380a3a6738573a0738073a472a3727032967142317621a321))).map Grid.toRows)
private def box27686_21_gram1699_run32 : Option (Grid 12) := box27686_21_gram1699_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1699_run32_eq : (box27686_21_gram1699_run0.bind (run row27686Orientation.signs 18 0x409884a798b686a587a385a380a3a6738573a0738073a472a3727032967142317621a321)) = box27686_21_gram1699_run32 := by decide +kernel

private theorem box27686_21_gram1699_run : box27686_21_gram1697_right.bind (run row27686Orientation.signs 50 0x409884a798b686a587a385a380a3a6738573a0738073a472a3727032967142317621a3216321984097402130321084a743a742a721a7617587a3a27380739143a3724031762132a0213043a732a721a761a5a273a6537653a0726352a371537197317031) = box27686_21_gram1699_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x409884a798b686a587a385a380a3a6738573a0738073a472a3727032967142317621a3216321984097402130321084a743a742a721a7617587a3a27380739143a3724031762132a0213043a732a721a761a5a273a6537653a0726352a371537197317031 box27686_21_gram1699_run0_eq (box27686_21_gram1699_run32_eq)

def box27686_21_gram1699 : Tree 12 := .close 50 0x409884a798b686a587a385a380a3a6738573a0738073a472a3727032967142317621a3216321984097402130321084a743a742a721a7617587a3a27380739143a3724031762132a0213043a732a721a761a5a273a6537653a0726352a371537197317031
private theorem box27686_21_gram1699_checked : box27686_21_gram1699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1697_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1699_run (by decide +kernel)

def box27686_21_gram1697 : Tree 12 := .split 12 0x5273327070a2a05150316372537132a0a27375a1a471a371 3 7 (83264449919583) box27686_21_gram1698 box27686_21_gram1699
private theorem box27686_21_gram1697_checked : box27686_21_gram1697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1696_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1697_run box27686_21_gram1697_left_eq box27686_21_gram1697_right_eq box27686_21_gram1698_checked box27686_21_gram1699_checked

private def box27686_21_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1696_right.bind (run row27686Orientation.signs 11 0x21a7a273a3723271a3212130321032a721a7a273a371))).map Grid.toRows)
private def box27686_21_gram1700_run0 : Option (Grid 12) := box27686_21_gram1700_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1700_run0_eq : (box27686_21_gram1696_right.bind (run row27686Orientation.signs 11 0x21a7a273a3723271a3212130321032a721a7a273a371)) = box27686_21_gram1700_run0 := by decide +kernel

private theorem box27686_21_gram1700_run : box27686_21_gram1696_right.bind (run row27686Orientation.signs 11 0x21a7a273a3723271a3212130321032a721a7a273a371) = box27686_21_gram1700_run0 :=
  box27686_21_gram1700_run0_eq

def box27686_21_gram1700 : Tree 12 := .close 11 0x21a7a273a3723271a3212130321032a721a7a273a371
private theorem box27686_21_gram1700_checked : box27686_21_gram1700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1696_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1700_run (by decide +kernel)

def box27686_21_gram1696 : Tree 12 := .split 12 0x2130765363725371327032a7a0735073a07275a1a3717031 1 10 (150695091889019) box27686_21_gram1697 box27686_21_gram1700
private theorem box27686_21_gram1696_checked : box27686_21_gram1696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1690_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1696_run box27686_21_gram1696_left_eq box27686_21_gram1696_right_eq box27686_21_gram1697_checked box27686_21_gram1700_checked

def box27686_21_gram1690 : Tree 12 := .split 0 0x0 1 7 (-59244553927813) box27686_21_gram1691 box27686_21_gram1696
private theorem box27686_21_gram1690_checked : box27686_21_gram1690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1676_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1690_run box27686_21_gram1690_left_eq box27686_21_gram1690_right_eq box27686_21_gram1691_checked box27686_21_gram1696_checked

def box27686_21_gram1676 : Tree 12 := .split 1 0xa471 3 7 (77331724767431) box27686_21_gram1677 box27686_21_gram1690
theorem box27686_21_gram1676_checked : box27686_21_gram1676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1646_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1676_run box27686_21_gram1676_left_eq box27686_21_gram1676_right_eq box27686_21_gram1677_checked box27686_21_gram1690_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
