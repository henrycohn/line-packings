module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram670_right.bind (run row27686Orientation.signs 15 0x217321303210843140312130632032102173a07391436072437170312130))).map Grid.toRows)
private def box27686_27_gram684_run0 : Option (Grid 12) := box27686_27_gram684_run0Rows.map Grid.ofRows
private theorem box27686_27_gram684_run0_eq : (box27686_27_gram670_right.bind (run row27686Orientation.signs 15 0x217321303210843140312130632032102173a07391436072437170312130)) = box27686_27_gram684_run0 := by decide +kernel

private theorem box27686_27_gram684_run : box27686_27_gram670_right.bind (run row27686Orientation.signs 15 0x217321303210843140312130632032102173a07391436072437170312130) = box27686_27_gram684_run0 :=
  box27686_27_gram684_run0_eq

private def box27686_27_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram684_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram684_left : Option (Grid 12) := box27686_27_gram684_leftRows.map Grid.ofRows
private theorem box27686_27_gram684_left_eq : splitChild? row27686Orientation.signs box27686_27_gram684_run0 0 0 1 10 (129705310144092) false = box27686_27_gram684_left := by decide +kernel

private def box27686_27_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram684_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram684_right : Option (Grid 12) := box27686_27_gram684_rightRows.map Grid.ofRows
private theorem box27686_27_gram684_right_eq : splitChild? row27686Orientation.signs box27686_27_gram684_run0 0 0 1 10 (129705310144092) true = box27686_27_gram684_right := by decide +kernel

private def box27686_27_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram684_left.bind (run row27686Orientation.signs 4 0x87a175a1a4713210))).map Grid.toRows)
private def box27686_27_gram685_run0 : Option (Grid 12) := box27686_27_gram685_run0Rows.map Grid.ofRows
private theorem box27686_27_gram685_run0_eq : (box27686_27_gram684_left.bind (run row27686Orientation.signs 4 0x87a175a1a4713210)) = box27686_27_gram685_run0 := by decide +kernel

private theorem box27686_27_gram685_run : box27686_27_gram684_left.bind (run row27686Orientation.signs 4 0x87a175a1a4713210) = box27686_27_gram685_run0 :=
  box27686_27_gram685_run0_eq

private def box27686_27_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram685_run0 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram685_left : Option (Grid 12) := box27686_27_gram685_leftRows.map Grid.ofRows
private theorem box27686_27_gram685_left_eq : splitChild? row27686Orientation.signs box27686_27_gram685_run0 0 0 3 7 (-20688045019044) false = box27686_27_gram685_left := by decide +kernel

private def box27686_27_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram685_run0 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram685_right : Option (Grid 12) := box27686_27_gram685_rightRows.map Grid.ofRows
private theorem box27686_27_gram685_right_eq : splitChild? row27686Orientation.signs box27686_27_gram685_run0 0 0 3 7 (-20688045019044) true = box27686_27_gram685_right := by decide +kernel

private def box27686_27_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram685_left.bind (run row27686Orientation.signs 25 0x98402130849352732173a94098409140321021738073507390438471a04140312130321087a375a32173a371537143717031))).map Grid.toRows)
private def box27686_27_gram686_run0 : Option (Grid 12) := box27686_27_gram686_run0Rows.map Grid.ofRows
private theorem box27686_27_gram686_run0_eq : (box27686_27_gram685_left.bind (run row27686Orientation.signs 25 0x98402130849352732173a94098409140321021738073507390438471a04140312130321087a375a32173a371537143717031)) = box27686_27_gram686_run0 := by decide +kernel

private theorem box27686_27_gram686_run : box27686_27_gram685_left.bind (run row27686Orientation.signs 25 0x98402130849352732173a94098409140321021738073507390438471a04140312130321087a375a32173a371537143717031) = box27686_27_gram686_run0 :=
  box27686_27_gram686_run0_eq

private def box27686_27_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram686_run0 0 0 1 7 (-79060369421840) false).map Grid.toRows)
private def box27686_27_gram686_left : Option (Grid 12) := box27686_27_gram686_leftRows.map Grid.ofRows
private theorem box27686_27_gram686_left_eq : splitChild? row27686Orientation.signs box27686_27_gram686_run0 0 0 1 7 (-79060369421840) false = box27686_27_gram686_left := by decide +kernel

private def box27686_27_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram686_run0 0 0 1 7 (-79060369421840) true).map Grid.toRows)
private def box27686_27_gram686_right : Option (Grid 12) := box27686_27_gram686_rightRows.map Grid.ofRows
private theorem box27686_27_gram686_right_eq : splitChild? row27686Orientation.signs box27686_27_gram686_run0 0 0 1 7 (-79060369421840) true = box27686_27_gram686_right := by decide +kernel

private def box27686_27_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram686_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a983954395626352547153719621a94098409610321061a575a392a390a3a983a27352732173a0738073a65391436352605275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_27_gram687_run0 : Option (Grid 12) := box27686_27_gram687_run0Rows.map Grid.ofRows
private theorem box27686_27_gram687_run0_eq : (box27686_27_gram686_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a983954395626352547153719621a94098409610321061a575a392a390a3a983a27352732173a0738073a65391436352605275a1a471a3715371437170313210)) = box27686_27_gram687_run0 := by decide +kernel

private def box27686_27_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram687_run0.bind (run row27686Orientation.signs 5 0x529696a5a67592a3a693))).map Grid.toRows)
private def box27686_27_gram687_run32 : Option (Grid 12) := box27686_27_gram687_run32Rows.map Grid.ofRows
private theorem box27686_27_gram687_run32_eq : (box27686_27_gram687_run0.bind (run row27686Orientation.signs 5 0x529696a5a67592a3a693)) = box27686_27_gram687_run32 := by decide +kernel

private theorem box27686_27_gram687_run : box27686_27_gram686_left.bind (run row27686Orientation.signs 37 0x529696a5a67592a3a693a983954395626352547153719621a94098409610321061a575a392a390a3a983a27352732173a0738073a65391436352605275a1a471a3715371437170313210) = box27686_27_gram687_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x529696a5a67592a3a693a983954395626352547153719621a94098409610321061a575a392a390a3a983a27352732173a0738073a65391436352605275a1a471a3715371437170313210 box27686_27_gram687_run0_eq (box27686_27_gram687_run32_eq)

def box27686_27_gram687 : Tree 12 := .close 37 0x529696a5a67592a3a693a983954395626352547153719621a94098409610321061a575a392a390a3a983a27352732173a0738073a65391436352605275a1a471a3715371437170313210
private theorem box27686_27_gram687_checked : box27686_27_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram686_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram687_run (by decide +kernel)

private def box27686_27_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram686_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a2735273a9539543956296526352547153719650a9409610321061a5957475a392a390a3a983a27352732173a0735073a65395436352605275a1a4715471a371537143719731703121303210))).map Grid.toRows)
private def box27686_27_gram688_run0 : Option (Grid 12) := box27686_27_gram688_run0Rows.map Grid.ofRows
private theorem box27686_27_gram688_run0_eq : (box27686_27_gram686_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a2735273a9539543956296526352547153719650a9409610321061a5957475a392a390a3a983a27352732173a0735073a65395436352605275a1a4715471a371537143719731703121303210)) = box27686_27_gram688_run0 := by decide +kernel

private def box27686_27_gram688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram688_run0.bind (run row27686Orientation.signs 11 0x529696a5a67592a3a693a2735273a953954395629652))).map Grid.toRows)
private def box27686_27_gram688_run32 : Option (Grid 12) := box27686_27_gram688_run32Rows.map Grid.ofRows
private theorem box27686_27_gram688_run32_eq : (box27686_27_gram688_run0.bind (run row27686Orientation.signs 11 0x529696a5a67592a3a693a2735273a953954395629652)) = box27686_27_gram688_run32 := by decide +kernel

private theorem box27686_27_gram688_run : box27686_27_gram686_right.bind (run row27686Orientation.signs 43 0x529696a5a67592a3a693a2735273a9539543956296526352547153719650a9409610321061a5957475a392a390a3a983a27352732173a0735073a65395436352605275a1a4715471a371537143719731703121303210) = box27686_27_gram688_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x529696a5a67592a3a693a2735273a9539543956296526352547153719650a9409610321061a5957475a392a390a3a983a27352732173a0735073a65395436352605275a1a4715471a371537143719731703121303210 box27686_27_gram688_run0_eq (box27686_27_gram688_run32_eq)

def box27686_27_gram688 : Tree 12 := .close 43 0x529696a5a67592a3a693a2735273a9539543956296526352547153719650a9409610321061a5957475a392a390a3a983a27352732173a0735073a65395436352605275a1a4715471a371537143719731703121303210
private theorem box27686_27_gram688_checked : box27686_27_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram686_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram688_run (by decide +kernel)

def box27686_27_gram686 : Tree 12 := .split 25 0x98402130849352732173a94098409140321021738073507390438471a04140312130321087a375a32173a371537143717031 1 7 (-79060369421840) box27686_27_gram687 box27686_27_gram688
private theorem box27686_27_gram686_checked : box27686_27_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram685_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram686_run box27686_27_gram686_left_eq box27686_27_gram686_right_eq box27686_27_gram687_checked box27686_27_gram688_checked

private def box27686_27_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram685_right.bind (run row27686Orientation.signs 32 0x984021303210a675849352732173763298402130321090a38493a98321736352984021309610321061a5849352732173a65363526052984021303210527321738073507384715371a9402130321087a375a32173a073a3717031))).map Grid.toRows)
private def box27686_27_gram689_run0 : Option (Grid 12) := box27686_27_gram689_run0Rows.map Grid.ofRows
private theorem box27686_27_gram689_run0_eq : (box27686_27_gram685_right.bind (run row27686Orientation.signs 32 0x984021303210a675849352732173763298402130321090a38493a98321736352984021309610321061a5849352732173a65363526052984021303210527321738073507384715371a9402130321087a375a32173a073a3717031)) = box27686_27_gram689_run0 := by decide +kernel

private def box27686_27_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram689_run0.bind (run row27686Orientation.signs 13 0x984021303210a675849352732173763298402130321090a38493))).map Grid.toRows)
private def box27686_27_gram689_run32 : Option (Grid 12) := box27686_27_gram689_run32Rows.map Grid.ofRows
private theorem box27686_27_gram689_run32_eq : (box27686_27_gram689_run0.bind (run row27686Orientation.signs 13 0x984021303210a675849352732173763298402130321090a38493)) = box27686_27_gram689_run32 := by decide +kernel

private theorem box27686_27_gram689_run : box27686_27_gram685_right.bind (run row27686Orientation.signs 45 0x984021303210a675849352732173763298402130321090a38493a98321736352984021309610321061a5849352732173a65363526052984021303210527321738073507384715371a9402130321087a375a32173a073a3717031) = box27686_27_gram689_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x984021303210a675849352732173763298402130321090a38493a98321736352984021309610321061a5849352732173a65363526052984021303210527321738073507384715371a9402130321087a375a32173a073a3717031 box27686_27_gram689_run0_eq (box27686_27_gram689_run32_eq)

private def box27686_27_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram689_run32 0 0 1 7 (-79060369421840) false).map Grid.toRows)
private def box27686_27_gram689_left : Option (Grid 12) := box27686_27_gram689_leftRows.map Grid.ofRows
private theorem box27686_27_gram689_left_eq : splitChild? row27686Orientation.signs box27686_27_gram689_run32 0 0 1 7 (-79060369421840) false = box27686_27_gram689_left := by decide +kernel

private def box27686_27_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram689_run32 0 0 1 7 (-79060369421840) true).map Grid.toRows)
private def box27686_27_gram689_right : Option (Grid 12) := box27686_27_gram689_rightRows.map Grid.ofRows
private theorem box27686_27_gram689_right_eq : splitChild? row27686Orientation.signs box27686_27_gram689_run32 0 0 1 7 (-79060369421840) true = box27686_27_gram689_right := by decide +kernel

private def box27686_27_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram689_left.bind (run row27686Orientation.signs 32 0xa09898b696a586a585a3a693a98398738573807395439562635254715371a9409740321086b987a396a375a392a390a3a983a27352732173a073635275a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_27_gram690_run0 : Option (Grid 12) := box27686_27_gram690_run0Rows.map Grid.ofRows
private theorem box27686_27_gram690_run0_eq : (box27686_27_gram689_left.bind (run row27686Orientation.signs 32 0xa09898b696a586a585a3a693a98398738573807395439562635254715371a9409740321086b987a396a375a392a390a3a983a27352732173a073635275a1a471a37163715371437197317031)) = box27686_27_gram690_run0 := by decide +kernel

private def box27686_27_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram690_run0.bind (run row27686Orientation.signs 6 0xa09898b696a586a585a3a693))).map Grid.toRows)
private def box27686_27_gram690_run32 : Option (Grid 12) := box27686_27_gram690_run32Rows.map Grid.ofRows
private theorem box27686_27_gram690_run32_eq : (box27686_27_gram690_run0.bind (run row27686Orientation.signs 6 0xa09898b696a586a585a3a693)) = box27686_27_gram690_run32 := by decide +kernel

private theorem box27686_27_gram690_run : box27686_27_gram689_left.bind (run row27686Orientation.signs 38 0xa09898b696a586a585a3a693a98398738573807395439562635254715371a9409740321086b987a396a375a392a390a3a983a27352732173a073635275a1a471a37163715371437197317031) = box27686_27_gram690_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa09898b696a586a585a3a693a98398738573807395439562635254715371a9409740321086b987a396a375a392a390a3a983a27352732173a073635275a1a471a37163715371437197317031 box27686_27_gram690_run0_eq (box27686_27_gram690_run32_eq)

def box27686_27_gram690 : Tree 12 := .close 38 0xa09898b696a586a585a3a693a98398738573807395439562635254715371a9409740321086b987a396a375a392a390a3a983a27352732173a073635275a1a471a37163715371437197317031
private theorem box27686_27_gram690_checked : box27686_27_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram689_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram690_run (by decide +kernel)

private def box27686_27_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram689_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a5957485a3a693a983987385739543635287a15471537197419731a9409140321086b987a396a375a390a3a98352732173a073a6539143635275a1a471a37163715371437170313210))).map Grid.toRows)
private def box27686_27_gram691_run0 : Option (Grid 12) := box27686_27_gram691_run0Rows.map Grid.ofRows
private theorem box27686_27_gram691_run0_eq : (box27686_27_gram689_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696a586a5957485a3a693a983987385739543635287a15471537197419731a9409140321086b987a396a375a390a3a98352732173a073a6539143635275a1a471a37163715371437170313210)) = box27686_27_gram691_run0 := by decide +kernel

private def box27686_27_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram691_run0.bind (run row27686Orientation.signs 9 0x63b8b39898b696a586a5957485a3a693a983))).map Grid.toRows)
private def box27686_27_gram691_run32 : Option (Grid 12) := box27686_27_gram691_run32Rows.map Grid.ofRows
private theorem box27686_27_gram691_run32_eq : (box27686_27_gram691_run0.bind (run row27686Orientation.signs 9 0x63b8b39898b696a586a5957485a3a693a983)) = box27686_27_gram691_run32 := by decide +kernel

private theorem box27686_27_gram691_run : box27686_27_gram689_right.bind (run row27686Orientation.signs 41 0x63b8b39898b696a586a5957485a3a693a983987385739543635287a15471537197419731a9409140321086b987a396a375a390a3a98352732173a073a6539143635275a1a471a37163715371437170313210) = box27686_27_gram691_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b8b39898b696a586a5957485a3a693a983987385739543635287a15471537197419731a9409140321086b987a396a375a390a3a98352732173a073a6539143635275a1a471a37163715371437170313210 box27686_27_gram691_run0_eq (box27686_27_gram691_run32_eq)

def box27686_27_gram691 : Tree 12 := .close 41 0x63b8b39898b696a586a5957485a3a693a983987385739543635287a15471537197419731a9409140321086b987a396a375a390a3a98352732173a073a6539143635275a1a471a37163715371437170313210
private theorem box27686_27_gram691_checked : box27686_27_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram689_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram691_run (by decide +kernel)

def box27686_27_gram689 : Tree 12 := .split 45 0x984021303210a675849352732173763298402130321090a38493a98321736352984021309610321061a5849352732173a65363526052984021303210527321738073507384715371a9402130321087a375a32173a073a3717031 1 7 (-79060369421840) box27686_27_gram690 box27686_27_gram691
private theorem box27686_27_gram689_checked : box27686_27_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram685_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram689_run box27686_27_gram689_left_eq box27686_27_gram689_right_eq box27686_27_gram690_checked box27686_27_gram691_checked

def box27686_27_gram685 : Tree 12 := .split 4 0x87a175a1a4713210 3 7 (-20688045019044) box27686_27_gram686 box27686_27_gram689
private theorem box27686_27_gram685_checked : box27686_27_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram684_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram685_run box27686_27_gram685_left_eq box27686_27_gram685_right_eq box27686_27_gram686_checked box27686_27_gram689_checked

private def box27686_27_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram684_right.bind (run row27686Orientation.signs 32 0x6352a9402130321090a352732173a94021309610321061a590a32173a653635260525031a940213032105273217384715371a0312130321087a3217387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_27_gram692_run0 : Option (Grid 12) := box27686_27_gram692_run0Rows.map Grid.ofRows
private theorem box27686_27_gram692_run0_eq : (box27686_27_gram684_right.bind (run row27686Orientation.signs 32 0x6352a9402130321090a352732173a94021309610321061a590a32173a653635260525031a940213032105273217384715371a0312130321087a3217387a175a1a471a37121303210)) = box27686_27_gram692_run0 := by decide +kernel

private def box27686_27_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram692_run0.bind (run row27686Orientation.signs 4 0x6352a94021303210))).map Grid.toRows)
private def box27686_27_gram692_run32 : Option (Grid 12) := box27686_27_gram692_run32Rows.map Grid.ofRows
private theorem box27686_27_gram692_run32_eq : (box27686_27_gram692_run0.bind (run row27686Orientation.signs 4 0x6352a94021303210)) = box27686_27_gram692_run32 := by decide +kernel

private theorem box27686_27_gram692_run : box27686_27_gram684_right.bind (run row27686Orientation.signs 36 0x6352a9402130321090a352732173a94021309610321061a590a32173a653635260525031a940213032105273217384715371a0312130321087a3217387a175a1a471a37121303210) = box27686_27_gram692_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x6352a9402130321090a352732173a94021309610321061a590a32173a653635260525031a940213032105273217384715371a0312130321087a3217387a175a1a471a37121303210 box27686_27_gram692_run0_eq (box27686_27_gram692_run32_eq)

private def box27686_27_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram692_run32 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram692_left : Option (Grid 12) := box27686_27_gram692_leftRows.map Grid.ofRows
private theorem box27686_27_gram692_left_eq : splitChild? row27686Orientation.signs box27686_27_gram692_run32 0 0 3 7 (-20688045019044) false = box27686_27_gram692_left := by decide +kernel

private def box27686_27_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram692_run32 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram692_right : Option (Grid 12) := box27686_27_gram692_rightRows.map Grid.ofRows
private theorem box27686_27_gram692_right_eq : splitChild? row27686Orientation.signs box27686_27_gram692_run32 0 0 3 7 (-20688045019044) true = box27686_27_gram692_right := by decide +kernel

private def box27686_27_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram692_left.bind (run row27686Orientation.signs 32 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a390a3a6939873a273827352738173217376539543956263526052763287a154716371974197315031a621a940984091402130321061a596a375a392a390a38493a2735273817321738073a65363527632847163715371a0314031a940984021303210a67587a375a390a352732173a0738073914363527632a371537143717031))).map Grid.toRows)
private def box27686_27_gram693_run0 : Option (Grid 12) := box27686_27_gram693_run0Rows.map Grid.ofRows
private theorem box27686_27_gram693_run0_eq : (box27686_27_gram692_left.bind (run row27686Orientation.signs 32 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a390a3a6939873a273827352738173217376539543956263526052763287a154716371974197315031a621a940984091402130321061a596a375a392a390a38493a2735273817321738073a65363527632847163715371a0314031a940984021303210a67587a375a390a352732173a0738073914363527632a371537143717031)) = box27686_27_gram693_run0 := by decide +kernel

private def box27686_27_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram693_run0.bind (run row27686Orientation.signs 32 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a390a3a6939873a273827352738173217376539543956263526052763287a154716371974197315031a621a940984091402130321061a596a375a392a390a38493))).map Grid.toRows)
private def box27686_27_gram693_run32 : Option (Grid 12) := box27686_27_gram693_run32Rows.map Grid.ofRows
private theorem box27686_27_gram693_run32_eq : (box27686_27_gram693_run0.bind (run row27686Orientation.signs 32 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a390a3a6939873a273827352738173217376539543956263526052763287a154716371974197315031a621a940984091402130321061a596a375a392a390a38493)) = box27686_27_gram693_run32 := by decide +kernel

private def box27686_27_gram693_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram693_run32.bind (run row27686Orientation.signs 32 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a3))).map Grid.toRows)
private def box27686_27_gram693_run64 : Option (Grid 12) := box27686_27_gram693_run64Rows.map Grid.ofRows
private theorem box27686_27_gram693_run64_eq : (box27686_27_gram693_run32.bind (run row27686Orientation.signs 32 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a3)) = box27686_27_gram693_run64 := by decide +kernel

private def box27686_27_gram693_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram693_run64.bind (run row27686Orientation.signs 10 0x7693968376926372976276919681637198619741))).map Grid.toRows)
private def box27686_27_gram693_run96 : Option (Grid 12) := box27686_27_gram693_run96Rows.map Grid.ofRows
private theorem box27686_27_gram693_run96_eq : (box27686_27_gram693_run64.bind (run row27686Orientation.signs 10 0x7693968376926372976276919681637198619741)) = box27686_27_gram693_run96 := by decide +kernel

private theorem box27686_27_gram693_run : box27686_27_gram692_left.bind (run row27686Orientation.signs 106 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a390a3a6939873a273827352738173217376539543956263526052763287a154716371974197315031a621a940984091402130321061a596a375a392a390a38493a2735273817321738073a65363527632847163715371a0314031a940984021303210a67587a375a390a352732173a0738073914363527632a371537143717031) = box27686_27_gram693_run96 :=
  run_from_eq row27686Orientation.signs 32 74 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a390a3a6939873a273827352738173217376539543956263526052763287a154716371974197315031a621a940984091402130321061a596a375a392a390a38493a2735273817321738073a65363527632847163715371a0314031a940984021303210a67587a375a390a352732173a0738073914363527632a371537143717031 box27686_27_gram693_run0_eq (run_from_eq row27686Orientation.signs 32 42 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a390a3a6939873a273827352738173217376539543956263526052763287a154716371974197315031a621a940984091402130321061a596a375a392a390a38493 box27686_27_gram693_run32_eq (run_from_eq row27686Orientation.signs 32 10 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a3 box27686_27_gram693_run64_eq (box27686_27_gram693_run96_eq)))

def box27686_27_gram693 : Tree 12 := .close 106 0x76939683769263729762769196816371986197418621619091409610321086b996b898b661a590a3a693987382732173975360729562965263526052974150418621a940914021309610321086b961a596a392a390a3a6939873a273827352738173217376539543956263526052763287a154716371974197315031a621a940984091402130321061a596a375a392a390a38493a2735273817321738073a65363527632847163715371a0314031a940984021303210a67587a375a390a352732173a0738073914363527632a371537143717031
private theorem box27686_27_gram693_checked : box27686_27_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram693_run (by decide +kernel)

private def box27686_27_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram692_right.bind (run row27686Orientation.signs 32 0x217321303210a675763287a1a940984091402130321090a3849352738173217380737653635287a18471a031a94098402130321087a3527381732173a0738073a3717031))).map Grid.toRows)
private def box27686_27_gram694_run0 : Option (Grid 12) := box27686_27_gram694_run0Rows.map Grid.ofRows
private theorem box27686_27_gram694_run0_eq : (box27686_27_gram692_right.bind (run row27686Orientation.signs 32 0x217321303210a675763287a1a940984091402130321090a3849352738173217380737653635287a18471a031a94098402130321087a3527381732173a0738073a3717031)) = box27686_27_gram694_run0 := by decide +kernel

private def box27686_27_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram694_run0.bind (run row27686Orientation.signs 2 0x21732130))).map Grid.toRows)
private def box27686_27_gram694_run32 : Option (Grid 12) := box27686_27_gram694_run32Rows.map Grid.ofRows
private theorem box27686_27_gram694_run32_eq : (box27686_27_gram694_run0.bind (run row27686Orientation.signs 2 0x21732130)) = box27686_27_gram694_run32 := by decide +kernel

private theorem box27686_27_gram694_run : box27686_27_gram692_right.bind (run row27686Orientation.signs 34 0x217321303210a675763287a1a940984091402130321090a3849352738173217380737653635287a18471a031a94098402130321087a3527381732173a0738073a3717031) = box27686_27_gram694_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x217321303210a675763287a1a940984091402130321090a3849352738173217380737653635287a18471a031a94098402130321087a3527381732173a0738073a3717031 box27686_27_gram694_run0_eq (box27686_27_gram694_run32_eq)

private def box27686_27_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram694_run32 0 0 1 7 (-79060369421840) false).map Grid.toRows)
private def box27686_27_gram694_left : Option (Grid 12) := box27686_27_gram694_leftRows.map Grid.ofRows
private theorem box27686_27_gram694_left_eq : splitChild? row27686Orientation.signs box27686_27_gram694_run32 0 0 1 7 (-79060369421840) false = box27686_27_gram694_left := by decide +kernel

private def box27686_27_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram694_run32 0 0 1 7 (-79060369421840) true).map Grid.toRows)
private def box27686_27_gram694_right : Option (Grid 12) := box27686_27_gram694_rightRows.map Grid.ofRows
private theorem box27686_27_gram694_right_eq : splitChild? row27686Orientation.signs box27686_27_gram694_run32 0 0 1 7 (-79060369421840) true = box27686_27_gram694_right := by decide +kernel

private def box27686_27_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram694_left.bind (run row27686Orientation.signs 32 0x6490961060a996b898b696a564a561a5a67590a3a693987395439562965263526052763264a1547153719731503140318621a9409610321086b961a5957487a396a375a392a390a3a2738273527381732173a0735073a6539543914360726352605275a1a4715471a371637153714371973170313210))).map Grid.toRows)
private def box27686_27_gram695_run0 : Option (Grid 12) := box27686_27_gram695_run0Rows.map Grid.ofRows
private theorem box27686_27_gram695_run0_eq : (box27686_27_gram694_left.bind (run row27686Orientation.signs 32 0x6490961060a996b898b696a564a561a5a67590a3a693987395439562965263526052763264a1547153719731503140318621a9409610321086b961a5957487a396a375a392a390a3a2738273527381732173a0735073a6539543914360726352605275a1a4715471a371637153714371973170313210)) = box27686_27_gram695_run0 := by decide +kernel

private def box27686_27_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram695_run0.bind (run row27686Orientation.signs 27 0x6490961060a996b898b696a564a561a5a67590a3a693987395439562965263526052763264a1547153719731503140318621a9409610))).map Grid.toRows)
private def box27686_27_gram695_run32 : Option (Grid 12) := box27686_27_gram695_run32Rows.map Grid.ofRows
private theorem box27686_27_gram695_run32_eq : (box27686_27_gram695_run0.bind (run row27686Orientation.signs 27 0x6490961060a996b898b696a564a561a5a67590a3a693987395439562965263526052763264a1547153719731503140318621a9409610)) = box27686_27_gram695_run32 := by decide +kernel

private theorem box27686_27_gram695_run : box27686_27_gram694_left.bind (run row27686Orientation.signs 59 0x6490961060a996b898b696a564a561a5a67590a3a693987395439562965263526052763264a1547153719731503140318621a9409610321086b961a5957487a396a375a392a390a3a2738273527381732173a0735073a6539543914360726352605275a1a4715471a371637153714371973170313210) = box27686_27_gram695_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x6490961060a996b898b696a564a561a5a67590a3a693987395439562965263526052763264a1547153719731503140318621a9409610321086b961a5957487a396a375a392a390a3a2738273527381732173a0735073a6539543914360726352605275a1a4715471a371637153714371973170313210 box27686_27_gram695_run0_eq (box27686_27_gram695_run32_eq)

def box27686_27_gram695 : Tree 12 := .close 59 0x6490961060a996b898b696a564a561a5a67590a3a693987395439562965263526052763264a1547153719731503140318621a9409610321086b961a5957487a396a375a392a390a3a2738273527381732173a0735073a6539543914360726352605275a1a4715471a371637153714371973170313210
private theorem box27686_27_gram695_checked : box27686_27_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram694_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram695_run (by decide +kernel)

private def box27686_27_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram694_right.bind (run row27686Orientation.signs 23 0x5296957496a392a3a693a273527397539543635254716371a9403210a67575a35273217375a1a471a37153714371))).map Grid.toRows)
private def box27686_27_gram696_run0 : Option (Grid 12) := box27686_27_gram696_run0Rows.map Grid.ofRows
private theorem box27686_27_gram696_run0_eq : (box27686_27_gram694_right.bind (run row27686Orientation.signs 23 0x5296957496a392a3a693a273527397539543635254716371a9403210a67575a35273217375a1a471a37153714371)) = box27686_27_gram696_run0 := by decide +kernel

private theorem box27686_27_gram696_run : box27686_27_gram694_right.bind (run row27686Orientation.signs 23 0x5296957496a392a3a693a273527397539543635254716371a9403210a67575a35273217375a1a471a37153714371) = box27686_27_gram696_run0 :=
  box27686_27_gram696_run0_eq

def box27686_27_gram696 : Tree 12 := .close 23 0x5296957496a392a3a693a273527397539543635254716371a9403210a67575a35273217375a1a471a37153714371
private theorem box27686_27_gram696_checked : box27686_27_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram694_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram696_run (by decide +kernel)

def box27686_27_gram694 : Tree 12 := .split 34 0x217321303210a675763287a1a940984091402130321090a3849352738173217380737653635287a18471a031a94098402130321087a3527381732173a0738073a3717031 1 7 (-79060369421840) box27686_27_gram695 box27686_27_gram696
private theorem box27686_27_gram694_checked : box27686_27_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram692_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram694_run box27686_27_gram694_left_eq box27686_27_gram694_right_eq box27686_27_gram695_checked box27686_27_gram696_checked

def box27686_27_gram692 : Tree 12 := .split 36 0x6352a9402130321090a352732173a94021309610321061a590a32173a653635260525031a940213032105273217384715371a0312130321087a3217387a175a1a471a37121303210 3 7 (-20688045019044) box27686_27_gram693 box27686_27_gram694
private theorem box27686_27_gram692_checked : box27686_27_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram684_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram692_run box27686_27_gram692_left_eq box27686_27_gram692_right_eq box27686_27_gram693_checked box27686_27_gram694_checked

def box27686_27_gram684 : Tree 12 := .split 15 0x217321303210843140312130632032102173a07391436072437170312130 1 10 (129705310144092) box27686_27_gram685 box27686_27_gram692
theorem box27686_27_gram684_checked : box27686_27_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram670_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram684_run box27686_27_gram684_left_eq box27686_27_gram684_right_eq box27686_27_gram685_checked box27686_27_gram692_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
