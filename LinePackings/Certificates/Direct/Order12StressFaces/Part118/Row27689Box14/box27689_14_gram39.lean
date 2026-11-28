module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

/-! # Gram checks for row 27689 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram38_left.bind (run row27689Orientation.signs 8 0x43b9b490b387b084b083a17380737031))).map Grid.toRows)
private def box27689_14_gram39_run0 : Option (Grid 12) := box27689_14_gram39_run0Rows.map Grid.ofRows
private theorem box27689_14_gram39_run0_eq : (box27689_14_gram38_left.bind (run row27689Orientation.signs 8 0x43b9b490b387b084b083a17380737031)) = box27689_14_gram39_run0 := by decide +kernel

private theorem box27689_14_gram39_run : box27689_14_gram38_left.bind (run row27689Orientation.signs 8 0x43b9b490b387b084b083a17380737031) = box27689_14_gram39_run0 :=
  box27689_14_gram39_run0_eq

private def box27689_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram39_run0 0 0 1 7 (-50403822783732) false).map Grid.toRows)
private def box27689_14_gram39_left : Option (Grid 12) := box27689_14_gram39_leftRows.map Grid.ofRows
private theorem box27689_14_gram39_left_eq : splitChild? row27689Orientation.signs box27689_14_gram39_run0 0 0 1 7 (-50403822783732) false = box27689_14_gram39_left := by decide +kernel

private def box27689_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram39_run0 0 0 1 7 (-50403822783732) true).map Grid.toRows)
private def box27689_14_gram39_right : Option (Grid 12) := box27689_14_gram39_rightRows.map Grid.ofRows
private theorem box27689_14_gram39_right_eq : splitChild? row27689Orientation.signs box27689_14_gram39_run0 0 0 1 7 (-50403822783732) true = box27689_14_gram39_right := by decide +kernel

private def box27689_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram39_left.bind (run row27689Orientation.signs 8 0x43a7a4719541b490a187a087b0835471))).map Grid.toRows)
private def box27689_14_gram40_run0 : Option (Grid 12) := box27689_14_gram40_run0Rows.map Grid.ofRows
private theorem box27689_14_gram40_run0_eq : (box27689_14_gram39_left.bind (run row27689Orientation.signs 8 0x43a7a4719541b490a187a087b0835471)) = box27689_14_gram40_run0 := by decide +kernel

private theorem box27689_14_gram40_run : box27689_14_gram39_left.bind (run row27689Orientation.signs 8 0x43a7a4719541b490a187a087b0835471) = box27689_14_gram40_run0 :=
  box27689_14_gram40_run0_eq

private def box27689_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram40_run0 0 0 3 7 (43755762762663) false).map Grid.toRows)
private def box27689_14_gram40_left : Option (Grid 12) := box27689_14_gram40_leftRows.map Grid.ofRows
private theorem box27689_14_gram40_left_eq : splitChild? row27689Orientation.signs box27689_14_gram40_run0 0 0 3 7 (43755762762663) false = box27689_14_gram40_left := by decide +kernel

private def box27689_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram40_run0 0 0 3 7 (43755762762663) true).map Grid.toRows)
private def box27689_14_gram40_right : Option (Grid 12) := box27689_14_gram40_rightRows.map Grid.ofRows
private theorem box27689_14_gram40_right_eq : splitChild? row27689Orientation.signs box27689_14_gram40_run0 0 0 3 7 (43755762762663) true = box27689_14_gram40_right := by decide +kernel

private def box27689_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram40_left.bind (run row27689Orientation.signs 29 0x94739743973143b9b38797b4b783b7439143b49043b9b394b0839043b49043b9b387b783b08390434031b49043b9b387b783b083807343717031))).map Grid.toRows)
private def box27689_14_gram41_run0 : Option (Grid 12) := box27689_14_gram41_run0Rows.map Grid.ofRows
private theorem box27689_14_gram41_run0_eq : (box27689_14_gram40_left.bind (run row27689Orientation.signs 29 0x94739743973143b9b38797b4b783b7439143b49043b9b394b0839043b49043b9b387b783b08390434031b49043b9b387b783b083807343717031)) = box27689_14_gram41_run0 := by decide +kernel

private theorem box27689_14_gram41_run : box27689_14_gram40_left.bind (run row27689Orientation.signs 29 0x94739743973143b9b38797b4b783b7439143b49043b9b394b0839043b49043b9b387b783b08390434031b49043b9b387b783b083807343717031) = box27689_14_gram41_run0 :=
  box27689_14_gram41_run0_eq

def box27689_14_gram41 : Tree 12 := .close 29 0x94739743973143b9b38797b4b783b7439143b49043b9b394b0839043b49043b9b387b783b08390434031b49043b9b387b783b083807343717031
private theorem box27689_14_gram41_checked : box27689_14_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram41_run (by decide +kernel)

private def box27689_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram40_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_14_gram42_run0 : Option (Grid 12) := box27689_14_gram42_run0Rows.map Grid.ofRows
private theorem box27689_14_gram42_run0_eq : (box27689_14_gram40_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_14_gram42_run0 := by decide +kernel

private theorem box27689_14_gram42_run : box27689_14_gram40_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_14_gram42_run0 :=
  box27689_14_gram42_run0_eq

private def box27689_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram42_run0 0 0 1 7 (-61216553046243) false).map Grid.toRows)
private def box27689_14_gram42_left : Option (Grid 12) := box27689_14_gram42_leftRows.map Grid.ofRows
private theorem box27689_14_gram42_left_eq : splitChild? row27689Orientation.signs box27689_14_gram42_run0 0 0 1 7 (-61216553046243) false = box27689_14_gram42_left := by decide +kernel

private def box27689_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram42_run0 0 0 1 7 (-61216553046243) true).map Grid.toRows)
private def box27689_14_gram42_right : Option (Grid 12) := box27689_14_gram42_rightRows.map Grid.ofRows
private theorem box27689_14_gram42_right_eq : splitChild? row27689Orientation.signs box27689_14_gram42_run0 0 0 1 7 (-61216553046243) true = box27689_14_gram42_right := by decide +kernel

private def box27689_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram42_left.bind (run row27689Orientation.signs 18 0x64858573b073547175a384a764818671a4715371403175a3b083a1738173807343717031))).map Grid.toRows)
private def box27689_14_gram43_run0 : Option (Grid 12) := box27689_14_gram43_run0Rows.map Grid.ofRows
private theorem box27689_14_gram43_run0_eq : (box27689_14_gram42_left.bind (run row27689Orientation.signs 18 0x64858573b073547175a384a764818671a4715371403175a3b083a1738173807343717031)) = box27689_14_gram43_run0 := by decide +kernel

private theorem box27689_14_gram43_run : box27689_14_gram42_left.bind (run row27689Orientation.signs 18 0x64858573b073547175a384a764818671a4715371403175a3b083a1738173807343717031) = box27689_14_gram43_run0 :=
  box27689_14_gram43_run0_eq

private def box27689_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram43_run0 0 0 3 7 (49274884728658) false).map Grid.toRows)
private def box27689_14_gram43_left : Option (Grid 12) := box27689_14_gram43_leftRows.map Grid.ofRows
private theorem box27689_14_gram43_left_eq : splitChild? row27689Orientation.signs box27689_14_gram43_run0 0 0 3 7 (49274884728658) false = box27689_14_gram43_left := by decide +kernel

private def box27689_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram43_run0 0 0 3 7 (49274884728658) true).map Grid.toRows)
private def box27689_14_gram43_right : Option (Grid 12) := box27689_14_gram43_rightRows.map Grid.ofRows
private theorem box27689_14_gram43_right_eq : splitChild? row27689Orientation.signs box27689_14_gram43_run0 0 0 3 7 (49274884728658) true = box27689_14_gram43_right := by decide +kernel

private def box27689_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram43_left.bind (run row27689Orientation.signs 32 0x7152753252b6b57675a3b783b573b2737632b781537132a063b9b387968586b4b394b19485a375a39873a2735273a07395436352b7816481957184715471537197415341b49032709840914043b996b7b387a3876387648586b4b19475a3b0838573527381732173b073807391439043537143717031b4903270))).map Grid.toRows)
private def box27689_14_gram44_run0 : Option (Grid 12) := box27689_14_gram44_run0Rows.map Grid.ofRows
private theorem box27689_14_gram44_run0_eq : (box27689_14_gram43_left.bind (run row27689Orientation.signs 32 0x7152753252b6b57675a3b783b573b2737632b781537132a063b9b387968586b4b394b19485a375a39873a2735273a07395436352b7816481957184715471537197415341b49032709840914043b996b7b387a3876387648586b4b19475a3b0838573527381732173b073807391439043537143717031b4903270)) = box27689_14_gram44_run0 := by decide +kernel

private def box27689_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram44_run0.bind (run row27689Orientation.signs 29 0x7152753252b6b57675a3b783b573b2737632b781537132a063b9b387968586b4b394b19485a375a39873a2735273a07395436352b78164819571))).map Grid.toRows)
private def box27689_14_gram44_run32 : Option (Grid 12) := box27689_14_gram44_run32Rows.map Grid.ofRows
private theorem box27689_14_gram44_run32_eq : (box27689_14_gram44_run0.bind (run row27689Orientation.signs 29 0x7152753252b6b57675a3b783b573b2737632b781537132a063b9b387968586b4b394b19485a375a39873a2735273a07395436352b78164819571)) = box27689_14_gram44_run32 := by decide +kernel

private theorem box27689_14_gram44_run : box27689_14_gram43_left.bind (run row27689Orientation.signs 61 0x7152753252b6b57675a3b783b573b2737632b781537132a063b9b387968586b4b394b19485a375a39873a2735273a07395436352b7816481957184715471537197415341b49032709840914043b996b7b387a3876387648586b4b19475a3b0838573527381732173b073807391439043537143717031b4903270) = box27689_14_gram44_run32 :=
  run_from_eq row27689Orientation.signs 32 29 0x7152753252b6b57675a3b783b573b2737632b781537132a063b9b387968586b4b394b19485a375a39873a2735273a07395436352b7816481957184715471537197415341b49032709840914043b996b7b387a3876387648586b4b19475a3b0838573527381732173b073807391439043537143717031b4903270 box27689_14_gram44_run0_eq (box27689_14_gram44_run32_eq)

def box27689_14_gram44 : Tree 12 := .close 61 0x7152753252b6b57675a3b783b573b2737632b781537132a063b9b387968586b4b394b19485a375a39873a2735273a07395436352b7816481957184715471537197415341b49032709840914043b996b7b387a3876387648586b4b19475a3b0838573527381732173b073807391439043537143717031b4903270
private theorem box27689_14_gram44_checked : box27689_14_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram44_run (by decide +kernel)

private def box27689_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram43_right.bind (run row27689Orientation.signs 32 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387968586b4b394b17475a3b08398738573a27390436352b7819571a47153719741403132a0b490984084a743a7648597b486b4b394618475a3b193b0838573a2735273a173a073914390436481a4718471547153714031b490327043a7b387a387a187648586b4b39475a3b08385738173807390436372537143717031b4903270))).map Grid.toRows)
private def box27689_14_gram45_run0 : Option (Grid 12) := box27689_14_gram45_run0Rows.map Grid.ofRows
private theorem box27689_14_gram45_run0_eq : (box27689_14_gram43_right.bind (run row27689Orientation.signs 32 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387968586b4b394b17475a3b08398738573a27390436352b7819571a47153719741403132a0b490984084a743a7648597b486b4b394618475a3b193b0838573a2735273a173a073914390436481a4718471547153714031b490327043a7b387a387a187648586b4b39475a3b08385738173807390436372537143717031b4903270)) = box27689_14_gram45_run0 := by decide +kernel

private def box27689_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram45_run0.bind (run row27689Orientation.signs 32 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387968586b4b394b17475a3b08398738573a27390436352b7819571a47153719741403132a0b490984084a743a7648597b486b4b394618475a3b193b0838573a273))).map Grid.toRows)
private def box27689_14_gram45_run32 : Option (Grid 12) := box27689_14_gram45_run32Rows.map Grid.ofRows
private theorem box27689_14_gram45_run32_eq : (box27689_14_gram45_run0.bind (run row27689Orientation.signs 32 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387968586b4b394b17475a3b08398738573a27390436352b7819571a47153719741403132a0b490984084a743a7648597b486b4b394618475a3b193b0838573a273)) = box27689_14_gram45_run32 := by decide +kernel

private def box27689_14_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram45_run32.bind (run row27689Orientation.signs 32 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387))).map Grid.toRows)
private def box27689_14_gram45_run64 : Option (Grid 12) := box27689_14_gram45_run64Rows.map Grid.ofRows
private theorem box27689_14_gram45_run64_eq : (box27689_14_gram45_run32.bind (run row27689Orientation.signs 32 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387)) = box27689_14_gram45_run64 := by decide +kernel

private def box27689_14_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram45_run64.bind (run row27689Orientation.signs 15 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652))).map Grid.toRows)
private def box27689_14_gram45_run96 : Option (Grid 12) := box27689_14_gram45_run96Rows.map Grid.ofRows
private theorem box27689_14_gram45_run96_eq : (box27689_14_gram45_run64.bind (run row27689Orientation.signs 15 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652)) = box27689_14_gram45_run96 := by decide +kernel

private theorem box27689_14_gram45_run : box27689_14_gram43_right.bind (run row27689Orientation.signs 111 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387968586b4b394b17475a3b08398738573a27390436352b7819571a47153719741403132a0b490984084a743a7648597b486b4b394618475a3b193b0838573a2735273a173a073914390436481a4718471547153714031b490327043a7b387a387a187648586b4b39475a3b08385738173807390436372537143717031b4903270) = box27689_14_gram45_run96 :=
  run_from_eq row27689Orientation.signs 32 79 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387968586b4b394b17475a3b08398738573a27390436352b7819571a47153719741403132a0b490984084a743a7648597b486b4b394618475a3b193b0838573a2735273a173a073914390436481a4718471547153714031b490327043a7b387a387a187648586b4b39475a3b08385738173807390436372537143717031b4903270 box27689_14_gram45_run0_eq (run_from_eq row27689Orientation.signs 32 47 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387968586b4b394b17475a3b08398738573a27390436352b7819571a47153719741403132a0b490984084a743a7648597b486b4b394618475a3b193b0838573a273 box27689_14_gram45_run32_eq (run_from_eq row27689Orientation.signs 32 15 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387 box27689_14_gram45_run64_eq (box27689_14_gram45_run96_eq)))

def box27689_14_gram45 : Tree 12 := .close 111 0x4321321043b942b721b721b6b17661a5b375b265b174b2735273b562a652a6327532b781b571b26132a0b49063b7b38752b6b17663756175b39475a3b193b083b273a27352732173914390437632b781b571537132a0b49063b943a7b387968586b4b394b17475a3b08398738573a27390436352b7819571a47153719741403132a0b490984084a743a7648597b486b4b394618475a3b193b0838573a2735273a173a073914390436481a4718471547153714031b490327043a7b387a387a187648586b4b39475a3b08385738173807390436372537143717031b4903270
private theorem box27689_14_gram45_checked : box27689_14_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram45_run (by decide +kernel)

def box27689_14_gram43 : Tree 12 := .split 18 0x64858573b073547175a384a764818671a4715371403175a3b083a1738173807343717031 3 7 (49274884728658) box27689_14_gram44 box27689_14_gram45
private theorem box27689_14_gram43_checked : box27689_14_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram43_run box27689_14_gram43_left_eq box27689_14_gram43_right_eq box27689_14_gram44_checked box27689_14_gram45_checked

private def box27689_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram42_right.bind (run row27689Orientation.signs 7 0x75a38671a4714031a17343717031))).map Grid.toRows)
private def box27689_14_gram46_run0 : Option (Grid 12) := box27689_14_gram46_run0Rows.map Grid.ofRows
private theorem box27689_14_gram46_run0_eq : (box27689_14_gram42_right.bind (run row27689Orientation.signs 7 0x75a38671a4714031a17343717031)) = box27689_14_gram46_run0 := by decide +kernel

private theorem box27689_14_gram46_run : box27689_14_gram42_right.bind (run row27689Orientation.signs 7 0x75a38671a4714031a17343717031) = box27689_14_gram46_run0 :=
  box27689_14_gram46_run0_eq

private def box27689_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram46_run0 0 0 3 7 (49274884728658) false).map Grid.toRows)
private def box27689_14_gram46_left : Option (Grid 12) := box27689_14_gram46_leftRows.map Grid.ofRows
private theorem box27689_14_gram46_left_eq : splitChild? row27689Orientation.signs box27689_14_gram46_run0 0 0 3 7 (49274884728658) false = box27689_14_gram46_left := by decide +kernel

private def box27689_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram46_run0 0 0 3 7 (49274884728658) true).map Grid.toRows)
private def box27689_14_gram46_right : Option (Grid 12) := box27689_14_gram46_rightRows.map Grid.ofRows
private theorem box27689_14_gram46_right_eq : splitChild? row27689Orientation.signs box27689_14_gram46_run0 0 0 3 7 (49274884728658) true = box27689_14_gram46_right := by decide +kernel

private def box27689_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram46_left.bind (run row27689Orientation.signs 21 0x52b6b573b2735273537132a0b39475a3a273a073b490327043b9b387a387b084b0838073537143717031))).map Grid.toRows)
private def box27689_14_gram47_run0 : Option (Grid 12) := box27689_14_gram47_run0Rows.map Grid.ofRows
private theorem box27689_14_gram47_run0_eq : (box27689_14_gram46_left.bind (run row27689Orientation.signs 21 0x52b6b573b2735273537132a0b39475a3a273a073b490327043b9b387a387b084b0838073537143717031)) = box27689_14_gram47_run0 := by decide +kernel

private theorem box27689_14_gram47_run : box27689_14_gram46_left.bind (run row27689Orientation.signs 21 0x52b6b573b2735273537132a0b39475a3a273a073b490327043b9b387a387b084b0838073537143717031) = box27689_14_gram47_run0 :=
  box27689_14_gram47_run0_eq

def box27689_14_gram47 : Tree 12 := .close 21 0x52b6b573b2735273537132a0b39475a3a273a073b490327043b9b387a387b084b0838073537143717031
private theorem box27689_14_gram47_checked : box27689_14_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram47_run (by decide +kernel)

private def box27689_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram46_right.bind (run row27689Orientation.signs 32 0xb76575a3b5735372b56276527632753232a063b952b6968586b4b39475a39873b5738573b273a2735273a07364819571537170519731503132a0b4909840b7a884a743a7648597b4b39475a3b083ba738573a273a073507391439043a47154715371403132a0b49043a7b387a387a18775a3b083a2738173a073807390435371437170313270))).map Grid.toRows)
private def box27689_14_gram48_run0 : Option (Grid 12) := box27689_14_gram48_run0Rows.map Grid.ofRows
private theorem box27689_14_gram48_run0_eq : (box27689_14_gram46_right.bind (run row27689Orientation.signs 32 0xb76575a3b5735372b56276527632753232a063b952b6968586b4b39475a39873b5738573b273a2735273a07364819571537170519731503132a0b4909840b7a884a743a7648597b4b39475a3b083ba738573a273a073507391439043a47154715371403132a0b49043a7b387a387a18775a3b083a2738173a073807390435371437170313270)) = box27689_14_gram48_run0 := by decide +kernel

private def box27689_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram48_run0.bind (run row27689Orientation.signs 32 0xb76575a3b5735372b56276527632753232a063b952b6968586b4b39475a39873b5738573b273a2735273a07364819571537170519731503132a0b4909840b7a884a743a76485))).map Grid.toRows)
private def box27689_14_gram48_run32 : Option (Grid 12) := box27689_14_gram48_run32Rows.map Grid.ofRows
private theorem box27689_14_gram48_run32_eq : (box27689_14_gram48_run0.bind (run row27689Orientation.signs 32 0xb76575a3b5735372b56276527632753232a063b952b6968586b4b39475a39873b5738573b273a2735273a07364819571537170519731503132a0b4909840b7a884a743a76485)) = box27689_14_gram48_run32 := by decide +kernel

private def box27689_14_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram48_run32.bind (run row27689Orientation.signs 3 0xb76575a3b573))).map Grid.toRows)
private def box27689_14_gram48_run64 : Option (Grid 12) := box27689_14_gram48_run64Rows.map Grid.ofRows
private theorem box27689_14_gram48_run64_eq : (box27689_14_gram48_run32.bind (run row27689Orientation.signs 3 0xb76575a3b573)) = box27689_14_gram48_run64 := by decide +kernel

private theorem box27689_14_gram48_run : box27689_14_gram46_right.bind (run row27689Orientation.signs 67 0xb76575a3b5735372b56276527632753232a063b952b6968586b4b39475a39873b5738573b273a2735273a07364819571537170519731503132a0b4909840b7a884a743a7648597b4b39475a3b083ba738573a273a073507391439043a47154715371403132a0b49043a7b387a387a18775a3b083a2738173a073807390435371437170313270) = box27689_14_gram48_run64 :=
  run_from_eq row27689Orientation.signs 32 35 0xb76575a3b5735372b56276527632753232a063b952b6968586b4b39475a39873b5738573b273a2735273a07364819571537170519731503132a0b4909840b7a884a743a7648597b4b39475a3b083ba738573a273a073507391439043a47154715371403132a0b49043a7b387a387a18775a3b083a2738173a073807390435371437170313270 box27689_14_gram48_run0_eq (run_from_eq row27689Orientation.signs 32 3 0xb76575a3b5735372b56276527632753232a063b952b6968586b4b39475a39873b5738573b273a2735273a07364819571537170519731503132a0b4909840b7a884a743a76485 box27689_14_gram48_run32_eq (box27689_14_gram48_run64_eq))

def box27689_14_gram48 : Tree 12 := .close 67 0xb76575a3b5735372b56276527632753232a063b952b6968586b4b39475a39873b5738573b273a2735273a07364819571537170519731503132a0b4909840b7a884a743a7648597b4b39475a3b083ba738573a273a073507391439043a47154715371403132a0b49043a7b387a387a18775a3b083a2738173a073807390435371437170313270
private theorem box27689_14_gram48_checked : box27689_14_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram48_run (by decide +kernel)

def box27689_14_gram46 : Tree 12 := .split 7 0x75a38671a4714031a17343717031 3 7 (49274884728658) box27689_14_gram47 box27689_14_gram48
private theorem box27689_14_gram46_checked : box27689_14_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram46_run box27689_14_gram46_left_eq box27689_14_gram46_right_eq box27689_14_gram47_checked box27689_14_gram48_checked

def box27689_14_gram42 : Tree 12 := .split 1 0xa387 1 7 (-61216553046243) box27689_14_gram43 box27689_14_gram46
private theorem box27689_14_gram42_checked : box27689_14_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram42_run box27689_14_gram42_left_eq box27689_14_gram42_right_eq box27689_14_gram43_checked box27689_14_gram46_checked

def box27689_14_gram40 : Tree 12 := .split 8 0x43a7a4719541b490a187a087b0835471 3 7 (43755762762663) box27689_14_gram41 box27689_14_gram42
private theorem box27689_14_gram40_checked : box27689_14_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram40_run box27689_14_gram40_left_eq box27689_14_gram40_right_eq box27689_14_gram41_checked box27689_14_gram42_checked

private def box27689_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram39_right.bind (run row27689Orientation.signs 27 0x217321303210217321303210917475a397b421735371b490213084a775a3a471537195414031327043a7a18775a3b0838073a4717031))).map Grid.toRows)
private def box27689_14_gram49_run0 : Option (Grid 12) := box27689_14_gram49_run0Rows.map Grid.ofRows
private theorem box27689_14_gram49_run0_eq : (box27689_14_gram39_right.bind (run row27689Orientation.signs 27 0x217321303210217321303210917475a397b421735371b490213084a775a3a471537195414031327043a7a18775a3b0838073a4717031)) = box27689_14_gram49_run0 := by decide +kernel

private theorem box27689_14_gram49_run : box27689_14_gram39_right.bind (run row27689Orientation.signs 27 0x217321303210217321303210917475a397b421735371b490213084a775a3a471537195414031327043a7a18775a3b0838073a4717031) = box27689_14_gram49_run0 :=
  box27689_14_gram49_run0_eq

private def box27689_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram49_run0 0 0 3 7 (43755762762663) false).map Grid.toRows)
private def box27689_14_gram49_left : Option (Grid 12) := box27689_14_gram49_leftRows.map Grid.ofRows
private theorem box27689_14_gram49_left_eq : splitChild? row27689Orientation.signs box27689_14_gram49_run0 0 0 3 7 (43755762762663) false = box27689_14_gram49_left := by decide +kernel

private def box27689_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram49_run0 0 0 3 7 (43755762762663) true).map Grid.toRows)
private def box27689_14_gram49_right : Option (Grid 12) := box27689_14_gram49_rightRows.map Grid.ofRows
private theorem box27689_14_gram49_right_eq : splitChild? row27689Orientation.signs box27689_14_gram49_run0 0 0 3 7 (43755762762663) true = box27689_14_gram49_right := by decide +kernel

private def box27689_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram49_left.bind (run row27689Orientation.signs 32 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b2739173217361527632b781b57195718571537197319031b4902130321063b964b79685648597b4b1947194b184917475a3b783b083987395738573527391738173217380738671957185715471537198319731903170314031b4902130321043b943a7b387a38797b47194b08475a3b78391738173217380735371703121303210))).map Grid.toRows)
private def box27689_14_gram50_run0 : Option (Grid 12) := box27689_14_gram50_run0Rows.map Grid.ofRows
private theorem box27689_14_gram50_run0_eq : (box27689_14_gram49_left.bind (run row27689Orientation.signs 32 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b2739173217361527632b781b57195718571537197319031b4902130321063b964b79685648597b4b1947194b184917475a3b783b083987395738573527391738173217380738671957185715471537198319731903170314031b4902130321043b943a7b387a38797b47194b08475a3b78391738173217380735371703121303210)) = box27689_14_gram50_run0 := by decide +kernel

private def box27689_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram50_run0.bind (run row27689Orientation.signs 32 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b2739173217361527632b781b57195718571537197319031b4902130321063b964b79685648597b4b1947194b184917475a3b783b083987395738573527391738173))).map Grid.toRows)
private def box27689_14_gram50_run32 : Option (Grid 12) := box27689_14_gram50_run32Rows.map Grid.ofRows
private theorem box27689_14_gram50_run32_eq : (box27689_14_gram50_run0.bind (run row27689Orientation.signs 32 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b2739173217361527632b781b57195718571537197319031b4902130321063b964b79685648597b4b1947194b184917475a3b783b083987395738573527391738173)) = box27689_14_gram50_run32 := by decide +kernel

private def box27689_14_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram50_run32.bind (run row27689Orientation.signs 32 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b273))).map Grid.toRows)
private def box27689_14_gram50_run64 : Option (Grid 12) := box27689_14_gram50_run64Rows.map Grid.ofRows
private theorem box27689_14_gram50_run64_eq : (box27689_14_gram50_run32.bind (run row27689Orientation.signs 32 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b273)) = box27689_14_gram50_run64 := by decide +kernel

private def box27689_14_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram50_run64.bind (run row27689Orientation.signs 17 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273))).map Grid.toRows)
private def box27689_14_gram50_run96 : Option (Grid 12) := box27689_14_gram50_run96Rows.map Grid.ofRows
private theorem box27689_14_gram50_run96_eq : (box27689_14_gram50_run64.bind (run row27689Orientation.signs 17 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273)) = box27689_14_gram50_run96 := by decide +kernel

private theorem box27689_14_gram50_run : box27689_14_gram49_left.bind (run row27689Orientation.signs 113 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b2739173217361527632b781b57195718571537197319031b4902130321063b964b79685648597b4b1947194b184917475a3b783b083987395738573527391738173217380738671957185715471537198319731903170314031b4902130321043b943a7b387a38797b47194b08475a3b78391738173217380735371703121303210) = box27689_14_gram50_run96 :=
  run_from_eq row27689Orientation.signs 32 81 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b2739173217361527632b781b57195718571537197319031b4902130321063b964b79685648597b4b1947194b184917475a3b783b083987395738573527391738173217380738671957185715471537198319731903170314031b4902130321043b943a7b387a38797b47194b08475a3b78391738173217380735371703121303210 box27689_14_gram50_run0_eq (run_from_eq row27689Orientation.signs 32 49 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b2739173217361527632b781b57195718571537197319031b4902130321063b964b79685648597b4b1947194b184917475a3b783b083987395738573527391738173 box27689_14_gram50_run32_eq (run_from_eq row27689Orientation.signs 32 17 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b273 box27689_14_gram50_run64_eq (box27689_14_gram50_run96_eq)))

def box27689_14_gram50 : Tree 12 := .close 113 0x76527632753276b15371321063b952b6b5766175b794b1947194b18475a39673b273527391732173974363727632753276b1b57153714371b341b4902130321063b943b984a7b38752b69685617597b486b4b194719475a3987395738573a473b2739173217361527632b781b57195718571537197319031b4902130321063b964b79685648597b4b1947194b184917475a3b783b083987395738573527391738173217380738671957185715471537198319731903170314031b4902130321043b943a7b387a38797b47194b08475a3b78391738173217380735371703121303210
private theorem box27689_14_gram50_checked : box27689_14_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram50_run (by decide +kernel)

private def box27689_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram49_right.bind (run row27689Orientation.signs 25 0x615221303210527321732130321097b475a321735371b49021303210b08475a340312130321043a7a3872173807370313210))).map Grid.toRows)
private def box27689_14_gram51_run0 : Option (Grid 12) := box27689_14_gram51_run0Rows.map Grid.ofRows
private theorem box27689_14_gram51_run0_eq : (box27689_14_gram49_right.bind (run row27689Orientation.signs 25 0x615221303210527321732130321097b475a321735371b49021303210b08475a340312130321043a7a3872173807370313210)) = box27689_14_gram51_run0 := by decide +kernel

private theorem box27689_14_gram51_run : box27689_14_gram49_right.bind (run row27689Orientation.signs 25 0x615221303210527321732130321097b475a321735371b49021303210b08475a340312130321043a7a3872173807370313210) = box27689_14_gram51_run0 :=
  box27689_14_gram51_run0_eq

private def box27689_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram51_run0 0 0 1 7 (-39591092521221) false).map Grid.toRows)
private def box27689_14_gram51_left : Option (Grid 12) := box27689_14_gram51_leftRows.map Grid.ofRows
private theorem box27689_14_gram51_left_eq : splitChild? row27689Orientation.signs box27689_14_gram51_run0 0 0 1 7 (-39591092521221) false = box27689_14_gram51_left := by decide +kernel

private def box27689_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram51_run0 0 0 1 7 (-39591092521221) true).map Grid.toRows)
private def box27689_14_gram51_right : Option (Grid 12) := box27689_14_gram51_rightRows.map Grid.ofRows
private theorem box27689_14_gram51_right_eq : splitChild? row27689Orientation.signs box27689_14_gram51_run0 0 0 1 7 (-39591092521221) true = box27689_14_gram51_right := by decide +kernel

private def box27689_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram51_left.bind (run row27689Orientation.signs 32 0x63b9917475a352739173217353713210648597b486b475a3b490648586b4b0848573537190314031b49096b784a7a0876485b0849574917475a3857391732173807386718571a47154715371437197317031))).map Grid.toRows)
private def box27689_14_gram52_run0 : Option (Grid 12) := box27689_14_gram52_run0Rows.map Grid.ofRows
private theorem box27689_14_gram52_run0_eq : (box27689_14_gram51_left.bind (run row27689Orientation.signs 32 0x63b9917475a352739173217353713210648597b486b475a3b490648586b4b0848573537190314031b49096b784a7a0876485b0849574917475a3857391732173807386718571a47154715371437197317031)) = box27689_14_gram52_run0 := by decide +kernel

private def box27689_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram52_run0.bind (run row27689Orientation.signs 9 0x63b9917475a3527391732173537132106485))).map Grid.toRows)
private def box27689_14_gram52_run32 : Option (Grid 12) := box27689_14_gram52_run32Rows.map Grid.ofRows
private theorem box27689_14_gram52_run32_eq : (box27689_14_gram52_run0.bind (run row27689Orientation.signs 9 0x63b9917475a3527391732173537132106485)) = box27689_14_gram52_run32 := by decide +kernel

private theorem box27689_14_gram52_run : box27689_14_gram51_left.bind (run row27689Orientation.signs 41 0x63b9917475a352739173217353713210648597b486b475a3b490648586b4b0848573537190314031b49096b784a7a0876485b0849574917475a3857391732173807386718571a47154715371437197317031) = box27689_14_gram52_run32 :=
  run_from_eq row27689Orientation.signs 32 9 0x63b9917475a352739173217353713210648597b486b475a3b490648586b4b0848573537190314031b49096b784a7a0876485b0849574917475a3857391732173807386718571a47154715371437197317031 box27689_14_gram52_run0_eq (box27689_14_gram52_run32_eq)

private def box27689_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram52_run32 0 0 3 7 (49274884728658) false).map Grid.toRows)
private def box27689_14_gram52_left : Option (Grid 12) := box27689_14_gram52_leftRows.map Grid.ofRows
private theorem box27689_14_gram52_left_eq : splitChild? row27689Orientation.signs box27689_14_gram52_run32 0 0 3 7 (49274884728658) false = box27689_14_gram52_left := by decide +kernel

private def box27689_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram52_run32 0 0 3 7 (49274884728658) true).map Grid.toRows)
private def box27689_14_gram52_right : Option (Grid 12) := box27689_14_gram52_rightRows.map Grid.ofRows
private theorem box27689_14_gram52_right_eq : splitChild? row27689Orientation.signs box27689_14_gram52_run32 0 0 3 7 (49274884728658) true = box27689_14_gram52_right := by decide +kernel

private def box27689_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram52_left.bind (run row27689Orientation.signs 32 0x7532537132a052b6b57675a3b573b273a2735273a0737632b781537132a063b9b387a387a087968575a3987395738573a273b1738173807363529571537197317031))).map Grid.toRows)
private def box27689_14_gram53_run0 : Option (Grid 12) := box27689_14_gram53_run0Rows.map Grid.ofRows
private theorem box27689_14_gram53_run0_eq : (box27689_14_gram52_left.bind (run row27689Orientation.signs 32 0x7532537132a052b6b57675a3b573b273a2735273a0737632b781537132a063b9b387a387a087968575a3987395738573a273b1738173807363529571537197317031)) = box27689_14_gram53_run0 := by decide +kernel

private def box27689_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram53_run0.bind (run row27689Orientation.signs 1 0x7532))).map Grid.toRows)
private def box27689_14_gram53_run32 : Option (Grid 12) := box27689_14_gram53_run32Rows.map Grid.ofRows
private theorem box27689_14_gram53_run32_eq : (box27689_14_gram53_run0.bind (run row27689Orientation.signs 1 0x7532)) = box27689_14_gram53_run32 := by decide +kernel

private theorem box27689_14_gram53_run : box27689_14_gram52_left.bind (run row27689Orientation.signs 33 0x7532537132a052b6b57675a3b573b273a2735273a0737632b781537132a063b9b387a387a087968575a3987395738573a273b1738173807363529571537197317031) = box27689_14_gram53_run32 :=
  run_from_eq row27689Orientation.signs 32 1 0x7532537132a052b6b57675a3b573b273a2735273a0737632b781537132a063b9b387a387a087968575a3987395738573a273b1738173807363529571537197317031 box27689_14_gram53_run0_eq (box27689_14_gram53_run32_eq)

def box27689_14_gram53 : Tree 12 := .close 33 0x7532537132a052b6b57675a3b573b273a2735273a0737632b781537132a063b9b387a387a087968575a3987395738573a273b1738173807363529571537197317031
private theorem box27689_14_gram53_checked : box27689_14_gram53.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram53_run (by decide +kernel)

private def box27689_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram52_right.bind (run row27689Orientation.signs 32 0xb765b562765276327532632132a063b952b69675617597b4957475a352a3b5739573b273a2732173a0737632537132a0b49063b9b387a387968586b4b084957475a3b08398738573a273a07380739853635295719731903170313210))).map Grid.toRows)
private def box27689_14_gram54_run0 : Option (Grid 12) := box27689_14_gram54_run0Rows.map Grid.ofRows
private theorem box27689_14_gram54_run0_eq : (box27689_14_gram52_right.bind (run row27689Orientation.signs 32 0xb765b562765276327532632132a063b952b69675617597b4957475a352a3b5739573b273a2732173a0737632537132a0b49063b9b387a387968586b4b084957475a3b08398738573a273a07380739853635295719731903170313210)) = box27689_14_gram54_run0 := by decide +kernel

private def box27689_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram54_run0.bind (run row27689Orientation.signs 14 0xb765b562765276327532632132a063b952b69675617597b4957475a3))).map Grid.toRows)
private def box27689_14_gram54_run32 : Option (Grid 12) := box27689_14_gram54_run32Rows.map Grid.ofRows
private theorem box27689_14_gram54_run32_eq : (box27689_14_gram54_run0.bind (run row27689Orientation.signs 14 0xb765b562765276327532632132a063b952b69675617597b4957475a3)) = box27689_14_gram54_run32 := by decide +kernel

private theorem box27689_14_gram54_run : box27689_14_gram52_right.bind (run row27689Orientation.signs 46 0xb765b562765276327532632132a063b952b69675617597b4957475a352a3b5739573b273a2732173a0737632537132a0b49063b9b387a387968586b4b084957475a3b08398738573a273a07380739853635295719731903170313210) = box27689_14_gram54_run32 :=
  run_from_eq row27689Orientation.signs 32 14 0xb765b562765276327532632132a063b952b69675617597b4957475a352a3b5739573b273a2732173a0737632537132a0b49063b9b387a387968586b4b084957475a3b08398738573a273a07380739853635295719731903170313210 box27689_14_gram54_run0_eq (box27689_14_gram54_run32_eq)

def box27689_14_gram54 : Tree 12 := .close 46 0xb765b562765276327532632132a063b952b69675617597b4957475a352a3b5739573b273a2732173a0737632537132a0b49063b9b387a387968586b4b084957475a3b08398738573a273a07380739853635295719731903170313210
private theorem box27689_14_gram54_checked : box27689_14_gram54.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram54_run (by decide +kernel)

def box27689_14_gram52 : Tree 12 := .split 41 0x63b9917475a352739173217353713210648597b486b475a3b490648586b4b0848573537190314031b49096b784a7a0876485b0849574917475a3857391732173807386718571a47154715371437197317031 3 7 (49274884728658) box27689_14_gram53 box27689_14_gram54
private theorem box27689_14_gram52_checked : box27689_14_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram52_run box27689_14_gram52_left_eq box27689_14_gram52_right_eq box27689_14_gram53_checked box27689_14_gram54_checked

private def box27689_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram51_right.bind (run row27689Orientation.signs 32 0xb765b56276527632753263212130321063b7b38752b66175b79475a3b573b27352732173b571b371537197317621213032106175b174917475a3b17391732173637153717621))).map Grid.toRows)
private def box27689_14_gram55_run0 : Option (Grid 12) := box27689_14_gram55_run0Rows.map Grid.ofRows
private theorem box27689_14_gram55_run0_eq : (box27689_14_gram51_right.bind (run row27689Orientation.signs 32 0xb765b56276527632753263212130321063b7b38752b66175b79475a3b573b27352732173b571b371537197317621213032106175b174917475a3b17391732173637153717621)) = box27689_14_gram55_run0 := by decide +kernel

private def box27689_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram55_run0.bind (run row27689Orientation.signs 3 0xb765b5627652))).map Grid.toRows)
private def box27689_14_gram55_run32 : Option (Grid 12) := box27689_14_gram55_run32Rows.map Grid.ofRows
private theorem box27689_14_gram55_run32_eq : (box27689_14_gram55_run0.bind (run row27689Orientation.signs 3 0xb765b5627652)) = box27689_14_gram55_run32 := by decide +kernel

private theorem box27689_14_gram55_run : box27689_14_gram51_right.bind (run row27689Orientation.signs 35 0xb765b56276527632753263212130321063b7b38752b66175b79475a3b573b27352732173b571b371537197317621213032106175b174917475a3b17391732173637153717621) = box27689_14_gram55_run32 :=
  run_from_eq row27689Orientation.signs 32 3 0xb765b56276527632753263212130321063b7b38752b66175b79475a3b573b27352732173b571b371537197317621213032106175b174917475a3b17391732173637153717621 box27689_14_gram55_run0_eq (box27689_14_gram55_run32_eq)

def box27689_14_gram55 : Tree 12 := .close 35 0xb765b56276527632753263212130321063b7b38752b66175b79475a3b573b27352732173b571b371537197317621213032106175b174917475a3b17391732173637153717621
private theorem box27689_14_gram55_checked : box27689_14_gram55.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram55_run (by decide +kernel)

def box27689_14_gram51 : Tree 12 := .split 25 0x615221303210527321732130321097b475a321735371b49021303210b08475a340312130321043a7a3872173807370313210 1 7 (-39591092521221) box27689_14_gram52 box27689_14_gram55
private theorem box27689_14_gram51_checked : box27689_14_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram51_run box27689_14_gram51_left_eq box27689_14_gram51_right_eq box27689_14_gram52_checked box27689_14_gram55_checked

def box27689_14_gram49 : Tree 12 := .split 27 0x217321303210217321303210917475a397b421735371b490213084a775a3a471537195414031327043a7a18775a3b0838073a4717031 3 7 (43755762762663) box27689_14_gram50 box27689_14_gram51
private theorem box27689_14_gram49_checked : box27689_14_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram49_run box27689_14_gram49_left_eq box27689_14_gram49_right_eq box27689_14_gram50_checked box27689_14_gram51_checked

def box27689_14_gram39 : Tree 12 := .split 8 0x43b9b490b387b084b083a17380737031 1 7 (-50403822783732) box27689_14_gram40 box27689_14_gram49
theorem box27689_14_gram39_checked : box27689_14_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram39_run box27689_14_gram39_left_eq box27689_14_gram39_right_eq box27689_14_gram40_checked box27689_14_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
