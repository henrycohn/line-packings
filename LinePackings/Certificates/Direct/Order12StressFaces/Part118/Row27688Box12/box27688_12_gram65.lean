module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds

/-! # Gram checks for row 27688 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram15_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_12_gram65_run0 : Option (Grid 12) := box27688_12_gram65_run0Rows.map Grid.ofRows
private theorem box27688_12_gram65_run0_eq : (box27688_12_gram15_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_12_gram65_run0 := by decide +kernel

private theorem box27688_12_gram65_run : box27688_12_gram15_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_12_gram65_run0 :=
  box27688_12_gram65_run0_eq

private def box27688_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram65_run0 0 0 3 7 (64450177252509) false).map Grid.toRows)
private def box27688_12_gram65_left : Option (Grid 12) := box27688_12_gram65_leftRows.map Grid.ofRows
private theorem box27688_12_gram65_left_eq : splitChild? row27688Orientation.signs box27688_12_gram65_run0 0 0 3 7 (64450177252509) false = box27688_12_gram65_left := by decide +kernel

private def box27688_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram65_run0 0 0 3 7 (64450177252509) true).map Grid.toRows)
private def box27688_12_gram65_right : Option (Grid 12) := box27688_12_gram65_rightRows.map Grid.ofRows
private theorem box27688_12_gram65_right_eq : splitChild? row27688Orientation.signs box27688_12_gram65_run0 0 0 3 7 (64450177252509) true = box27688_12_gram65_right := by decide +kernel

private theorem box27688_12_gram66_run : box27688_12_gram65_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram65_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram65_left

private def box27688_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram65_left 0 0 1 7 (-48724680901513) false).map Grid.toRows)
private def box27688_12_gram66_left : Option (Grid 12) := box27688_12_gram66_leftRows.map Grid.ofRows
private theorem box27688_12_gram66_left_eq : splitChild? row27688Orientation.signs box27688_12_gram65_left 0 0 1 7 (-48724680901513) false = box27688_12_gram66_left := by decide +kernel

private def box27688_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram65_left 0 0 1 7 (-48724680901513) true).map Grid.toRows)
private def box27688_12_gram66_right : Option (Grid 12) := box27688_12_gram66_rightRows.map Grid.ofRows
private theorem box27688_12_gram66_right_eq : splitChild? row27688Orientation.signs box27688_12_gram65_left 0 0 1 7 (-48724680901513) true = box27688_12_gram66_right := by decide +kernel

private theorem box27688_12_gram67_run : box27688_12_gram66_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram66_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram66_left

private def box27688_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram66_left 0 0 3 7 (45519169368483) false).map Grid.toRows)
private def box27688_12_gram67_left : Option (Grid 12) := box27688_12_gram67_leftRows.map Grid.ofRows
private theorem box27688_12_gram67_left_eq : splitChild? row27688Orientation.signs box27688_12_gram66_left 0 0 3 7 (45519169368483) false = box27688_12_gram67_left := by decide +kernel

private def box27688_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram66_left 0 0 3 7 (45519169368483) true).map Grid.toRows)
private def box27688_12_gram67_right : Option (Grid 12) := box27688_12_gram67_rightRows.map Grid.ofRows
private theorem box27688_12_gram67_right_eq : splitChild? row27688Orientation.signs box27688_12_gram66_left 0 0 3 7 (45519169368483) true = box27688_12_gram67_right := by decide +kernel

private def box27688_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram67_left.bind (run row27688Orientation.signs 8 0x7541548184a743a7a471a387a1878173))).map Grid.toRows)
private def box27688_12_gram68_run0 : Option (Grid 12) := box27688_12_gram68_run0Rows.map Grid.ofRows
private theorem box27688_12_gram68_run0_eq : (box27688_12_gram67_left.bind (run row27688Orientation.signs 8 0x7541548184a743a7a471a387a1878173)) = box27688_12_gram68_run0 := by decide +kernel

private theorem box27688_12_gram68_run : box27688_12_gram67_left.bind (run row27688Orientation.signs 8 0x7541548184a743a7a471a387a1878173) = box27688_12_gram68_run0 :=
  box27688_12_gram68_run0_eq

private def box27688_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram68_run0 0 0 1 7 (-59792940610040) false).map Grid.toRows)
private def box27688_12_gram68_left : Option (Grid 12) := box27688_12_gram68_leftRows.map Grid.ofRows
private theorem box27688_12_gram68_left_eq : splitChild? row27688Orientation.signs box27688_12_gram68_run0 0 0 1 7 (-59792940610040) false = box27688_12_gram68_left := by decide +kernel

private def box27688_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram68_run0 0 0 1 7 (-59792940610040) true).map Grid.toRows)
private def box27688_12_gram68_right : Option (Grid 12) := box27688_12_gram68_rightRows.map Grid.ofRows
private theorem box27688_12_gram68_right_eq : splitChild? row27688Orientation.signs box27688_12_gram68_run0 0 0 1 7 (-59792940610040) true = box27688_12_gram68_right := by decide +kernel

private def box27688_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram68_left.bind (run row27688Orientation.signs 12 0xa940a47153714031b0a7a187a087b5738073758143717031))).map Grid.toRows)
private def box27688_12_gram69_run0 : Option (Grid 12) := box27688_12_gram69_run0Rows.map Grid.ofRows
private theorem box27688_12_gram69_run0_eq : (box27688_12_gram68_left.bind (run row27688Orientation.signs 12 0xa940a47153714031b0a7a187a087b5738073758143717031)) = box27688_12_gram69_run0 := by decide +kernel

private theorem box27688_12_gram69_run : box27688_12_gram68_left.bind (run row27688Orientation.signs 12 0xa940a47153714031b0a7a187a087b5738073758143717031) = box27688_12_gram69_run0 :=
  box27688_12_gram69_run0_eq

private def box27688_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram69_run0 0 0 3 7 (36053665426470) false).map Grid.toRows)
private def box27688_12_gram69_left : Option (Grid 12) := box27688_12_gram69_leftRows.map Grid.ofRows
private theorem box27688_12_gram69_left_eq : splitChild? row27688Orientation.signs box27688_12_gram69_run0 0 0 3 7 (36053665426470) false = box27688_12_gram69_left := by decide +kernel

private def box27688_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram69_run0 0 0 3 7 (36053665426470) true).map Grid.toRows)
private def box27688_12_gram69_right : Option (Grid 12) := box27688_12_gram69_rightRows.map Grid.ofRows
private theorem box27688_12_gram69_right_eq : splitChild? row27688Orientation.signs box27688_12_gram69_run0 0 0 3 7 (36053665426470) true = box27688_12_gram69_right := by decide +kernel

private def box27688_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram69_left.bind (run row27688Orientation.signs 32 0xb394b173b073b371b490b394b173b073b490b394b073b371b490b173b39490a3b073b371b490a94090a3b173b073a471b371a940b1a590a3b173a173a0734031a387a087b1a5b573a37143717031))).map Grid.toRows)
private def box27688_12_gram70_run0 : Option (Grid 12) := box27688_12_gram70_run0Rows.map Grid.ofRows
private theorem box27688_12_gram70_run0_eq : (box27688_12_gram69_left.bind (run row27688Orientation.signs 32 0xb394b173b073b371b490b394b173b073b490b394b073b371b490b173b39490a3b073b371b490a94090a3b173b073a471b371a940b1a590a3b173a173a0734031a387a087b1a5b573a37143717031)) = box27688_12_gram70_run0 := by decide +kernel

private def box27688_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram70_run0.bind (run row27688Orientation.signs 7 0xb394b173b073b371b490b394b173))).map Grid.toRows)
private def box27688_12_gram70_run32 : Option (Grid 12) := box27688_12_gram70_run32Rows.map Grid.ofRows
private theorem box27688_12_gram70_run32_eq : (box27688_12_gram70_run0.bind (run row27688Orientation.signs 7 0xb394b173b073b371b490b394b173)) = box27688_12_gram70_run32 := by decide +kernel

private theorem box27688_12_gram70_run : box27688_12_gram69_left.bind (run row27688Orientation.signs 39 0xb394b173b073b371b490b394b173b073b490b394b073b371b490b173b39490a3b073b371b490a94090a3b173b073a471b371a940b1a590a3b173a173a0734031a387a087b1a5b573a37143717031) = box27688_12_gram70_run32 :=
  run_from_eq row27688Orientation.signs 32 7 0xb394b173b073b371b490b394b173b073b490b394b073b371b490b173b39490a3b073b371b490a94090a3b173b073a471b371a940b1a590a3b173a173a0734031a387a087b1a5b573a37143717031 box27688_12_gram70_run0_eq (box27688_12_gram70_run32_eq)

private def box27688_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram70_run32 0 0 1 7 (-65327070464304) false).map Grid.toRows)
private def box27688_12_gram70_left : Option (Grid 12) := box27688_12_gram70_leftRows.map Grid.ofRows
private theorem box27688_12_gram70_left_eq : splitChild? row27688Orientation.signs box27688_12_gram70_run32 0 0 1 7 (-65327070464304) false = box27688_12_gram70_left := by decide +kernel

private def box27688_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram70_run32 0 0 1 7 (-65327070464304) true).map Grid.toRows)
private def box27688_12_gram70_right : Option (Grid 12) := box27688_12_gram70_rightRows.map Grid.ofRows
private theorem box27688_12_gram70_right_eq : splitChild? row27688Orientation.signs box27688_12_gram70_run32 0 0 1 7 (-65327070464304) true = box27688_12_gram70_right := by decide +kernel

private def box27688_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram70_left.bind (run row27688Orientation.signs 32 0xa25152b621a5a175b573b2737532b3715371a28752b6b1a5b394b194b573b27382735273217375a1b3715371b49082703270a187b1a5b394b19475a3a1738173b073807391439043b371a371537143717031b490))).map Grid.toRows)
private def box27688_12_gram71_run0 : Option (Grid 12) := box27688_12_gram71_run0Rows.map Grid.ofRows
private theorem box27688_12_gram71_run0_eq : (box27688_12_gram70_left.bind (run row27688Orientation.signs 32 0xa25152b621a5a175b573b2737532b3715371a28752b6b1a5b394b194b573b27382735273217375a1b3715371b49082703270a187b1a5b394b19475a3a1738173b073807391439043b371a371537143717031b490)) = box27688_12_gram71_run0 := by decide +kernel

private def box27688_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram71_run0.bind (run row27688Orientation.signs 10 0xa25152b621a5a175b573b2737532b3715371a287))).map Grid.toRows)
private def box27688_12_gram71_run32 : Option (Grid 12) := box27688_12_gram71_run32Rows.map Grid.ofRows
private theorem box27688_12_gram71_run32_eq : (box27688_12_gram71_run0.bind (run row27688Orientation.signs 10 0xa25152b621a5a175b573b2737532b3715371a287)) = box27688_12_gram71_run32 := by decide +kernel

private theorem box27688_12_gram71_run : box27688_12_gram70_left.bind (run row27688Orientation.signs 42 0xa25152b621a5a175b573b2737532b3715371a28752b6b1a5b394b194b573b27382735273217375a1b3715371b49082703270a187b1a5b394b19475a3a1738173b073807391439043b371a371537143717031b490) = box27688_12_gram71_run32 :=
  run_from_eq row27688Orientation.signs 32 10 0xa25152b621a5a175b573b2737532b3715371a28752b6b1a5b394b194b573b27382735273217375a1b3715371b49082703270a187b1a5b394b19475a3a1738173b073807391439043b371a371537143717031b490 box27688_12_gram71_run0_eq (box27688_12_gram71_run32_eq)

def box27688_12_gram71 : Tree 12 := .close 42 0xa25152b621a5a175b573b2737532b3715371a28752b6b1a5b394b194b573b27382735273217375a1b3715371b49082703270a187b1a5b394b19475a3a1738173b073807391439043b371a371537143717031b490
private theorem box27688_12_gram71_checked : box27688_12_gram71.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram71_run (by decide +kernel)

private def box27688_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram70_right.bind (run row27688Orientation.signs 21 0xa17575a375325371321052b6b573b2735273217375a1b371a37153713270b1a7a187b39443717031b490))).map Grid.toRows)
private def box27688_12_gram72_run0 : Option (Grid 12) := box27688_12_gram72_run0Rows.map Grid.ofRows
private theorem box27688_12_gram72_run0_eq : (box27688_12_gram70_right.bind (run row27688Orientation.signs 21 0xa17575a375325371321052b6b573b2735273217375a1b371a37153713270b1a7a187b39443717031b490)) = box27688_12_gram72_run0 := by decide +kernel

private theorem box27688_12_gram72_run : box27688_12_gram70_right.bind (run row27688Orientation.signs 21 0xa17575a375325371321052b6b573b2735273217375a1b371a37153713270b1a7a187b39443717031b490) = box27688_12_gram72_run0 :=
  box27688_12_gram72_run0_eq

def box27688_12_gram72 : Tree 12 := .close 21 0xa17575a375325371321052b6b573b2735273217375a1b371a37153713270b1a7a187b39443717031b490
private theorem box27688_12_gram72_checked : box27688_12_gram72.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram72_run (by decide +kernel)

def box27688_12_gram70 : Tree 12 := .split 39 0xb394b173b073b371b490b394b173b073b490b394b073b371b490b173b39490a3b073b371b490a94090a3b173b073a471b371a940b1a590a3b173a173a0734031a387a087b1a5b573a37143717031 1 7 (-65327070464304) box27688_12_gram71 box27688_12_gram72
private theorem box27688_12_gram70_checked : box27688_12_gram70.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram70_run box27688_12_gram70_left_eq box27688_12_gram70_right_eq box27688_12_gram71_checked box27688_12_gram72_checked

private def box27688_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram69_right.bind (run row27688Orientation.signs 32 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b562753296715371705197313270a9409140b3a952b6b375b26575a390a3b573b2735273a073507376b2615275325371705150415031a940b3a952b6b375b26575a390a3b573b2735273a4715471b3715371a940b3a9b17597a375a390a3b573b173a1732173a073a471b37140313270a940b3a9a387a187a087b1a581738073914343717031))).map Grid.toRows)
private def box27688_12_gram73_run0 : Option (Grid 12) := box27688_12_gram73_run0Rows.map Grid.ofRows
private theorem box27688_12_gram73_run0_eq : (box27688_12_gram69_right.bind (run row27688Orientation.signs 32 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b562753296715371705197313270a9409140b3a952b6b375b26575a390a3b573b2735273a073507376b2615275325371705150415031a940b3a952b6b375b26575a390a3b573b2735273a4715471b3715371a940b3a9b17597a375a390a3b573b173a1732173a073a471b37140313270a940b3a9a387a187a087b1a581738073914343717031)) = box27688_12_gram73_run0 := by decide +kernel

private def box27688_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram73_run0.bind (run row27688Orientation.signs 32 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b562753296715371705197313270a9409140b3a952b6b375b26575a390a3b573b2735273a073507376b2615275325371705150415031a940b3a952b6b375b26575a390a3b573))).map Grid.toRows)
private def box27688_12_gram73_run32 : Option (Grid 12) := box27688_12_gram73_run32Rows.map Grid.ofRows
private theorem box27688_12_gram73_run32_eq : (box27688_12_gram73_run0.bind (run row27688Orientation.signs 32 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b562753296715371705197313270a9409140b3a952b6b375b26575a390a3b573b2735273a073507376b2615275325371705150415031a940b3a952b6b375b26575a390a3b573)) = box27688_12_gram73_run32 := by decide +kernel

private def box27688_12_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram73_run32.bind (run row27688Orientation.signs 32 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b56275329671))).map Grid.toRows)
private def box27688_12_gram73_run64 : Option (Grid 12) := box27688_12_gram73_run64Rows.map Grid.ofRows
private theorem box27688_12_gram73_run64_eq : (box27688_12_gram73_run32.bind (run row27688Orientation.signs 32 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b56275329671)) = box27688_12_gram73_run64 := by decide +kernel

private def box27688_12_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram73_run64.bind (run row27688Orientation.signs 5 0x76535372765273527632))).map Grid.toRows)
private def box27688_12_gram73_run96 : Option (Grid 12) := box27688_12_gram73_run96Rows.map Grid.ofRows
private theorem box27688_12_gram73_run96_eq : (box27688_12_gram73_run64.bind (run row27688Orientation.signs 5 0x76535372765273527632)) = box27688_12_gram73_run96 := by decide +kernel

private theorem box27688_12_gram73_run : box27688_12_gram69_right.bind (run row27688Orientation.signs 101 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b562753296715371705197313270a9409140b3a952b6b375b26575a390a3b573b2735273a073507376b2615275325371705150415031a940b3a952b6b375b26575a390a3b573b2735273a4715471b3715371a940b3a9b17597a375a390a3b573b173a1732173a073a471b37140313270a940b3a9a387a187a087b1a581738073914343717031) = box27688_12_gram73_run96 :=
  run_from_eq row27688Orientation.signs 32 69 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b562753296715371705197313270a9409140b3a952b6b375b26575a390a3b573b2735273a073507376b2615275325371705150415031a940b3a952b6b375b26575a390a3b573b2735273a4715471b3715371a940b3a9b17597a375a390a3b573b173a1732173a073a471b37140313270a940b3a9a387a187a087b1a581738073914343717031 box27688_12_gram73_run0_eq (run_from_eq row27688Orientation.signs 32 37 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b562753296715371705197313270a9409140b3a952b6b375b26575a390a3b573b2735273a073507376b2615275325371705150415031a940b3a952b6b375b26575a390a3b573 box27688_12_gram73_run32_eq (run_from_eq row27688Orientation.signs 32 5 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b56275329671 box27688_12_gram73_run64_eq (box27688_12_gram73_run96_eq)))

def box27688_12_gram73 : Tree 12 := .close 101 0x765353727652735276327532537163b9b3a952b696a375a3b573b2735273a653b562635275325371a9b0327063b9b3a952b6b375b26575a3b573b2735273b073a073b072b562753296715371705197313270a9409140b3a952b6b375b26575a390a3b573b2735273a073507376b2615275325371705150415031a940b3a952b6b375b26575a390a3b573b2735273a4715471b3715371a940b3a9b17597a375a390a3b573b173a1732173a073a471b37140313270a940b3a9a387a187a087b1a581738073914343717031
private theorem box27688_12_gram73_checked : box27688_12_gram73.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram73_run (by decide +kernel)

def box27688_12_gram69 : Tree 12 := .split 12 0xa940a47153714031b0a7a187a087b5738073758143717031 3 7 (36053665426470) box27688_12_gram70 box27688_12_gram73
private theorem box27688_12_gram69_checked : box27688_12_gram69.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram69_run box27688_12_gram69_left_eq box27688_12_gram69_right_eq box27688_12_gram70_checked box27688_12_gram73_checked

private def box27688_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram68_right.bind (run row27688Orientation.signs 31 0x217321303210217321303210217321303210a940213032104031b1752173b571a47153714371327043a7b1a7a187a087b174817380737581a37175417031))).map Grid.toRows)
private def box27688_12_gram74_run0 : Option (Grid 12) := box27688_12_gram74_run0Rows.map Grid.ofRows
private theorem box27688_12_gram74_run0_eq : (box27688_12_gram68_right.bind (run row27688Orientation.signs 31 0x217321303210217321303210217321303210a940213032104031b1752173b571a47153714371327043a7b1a7a187a087b174817380737581a37175417031)) = box27688_12_gram74_run0 := by decide +kernel

private theorem box27688_12_gram74_run : box27688_12_gram68_right.bind (run row27688Orientation.signs 31 0x217321303210217321303210217321303210a940213032104031b1752173b571a47153714371327043a7b1a7a187a087b174817380737581a37175417031) = box27688_12_gram74_run0 :=
  box27688_12_gram74_run0_eq

private def box27688_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram74_run0 0 0 3 7 (36053665426470) false).map Grid.toRows)
private def box27688_12_gram74_left : Option (Grid 12) := box27688_12_gram74_leftRows.map Grid.ofRows
private theorem box27688_12_gram74_left_eq : splitChild? row27688Orientation.signs box27688_12_gram74_run0 0 0 3 7 (36053665426470) false = box27688_12_gram74_left := by decide +kernel

private def box27688_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram74_run0 0 0 3 7 (36053665426470) true).map Grid.toRows)
private def box27688_12_gram74_right : Option (Grid 12) := box27688_12_gram74_rightRows.map Grid.ofRows
private theorem box27688_12_gram74_right_eq : splitChild? row27688Orientation.signs box27688_12_gram74_run0 0 0 3 7 (36053665426470) true = box27688_12_gram74_right := by decide +kernel

private def box27688_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram74_left.bind (run row27688Orientation.signs 32 0xa152a28752b6b573b273827352732173b37153713210b3a9b1a575a32173a371537121808270a9403210a187a08775a390a371837083827381732173a0738073a37153717031))).map Grid.toRows)
private def box27688_12_gram75_run0 : Option (Grid 12) := box27688_12_gram75_run0Rows.map Grid.ofRows
private theorem box27688_12_gram75_run0_eq : (box27688_12_gram74_left.bind (run row27688Orientation.signs 32 0xa152a28752b6b573b273827352732173b37153713210b3a9b1a575a32173a371537121808270a9403210a187a08775a390a371837083827381732173a0738073a37153717031)) = box27688_12_gram75_run0 := by decide +kernel

private def box27688_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram75_run0.bind (run row27688Orientation.signs 3 0xa152a28752b6))).map Grid.toRows)
private def box27688_12_gram75_run32 : Option (Grid 12) := box27688_12_gram75_run32Rows.map Grid.ofRows
private theorem box27688_12_gram75_run32_eq : (box27688_12_gram75_run0.bind (run row27688Orientation.signs 3 0xa152a28752b6)) = box27688_12_gram75_run32 := by decide +kernel

private theorem box27688_12_gram75_run : box27688_12_gram74_left.bind (run row27688Orientation.signs 35 0xa152a28752b6b573b273827352732173b37153713210b3a9b1a575a32173a371537121808270a9403210a187a08775a390a371837083827381732173a0738073a37153717031) = box27688_12_gram75_run32 :=
  run_from_eq row27688Orientation.signs 32 3 0xa152a28752b6b573b273827352732173b37153713210b3a9b1a575a32173a371537121808270a9403210a187a08775a390a371837083827381732173a0738073a37153717031 box27688_12_gram75_run0_eq (box27688_12_gram75_run32_eq)

def box27688_12_gram75 : Tree 12 := .close 35 0xa152a28752b6b573b273827352732173b37153713210b3a9b1a575a32173a371537121808270a9403210a187a08775a390a371837083827381732173a0738073a37153717031
private theorem box27688_12_gram75_checked : box27688_12_gram75.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram75_run (by decide +kernel)

private def box27688_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram74_right.bind (run row27688Orientation.signs 13 0xa15252b652a3b573b273a27321733210b3a9a3872173b3713210))).map Grid.toRows)
private def box27688_12_gram76_run0 : Option (Grid 12) := box27688_12_gram76_run0Rows.map Grid.ofRows
private theorem box27688_12_gram76_run0_eq : (box27688_12_gram74_right.bind (run row27688Orientation.signs 13 0xa15252b652a3b573b273a27321733210b3a9a3872173b3713210)) = box27688_12_gram76_run0 := by decide +kernel

private theorem box27688_12_gram76_run : box27688_12_gram74_right.bind (run row27688Orientation.signs 13 0xa15252b652a3b573b273a27321733210b3a9a3872173b3713210) = box27688_12_gram76_run0 :=
  box27688_12_gram76_run0_eq

def box27688_12_gram76 : Tree 12 := .close 13 0xa15252b652a3b573b273a27321733210b3a9a3872173b3713210
private theorem box27688_12_gram76_checked : box27688_12_gram76.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram76_run (by decide +kernel)

def box27688_12_gram74 : Tree 12 := .split 31 0x217321303210217321303210217321303210a940213032104031b1752173b571a47153714371327043a7b1a7a187a087b174817380737581a37175417031 3 7 (36053665426470) box27688_12_gram75 box27688_12_gram76
private theorem box27688_12_gram74_checked : box27688_12_gram74.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram74_run box27688_12_gram74_left_eq box27688_12_gram74_right_eq box27688_12_gram75_checked box27688_12_gram76_checked

def box27688_12_gram68 : Tree 12 := .split 8 0x7541548184a743a7a471a387a1878173 1 7 (-59792940610040) box27688_12_gram69 box27688_12_gram74
private theorem box27688_12_gram68_checked : box27688_12_gram68.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram68_run box27688_12_gram68_left_eq box27688_12_gram68_right_eq box27688_12_gram69_checked box27688_12_gram74_checked

private def box27688_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram67_right.bind (run row27688Orientation.signs 7 0x43a775a3a471a173a387a0877031))).map Grid.toRows)
private def box27688_12_gram77_run0 : Option (Grid 12) := box27688_12_gram77_run0Rows.map Grid.ofRows
private theorem box27688_12_gram77_run0_eq : (box27688_12_gram67_right.bind (run row27688Orientation.signs 7 0x43a775a3a471a173a387a0877031)) = box27688_12_gram77_run0 := by decide +kernel

private theorem box27688_12_gram77_run : box27688_12_gram67_right.bind (run row27688Orientation.signs 7 0x43a775a3a471a173a387a0877031) = box27688_12_gram77_run0 :=
  box27688_12_gram77_run0_eq

private def box27688_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram77_run0 0 0 1 7 (-59792940610040) false).map Grid.toRows)
private def box27688_12_gram77_left : Option (Grid 12) := box27688_12_gram77_leftRows.map Grid.ofRows
private theorem box27688_12_gram77_left_eq : splitChild? row27688Orientation.signs box27688_12_gram77_run0 0 0 1 7 (-59792940610040) false = box27688_12_gram77_left := by decide +kernel

private def box27688_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram77_run0 0 0 1 7 (-59792940610040) true).map Grid.toRows)
private def box27688_12_gram77_right : Option (Grid 12) := box27688_12_gram77_rightRows.map Grid.ofRows
private theorem box27688_12_gram77_right_eq : splitChild? row27688Orientation.signs box27688_12_gram77_run0 0 0 1 7 (-59792940610040) true = box27688_12_gram77_right := by decide +kernel

private def box27688_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram77_left.bind (run row27688Orientation.signs 5 0xa940a073a4714031a187))).map Grid.toRows)
private def box27688_12_gram78_run0 : Option (Grid 12) := box27688_12_gram78_run0Rows.map Grid.ofRows
private theorem box27688_12_gram78_run0_eq : (box27688_12_gram77_left.bind (run row27688Orientation.signs 5 0xa940a073a4714031a187)) = box27688_12_gram78_run0 := by decide +kernel

private theorem box27688_12_gram78_run : box27688_12_gram77_left.bind (run row27688Orientation.signs 5 0xa940a073a4714031a187) = box27688_12_gram78_run0 :=
  box27688_12_gram78_run0_eq

private def box27688_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram78_run0 0 0 3 7 (54984673310496) false).map Grid.toRows)
private def box27688_12_gram78_left : Option (Grid 12) := box27688_12_gram78_leftRows.map Grid.ofRows
private theorem box27688_12_gram78_left_eq : splitChild? row27688Orientation.signs box27688_12_gram78_run0 0 0 3 7 (54984673310496) false = box27688_12_gram78_left := by decide +kernel

private def box27688_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram78_run0 0 0 3 7 (54984673310496) true).map Grid.toRows)
private def box27688_12_gram78_right : Option (Grid 12) := box27688_12_gram78_rightRows.map Grid.ofRows
private theorem box27688_12_gram78_right_eq : splitChild? row27688Orientation.signs box27688_12_gram78_run0 0 0 3 7 (54984673310496) true = box27688_12_gram78_right := by decide +kernel

private def box27688_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram78_left.bind (run row27688Orientation.signs 15 0x753252b675a3b573b273527353713270b3a9a387b37575a3b57353717031))).map Grid.toRows)
private def box27688_12_gram79_run0 : Option (Grid 12) := box27688_12_gram79_run0Rows.map Grid.ofRows
private theorem box27688_12_gram79_run0_eq : (box27688_12_gram78_left.bind (run row27688Orientation.signs 15 0x753252b675a3b573b273527353713270b3a9a387b37575a3b57353717031)) = box27688_12_gram79_run0 := by decide +kernel

private theorem box27688_12_gram79_run : box27688_12_gram78_left.bind (run row27688Orientation.signs 15 0x753252b675a3b573b273527353713270b3a9a387b37575a3b57353717031) = box27688_12_gram79_run0 :=
  box27688_12_gram79_run0_eq

def box27688_12_gram79 : Tree 12 := .close 15 0x753252b675a3b573b273527353713270b3a9a387b37575a3b57353717031
private theorem box27688_12_gram79_checked : box27688_12_gram79.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram79_run (by decide +kernel)

private def box27688_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram78_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a387b3757031))).map Grid.toRows)
private def box27688_12_gram80_run0 : Option (Grid 12) := box27688_12_gram80_run0Rows.map Grid.ofRows
private theorem box27688_12_gram80_run0_eq : (box27688_12_gram78_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a387b3757031)) = box27688_12_gram80_run0 := by decide +kernel

private theorem box27688_12_gram80_run : box27688_12_gram78_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a387b3757031) = box27688_12_gram80_run0 :=
  box27688_12_gram80_run0_eq

def box27688_12_gram80 : Tree 12 := .close 10 0x52b652a3b573b273a2733270b3a7a387b3757031
private theorem box27688_12_gram80_checked : box27688_12_gram80.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram80_run (by decide +kernel)

def box27688_12_gram78 : Tree 12 := .split 5 0xa940a073a4714031a187 3 7 (54984673310496) box27688_12_gram79 box27688_12_gram80
private theorem box27688_12_gram78_checked : box27688_12_gram78.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram77_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram78_run box27688_12_gram78_left_eq box27688_12_gram78_right_eq box27688_12_gram79_checked box27688_12_gram80_checked

private def box27688_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram77_right.bind (run row27688Orientation.signs 32 0xb3a9b175b173b571b371a940b3a990a3b173a940b3a990a3a073b371705150415471a940b17575a3a47153714031a187817575a3b573b173a073537143717031))).map Grid.toRows)
private def box27688_12_gram81_run0 : Option (Grid 12) := box27688_12_gram81_run0Rows.map Grid.ofRows
private theorem box27688_12_gram81_run0_eq : (box27688_12_gram77_right.bind (run row27688Orientation.signs 32 0xb3a9b175b173b571b371a940b3a990a3b173a940b3a990a3a073b371705150415471a940b17575a3a47153714031a187817575a3b573b173a073537143717031)) = box27688_12_gram81_run0 := by decide +kernel

private theorem box27688_12_gram81_run : box27688_12_gram77_right.bind (run row27688Orientation.signs 32 0xb3a9b175b173b571b371a940b3a990a3b173a940b3a990a3a073b371705150415471a940b17575a3a47153714031a187817575a3b573b173a073537143717031) = box27688_12_gram81_run0 :=
  box27688_12_gram81_run0_eq

private def box27688_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram81_run0 0 0 3 7 (54984673310496) false).map Grid.toRows)
private def box27688_12_gram81_left : Option (Grid 12) := box27688_12_gram81_leftRows.map Grid.ofRows
private theorem box27688_12_gram81_left_eq : splitChild? row27688Orientation.signs box27688_12_gram81_run0 0 0 3 7 (54984673310496) false = box27688_12_gram81_left := by decide +kernel

private def box27688_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram81_run0 0 0 3 7 (54984673310496) true).map Grid.toRows)
private def box27688_12_gram81_right : Option (Grid 12) := box27688_12_gram81_rightRows.map Grid.ofRows
private theorem box27688_12_gram81_right_eq : splitChild? row27688Orientation.signs box27688_12_gram81_run0 0 0 3 7 (54984673310496) true = box27688_12_gram81_right := by decide +kernel

private def box27688_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram81_left.bind (run row27688Orientation.signs 12 0x73525371327052b675a3b573b2735273b371537170313270))).map Grid.toRows)
private def box27688_12_gram82_run0 : Option (Grid 12) := box27688_12_gram82_run0Rows.map Grid.ofRows
private theorem box27688_12_gram82_run0_eq : (box27688_12_gram81_left.bind (run row27688Orientation.signs 12 0x73525371327052b675a3b573b2735273b371537170313270)) = box27688_12_gram82_run0 := by decide +kernel

private theorem box27688_12_gram82_run : box27688_12_gram81_left.bind (run row27688Orientation.signs 12 0x73525371327052b675a3b573b2735273b371537170313270) = box27688_12_gram82_run0 :=
  box27688_12_gram82_run0_eq

def box27688_12_gram82 : Tree 12 := .close 12 0x73525371327052b675a3b573b2735273b371537170313270
private theorem box27688_12_gram82_checked : box27688_12_gram82.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram81_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram82_run (by decide +kernel)

private def box27688_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram81_right.bind (run row27688Orientation.signs 14 0xa273a25353a2a3523270a38752b6b573b273a2735273b37170313270))).map Grid.toRows)
private def box27688_12_gram83_run0 : Option (Grid 12) := box27688_12_gram83_run0Rows.map Grid.ofRows
private theorem box27688_12_gram83_run0_eq : (box27688_12_gram81_right.bind (run row27688Orientation.signs 14 0xa273a25353a2a3523270a38752b6b573b273a2735273b37170313270)) = box27688_12_gram83_run0 := by decide +kernel

private theorem box27688_12_gram83_run : box27688_12_gram81_right.bind (run row27688Orientation.signs 14 0xa273a25353a2a3523270a38752b6b573b273a2735273b37170313270) = box27688_12_gram83_run0 :=
  box27688_12_gram83_run0_eq

def box27688_12_gram83 : Tree 12 := .close 14 0xa273a25353a2a3523270a38752b6b573b273a2735273b37170313270
private theorem box27688_12_gram83_checked : box27688_12_gram83.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram83_run (by decide +kernel)

def box27688_12_gram81 : Tree 12 := .split 32 0xb3a9b175b173b571b371a940b3a990a3b173a940b3a990a3a073b371705150415471a940b17575a3a47153714031a187817575a3b573b173a073537143717031 3 7 (54984673310496) box27688_12_gram82 box27688_12_gram83
private theorem box27688_12_gram81_checked : box27688_12_gram81.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram77_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram81_run box27688_12_gram81_left_eq box27688_12_gram81_right_eq box27688_12_gram82_checked box27688_12_gram83_checked

def box27688_12_gram77 : Tree 12 := .split 7 0x43a775a3a471a173a387a0877031 1 7 (-59792940610040) box27688_12_gram78 box27688_12_gram81
private theorem box27688_12_gram77_checked : box27688_12_gram77.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram77_run box27688_12_gram77_left_eq box27688_12_gram77_right_eq box27688_12_gram78_checked box27688_12_gram81_checked

def box27688_12_gram67 : Tree 12 := .split 0 0x0 3 7 (45519169368483) box27688_12_gram68 box27688_12_gram77
private theorem box27688_12_gram67_checked : box27688_12_gram67.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram67_run box27688_12_gram67_left_eq box27688_12_gram67_right_eq box27688_12_gram68_checked box27688_12_gram77_checked

private def box27688_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram66_right.bind (run row27688Orientation.signs 32 0xa08721737032213032102173213032102173213032102173213032102173213032102173213032109174213052b697b42173a073b571b471a471a371537180313270b1a7a187a6758675a1758175b1748073758175417031))).map Grid.toRows)
private def box27688_12_gram84_run0 : Option (Grid 12) := box27688_12_gram84_run0Rows.map Grid.ofRows
private theorem box27688_12_gram84_run0_eq : (box27688_12_gram66_right.bind (run row27688Orientation.signs 32 0xa08721737032213032102173213032102173213032102173213032102173213032102173213032109174213052b697b42173a073b571b471a471a371537180313270b1a7a187a6758675a1758175b1748073758175417031)) = box27688_12_gram84_run0 := by decide +kernel

private def box27688_12_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram84_run0.bind (run row27688Orientation.signs 12 0xa08721737032213032102173213032102173213032102173))).map Grid.toRows)
private def box27688_12_gram84_run32 : Option (Grid 12) := box27688_12_gram84_run32Rows.map Grid.ofRows
private theorem box27688_12_gram84_run32_eq : (box27688_12_gram84_run0.bind (run row27688Orientation.signs 12 0xa08721737032213032102173213032102173213032102173)) = box27688_12_gram84_run32 := by decide +kernel

private theorem box27688_12_gram84_run : box27688_12_gram66_right.bind (run row27688Orientation.signs 44 0xa08721737032213032102173213032102173213032102173213032102173213032102173213032109174213052b697b42173a073b571b471a471a371537180313270b1a7a187a6758675a1758175b1748073758175417031) = box27688_12_gram84_run32 :=
  run_from_eq row27688Orientation.signs 32 12 0xa08721737032213032102173213032102173213032102173213032102173213032102173213032109174213052b697b42173a073b571b471a471a371537180313270b1a7a187a6758675a1758175b1748073758175417031 box27688_12_gram84_run0_eq (box27688_12_gram84_run32_eq)

private def box27688_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram84_run32 0 0 3 7 (45519169368483) false).map Grid.toRows)
private def box27688_12_gram84_left : Option (Grid 12) := box27688_12_gram84_leftRows.map Grid.ofRows
private theorem box27688_12_gram84_left_eq : splitChild? row27688Orientation.signs box27688_12_gram84_run32 0 0 3 7 (45519169368483) false = box27688_12_gram84_left := by decide +kernel

private def box27688_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram84_run32 0 0 3 7 (45519169368483) true).map Grid.toRows)
private def box27688_12_gram84_right : Option (Grid 12) := box27688_12_gram84_rightRows.map Grid.ofRows
private theorem box27688_12_gram84_right_eq : splitChild? row27688Orientation.signs box27688_12_gram84_run32 0 0 3 7 (45519169368483) true = box27688_12_gram84_right := by decide +kernel

private def box27688_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram84_left.bind (run row27688Orientation.signs 32 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a18752b696857194a974957495a39873b273527391732173862121303210618597b4a974957421735481b871a471827186212130321096b7b4a784a761a5a17381732173a65386726352b5718571a4715471b371a3715371827198319731a490213063203210b1a7a387a187a0877194827352739173817321738073607253717031))).map Grid.toRows)
private def box27688_12_gram85_run0 : Option (Grid 12) := box27688_12_gram85_run0Rows.map Grid.ofRows
private theorem box27688_12_gram85_run0_eq : (box27688_12_gram84_left.bind (run row27688Orientation.signs 32 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a18752b696857194a974957495a39873b273527391732173862121303210618597b4a974957421735481b871a471827186212130321096b7b4a784a761a5a17381732173a65386726352b5718571a4715471b371a3715371827198319731a490213063203210b1a7a387a187a0877194827352739173817321738073607253717031)) = box27688_12_gram85_run0 := by decide +kernel

private def box27688_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram85_run0.bind (run row27688Orientation.signs 32 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a18752b696857194a974957495a39873b273527391732173862121303210618597b4a974957421735481b871a471827186212130321096b7b4a784a761a5a1738173))).map Grid.toRows)
private def box27688_12_gram85_run32 : Option (Grid 12) := box27688_12_gram85_run32Rows.map Grid.ofRows
private theorem box27688_12_gram85_run32_eq : (box27688_12_gram85_run0.bind (run row27688Orientation.signs 32 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a18752b696857194a974957495a39873b273527391732173862121303210618597b4a974957421735481b871a471827186212130321096b7b4a784a761a5a1738173)) = box27688_12_gram85_run32 := by decide +kernel

private def box27688_12_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram85_run32.bind (run row27688Orientation.signs 32 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a187))).map Grid.toRows)
private def box27688_12_gram85_run64 : Option (Grid 12) := box27688_12_gram85_run64Rows.map Grid.ofRows
private theorem box27688_12_gram85_run64_eq : (box27688_12_gram85_run32.bind (run row27688Orientation.signs 32 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a187)) = box27688_12_gram85_run64 := by decide +kernel

private def box27688_12_gram85_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram85_run64.bind (run row27688Orientation.signs 10 0x85bab5a8b576b8a5763275818571321085ba63b9))).map Grid.toRows)
private def box27688_12_gram85_run96 : Option (Grid 12) := box27688_12_gram85_run96Rows.map Grid.ofRows
private theorem box27688_12_gram85_run96_eq : (box27688_12_gram85_run64.bind (run row27688Orientation.signs 10 0x85bab5a8b576b8a5763275818571321085ba63b9)) = box27688_12_gram85_run96 := by decide +kernel

private theorem box27688_12_gram85_run : box27688_12_gram84_left.bind (run row27688Orientation.signs 106 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a18752b696857194a974957495a39873b273527391732173862121303210618597b4a974957421735481b871a471827186212130321096b7b4a784a761a5a17381732173a65386726352b5718571a4715471b371a3715371827198319731a490213063203210b1a7a387a187a0877194827352739173817321738073607253717031) = box27688_12_gram85_run96 :=
  run_from_eq row27688Orientation.signs 32 74 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a18752b696857194a974957495a39873b273527391732173862121303210618597b4a974957421735481b871a471827186212130321096b7b4a784a761a5a17381732173a65386726352b5718571a4715471b371a3715371827198319731a490213063203210b1a7a387a187a0877194827352739173817321738073607253717031 box27688_12_gram85_run0_eq (run_from_eq row27688Orientation.signs 32 42 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a18752b696857194a974957495a39873b273527391732173862121303210618597b4a974957421735481b871a471827186212130321096b7b4a784a761a5a1738173 box27688_12_gram85_run32_eq (run_from_eq row27688Orientation.signs 32 10 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a187 box27688_12_gram85_run64_eq (box27688_12_gram85_run96_eq)))

def box27688_12_gram85 : Tree 12 := .close 106 0x85bab5a8b576b8a5763275818571321085ba63b996a3a6732173a653b56263527632753253712130321063b952b6b265a97496a3b27352732173a65363527532b571a471b371a37153712130321063b9b1a7a18752b696857194a974957495a39873b273527391732173862121303210618597b4a974957421735481b871a471827186212130321096b7b4a784a761a5a17381732173a65386726352b5718571a4715471b371a3715371827198319731a490213063203210b1a7a387a187a0877194827352739173817321738073607253717031
private theorem box27688_12_gram85_checked : box27688_12_gram85.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram85_run (by decide +kernel)

private def box27688_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram84_right.bind (run row27688Orientation.signs 32 0x327575a35372a35273525371321052b675a3b273a273527321737532b571b371537121303210b3a952b675a3b573b273b1732173a94021303210b3a9a387a08752732173a073b3717031a94021303210))).map Grid.toRows)
private def box27688_12_gram86_run0 : Option (Grid 12) := box27688_12_gram86_run0Rows.map Grid.ofRows
private theorem box27688_12_gram86_run0_eq : (box27688_12_gram84_right.bind (run row27688Orientation.signs 32 0x327575a35372a35273525371321052b675a3b273a273527321737532b571b371537121303210b3a952b675a3b573b273b1732173a94021303210b3a9a387a08752732173a073b3717031a94021303210)) = box27688_12_gram86_run0 := by decide +kernel

private def box27688_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram86_run0.bind (run row27688Orientation.signs 8 0x327575a35372a35273525371321052b6))).map Grid.toRows)
private def box27688_12_gram86_run32 : Option (Grid 12) := box27688_12_gram86_run32Rows.map Grid.ofRows
private theorem box27688_12_gram86_run32_eq : (box27688_12_gram86_run0.bind (run row27688Orientation.signs 8 0x327575a35372a35273525371321052b6)) = box27688_12_gram86_run32 := by decide +kernel

private theorem box27688_12_gram86_run : box27688_12_gram84_right.bind (run row27688Orientation.signs 40 0x327575a35372a35273525371321052b675a3b273a273527321737532b571b371537121303210b3a952b675a3b573b273b1732173a94021303210b3a9a387a08752732173a073b3717031a94021303210) = box27688_12_gram86_run32 :=
  run_from_eq row27688Orientation.signs 32 8 0x327575a35372a35273525371321052b675a3b273a273527321737532b571b371537121303210b3a952b675a3b573b273b1732173a94021303210b3a9a387a08752732173a073b3717031a94021303210 box27688_12_gram86_run0_eq (box27688_12_gram86_run32_eq)

def box27688_12_gram86 : Tree 12 := .close 40 0x327575a35372a35273525371321052b675a3b273a273527321737532b571b371537121303210b3a952b675a3b573b273b1732173a94021303210b3a9a387a08752732173a073b3717031a94021303210
private theorem box27688_12_gram86_checked : box27688_12_gram86.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram86_run (by decide +kernel)

def box27688_12_gram84 : Tree 12 := .split 44 0xa08721737032213032102173213032102173213032102173213032102173213032102173213032109174213052b697b42173a073b571b471a471a371537180313270b1a7a187a6758675a1758175b1748073758175417031 3 7 (45519169368483) box27688_12_gram85 box27688_12_gram86
private theorem box27688_12_gram84_checked : box27688_12_gram84.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram84_run box27688_12_gram84_left_eq box27688_12_gram84_right_eq box27688_12_gram85_checked box27688_12_gram86_checked

def box27688_12_gram66 : Tree 12 := .split 0 0x0 1 7 (-48724680901513) box27688_12_gram67 box27688_12_gram84
private theorem box27688_12_gram66_checked : box27688_12_gram66.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram66_run box27688_12_gram66_left_eq box27688_12_gram66_right_eq box27688_12_gram67_checked box27688_12_gram84_checked

private def box27688_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram65_right.bind (run row27688Orientation.signs 32 0x73859174b7a397a395a375a3857396b7b3a7a3875387b276b3a57385b7a375a3a3875387b3a573857583a973b5738573b3a7a38753877385758350838573807370315387738575a3a387))).map Grid.toRows)
private def box27688_12_gram87_run0 : Option (Grid 12) := box27688_12_gram87_run0Rows.map Grid.ofRows
private theorem box27688_12_gram87_run0_eq : (box27688_12_gram65_right.bind (run row27688Orientation.signs 32 0x73859174b7a397a395a375a3857396b7b3a7a3875387b276b3a57385b7a375a3a3875387b3a573857583a973b5738573b3a7a38753877385758350838573807370315387738575a3a387)) = box27688_12_gram87_run0 := by decide +kernel

private def box27688_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram87_run0.bind (run row27688Orientation.signs 5 0x73859174b7a397a395a3))).map Grid.toRows)
private def box27688_12_gram87_run32 : Option (Grid 12) := box27688_12_gram87_run32Rows.map Grid.ofRows
private theorem box27688_12_gram87_run32_eq : (box27688_12_gram87_run0.bind (run row27688Orientation.signs 5 0x73859174b7a397a395a3)) = box27688_12_gram87_run32 := by decide +kernel

private theorem box27688_12_gram87_run : box27688_12_gram65_right.bind (run row27688Orientation.signs 37 0x73859174b7a397a395a375a3857396b7b3a7a3875387b276b3a57385b7a375a3a3875387b3a573857583a973b5738573b3a7a38753877385758350838573807370315387738575a3a387) = box27688_12_gram87_run32 :=
  run_from_eq row27688Orientation.signs 32 5 0x73859174b7a397a395a375a3857396b7b3a7a3875387b276b3a57385b7a375a3a3875387b3a573857583a973b5738573b3a7a38753877385758350838573807370315387738575a3a387 box27688_12_gram87_run0_eq (box27688_12_gram87_run32_eq)

private def box27688_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram87_run32 0 0 1 7 (-48724680901513) false).map Grid.toRows)
private def box27688_12_gram87_left : Option (Grid 12) := box27688_12_gram87_leftRows.map Grid.ofRows
private theorem box27688_12_gram87_left_eq : splitChild? row27688Orientation.signs box27688_12_gram87_run32 0 0 1 7 (-48724680901513) false = box27688_12_gram87_left := by decide +kernel

private def box27688_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram87_run32 0 0 1 7 (-48724680901513) true).map Grid.toRows)
private def box27688_12_gram87_right : Option (Grid 12) := box27688_12_gram87_rightRows.map Grid.ofRows
private theorem box27688_12_gram87_right_eq : splitChild? row27688Orientation.signs box27688_12_gram87_run32 0 0 1 7 (-48724680901513) true = box27688_12_gram87_right := by decide +kernel

private def box27688_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram87_left.bind (run row27688Orientation.signs 12 0x7385b5a375a35031b3a7a3875387b3a5738575a38573a387))).map Grid.toRows)
private def box27688_12_gram88_run0 : Option (Grid 12) := box27688_12_gram88_run0Rows.map Grid.ofRows
private theorem box27688_12_gram88_run0_eq : (box27688_12_gram87_left.bind (run row27688Orientation.signs 12 0x7385b5a375a35031b3a7a3875387b3a5738575a38573a387)) = box27688_12_gram88_run0 := by decide +kernel

private theorem box27688_12_gram88_run : box27688_12_gram87_left.bind (run row27688Orientation.signs 12 0x7385b5a375a35031b3a7a3875387b3a5738575a38573a387) = box27688_12_gram88_run0 :=
  box27688_12_gram88_run0_eq

private def box27688_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram88_run0 0 0 1 7 (-59792940610040) false).map Grid.toRows)
private def box27688_12_gram88_left : Option (Grid 12) := box27688_12_gram88_leftRows.map Grid.ofRows
private theorem box27688_12_gram88_left_eq : splitChild? row27688Orientation.signs box27688_12_gram88_run0 0 0 1 7 (-59792940610040) false = box27688_12_gram88_left := by decide +kernel

private def box27688_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram88_run0 0 0 1 7 (-59792940610040) true).map Grid.toRows)
private def box27688_12_gram88_right : Option (Grid 12) := box27688_12_gram88_rightRows.map Grid.ofRows
private theorem box27688_12_gram88_right_eq : splitChild? row27688Orientation.signs box27688_12_gram88_run0 0 0 1 7 (-59792940610040) true = box27688_12_gram88_right := by decide +kernel

private def box27688_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram88_left.bind (run row27688Orientation.signs 8 0x71527532215052b6b273527332707051))).map Grid.toRows)
private def box27688_12_gram89_run0 : Option (Grid 12) := box27688_12_gram89_run0Rows.map Grid.ofRows
private theorem box27688_12_gram89_run0_eq : (box27688_12_gram88_left.bind (run row27688Orientation.signs 8 0x71527532215052b6b273527332707051)) = box27688_12_gram89_run0 := by decide +kernel

private theorem box27688_12_gram89_run : box27688_12_gram88_left.bind (run row27688Orientation.signs 8 0x71527532215052b6b273527332707051) = box27688_12_gram89_run0 :=
  box27688_12_gram89_run0_eq

def box27688_12_gram89 : Tree 12 := .close 8 0x71527532215052b6b273527332707051
private theorem box27688_12_gram89_checked : box27688_12_gram89.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram89_run (by decide +kernel)

private def box27688_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram88_right.bind (run row27688Orientation.signs 5 0x52b6b273527332707031))).map Grid.toRows)
private def box27688_12_gram90_run0 : Option (Grid 12) := box27688_12_gram90_run0Rows.map Grid.ofRows
private theorem box27688_12_gram90_run0_eq : (box27688_12_gram88_right.bind (run row27688Orientation.signs 5 0x52b6b273527332707031)) = box27688_12_gram90_run0 := by decide +kernel

private theorem box27688_12_gram90_run : box27688_12_gram88_right.bind (run row27688Orientation.signs 5 0x52b6b273527332707031) = box27688_12_gram90_run0 :=
  box27688_12_gram90_run0_eq

def box27688_12_gram90 : Tree 12 := .close 5 0x52b6b273527332707031
private theorem box27688_12_gram90_checked : box27688_12_gram90.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram90_run (by decide +kernel)

def box27688_12_gram88 : Tree 12 := .split 12 0x7385b5a375a35031b3a7a3875387b3a5738575a38573a387 1 7 (-59792940610040) box27688_12_gram89 box27688_12_gram90
private theorem box27688_12_gram88_checked : box27688_12_gram88.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram88_run box27688_12_gram88_left_eq box27688_12_gram88_right_eq box27688_12_gram89_checked box27688_12_gram90_checked

private def box27688_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram87_right.bind (run row27688Orientation.signs 21 0x7653763253717531327063b9b3a7a3875387b3a573859675957495a37583857376b29571547153717031))).map Grid.toRows)
private def box27688_12_gram91_run0 : Option (Grid 12) := box27688_12_gram91_run0Rows.map Grid.ofRows
private theorem box27688_12_gram91_run0_eq : (box27688_12_gram87_right.bind (run row27688Orientation.signs 21 0x7653763253717531327063b9b3a7a3875387b3a573859675957495a37583857376b29571547153717031)) = box27688_12_gram91_run0 := by decide +kernel

private theorem box27688_12_gram91_run : box27688_12_gram87_right.bind (run row27688Orientation.signs 21 0x7653763253717531327063b9b3a7a3875387b3a573859675957495a37583857376b29571547153717031) = box27688_12_gram91_run0 :=
  box27688_12_gram91_run0_eq

def box27688_12_gram91 : Tree 12 := .close 21 0x7653763253717531327063b9b3a7a3875387b3a573859675957495a37583857376b29571547153717031
private theorem box27688_12_gram91_checked : box27688_12_gram91.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram91_run (by decide +kernel)

def box27688_12_gram87 : Tree 12 := .split 37 0x73859174b7a397a395a375a3857396b7b3a7a3875387b276b3a57385b7a375a3a3875387b3a573857583a973b5738573b3a7a38753877385758350838573807370315387738575a3a387 1 7 (-48724680901513) box27688_12_gram88 box27688_12_gram91
private theorem box27688_12_gram87_checked : box27688_12_gram87.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram87_run box27688_12_gram87_left_eq box27688_12_gram87_right_eq box27688_12_gram88_checked box27688_12_gram91_checked

def box27688_12_gram65 : Tree 12 := .split 1 0x7541 3 7 (64450177252509) box27688_12_gram66 box27688_12_gram87
theorem box27688_12_gram65_checked : box27688_12_gram65.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram65_run box27688_12_gram65_left_eq box27688_12_gram65_right_eq box27688_12_gram66_checked box27688_12_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
