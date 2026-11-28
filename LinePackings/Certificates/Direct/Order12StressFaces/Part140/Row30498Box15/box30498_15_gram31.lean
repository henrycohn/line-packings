module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.Bounds

/-! # Gram checks for row 30498 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram23_right.bind (run row30498Orientation.signs 5 0x87a28762215082a576a2))).map Grid.toRows)
private def box30498_15_gram31_run0 : Option (Grid 12) := box30498_15_gram31_run0Rows.map Grid.ofRows
private theorem box30498_15_gram31_run0_eq : (box30498_15_gram23_right.bind (run row30498Orientation.signs 5 0x87a28762215082a576a2)) = box30498_15_gram31_run0 := by decide +kernel

private theorem box30498_15_gram31_run : box30498_15_gram23_right.bind (run row30498Orientation.signs 5 0x87a28762215082a576a2) = box30498_15_gram31_run0 :=
  box30498_15_gram31_run0_eq

private def box30498_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram31_run0 0 0 5 10 (54599142030997) false).map Grid.toRows)
private def box30498_15_gram31_left : Option (Grid 12) := box30498_15_gram31_leftRows.map Grid.ofRows
private theorem box30498_15_gram31_left_eq : splitChild? row30498Orientation.signs box30498_15_gram31_run0 0 0 5 10 (54599142030997) false = box30498_15_gram31_left := by decide +kernel

private def box30498_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram31_run0 0 0 5 10 (54599142030997) true).map Grid.toRows)
private def box30498_15_gram31_right : Option (Grid 12) := box30498_15_gram31_rightRows.map Grid.ofRows
private theorem box30498_15_gram31_right_eq : splitChild? row30498Orientation.signs box30498_15_gram31_run0 0 0 5 10 (54599142030997) true = box30498_15_gram31_right := by decide +kernel

private def box30498_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram31_left.bind (run row30498Orientation.signs 21 0x6152b761712021a5a185b175b765817370a2a08275626152712031a887a582a581a521a5a18565a2a152))).map Grid.toRows)
private def box30498_15_gram32_run0 : Option (Grid 12) := box30498_15_gram32_run0Rows.map Grid.ofRows
private theorem box30498_15_gram32_run0_eq : (box30498_15_gram31_left.bind (run row30498Orientation.signs 21 0x6152b761712021a5a185b175b765817370a2a08275626152712031a887a582a581a521a5a18565a2a152)) = box30498_15_gram32_run0 := by decide +kernel

private theorem box30498_15_gram32_run : box30498_15_gram31_left.bind (run row30498Orientation.signs 21 0x6152b761712021a5a185b175b765817370a2a08275626152712031a887a582a581a521a5a18565a2a152) = box30498_15_gram32_run0 :=
  box30498_15_gram32_run0_eq

private def box30498_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram32_run0 0 0 2 10 (-77951992372148) false).map Grid.toRows)
private def box30498_15_gram32_left : Option (Grid 12) := box30498_15_gram32_leftRows.map Grid.ofRows
private theorem box30498_15_gram32_left_eq : splitChild? row30498Orientation.signs box30498_15_gram32_run0 0 0 2 10 (-77951992372148) false = box30498_15_gram32_left := by decide +kernel

private def box30498_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram32_run0 0 0 2 10 (-77951992372148) true).map Grid.toRows)
private def box30498_15_gram32_right : Option (Grid 12) := box30498_15_gram32_rightRows.map Grid.ofRows
private theorem box30498_15_gram32_right_eq : splitChild? row30498Orientation.signs box30498_15_gram32_run0 0 0 2 10 (-77951992372148) true = box30498_15_gram32_right := by decide +kernel

private def box30498_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram32_left.bind (run row30498Orientation.signs 32 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b79195b7a975917591a45471b761712095b7549774a521a5a185a975b175817361525471b761712095b787a574a521a5a185b175817370a2a082b762756261525471b761712087a582a5b175b765b26576a275a265a270a2a082a152))).map Grid.toRows)
private def box30498_15_gram33_run0 : Option (Grid 12) := box30498_15_gram33_run0Rows.map Grid.ofRows
private theorem box30498_15_gram33_run0_eq : (box30498_15_gram32_left.bind (run row30498Orientation.signs 32 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b79195b7a975917591a45471b761712095b7549774a521a5a185a975b175817361525471b761712095b787a574a521a5a185b175817370a2a082b762756261525471b761712087a582a5b175b765b26576a275a265a270a2a082a152)) = box30498_15_gram33_run0 := by decide +kernel

private def box30498_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram33_run0.bind (run row30498Orientation.signs 32 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b79195b7a975917591a45471b761712095b7549774a521a5a185a975))).map Grid.toRows)
private def box30498_15_gram33_run32 : Option (Grid 12) := box30498_15_gram33_run32Rows.map Grid.ofRows
private theorem box30498_15_gram33_run32_eq : (box30498_15_gram33_run0.bind (run row30498Orientation.signs 32 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b79195b7a975917591a45471b761712095b7549774a521a5a185a975)) = box30498_15_gram33_run32 := by decide +kernel

private def box30498_15_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram33_run32.bind (run row30498Orientation.signs 32 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975))).map Grid.toRows)
private def box30498_15_gram33_run64 : Option (Grid 12) := box30498_15_gram33_run64Rows.map Grid.ofRows
private theorem box30498_15_gram33_run64_eq : (box30498_15_gram33_run32.bind (run row30498Orientation.signs 32 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975)) = box30498_15_gram33_run64 := by decide +kernel

private def box30498_15_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram33_run64.bind (run row30498Orientation.signs 12 0x95b7549774a5a975917591a4b791547195b7549774a5a975))).map Grid.toRows)
private def box30498_15_gram33_run96 : Option (Grid 12) := box30498_15_gram33_run96Rows.map Grid.ofRows
private theorem box30498_15_gram33_run96_eq : (box30498_15_gram33_run64.bind (run row30498Orientation.signs 12 0x95b7549774a5a975917591a4b791547195b7549774a5a975)) = box30498_15_gram33_run96 := by decide +kernel

private theorem box30498_15_gram33_run : box30498_15_gram32_left.bind (run row30498Orientation.signs 108 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b79195b7a975917591a45471b761712095b7549774a521a5a185a975b175817361525471b761712095b787a574a521a5a185b175817370a2a082b762756261525471b761712087a582a5b175b765b26576a275a265a270a2a082a152) = box30498_15_gram33_run96 :=
  run_from_eq row30498Orientation.signs 32 76 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b79195b7a975917591a45471b761712095b7549774a521a5a185a975b175817361525471b761712095b787a574a521a5a185b175817370a2a082b762756261525471b761712087a582a5b175b765b26576a275a265a270a2a082a152 box30498_15_gram33_run0_eq (run_from_eq row30498Orientation.signs 32 44 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b79195b7a975917591a45471b761712095b7549774a521a5a185a975 box30498_15_gram33_run32_eq (run_from_eq row30498Orientation.signs 32 12 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975 box30498_15_gram33_run64_eq (box30498_15_gram33_run96_eq)))

private def box30498_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram33_run96 0 0 5 10 (50478680351431) false).map Grid.toRows)
private def box30498_15_gram33_left : Option (Grid 12) := box30498_15_gram33_leftRows.map Grid.ofRows
private theorem box30498_15_gram33_left_eq : splitChild? row30498Orientation.signs box30498_15_gram33_run96 0 0 5 10 (50478680351431) false = box30498_15_gram33_left := by decide +kernel

private def box30498_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram33_run96 0 0 5 10 (50478680351431) true).map Grid.toRows)
private def box30498_15_gram33_right : Option (Grid 12) := box30498_15_gram33_rightRows.map Grid.ofRows
private theorem box30498_15_gram33_right_eq : splitChild? row30498Orientation.signs box30498_15_gram33_run96 0 0 5 10 (50478680351431) true = box30498_15_gram33_right := by decide +kernel

private def box30498_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram33_left.bind (run row30498Orientation.signs 18 0x754171b954b7b49774a5b17591a4b762b791547171b9a975b175b765b26591a465a2a152))).map Grid.toRows)
private def box30498_15_gram34_run0 : Option (Grid 12) := box30498_15_gram34_run0Rows.map Grid.ofRows
private theorem box30498_15_gram34_run0_eq : (box30498_15_gram33_left.bind (run row30498Orientation.signs 18 0x754171b954b7b49774a5b17591a4b762b791547171b9a975b175b765b26591a465a2a152)) = box30498_15_gram34_run0 := by decide +kernel

private theorem box30498_15_gram34_run : box30498_15_gram33_left.bind (run row30498Orientation.signs 18 0x754171b954b7b49774a5b17591a4b762b791547171b9a975b175b765b26591a465a2a152) = box30498_15_gram34_run0 :=
  box30498_15_gram34_run0_eq

def box30498_15_gram34 : Tree 12 := .close 18 0x754171b954b7b49774a5b17591a4b762b791547171b9a975b175b765b26591a465a2a152
private theorem box30498_15_gram34_checked : box30498_15_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box30498_15_gram34_run (by decide +kernel)

private def box30498_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram33_right.bind (run row30498Orientation.signs 32 0x917697b596b576b571b561b5b79596a495a491a4b174b7547154b7836452b391b4715471b3714251b741316071b995b754b763a7b497b8a597a587a574a542a571a5a1859185ba75a975b475b17591a49574a95498738173a3826082b7627562b852615297b1b7915471425171b995b754b732a7b497a38798a587a574a582a571a521a5a185a975b475b1759175b765b26591a475a265a2a152b79195715471))).map Grid.toRows)
private def box30498_15_gram35_run0 : Option (Grid 12) := box30498_15_gram35_run0Rows.map Grid.ofRows
private theorem box30498_15_gram35_run0_eq : (box30498_15_gram33_right.bind (run row30498Orientation.signs 32 0x917697b596b576b571b561b5b79596a495a491a4b174b7547154b7836452b391b4715471b3714251b741316071b995b754b763a7b497b8a597a587a574a542a571a5a1859185ba75a975b475b17591a49574a95498738173a3826082b7627562b852615297b1b7915471425171b995b754b732a7b497a38798a587a574a582a571a521a5a185a975b475b1759175b765b26591a475a265a2a152b79195715471)) = box30498_15_gram35_run0 := by decide +kernel

private def box30498_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram35_run0.bind (run row30498Orientation.signs 32 0x917697b596b576b571b561b5b79596a495a491a4b174b7547154b7836452b391b4715471b3714251b741316071b995b754b763a7b497b8a597a587a574a542a571a5a1859185ba75a975b475b17591a49574a95498738173a3826082b7627562))).map Grid.toRows)
private def box30498_15_gram35_run32 : Option (Grid 12) := box30498_15_gram35_run32Rows.map Grid.ofRows
private theorem box30498_15_gram35_run32_eq : (box30498_15_gram35_run0.bind (run row30498Orientation.signs 32 0x917697b596b576b571b561b5b79596a495a491a4b174b7547154b7836452b391b4715471b3714251b741316071b995b754b763a7b497b8a597a587a574a542a571a5a1859185ba75a975b475b17591a49574a95498738173a3826082b7627562)) = box30498_15_gram35_run32 := by decide +kernel

private def box30498_15_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram35_run32.bind (run row30498Orientation.signs 16 0x917697b596b576b571b561b5b79596a495a491a4b174b7547154b7836452b391))).map Grid.toRows)
private def box30498_15_gram35_run64 : Option (Grid 12) := box30498_15_gram35_run64Rows.map Grid.ofRows
private theorem box30498_15_gram35_run64_eq : (box30498_15_gram35_run32.bind (run row30498Orientation.signs 16 0x917697b596b576b571b561b5b79596a495a491a4b174b7547154b7836452b391)) = box30498_15_gram35_run64 := by decide +kernel

private theorem box30498_15_gram35_run : box30498_15_gram33_right.bind (run row30498Orientation.signs 80 0x917697b596b576b571b561b5b79596a495a491a4b174b7547154b7836452b391b4715471b3714251b741316071b995b754b763a7b497b8a597a587a574a542a571a5a1859185ba75a975b475b17591a49574a95498738173a3826082b7627562b852615297b1b7915471425171b995b754b732a7b497a38798a587a574a582a571a521a5a185a975b475b1759175b765b26591a475a265a2a152b79195715471) = box30498_15_gram35_run64 :=
  run_from_eq row30498Orientation.signs 32 48 0x917697b596b576b571b561b5b79596a495a491a4b174b7547154b7836452b391b4715471b3714251b741316071b995b754b763a7b497b8a597a587a574a542a571a5a1859185ba75a975b475b17591a49574a95498738173a3826082b7627562b852615297b1b7915471425171b995b754b732a7b497a38798a587a574a582a571a521a5a185a975b475b1759175b765b26591a475a265a2a152b79195715471 box30498_15_gram35_run0_eq (run_from_eq row30498Orientation.signs 32 16 0x917697b596b576b571b561b5b79596a495a491a4b174b7547154b7836452b391b4715471b3714251b741316071b995b754b763a7b497b8a597a587a574a542a571a5a1859185ba75a975b475b17591a49574a95498738173a3826082b7627562 box30498_15_gram35_run32_eq (box30498_15_gram35_run64_eq))

def box30498_15_gram35 : Tree 12 := .close 80 0x917697b596b576b571b561b5b79596a495a491a4b174b7547154b7836452b391b4715471b3714251b741316071b995b754b763a7b497b8a597a587a574a542a571a5a1859185ba75a975b475b17591a49574a95498738173a3826082b7627562b852615297b1b7915471425171b995b754b732a7b497a38798a587a574a582a571a521a5a185a975b475b1759175b765b26591a475a265a2a152b79195715471
private theorem box30498_15_gram35_checked : box30498_15_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box30498_15_gram35_run (by decide +kernel)

def box30498_15_gram33 : Tree 12 := .split 108 0x95b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b791547195b7549774a5a975917591a4b79195b7a975917591a45471b761712095b7549774a521a5a185a975b175817361525471b761712095b787a574a521a5a185b175817370a2a082b762756261525471b761712087a582a5b175b765b26576a275a265a270a2a082a152 5 10 (50478680351431) box30498_15_gram34 box30498_15_gram35
private theorem box30498_15_gram33_checked : box30498_15_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram33_run box30498_15_gram33_left_eq box30498_15_gram33_right_eq box30498_15_gram34_checked box30498_15_gram35_checked

private def box30498_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram32_right.bind (run row30498Orientation.signs 32 0x7163615263b1b3916371316071b971a521a5a1859185b17591a49873816397b163b1b39195716371316071b998a59185a97591a49574615254a195b798a574a521a5a185a975b1759873817354a1b761b3613160712095b763a7a38787a571a521a5a185b175b7658173608275626152b761712076a265a270a2a152))).map Grid.toRows)
private def box30498_15_gram36_run0 : Option (Grid 12) := box30498_15_gram36_run0Rows.map Grid.ofRows
private theorem box30498_15_gram36_run0_eq : (box30498_15_gram32_right.bind (run row30498Orientation.signs 32 0x7163615263b1b3916371316071b971a521a5a1859185b17591a49873816397b163b1b39195716371316071b998a59185a97591a49574615254a195b798a574a521a5a185a975b1759873817354a1b761b3613160712095b763a7a38787a571a521a5a185b175b7658173608275626152b761712076a265a270a2a152)) = box30498_15_gram36_run0 := by decide +kernel

private def box30498_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram36_run0.bind (run row30498Orientation.signs 30 0x7163615263b1b3916371316071b971a521a5a1859185b17591a49873816397b163b1b39195716371316071b998a59185a97591a49574615254a195b7))).map Grid.toRows)
private def box30498_15_gram36_run32 : Option (Grid 12) := box30498_15_gram36_run32Rows.map Grid.ofRows
private theorem box30498_15_gram36_run32_eq : (box30498_15_gram36_run0.bind (run row30498Orientation.signs 30 0x7163615263b1b3916371316071b971a521a5a1859185b17591a49873816397b163b1b39195716371316071b998a59185a97591a49574615254a195b7)) = box30498_15_gram36_run32 := by decide +kernel

private theorem box30498_15_gram36_run : box30498_15_gram32_right.bind (run row30498Orientation.signs 62 0x7163615263b1b3916371316071b971a521a5a1859185b17591a49873816397b163b1b39195716371316071b998a59185a97591a49574615254a195b798a574a521a5a185a975b1759873817354a1b761b3613160712095b763a7a38787a571a521a5a185b175b7658173608275626152b761712076a265a270a2a152) = box30498_15_gram36_run32 :=
  run_from_eq row30498Orientation.signs 32 30 0x7163615263b1b3916371316071b971a521a5a1859185b17591a49873816397b163b1b39195716371316071b998a59185a97591a49574615254a195b798a574a521a5a185a975b1759873817354a1b761b3613160712095b763a7a38787a571a521a5a185b175b7658173608275626152b761712076a265a270a2a152 box30498_15_gram36_run0_eq (box30498_15_gram36_run32_eq)

def box30498_15_gram36 : Tree 12 := .close 62 0x7163615263b1b3916371316071b971a521a5a1859185b17591a49873816397b163b1b39195716371316071b998a59185a97591a49574615254a195b798a574a521a5a185a975b1759873817354a1b761b3613160712095b763a7a38787a571a521a5a185b175b7658173608275626152b761712076a265a270a2a152
private theorem box30498_15_gram36_checked : box30498_15_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box30498_15_gram36_run (by decide +kernel)

def box30498_15_gram32 : Tree 12 := .split 21 0x6152b761712021a5a185b175b765817370a2a08275626152712031a887a582a581a521a5a18565a2a152 2 10 (-77951992372148) box30498_15_gram33 box30498_15_gram36
private theorem box30498_15_gram32_checked : box30498_15_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram32_run box30498_15_gram32_left_eq box30498_15_gram32_right_eq box30498_15_gram33_checked box30498_15_gram36_checked

private theorem box30498_15_gram37_run : box30498_15_gram31_right.bind (run row30498Orientation.signs 0 0x0) = box30498_15_gram31_right :=
  run_from_zero row30498Orientation.signs 0 box30498_15_gram31_right

private def box30498_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram31_right 0 0 2 10 (-77951992372148) false).map Grid.toRows)
private def box30498_15_gram37_left : Option (Grid 12) := box30498_15_gram37_leftRows.map Grid.ofRows
private theorem box30498_15_gram37_left_eq : splitChild? row30498Orientation.signs box30498_15_gram31_right 0 0 2 10 (-77951992372148) false = box30498_15_gram37_left := by decide +kernel

private def box30498_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram31_right 0 0 2 10 (-77951992372148) true).map Grid.toRows)
private def box30498_15_gram37_right : Option (Grid 12) := box30498_15_gram37_rightRows.map Grid.ofRows
private theorem box30498_15_gram37_right_eq : splitChild? row30498Orientation.signs box30498_15_gram31_right 0 0 2 10 (-77951992372148) true = box30498_15_gram37_right := by decide +kernel

private def box30498_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram37_left.bind (run row30498Orientation.signs 32 0x95b774a561525471b761712074a521a5a185b1758173615254713160712063a7a38787a574a521a5a1858173b7627562615254717120b26576a265a270a2a082a152))).map Grid.toRows)
private def box30498_15_gram38_run0 : Option (Grid 12) := box30498_15_gram38_run0Rows.map Grid.ofRows
private theorem box30498_15_gram38_run0_eq : (box30498_15_gram37_left.bind (run row30498Orientation.signs 32 0x95b774a561525471b761712074a521a5a185b1758173615254713160712063a7a38787a574a521a5a1858173b7627562615254717120b26576a265a270a2a082a152)) = box30498_15_gram38_run0 := by decide +kernel

private def box30498_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram38_run0.bind (run row30498Orientation.signs 1 0x95b7))).map Grid.toRows)
private def box30498_15_gram38_run32 : Option (Grid 12) := box30498_15_gram38_run32Rows.map Grid.ofRows
private theorem box30498_15_gram38_run32_eq : (box30498_15_gram38_run0.bind (run row30498Orientation.signs 1 0x95b7)) = box30498_15_gram38_run32 := by decide +kernel

private theorem box30498_15_gram38_run : box30498_15_gram37_left.bind (run row30498Orientation.signs 33 0x95b774a561525471b761712074a521a5a185b1758173615254713160712063a7a38787a574a521a5a1858173b7627562615254717120b26576a265a270a2a082a152) = box30498_15_gram38_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x95b774a561525471b761712074a521a5a185b1758173615254713160712063a7a38787a574a521a5a1858173b7627562615254717120b26576a265a270a2a082a152 box30498_15_gram38_run0_eq (box30498_15_gram38_run32_eq)

private def box30498_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram38_run32 0 0 5 10 (58719603710563) false).map Grid.toRows)
private def box30498_15_gram38_left : Option (Grid 12) := box30498_15_gram38_leftRows.map Grid.ofRows
private theorem box30498_15_gram38_left_eq : splitChild? row30498Orientation.signs box30498_15_gram38_run32 0 0 5 10 (58719603710563) false = box30498_15_gram38_left := by decide +kernel

private def box30498_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram38_run32 0 0 5 10 (58719603710563) true).map Grid.toRows)
private def box30498_15_gram38_right : Option (Grid 12) := box30498_15_gram38_rightRows.map Grid.ofRows
private theorem box30498_15_gram38_right_eq : splitChild? row30498Orientation.signs box30498_15_gram38_run32 0 0 5 10 (58719603710563) true = box30498_15_gram38_right := by decide +kernel

private def box30498_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram38_left.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152b791547171b995b754b7b49798a597a574a571a521a59185a975b17591a4a1949574a95498738173b7915471712095b754b763a7b497a38798a587a574a571a5a185a975b175917591a49574817370a2a0826082b7627562b8525471b76195b754b7b49787a574a582a581a571a5a185a975b175b765b26575a265a2a1525471))).map Grid.toRows)
private def box30498_15_gram39_run0 : Option (Grid 12) := box30498_15_gram39_run0Rows.map Grid.ofRows
private theorem box30498_15_gram39_run0_eq : (box30498_15_gram38_left.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152b791547171b995b754b7b49798a597a574a571a521a59185a975b17591a4a1949574a95498738173b7915471712095b754b763a7b497a38798a587a574a571a5a185a975b175917591a49574817370a2a0826082b7627562b8525471b76195b754b7b49787a574a582a581a571a5a185a975b175b765b26575a265a2a1525471)) = box30498_15_gram39_run0 := by decide +kernel

private def box30498_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram39_run0.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152b791547171b995b754b7b49798a597a574a571a521a59185a975b17591a4a1949574a95498738173b7915471712095b754b763a7b497a38798a587a574a571a5))).map Grid.toRows)
private def box30498_15_gram39_run32 : Option (Grid 12) := box30498_15_gram39_run32Rows.map Grid.ofRows
private theorem box30498_15_gram39_run32_eq : (box30498_15_gram39_run0.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152b791547171b995b754b7b49798a597a574a571a521a59185a975b17591a4a1949574a95498738173b7915471712095b754b763a7b497a38798a587a574a571a5)) = box30498_15_gram39_run32 := by decide +kernel

private def box30498_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram39_run32.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152))).map Grid.toRows)
private def box30498_15_gram39_run64 : Option (Grid 12) := box30498_15_gram39_run64Rows.map Grid.ofRows
private theorem box30498_15_gram39_run64_eq : (box30498_15_gram39_run32.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152)) = box30498_15_gram39_run64 := by decide +kernel

private def box30498_15_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram39_run64.bind (run row30498Orientation.signs 1 0x7541))).map Grid.toRows)
private def box30498_15_gram39_run96 : Option (Grid 12) := box30498_15_gram39_run96Rows.map Grid.ofRows
private theorem box30498_15_gram39_run96_eq : (box30498_15_gram39_run64.bind (run row30498Orientation.signs 1 0x7541)) = box30498_15_gram39_run96 := by decide +kernel

private theorem box30498_15_gram39_run : box30498_15_gram38_left.bind (run row30498Orientation.signs 97 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152b791547171b995b754b7b49798a597a574a571a521a59185a975b17591a4a1949574a95498738173b7915471712095b754b763a7b497a38798a587a574a571a5a185a975b175917591a49574817370a2a0826082b7627562b8525471b76195b754b7b49787a574a582a581a571a5a185a975b175b765b26575a265a2a1525471) = box30498_15_gram39_run96 :=
  run_from_eq row30498Orientation.signs 32 65 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152b791547171b995b754b7b49798a597a574a571a521a59185a975b17591a4a1949574a95498738173b7915471712095b754b763a7b497a38798a587a574a571a5a185a975b175917591a49574817370a2a0826082b7627562b8525471b76195b754b7b49787a574a582a581a571a5a185a975b175b765b26575a265a2a1525471 box30498_15_gram39_run0_eq (run_from_eq row30498Orientation.signs 32 33 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152b791547171b995b754b7b49798a597a574a571a521a59185a975b17591a4a1949574a95498738173b7915471712095b754b763a7b497a38798a587a574a571a5 box30498_15_gram39_run32_eq (run_from_eq row30498Orientation.signs 32 1 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152 box30498_15_gram39_run64_eq (box30498_15_gram39_run96_eq)))

def box30498_15_gram39 : Tree 12 := .close 97 0x754171b954b7b497b7a674a5ba75b475b17591a4b783b3915471b371ba41316071b954b7b497b8a574a571a59185ba75a975b475b17591a4a1949574987381736152b791547171b995b754b7b49798a597a574a571a521a59185a975b17591a4a1949574a95498738173b7915471712095b754b763a7b497a38798a587a574a571a5a185a975b175917591a49574817370a2a0826082b7627562b8525471b76195b754b7b49787a574a582a581a571a5a185a975b175b765b26575a265a2a1525471
private theorem box30498_15_gram39_checked : box30498_15_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box30498_15_gram39_run (by decide +kernel)

private def box30498_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram38_right.bind (run row30498Orientation.signs 32 0x549797a574a571a5a975a194a954547195b754b7b49797a574a59175a954b791547195b7549797a574a571a5a194a9549175b7915471549774a571a591a4a194549774a5a975b4759175712095b754b7b49774a571a5a185b175817370a2a082b762547187a574a582a5b26575a265a2a1525471))).map Grid.toRows)
private def box30498_15_gram40_run0 : Option (Grid 12) := box30498_15_gram40_run0Rows.map Grid.ofRows
private theorem box30498_15_gram40_run0_eq : (box30498_15_gram38_right.bind (run row30498Orientation.signs 32 0x549797a574a571a5a975a194a954547195b754b7b49797a574a59175a954b791547195b7549797a574a571a5a194a9549175b7915471549774a571a591a4a194549774a5a975b4759175712095b754b7b49774a571a5a185b175817370a2a082b762547187a574a582a5b26575a265a2a1525471)) = box30498_15_gram40_run0 := by decide +kernel

private def box30498_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram40_run0.bind (run row30498Orientation.signs 26 0x549797a574a571a5a975a194a954547195b754b7b49797a574a59175a954b791547195b7549797a574a571a5a194a9549175b791))).map Grid.toRows)
private def box30498_15_gram40_run32 : Option (Grid 12) := box30498_15_gram40_run32Rows.map Grid.ofRows
private theorem box30498_15_gram40_run32_eq : (box30498_15_gram40_run0.bind (run row30498Orientation.signs 26 0x549797a574a571a5a975a194a954547195b754b7b49797a574a59175a954b791547195b7549797a574a571a5a194a9549175b791)) = box30498_15_gram40_run32 := by decide +kernel

private theorem box30498_15_gram40_run : box30498_15_gram38_right.bind (run row30498Orientation.signs 58 0x549797a574a571a5a975a194a954547195b754b7b49797a574a59175a954b791547195b7549797a574a571a5a194a9549175b7915471549774a571a591a4a194549774a5a975b4759175712095b754b7b49774a571a5a185b175817370a2a082b762547187a574a582a5b26575a265a2a1525471) = box30498_15_gram40_run32 :=
  run_from_eq row30498Orientation.signs 32 26 0x549797a574a571a5a975a194a954547195b754b7b49797a574a59175a954b791547195b7549797a574a571a5a194a9549175b7915471549774a571a591a4a194549774a5a975b4759175712095b754b7b49774a571a5a185b175817370a2a082b762547187a574a582a5b26575a265a2a1525471 box30498_15_gram40_run0_eq (box30498_15_gram40_run32_eq)

private def box30498_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram40_run32 0 0 2 10 (-80622860173179) false).map Grid.toRows)
private def box30498_15_gram40_left : Option (Grid 12) := box30498_15_gram40_leftRows.map Grid.ofRows
private theorem box30498_15_gram40_left_eq : splitChild? row30498Orientation.signs box30498_15_gram40_run32 0 0 2 10 (-80622860173179) false = box30498_15_gram40_left := by decide +kernel

private def box30498_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram40_run32 0 0 2 10 (-80622860173179) true).map Grid.toRows)
private def box30498_15_gram40_right : Option (Grid 12) := box30498_15_gram40_rightRows.map Grid.ofRows
private theorem box30498_15_gram40_right_eq : splitChild? row30498Orientation.signs box30498_15_gram40_run32 0 0 2 10 (-80622860173179) true = box30498_15_gram40_right := by decide +kernel

private def box30498_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram40_left.bind (run row30498Orientation.signs 10 0x754171b954b7b497b175b76591a476a275a265a2))).map Grid.toRows)
private def box30498_15_gram41_run0 : Option (Grid 12) := box30498_15_gram41_run0Rows.map Grid.ofRows
private theorem box30498_15_gram41_run0_eq : (box30498_15_gram40_left.bind (run row30498Orientation.signs 10 0x754171b954b7b497b175b76591a476a275a265a2)) = box30498_15_gram41_run0 := by decide +kernel

private theorem box30498_15_gram41_run : box30498_15_gram40_left.bind (run row30498Orientation.signs 10 0x754171b954b7b497b175b76591a476a275a265a2) = box30498_15_gram41_run0 :=
  box30498_15_gram41_run0_eq

def box30498_15_gram41 : Tree 12 := .close 10 0x754171b954b7b497b175b76591a476a275a265a2
private theorem box30498_15_gram41_checked : box30498_15_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box30498_15_gram41_run (by decide +kernel)

private def box30498_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram40_right.bind (run row30498Orientation.signs 14 0x754171b954b7b49774a5b475b175b76591a476a275a265a2a1525471))).map Grid.toRows)
private def box30498_15_gram42_run0 : Option (Grid 12) := box30498_15_gram42_run0Rows.map Grid.ofRows
private theorem box30498_15_gram42_run0_eq : (box30498_15_gram40_right.bind (run row30498Orientation.signs 14 0x754171b954b7b49774a5b475b175b76591a476a275a265a2a1525471)) = box30498_15_gram42_run0 := by decide +kernel

private theorem box30498_15_gram42_run : box30498_15_gram40_right.bind (run row30498Orientation.signs 14 0x754171b954b7b49774a5b475b175b76591a476a275a265a2a1525471) = box30498_15_gram42_run0 :=
  box30498_15_gram42_run0_eq

def box30498_15_gram42 : Tree 12 := .close 14 0x754171b954b7b49774a5b475b175b76591a476a275a265a2a1525471
private theorem box30498_15_gram42_checked : box30498_15_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box30498_15_gram42_run (by decide +kernel)

def box30498_15_gram40 : Tree 12 := .split 58 0x549797a574a571a5a975a194a954547195b754b7b49797a574a59175a954b791547195b7549797a574a571a5a194a9549175b7915471549774a571a591a4a194549774a5a975b4759175712095b754b7b49774a571a5a185b175817370a2a082b762547187a574a582a5b26575a265a2a1525471 2 10 (-80622860173179) box30498_15_gram41 box30498_15_gram42
private theorem box30498_15_gram40_checked : box30498_15_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram40_run box30498_15_gram40_left_eq box30498_15_gram40_right_eq box30498_15_gram41_checked box30498_15_gram42_checked

def box30498_15_gram38 : Tree 12 := .split 33 0x95b774a561525471b761712074a521a5a185b1758173615254713160712063a7a38787a574a521a5a1858173b7627562615254717120b26576a265a270a2a082a152 5 10 (58719603710563) box30498_15_gram39 box30498_15_gram40
private theorem box30498_15_gram38_checked : box30498_15_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram38_run box30498_15_gram38_left_eq box30498_15_gram38_right_eq box30498_15_gram39_checked box30498_15_gram40_checked

private def box30498_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram37_right.bind (run row30498Orientation.signs 21 0x95b774a55471b761712021a5a185b17581733160712063a7a38787a5b76275626152b26576a265a270a2))).map Grid.toRows)
private def box30498_15_gram43_run0 : Option (Grid 12) := box30498_15_gram43_run0Rows.map Grid.ofRows
private theorem box30498_15_gram43_run0_eq : (box30498_15_gram37_right.bind (run row30498Orientation.signs 21 0x95b774a55471b761712021a5a185b17581733160712063a7a38787a5b76275626152b26576a265a270a2)) = box30498_15_gram43_run0 := by decide +kernel

private theorem box30498_15_gram43_run : box30498_15_gram37_right.bind (run row30498Orientation.signs 21 0x95b774a55471b761712021a5a185b17581733160712063a7a38787a5b76275626152b26576a265a270a2) = box30498_15_gram43_run0 :=
  box30498_15_gram43_run0_eq

private def box30498_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram43_run0 0 0 5 10 (58719603710563) false).map Grid.toRows)
private def box30498_15_gram43_left : Option (Grid 12) := box30498_15_gram43_leftRows.map Grid.ofRows
private theorem box30498_15_gram43_left_eq : splitChild? row30498Orientation.signs box30498_15_gram43_run0 0 0 5 10 (58719603710563) false = box30498_15_gram43_left := by decide +kernel

private def box30498_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram43_run0 0 0 5 10 (58719603710563) true).map Grid.toRows)
private def box30498_15_gram43_right : Option (Grid 12) := box30498_15_gram43_rightRows.map Grid.ofRows
private theorem box30498_15_gram43_right_eq : splitChild? row30498Orientation.signs box30498_15_gram43_run0 0 0 5 10 (58719603710563) true = box30498_15_gram43_right := by decide +kernel

private def box30498_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram43_left.bind (run row30498Orientation.signs 32 0x319797a6719696b571a5a975967595a491a4a954a154547171b995b754b7b49774a571a5a185a975b475b175917591a48173b7627562615254a195b754b7b49787a574a571a5a185a975b765b26565a2a1525471))).map Grid.toRows)
private def box30498_15_gram44_run0 : Option (Grid 12) := box30498_15_gram44_run0Rows.map Grid.ofRows
private theorem box30498_15_gram44_run0_eq : (box30498_15_gram43_left.bind (run row30498Orientation.signs 32 0x319797a6719696b571a5a975967595a491a4a954a154547171b995b754b7b49774a571a5a185a975b475b175917591a48173b7627562615254a195b754b7b49787a574a571a5a185a975b765b26565a2a1525471)) = box30498_15_gram44_run0 := by decide +kernel

private def box30498_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram44_run0.bind (run row30498Orientation.signs 10 0x319797a6719696b571a5a975967595a491a4a954))).map Grid.toRows)
private def box30498_15_gram44_run32 : Option (Grid 12) := box30498_15_gram44_run32Rows.map Grid.ofRows
private theorem box30498_15_gram44_run32_eq : (box30498_15_gram44_run0.bind (run row30498Orientation.signs 10 0x319797a6719696b571a5a975967595a491a4a954)) = box30498_15_gram44_run32 := by decide +kernel

private theorem box30498_15_gram44_run : box30498_15_gram43_left.bind (run row30498Orientation.signs 42 0x319797a6719696b571a5a975967595a491a4a954a154547171b995b754b7b49774a571a5a185a975b475b175917591a48173b7627562615254a195b754b7b49787a574a571a5a185a975b765b26565a2a1525471) = box30498_15_gram44_run32 :=
  run_from_eq row30498Orientation.signs 32 10 0x319797a6719696b571a5a975967595a491a4a954a154547171b995b754b7b49774a571a5a185a975b475b175917591a48173b7627562615254a195b754b7b49787a574a571a5a185a975b765b26565a2a1525471 box30498_15_gram44_run0_eq (box30498_15_gram44_run32_eq)

def box30498_15_gram44 : Tree 12 := .close 42 0x319797a6719696b571a5a975967595a491a4a954a154547171b995b754b7b49774a571a5a185a975b475b175917591a48173b7627562615254a195b754b7b49787a574a571a5a185a975b765b26565a2a1525471
private theorem box30498_15_gram44_checked : box30498_15_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box30498_15_gram44_run (by decide +kernel)

private def box30498_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram43_right.bind (run row30498Orientation.signs 32 0xb073b743b0a243b1b391b471b37143717451ba41b741316071b954b7b49774a571a5ba75b175917591a4a194b093b783615263b1b3915471b361316071b954b763a7b49774a571a521a590a5a975b475b175917591a4a19461525471712095b754b7b497a387b8a587a574a5ba75a975b475917570a2a082b762756295b754b7b49774a582a521a5b765b26565a2a1525471))).map Grid.toRows)
private def box30498_15_gram45_run0 : Option (Grid 12) := box30498_15_gram45_run0Rows.map Grid.ofRows
private theorem box30498_15_gram45_run0_eq : (box30498_15_gram43_right.bind (run row30498Orientation.signs 32 0xb073b743b0a243b1b391b471b37143717451ba41b741316071b954b7b49774a571a5ba75b175917591a4a194b093b783615263b1b3915471b361316071b954b763a7b49774a571a521a590a5a975b475b175917591a4a19461525471712095b754b7b497a387b8a587a574a5ba75a975b475917570a2a082b762756295b754b7b49774a582a521a5b765b26565a2a1525471)) = box30498_15_gram45_run0 := by decide +kernel

private def box30498_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram45_run0.bind (run row30498Orientation.signs 32 0xb073b743b0a243b1b391b471b37143717451ba41b741316071b954b7b49774a571a5ba75b175917591a4a194b093b783615263b1b3915471b361316071b954b763a7b49774a571a521a590a5a975b475b175))).map Grid.toRows)
private def box30498_15_gram45_run32 : Option (Grid 12) := box30498_15_gram45_run32Rows.map Grid.ofRows
private theorem box30498_15_gram45_run32_eq : (box30498_15_gram45_run0.bind (run row30498Orientation.signs 32 0xb073b743b0a243b1b391b471b37143717451ba41b741316071b954b7b49774a571a5ba75b175917591a4a194b093b783615263b1b3915471b361316071b954b763a7b49774a571a521a590a5a975b475b175)) = box30498_15_gram45_run32 := by decide +kernel

private def box30498_15_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram45_run32.bind (run row30498Orientation.signs 9 0xb073b743b0a243b1b391b471b37143717451))).map Grid.toRows)
private def box30498_15_gram45_run64 : Option (Grid 12) := box30498_15_gram45_run64Rows.map Grid.ofRows
private theorem box30498_15_gram45_run64_eq : (box30498_15_gram45_run32.bind (run row30498Orientation.signs 9 0xb073b743b0a243b1b391b471b37143717451)) = box30498_15_gram45_run64 := by decide +kernel

private theorem box30498_15_gram45_run : box30498_15_gram43_right.bind (run row30498Orientation.signs 73 0xb073b743b0a243b1b391b471b37143717451ba41b741316071b954b7b49774a571a5ba75b175917591a4a194b093b783615263b1b3915471b361316071b954b763a7b49774a571a521a590a5a975b475b175917591a4a19461525471712095b754b7b497a387b8a587a574a5ba75a975b475917570a2a082b762756295b754b7b49774a582a521a5b765b26565a2a1525471) = box30498_15_gram45_run64 :=
  run_from_eq row30498Orientation.signs 32 41 0xb073b743b0a243b1b391b471b37143717451ba41b741316071b954b7b49774a571a5ba75b175917591a4a194b093b783615263b1b3915471b361316071b954b763a7b49774a571a521a590a5a975b475b175917591a4a19461525471712095b754b7b497a387b8a587a574a5ba75a975b475917570a2a082b762756295b754b7b49774a582a521a5b765b26565a2a1525471 box30498_15_gram45_run0_eq (run_from_eq row30498Orientation.signs 32 9 0xb073b743b0a243b1b391b471b37143717451ba41b741316071b954b7b49774a571a5ba75b175917591a4a194b093b783615263b1b3915471b361316071b954b763a7b49774a571a521a590a5a975b475b175 box30498_15_gram45_run32_eq (box30498_15_gram45_run64_eq))

def box30498_15_gram45 : Tree 12 := .close 73 0xb073b743b0a243b1b391b471b37143717451ba41b741316071b954b7b49774a571a5ba75b175917591a4a194b093b783615263b1b3915471b361316071b954b763a7b49774a571a521a590a5a975b475b175917591a4a19461525471712095b754b7b497a387b8a587a574a5ba75a975b475917570a2a082b762756295b754b7b49774a582a521a5b765b26565a2a1525471
private theorem box30498_15_gram45_checked : box30498_15_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box30498_15_gram45_run (by decide +kernel)

def box30498_15_gram43 : Tree 12 := .split 21 0x95b774a55471b761712021a5a185b17581733160712063a7a38787a5b76275626152b26576a265a270a2 5 10 (58719603710563) box30498_15_gram44 box30498_15_gram45
private theorem box30498_15_gram43_checked : box30498_15_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram43_run box30498_15_gram43_left_eq box30498_15_gram43_right_eq box30498_15_gram44_checked box30498_15_gram45_checked

def box30498_15_gram37 : Tree 12 := .split 0 0x0 2 10 (-77951992372148) box30498_15_gram38 box30498_15_gram43
private theorem box30498_15_gram37_checked : box30498_15_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram37_run box30498_15_gram37_left_eq box30498_15_gram37_right_eq box30498_15_gram38_checked box30498_15_gram43_checked

def box30498_15_gram31 : Tree 12 := .split 5 0x87a28762215082a576a2 5 10 (54599142030997) box30498_15_gram32 box30498_15_gram37
theorem box30498_15_gram31_checked : box30498_15_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram31_run box30498_15_gram31_left_eq box30498_15_gram31_right_eq box30498_15_gram32_checked box30498_15_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
