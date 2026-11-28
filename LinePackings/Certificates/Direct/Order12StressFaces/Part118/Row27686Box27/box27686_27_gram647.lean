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
private def box27686_27_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram631_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_27_gram647_run0 : Option (Grid 12) := box27686_27_gram647_run0Rows.map Grid.ofRows
private theorem box27686_27_gram647_run0_eq : (box27686_27_gram631_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_27_gram647_run0 := by decide +kernel

private theorem box27686_27_gram647_run : box27686_27_gram631_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_27_gram647_run0 :=
  box27686_27_gram647_run0_eq

private def box27686_27_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram647_run0 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram647_left : Option (Grid 12) := box27686_27_gram647_leftRows.map Grid.ofRows
private theorem box27686_27_gram647_left_eq : splitChild? row27686Orientation.signs box27686_27_gram647_run0 0 0 1 7 (-107299416468304) false = box27686_27_gram647_left := by decide +kernel

private def box27686_27_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram647_run0 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram647_right : Option (Grid 12) := box27686_27_gram647_rightRows.map Grid.ofRows
private theorem box27686_27_gram647_right_eq : splitChild? row27686Orientation.signs box27686_27_gram647_run0 0 0 1 7 (-107299416468304) true = box27686_27_gram647_right := by decide +kernel

private def box27686_27_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram647_left.bind (run row27686Orientation.signs 13 0x98408493987184714031974087a384738073a371437197417031))).map Grid.toRows)
private def box27686_27_gram648_run0 : Option (Grid 12) := box27686_27_gram648_run0Rows.map Grid.ofRows
private theorem box27686_27_gram648_run0_eq : (box27686_27_gram647_left.bind (run row27686Orientation.signs 13 0x98408493987184714031974087a384738073a371437197417031)) = box27686_27_gram648_run0 := by decide +kernel

private theorem box27686_27_gram648_run : box27686_27_gram647_left.bind (run row27686Orientation.signs 13 0x98408493987184714031974087a384738073a371437197417031) = box27686_27_gram648_run0 :=
  box27686_27_gram648_run0_eq

private def box27686_27_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram648_run0 0 0 1 10 (151925859858502) false).map Grid.toRows)
private def box27686_27_gram648_left : Option (Grid 12) := box27686_27_gram648_leftRows.map Grid.ofRows
private theorem box27686_27_gram648_left_eq : splitChild? row27686Orientation.signs box27686_27_gram648_run0 0 0 1 10 (151925859858502) false = box27686_27_gram648_left := by decide +kernel

private def box27686_27_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram648_run0 0 0 1 10 (151925859858502) true).map Grid.toRows)
private def box27686_27_gram648_right : Option (Grid 12) := box27686_27_gram648_rightRows.map Grid.ofRows
private theorem box27686_27_gram648_right_eq : splitChild? row27686Orientation.signs box27686_27_gram648_run0 0 0 1 10 (151925859858502) true = box27686_27_gram648_right := by decide +kernel

private def box27686_27_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram648_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_27_gram649_run0 : Option (Grid 12) := box27686_27_gram649_run0Rows.map Grid.ofRows
private theorem box27686_27_gram649_run0_eq : (box27686_27_gram648_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_27_gram649_run0 := by decide +kernel

private theorem box27686_27_gram649_run : box27686_27_gram648_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_27_gram649_run0 :=
  box27686_27_gram649_run0_eq

private def box27686_27_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram649_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram649_left : Option (Grid 12) := box27686_27_gram649_leftRows.map Grid.ofRows
private theorem box27686_27_gram649_left_eq : splitChild? row27686Orientation.signs box27686_27_gram649_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram649_left := by decide +kernel

private def box27686_27_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram649_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram649_right : Option (Grid 12) := box27686_27_gram649_rightRows.map Grid.ofRows
private theorem box27686_27_gram649_right_eq : splitChild? row27686Orientation.signs box27686_27_gram649_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram649_right := by decide +kernel

private def box27686_27_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram649_left.bind (run row27686Orientation.signs 32 0x43b9b475b375b793b783b573b7a8b375ba93b793b375b793b375b792b26597a392a3b573b78192a0a9b8b7a8ba81b1988793b193987391738173a94097409140b39887939873a273527390735371a051503140313270974087a375a390735073a371537143717031))).map Grid.toRows)
private def box27686_27_gram650_run0 : Option (Grid 12) := box27686_27_gram650_run0Rows.map Grid.ofRows
private theorem box27686_27_gram650_run0_eq : (box27686_27_gram649_left.bind (run row27686Orientation.signs 32 0x43b9b475b375b793b783b573b7a8b375ba93b793b375b793b375b792b26597a392a3b573b78192a0a9b8b7a8ba81b1988793b193987391738173a94097409140b39887939873a273527390735371a051503140313270974087a375a390735073a371537143717031)) = box27686_27_gram650_run0 := by decide +kernel

private def box27686_27_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram650_run0.bind (run row27686Orientation.signs 20 0x43b9b475b375b793b783b573b7a8b375ba93b793b375b793b375b792b26597a392a3b573b78192a0))).map Grid.toRows)
private def box27686_27_gram650_run32 : Option (Grid 12) := box27686_27_gram650_run32Rows.map Grid.ofRows
private theorem box27686_27_gram650_run32_eq : (box27686_27_gram650_run0.bind (run row27686Orientation.signs 20 0x43b9b475b375b793b783b573b7a8b375ba93b793b375b793b375b792b26597a392a3b573b78192a0)) = box27686_27_gram650_run32 := by decide +kernel

private theorem box27686_27_gram650_run : box27686_27_gram649_left.bind (run row27686Orientation.signs 52 0x43b9b475b375b793b783b573b7a8b375ba93b793b375b793b375b792b26597a392a3b573b78192a0a9b8b7a8ba81b1988793b193987391738173a94097409140b39887939873a273527390735371a051503140313270974087a375a390735073a371537143717031) = box27686_27_gram650_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x43b9b475b375b793b783b573b7a8b375ba93b793b375b793b375b792b26597a392a3b573b78192a0a9b8b7a8ba81b1988793b193987391738173a94097409140b39887939873a273527390735371a051503140313270974087a375a390735073a371537143717031 box27686_27_gram650_run0_eq (box27686_27_gram650_run32_eq)

def box27686_27_gram650 : Tree 12 := .close 52 0x43b9b475b375b793b783b573b7a8b375ba93b793b375b793b375b792b26597a392a3b573b78192a0a9b8b7a8ba81b1988793b193987391738173a94097409140b39887939873a273527390735371a051503140313270974087a375a390735073a371537143717031
private theorem box27686_27_gram650_checked : box27686_27_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram649_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram650_run (by decide +kernel)

private def box27686_27_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram649_right.bind (run row27686Orientation.signs 16 0xba818793b193917381739740b398879398739073974087a3a341403143717031))).map Grid.toRows)
private def box27686_27_gram651_run0 : Option (Grid 12) := box27686_27_gram651_run0Rows.map Grid.ofRows
private theorem box27686_27_gram651_run0_eq : (box27686_27_gram649_right.bind (run row27686Orientation.signs 16 0xba818793b193917381739740b398879398739073974087a3a341403143717031)) = box27686_27_gram651_run0 := by decide +kernel

private theorem box27686_27_gram651_run : box27686_27_gram649_right.bind (run row27686Orientation.signs 16 0xba818793b193917381739740b398879398739073974087a3a341403143717031) = box27686_27_gram651_run0 :=
  box27686_27_gram651_run0_eq

private def box27686_27_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram651_run0 0 0 1 7 (-112947225877597) false).map Grid.toRows)
private def box27686_27_gram651_left : Option (Grid 12) := box27686_27_gram651_leftRows.map Grid.ofRows
private theorem box27686_27_gram651_left_eq : splitChild? row27686Orientation.signs box27686_27_gram651_run0 0 0 1 7 (-112947225877597) false = box27686_27_gram651_left := by decide +kernel

private def box27686_27_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram651_run0 0 0 1 7 (-112947225877597) true).map Grid.toRows)
private def box27686_27_gram651_right : Option (Grid 12) := box27686_27_gram651_rightRows.map Grid.ofRows
private theorem box27686_27_gram651_right_eq : splitChild? row27686Orientation.signs box27686_27_gram651_run0 0 0 1 7 (-112947225877597) true = box27686_27_gram651_right := by decide +kernel

private def box27686_27_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram651_left.bind (run row27686Orientation.signs 26 0xb265b573b2735273b753b3a9a9b8b7a887939873b573ba81b78153713270a9409740b198b193a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram652_run0 : Option (Grid 12) := box27686_27_gram652_run0Rows.map Grid.ofRows
private theorem box27686_27_gram652_run0_eq : (box27686_27_gram651_left.bind (run row27686Orientation.signs 26 0xb265b573b2735273b753b3a9a9b8b7a887939873b573ba81b78153713270a9409740b198b193a073914375a1a471a37143717031)) = box27686_27_gram652_run0 := by decide +kernel

private theorem box27686_27_gram652_run : box27686_27_gram651_left.bind (run row27686Orientation.signs 26 0xb265b573b2735273b753b3a9a9b8b7a887939873b573ba81b78153713270a9409740b198b193a073914375a1a471a37143717031) = box27686_27_gram652_run0 :=
  box27686_27_gram652_run0_eq

def box27686_27_gram652 : Tree 12 := .close 26 0xb265b573b2735273b753b3a9a9b8b7a887939873b573ba81b78153713270a9409740b198b193a073914375a1a471a37143717031
private theorem box27686_27_gram652_checked : box27686_27_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram651_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram652_run (by decide +kernel)

private def box27686_27_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram651_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b78153713270a9409740b7a8b19887a3b1938173a0739073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram653_run0 : Option (Grid 12) := box27686_27_gram653_run0Rows.map Grid.ofRows
private theorem box27686_27_gram653_run0_eq : (box27686_27_gram651_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b78153713270a9409740b7a8b19887a3b1938173a0739073914375a1a471a37143717031)) = box27686_27_gram653_run0 := by decide +kernel

private theorem box27686_27_gram653_run : box27686_27_gram651_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b78153713270a9409740b7a8b19887a3b1938173a0739073914375a1a471a37143717031) = box27686_27_gram653_run0 :=
  box27686_27_gram653_run0_eq

def box27686_27_gram653 : Tree 12 := .close 32 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b78153713270a9409740b7a8b19887a3b1938173a0739073914375a1a471a37143717031
private theorem box27686_27_gram653_checked : box27686_27_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram651_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram653_run (by decide +kernel)

def box27686_27_gram651 : Tree 12 := .split 16 0xba818793b193917381739740b398879398739073974087a3a341403143717031 1 7 (-112947225877597) box27686_27_gram652 box27686_27_gram653
private theorem box27686_27_gram651_checked : box27686_27_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram649_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram651_run box27686_27_gram651_left_eq box27686_27_gram651_right_eq box27686_27_gram652_checked box27686_27_gram653_checked

def box27686_27_gram649 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-8911222923936) box27686_27_gram650 box27686_27_gram651
private theorem box27686_27_gram649_checked : box27686_27_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram648_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram649_run box27686_27_gram649_left_eq box27686_27_gram649_right_eq box27686_27_gram650_checked box27686_27_gram651_checked

private def box27686_27_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram648_right.bind (run row27686Orientation.signs 3 0x75a1a471a371))).map Grid.toRows)
private def box27686_27_gram654_run0 : Option (Grid 12) := box27686_27_gram654_run0Rows.map Grid.ofRows
private theorem box27686_27_gram654_run0_eq : (box27686_27_gram648_right.bind (run row27686Orientation.signs 3 0x75a1a471a371)) = box27686_27_gram654_run0 := by decide +kernel

private theorem box27686_27_gram654_run : box27686_27_gram648_right.bind (run row27686Orientation.signs 3 0x75a1a471a371) = box27686_27_gram654_run0 :=
  box27686_27_gram654_run0_eq

private def box27686_27_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram654_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram654_left : Option (Grid 12) := box27686_27_gram654_leftRows.map Grid.ofRows
private theorem box27686_27_gram654_left_eq : splitChild? row27686Orientation.signs box27686_27_gram654_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram654_left := by decide +kernel

private def box27686_27_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram654_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram654_right : Option (Grid 12) := box27686_27_gram654_rightRows.map Grid.ofRows
private theorem box27686_27_gram654_right_eq : splitChild? row27686Orientation.signs box27686_27_gram654_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram654_right := by decide +kernel

private def box27686_27_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram654_left.bind (run row27686Orientation.signs 27 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b1988793b193ba83b3989873917381733270974087a3a37153717031))).map Grid.toRows)
private def box27686_27_gram655_run0 : Option (Grid 12) := box27686_27_gram655_run0Rows.map Grid.ofRows
private theorem box27686_27_gram655_run0_eq : (box27686_27_gram654_left.bind (run row27686Orientation.signs 27 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b1988793b193ba83b3989873917381733270974087a3a37153717031)) = box27686_27_gram655_run0 := by decide +kernel

private theorem box27686_27_gram655_run : box27686_27_gram654_left.bind (run row27686Orientation.signs 27 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b1988793b193ba83b3989873917381733270974087a3a37153717031) = box27686_27_gram655_run0 :=
  box27686_27_gram655_run0_eq

def box27686_27_gram655 : Tree 12 := .close 27 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b1988793b193ba83b3989873917381733270974087a3a37153717031
private theorem box27686_27_gram655_checked : box27686_27_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram654_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram655_run (by decide +kernel)

private def box27686_27_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram654_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b398b1988793b193ba839873917381739740b39887a38793978398735371a34140313270974087a343717031))).map Grid.toRows)
private def box27686_27_gram656_run0 : Option (Grid 12) := box27686_27_gram656_run0Rows.map Grid.ofRows
private theorem box27686_27_gram656_run0_eq : (box27686_27_gram654_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b398b1988793b193ba839873917381739740b39887a38793978398735371a34140313270974087a343717031)) = box27686_27_gram656_run0 := by decide +kernel

private def box27686_27_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram656_run0.bind (run row27686Orientation.signs 3 0x52b6b573b732))).map Grid.toRows)
private def box27686_27_gram656_run32 : Option (Grid 12) := box27686_27_gram656_run32Rows.map Grid.ofRows
private theorem box27686_27_gram656_run32_eq : (box27686_27_gram656_run0.bind (run row27686Orientation.signs 3 0x52b6b573b732)) = box27686_27_gram656_run32 := by decide +kernel

private theorem box27686_27_gram656_run : box27686_27_gram654_right.bind (run row27686Orientation.signs 35 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b398b1988793b193ba839873917381739740b39887a38793978398735371a34140313270974087a343717031) = box27686_27_gram656_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b398b1988793b193ba839873917381739740b39887a38793978398735371a34140313270974087a343717031 box27686_27_gram656_run0_eq (box27686_27_gram656_run32_eq)

def box27686_27_gram656 : Tree 12 := .close 35 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b398b1988793b193ba839873917381739740b39887a38793978398735371a34140313270974087a343717031
private theorem box27686_27_gram656_checked : box27686_27_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram654_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram656_run (by decide +kernel)

def box27686_27_gram654 : Tree 12 := .split 3 0x75a1a471a371 3 7 (-8911222923936) box27686_27_gram655 box27686_27_gram656
private theorem box27686_27_gram654_checked : box27686_27_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram648_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram654_run box27686_27_gram654_left_eq box27686_27_gram654_right_eq box27686_27_gram655_checked box27686_27_gram656_checked

def box27686_27_gram648 : Tree 12 := .split 13 0x98408493987184714031974087a384738073a371437197417031 1 10 (151925859858502) box27686_27_gram649 box27686_27_gram654
private theorem box27686_27_gram648_checked : box27686_27_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram647_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram648_run box27686_27_gram648_left_eq box27686_27_gram648_right_eq box27686_27_gram649_checked box27686_27_gram654_checked

private def box27686_27_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram647_right.bind (run row27686Orientation.signs 18 0x98408493984098a38471973140313270a94084a787a3a073807387a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram657_run0 : Option (Grid 12) := box27686_27_gram657_run0Rows.map Grid.ofRows
private theorem box27686_27_gram657_run0_eq : (box27686_27_gram647_right.bind (run row27686Orientation.signs 18 0x98408493984098a38471973140313270a94084a787a3a073807387a1a471a37143717031)) = box27686_27_gram657_run0 := by decide +kernel

private theorem box27686_27_gram657_run : box27686_27_gram647_right.bind (run row27686Orientation.signs 18 0x98408493984098a38471973140313270a94084a787a3a073807387a1a471a37143717031) = box27686_27_gram657_run0 :=
  box27686_27_gram657_run0_eq

private def box27686_27_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram657_run0 0 0 1 10 (151925859858502) false).map Grid.toRows)
private def box27686_27_gram657_left : Option (Grid 12) := box27686_27_gram657_leftRows.map Grid.ofRows
private theorem box27686_27_gram657_left_eq : splitChild? row27686Orientation.signs box27686_27_gram657_run0 0 0 1 10 (151925859858502) false = box27686_27_gram657_left := by decide +kernel

private def box27686_27_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram657_run0 0 0 1 10 (151925859858502) true).map Grid.toRows)
private def box27686_27_gram657_right : Option (Grid 12) := box27686_27_gram657_rightRows.map Grid.ofRows
private theorem box27686_27_gram657_right_eq : splitChild? row27686Orientation.signs box27686_27_gram657_run0 0 0 1 10 (151925859858502) true = box27686_27_gram657_right := by decide +kernel

private def box27686_27_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram657_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_27_gram658_run0 : Option (Grid 12) := box27686_27_gram658_run0Rows.map Grid.ofRows
private theorem box27686_27_gram658_run0_eq : (box27686_27_gram657_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_27_gram658_run0 := by decide +kernel

private theorem box27686_27_gram658_run : box27686_27_gram657_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_27_gram658_run0 :=
  box27686_27_gram658_run0_eq

private def box27686_27_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram658_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram658_left : Option (Grid 12) := box27686_27_gram658_leftRows.map Grid.ofRows
private theorem box27686_27_gram658_left_eq : splitChild? row27686Orientation.signs box27686_27_gram658_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram658_left := by decide +kernel

private def box27686_27_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram658_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram658_right : Option (Grid 12) := box27686_27_gram658_rightRows.map Grid.ofRows
private theorem box27686_27_gram658_right_eq : splitChild? row27686Orientation.signs box27686_27_gram658_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram658_right := by decide +kernel

private def box27686_27_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram658_left.bind (run row27686Orientation.signs 20 0x879398739740632090a352736052a05150314031327087a375a3a98352735073a371537143717031))).map Grid.toRows)
private def box27686_27_gram659_run0 : Option (Grid 12) := box27686_27_gram659_run0Rows.map Grid.ofRows
private theorem box27686_27_gram659_run0_eq : (box27686_27_gram658_left.bind (run row27686Orientation.signs 20 0x879398739740632090a352736052a05150314031327087a375a3a98352735073a371537143717031)) = box27686_27_gram659_run0 := by decide +kernel

private theorem box27686_27_gram659_run : box27686_27_gram658_left.bind (run row27686Orientation.signs 20 0x879398739740632090a352736052a05150314031327087a375a3a98352735073a371537143717031) = box27686_27_gram659_run0 :=
  box27686_27_gram659_run0_eq

private def box27686_27_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram659_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram659_left : Option (Grid 12) := box27686_27_gram659_leftRows.map Grid.ofRows
private theorem box27686_27_gram659_left_eq : splitChild? row27686Orientation.signs box27686_27_gram659_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram659_left := by decide +kernel

private def box27686_27_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram659_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram659_right : Option (Grid 12) := box27686_27_gram659_rightRows.map Grid.ofRows
private theorem box27686_27_gram659_right_eq : splitChild? row27686Orientation.signs box27686_27_gram659_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram659_right := by decide +kernel

private def box27686_27_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram659_left.bind (run row27686Orientation.signs 32 0x8652853286918251914086b985b996b8b59895b6529661a592a398739673b57395738573917376926352763285715371a6218621632192a0a940974086b9b39861a5b79492a38793b78390839873a2738273527381732173a653635296718741804140313270a940974061a587a375a390a3849352738173a0738073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram660_run0 : Option (Grid 12) := box27686_27_gram660_run0Rows.map Grid.ofRows
private theorem box27686_27_gram660_run0_eq : (box27686_27_gram659_left.bind (run row27686Orientation.signs 32 0x8652853286918251914086b985b996b8b59895b6529661a592a398739673b57395738573917376926352763285715371a6218621632192a0a940974086b9b39861a5b79492a38793b78390839873a2738273527381732173a653635296718741804140313270a940974061a587a375a390a3849352738173a0738073a65376539143635275a1a471a3716371537143717031)) = box27686_27_gram660_run0 := by decide +kernel

private def box27686_27_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram660_run0.bind (run row27686Orientation.signs 32 0x8652853286918251914086b985b996b8b59895b6529661a592a398739673b57395738573917376926352763285715371a6218621632192a0a940974086b9b39861a5b79492a38793b78390839873a2738273))).map Grid.toRows)
private def box27686_27_gram660_run32 : Option (Grid 12) := box27686_27_gram660_run32Rows.map Grid.ofRows
private theorem box27686_27_gram660_run32_eq : (box27686_27_gram660_run0.bind (run row27686Orientation.signs 32 0x8652853286918251914086b985b996b8b59895b6529661a592a398739673b57395738573917376926352763285715371a6218621632192a0a940974086b9b39861a5b79492a38793b78390839873a2738273)) = box27686_27_gram660_run32 := by decide +kernel

private def box27686_27_gram660_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram660_run32.bind (run row27686Orientation.signs 9 0x8652853286918251914086b985b996b8b598))).map Grid.toRows)
private def box27686_27_gram660_run64 : Option (Grid 12) := box27686_27_gram660_run64Rows.map Grid.ofRows
private theorem box27686_27_gram660_run64_eq : (box27686_27_gram660_run32.bind (run row27686Orientation.signs 9 0x8652853286918251914086b985b996b8b598)) = box27686_27_gram660_run64 := by decide +kernel

private theorem box27686_27_gram660_run : box27686_27_gram659_left.bind (run row27686Orientation.signs 73 0x8652853286918251914086b985b996b8b59895b6529661a592a398739673b57395738573917376926352763285715371a6218621632192a0a940974086b9b39861a5b79492a38793b78390839873a2738273527381732173a653635296718741804140313270a940974061a587a375a390a3849352738173a0738073a65376539143635275a1a471a3716371537143717031) = box27686_27_gram660_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x8652853286918251914086b985b996b8b59895b6529661a592a398739673b57395738573917376926352763285715371a6218621632192a0a940974086b9b39861a5b79492a38793b78390839873a2738273527381732173a653635296718741804140313270a940974061a587a375a390a3849352738173a0738073a65376539143635275a1a471a3716371537143717031 box27686_27_gram660_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x8652853286918251914086b985b996b8b59895b6529661a592a398739673b57395738573917376926352763285715371a6218621632192a0a940974086b9b39861a5b79492a38793b78390839873a2738273 box27686_27_gram660_run32_eq (box27686_27_gram660_run64_eq))

def box27686_27_gram660 : Tree 12 := .close 73 0x8652853286918251914086b985b996b8b59895b6529661a592a398739673b57395738573917376926352763285715371a6218621632192a0a940974086b9b39861a5b79492a38793b78390839873a2738273527381732173a653635296718741804140313270a940974061a587a375a390a3849352738173a0738073a65376539143635275a1a471a3716371537143717031
private theorem box27686_27_gram660_checked : box27686_27_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram659_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram660_run (by decide +kernel)

private def box27686_27_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram659_right.bind (run row27686Orientation.signs 32 0x529692a3967395737692635276325371632192a0a9409740961061a575a392a3a27352732173a653635260525371503140313270a940914090a3a9835273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram661_run0 : Option (Grid 12) := box27686_27_gram661_run0Rows.map Grid.ofRows
private theorem box27686_27_gram661_run0_eq : (box27686_27_gram659_right.bind (run row27686Orientation.signs 32 0x529692a3967395737692635276325371632192a0a9409740961061a575a392a3a27352732173a653635260525371503140313270a940914090a3a9835273a07375a1a471a371537143717031)) = box27686_27_gram661_run0 := by decide +kernel

private def box27686_27_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram661_run0.bind (run row27686Orientation.signs 6 0x529692a39673957376926352))).map Grid.toRows)
private def box27686_27_gram661_run32 : Option (Grid 12) := box27686_27_gram661_run32Rows.map Grid.ofRows
private theorem box27686_27_gram661_run32_eq : (box27686_27_gram661_run0.bind (run row27686Orientation.signs 6 0x529692a39673957376926352)) = box27686_27_gram661_run32 := by decide +kernel

private theorem box27686_27_gram661_run : box27686_27_gram659_right.bind (run row27686Orientation.signs 38 0x529692a3967395737692635276325371632192a0a9409740961061a575a392a3a27352732173a653635260525371503140313270a940914090a3a9835273a07375a1a471a371537143717031) = box27686_27_gram661_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x529692a3967395737692635276325371632192a0a9409740961061a575a392a3a27352732173a653635260525371503140313270a940914090a3a9835273a07375a1a471a371537143717031 box27686_27_gram661_run0_eq (box27686_27_gram661_run32_eq)

def box27686_27_gram661 : Tree 12 := .close 38 0x529692a3967395737692635276325371632192a0a9409740961061a575a392a3a27352732173a653635260525371503140313270a940914090a3a9835273a07375a1a471a371537143717031
private theorem box27686_27_gram661_checked : box27686_27_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram659_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram661_run (by decide +kernel)

def box27686_27_gram659 : Tree 12 := .split 20 0x879398739740632090a352736052a05150314031327087a375a3a98352735073a371537143717031 1 7 (-101651607059011) box27686_27_gram660 box27686_27_gram661
private theorem box27686_27_gram659_checked : box27686_27_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram658_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram659_run box27686_27_gram659_left_eq box27686_27_gram659_right_eq box27686_27_gram660_checked box27686_27_gram661_checked

private def box27686_27_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram658_right.bind (run row27686Orientation.signs 12 0x6320527360524031327075a3527350735371437170313270))).map Grid.toRows)
private def box27686_27_gram662_run0 : Option (Grid 12) := box27686_27_gram662_run0Rows.map Grid.ofRows
private theorem box27686_27_gram662_run0_eq : (box27686_27_gram658_right.bind (run row27686Orientation.signs 12 0x6320527360524031327075a3527350735371437170313270)) = box27686_27_gram662_run0 := by decide +kernel

private theorem box27686_27_gram662_run : box27686_27_gram658_right.bind (run row27686Orientation.signs 12 0x6320527360524031327075a3527350735371437170313270) = box27686_27_gram662_run0 :=
  box27686_27_gram662_run0_eq

private def box27686_27_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram662_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram662_left : Option (Grid 12) := box27686_27_gram662_leftRows.map Grid.ofRows
private theorem box27686_27_gram662_left_eq : splitChild? row27686Orientation.signs box27686_27_gram662_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram662_left := by decide +kernel

private def box27686_27_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram662_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram662_right : Option (Grid 12) := box27686_27_gram662_rightRows.map Grid.ofRows
private theorem box27686_27_gram662_right_eq : splitChild? row27686Orientation.signs box27686_27_gram662_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram662_right := by decide +kernel

private def box27686_27_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram662_left.bind (run row27686Orientation.signs 32 0x96529261962196b895b6529661a592a398739673b573957352739173a62196218621632192a0a940974086b9b39861a5b7839873a2738273817321739073967187414031a6213270974061a587a390a38493a2732173a073a65376539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram663_run0 : Option (Grid 12) := box27686_27_gram663_run0Rows.map Grid.ofRows
private theorem box27686_27_gram663_run0_eq : (box27686_27_gram662_left.bind (run row27686Orientation.signs 32 0x96529261962196b895b6529661a592a398739673b573957352739173a62196218621632192a0a940974086b9b39861a5b7839873a2738273817321739073967187414031a6213270974061a587a390a38493a2732173a073a65376539143635275a1a3716371537143717031)) = box27686_27_gram663_run0 := by decide +kernel

private def box27686_27_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram663_run0.bind (run row27686Orientation.signs 22 0x96529261962196b895b6529661a592a398739673b573957352739173a62196218621632192a0a940974086b9))).map Grid.toRows)
private def box27686_27_gram663_run32 : Option (Grid 12) := box27686_27_gram663_run32Rows.map Grid.ofRows
private theorem box27686_27_gram663_run32_eq : (box27686_27_gram663_run0.bind (run row27686Orientation.signs 22 0x96529261962196b895b6529661a592a398739673b573957352739173a62196218621632192a0a940974086b9)) = box27686_27_gram663_run32 := by decide +kernel

private theorem box27686_27_gram663_run : box27686_27_gram662_left.bind (run row27686Orientation.signs 54 0x96529261962196b895b6529661a592a398739673b573957352739173a62196218621632192a0a940974086b9b39861a5b7839873a2738273817321739073967187414031a6213270974061a587a390a38493a2732173a073a65376539143635275a1a3716371537143717031) = box27686_27_gram663_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x96529261962196b895b6529661a592a398739673b573957352739173a62196218621632192a0a940974086b9b39861a5b7839873a2738273817321739073967187414031a6213270974061a587a390a38493a2732173a073a65376539143635275a1a3716371537143717031 box27686_27_gram663_run0_eq (box27686_27_gram663_run32_eq)

def box27686_27_gram663 : Tree 12 := .close 54 0x96529261962196b895b6529661a592a398739673b573957352739173a62196218621632192a0a940974086b9b39861a5b7839873a2738273817321739073967187414031a6213270974061a587a390a38493a2732173a073a65376539143635275a1a3716371537143717031
private theorem box27686_27_gram663_checked : box27686_27_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram662_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram663_run (by decide +kernel)

private def box27686_27_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram662_right.bind (run row27686Orientation.signs 32 0x8621619086b960a996b898b661a5987396739173817376926352605276325031a62186216321974086b961a592a390a387939873a2738273527381732173a653635296715371403192a03270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram664_run0 : Option (Grid 12) := box27686_27_gram664_run0Rows.map Grid.ofRows
private theorem box27686_27_gram664_run0_eq : (box27686_27_gram662_right.bind (run row27686Orientation.signs 32 0x8621619086b960a996b898b661a5987396739173817376926352605276325031a62186216321974086b961a592a390a387939873a2738273527381732173a653635296715371403192a03270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_27_gram664_run0 := by decide +kernel

private def box27686_27_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram664_run0.bind (run row27686Orientation.signs 26 0x8621619086b960a996b898b661a5987396739173817376926352605276325031a62186216321974086b961a592a390a387939873))).map Grid.toRows)
private def box27686_27_gram664_run32 : Option (Grid 12) := box27686_27_gram664_run32Rows.map Grid.ofRows
private theorem box27686_27_gram664_run32_eq : (box27686_27_gram664_run0.bind (run row27686Orientation.signs 26 0x8621619086b960a996b898b661a5987396739173817376926352605276325031a62186216321974086b961a592a390a387939873)) = box27686_27_gram664_run32 := by decide +kernel

private theorem box27686_27_gram664_run : box27686_27_gram662_right.bind (run row27686Orientation.signs 58 0x8621619086b960a996b898b661a5987396739173817376926352605276325031a62186216321974086b961a592a390a387939873a2738273527381732173a653635296715371403192a03270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031) = box27686_27_gram664_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x8621619086b960a996b898b661a5987396739173817376926352605276325031a62186216321974086b961a592a390a387939873a2738273527381732173a653635296715371403192a03270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031 box27686_27_gram664_run0_eq (box27686_27_gram664_run32_eq)

def box27686_27_gram664 : Tree 12 := .close 58 0x8621619086b960a996b898b661a5987396739173817376926352605276325031a62186216321974086b961a592a390a387939873a2738273527381732173a653635296715371403192a03270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_27_gram664_checked : box27686_27_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram662_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram664_run (by decide +kernel)

def box27686_27_gram662 : Tree 12 := .split 12 0x6320527360524031327075a3527350735371437170313270 1 7 (-101651607059011) box27686_27_gram663 box27686_27_gram664
private theorem box27686_27_gram662_checked : box27686_27_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram662_run box27686_27_gram662_left_eq box27686_27_gram662_right_eq box27686_27_gram663_checked box27686_27_gram664_checked

def box27686_27_gram658 : Tree 12 := .split 1 0x75a1 3 7 (-8911222923936) box27686_27_gram659 box27686_27_gram662
private theorem box27686_27_gram658_checked : box27686_27_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram657_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram658_run box27686_27_gram658_left_eq box27686_27_gram658_right_eq box27686_27_gram659_checked box27686_27_gram662_checked

private def box27686_27_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram657_right.bind (run row27686Orientation.signs 20 0xa27332a0a940632090a3a2736052a031503132a0a940a27352735371a341a03187a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram665_run0 : Option (Grid 12) := box27686_27_gram665_run0Rows.map Grid.ofRows
private theorem box27686_27_gram665_run0_eq : (box27686_27_gram657_right.bind (run row27686Orientation.signs 20 0xa27332a0a940632090a3a2736052a031503132a0a940a27352735371a341a03187a175a1a471a371)) = box27686_27_gram665_run0 := by decide +kernel

private theorem box27686_27_gram665_run : box27686_27_gram657_right.bind (run row27686Orientation.signs 20 0xa27332a0a940632090a3a2736052a031503132a0a940a27352735371a341a03187a175a1a471a371) = box27686_27_gram665_run0 :=
  box27686_27_gram665_run0_eq

private def box27686_27_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram665_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram665_left : Option (Grid 12) := box27686_27_gram665_leftRows.map Grid.ofRows
private theorem box27686_27_gram665_left_eq : splitChild? row27686Orientation.signs box27686_27_gram665_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram665_left := by decide +kernel

private def box27686_27_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram665_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram665_right : Option (Grid 12) := box27686_27_gram665_rightRows.map Grid.ofRows
private theorem box27686_27_gram665_right_eq : splitChild? row27686Orientation.signs box27686_27_gram665_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram665_right := by decide +kernel

private def box27686_27_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram665_left.bind (run row27686Orientation.signs 32 0x9265957497539562965296b895b696218621961086b961a592a39873b5739573a2738273527381732173a6536352605287a19671503192a032a0a94097409140b39861a5b79490a3b7839873a273527391738173a6537653635287a154715371a031403132a0a9409740a67587a375a381a390a3a2735273a073a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram666_run0 : Option (Grid 12) := box27686_27_gram666_run0Rows.map Grid.ofRows
private theorem box27686_27_gram666_run0_eq : (box27686_27_gram665_left.bind (run row27686Orientation.signs 32 0x9265957497539562965296b895b696218621961086b961a592a39873b5739573a2738273527381732173a6536352605287a19671503192a032a0a94097409140b39861a5b79490a3b7839873a273527391738173a6537653635287a154715371a031403132a0a9409740a67587a375a381a390a3a2735273a073a3715371437170313270)) = box27686_27_gram666_run0 := by decide +kernel

private def box27686_27_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram666_run0.bind (run row27686Orientation.signs 32 0x9265957497539562965296b895b696218621961086b961a592a39873b5739573a2738273527381732173a6536352605287a19671503192a032a0a94097409140b39861a5))).map Grid.toRows)
private def box27686_27_gram666_run32 : Option (Grid 12) := box27686_27_gram666_run32Rows.map Grid.ofRows
private theorem box27686_27_gram666_run32_eq : (box27686_27_gram666_run0.bind (run row27686Orientation.signs 32 0x9265957497539562965296b895b696218621961086b961a592a39873b5739573a2738273527381732173a6536352605287a19671503192a032a0a94097409140b39861a5)) = box27686_27_gram666_run32 := by decide +kernel

private def box27686_27_gram666_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram666_run32.bind (run row27686Orientation.signs 2 0x92659574))).map Grid.toRows)
private def box27686_27_gram666_run64 : Option (Grid 12) := box27686_27_gram666_run64Rows.map Grid.ofRows
private theorem box27686_27_gram666_run64_eq : (box27686_27_gram666_run32.bind (run row27686Orientation.signs 2 0x92659574)) = box27686_27_gram666_run64 := by decide +kernel

private theorem box27686_27_gram666_run : box27686_27_gram665_left.bind (run row27686Orientation.signs 66 0x9265957497539562965296b895b696218621961086b961a592a39873b5739573a2738273527381732173a6536352605287a19671503192a032a0a94097409140b39861a5b79490a3b7839873a273527391738173a6537653635287a154715371a031403132a0a9409740a67587a375a381a390a3a2735273a073a3715371437170313270) = box27686_27_gram666_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x9265957497539562965296b895b696218621961086b961a592a39873b5739573a2738273527381732173a6536352605287a19671503192a032a0a94097409140b39861a5b79490a3b7839873a273527391738173a6537653635287a154715371a031403132a0a9409740a67587a375a381a390a3a2735273a073a3715371437170313270 box27686_27_gram666_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x9265957497539562965296b895b696218621961086b961a592a39873b5739573a2738273527381732173a6536352605287a19671503192a032a0a94097409140b39861a5 box27686_27_gram666_run32_eq (box27686_27_gram666_run64_eq))

def box27686_27_gram666 : Tree 12 := .close 66 0x9265957497539562965296b895b696218621961086b961a592a39873b5739573a2738273527381732173a6536352605287a19671503192a032a0a94097409140b39861a5b79490a3b7839873a273527391738173a6537653635287a154715371a031403132a0a9409740a67587a375a381a390a3a2735273a073a3715371437170313270
private theorem box27686_27_gram666_checked : box27686_27_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram665_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram666_run (by decide +kernel)

private def box27686_27_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram665_right.bind (run row27686Orientation.signs 32 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba819671a621862132a086b9b39861a5b79492a390a3b193b7839873a2738273917381732173a6537692635287a19671a03192a032a0a94097409140b3a8b39861a587a392a390a39873a27352738173a6537653635287a154715371a341403132a0a9409740a67587a375a390a3a27352738173a0739143637153714371703132a0))).map Grid.toRows)
private def box27686_27_gram667_run0 : Option (Grid 12) := box27686_27_gram667_run0Rows.map Grid.ofRows
private theorem box27686_27_gram667_run0_eq : (box27686_27_gram665_right.bind (run row27686Orientation.signs 32 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba819671a621862132a086b9b39861a5b79492a390a3b193b7839873a2738273917381732173a6537692635287a19671a03192a032a0a94097409140b3a8b39861a587a392a390a39873a27352738173a6537653635287a154715371a341403132a0a9409740a67587a375a390a3a27352738173a0739143637153714371703132a0)) = box27686_27_gram667_run0 := by decide +kernel

private def box27686_27_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram667_run0.bind (run row27686Orientation.signs 32 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba819671a621862132a086b9b39861a5b79492a390a3b193b7839873a2738273917381732173a6537692635287a19671a03192a032a0a94097409140b3a8b39861a5))).map Grid.toRows)
private def box27686_27_gram667_run32 : Option (Grid 12) := box27686_27_gram667_run32Rows.map Grid.ofRows
private theorem box27686_27_gram667_run32_eq : (box27686_27_gram667_run0.bind (run row27686Orientation.signs 32 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba819671a621862132a086b9b39861a5b79492a390a3b193b7839873a2738273917381732173a6537692635287a19671a03192a032a0a94097409140b3a8b39861a5)) = box27686_27_gram667_run32 := by decide +kernel

private def box27686_27_gram667_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram667_run32.bind (run row27686Orientation.signs 32 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba81))).map Grid.toRows)
private def box27686_27_gram667_run64 : Option (Grid 12) := box27686_27_gram667_run64Rows.map Grid.ofRows
private theorem box27686_27_gram667_run64_eq : (box27686_27_gram667_run32.bind (run row27686Orientation.signs 32 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba81)) = box27686_27_gram667_run64 := by decide +kernel

private def box27686_27_gram667_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram667_run64.bind (run row27686Orientation.signs 2 0x97545493))).map Grid.toRows)
private def box27686_27_gram667_run96 : Option (Grid 12) := box27686_27_gram667_run96Rows.map Grid.ofRows
private theorem box27686_27_gram667_run96_eq : (box27686_27_gram667_run64.bind (run row27686Orientation.signs 2 0x97545493)) = box27686_27_gram667_run96 := by decide +kernel

private theorem box27686_27_gram667_run : box27686_27_gram665_right.bind (run row27686Orientation.signs 98 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba819671a621862132a086b9b39861a5b79492a390a3b193b7839873a2738273917381732173a6537692635287a19671a03192a032a0a94097409140b3a8b39861a587a392a390a39873a27352738173a6537653635287a154715371a341403132a0a9409740a67587a375a390a3a27352738173a0739143637153714371703132a0) = box27686_27_gram667_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba819671a621862132a086b9b39861a5b79492a390a3b193b7839873a2738273917381732173a6537692635287a19671a03192a032a0a94097409140b3a8b39861a587a392a390a39873a27352738173a6537653635287a154715371a341403132a0a9409740a67587a375a390a3a27352738173a0739143637153714371703132a0 box27686_27_gram667_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba819671a621862132a086b9b39861a5b79492a390a3b193b7839873a2738273917381732173a6537692635287a19671a03192a032a0a94097409140b3a8b39861a5 box27686_27_gram667_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba81 box27686_27_gram667_run64_eq (box27686_27_gram667_run96_eq)))

def box27686_27_gram667 : Tree 12 := .close 98 0x9754549397539562965296b895b692a39673b573a2735273b792769263529621862192a032a0a94086b996b8b7a861a5b265b5739573a273827352738173217387a1ba819671a621862132a086b9b39861a5b79492a390a3b193b7839873a2738273917381732173a6537692635287a19671a03192a032a0a94097409140b3a8b39861a587a392a390a39873a27352738173a6537653635287a154715371a341403132a0a9409740a67587a375a390a3a27352738173a0739143637153714371703132a0
private theorem box27686_27_gram667_checked : box27686_27_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram665_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram667_run (by decide +kernel)

def box27686_27_gram665 : Tree 12 := .split 20 0xa27332a0a940632090a3a2736052a031503132a0a940a27352735371a341a03187a175a1a471a371 3 7 (-8911222923936) box27686_27_gram666 box27686_27_gram667
private theorem box27686_27_gram665_checked : box27686_27_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram657_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram665_run box27686_27_gram665_left_eq box27686_27_gram665_right_eq box27686_27_gram666_checked box27686_27_gram667_checked

def box27686_27_gram657 : Tree 12 := .split 18 0x98408493984098a38471973140313270a94084a787a3a073807387a1a471a37143717031 1 10 (151925859858502) box27686_27_gram658 box27686_27_gram665
private theorem box27686_27_gram657_checked : box27686_27_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram647_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram657_run box27686_27_gram657_left_eq box27686_27_gram657_right_eq box27686_27_gram658_checked box27686_27_gram665_checked

def box27686_27_gram647 : Tree 12 := .split 1 0x87a3 1 7 (-107299416468304) box27686_27_gram648 box27686_27_gram657
theorem box27686_27_gram647_checked : box27686_27_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram631_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram647_run box27686_27_gram647_left_eq box27686_27_gram647_right_eq box27686_27_gram648_checked box27686_27_gram657_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
