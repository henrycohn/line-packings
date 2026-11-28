module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram648_run : box27686_6_gram608_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram608_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram608_right

private def box27686_6_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram608_right 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram648_left : Option (Grid 12) := box27686_6_gram648_leftRows.map Grid.ofRows
private theorem box27686_6_gram648_left_eq : splitChild? row27686Orientation.signs box27686_6_gram608_right 0 0 1 7 (-87423006527693) false = box27686_6_gram648_left := by decide +kernel

private def box27686_6_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram608_right 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram648_right : Option (Grid 12) := box27686_6_gram648_rightRows.map Grid.ofRows
private theorem box27686_6_gram648_right_eq : splitChild? row27686Orientation.signs box27686_6_gram608_right 0 0 1 7 (-87423006527693) true = box27686_6_gram648_right := by decide +kernel

private def box27686_6_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram648_left.bind (run row27686Orientation.signs 11 0x403143714351a94197419173507375a1a47154717031))).map Grid.toRows)
private def box27686_6_gram649_run0 : Option (Grid 12) := box27686_6_gram649_run0Rows.map Grid.ofRows
private theorem box27686_6_gram649_run0_eq : (box27686_6_gram648_left.bind (run row27686Orientation.signs 11 0x403143714351a94197419173507375a1a47154717031)) = box27686_6_gram649_run0 := by decide +kernel

private theorem box27686_6_gram649_run : box27686_6_gram648_left.bind (run row27686Orientation.signs 11 0x403143714351a94197419173507375a1a47154717031) = box27686_6_gram649_run0 :=
  box27686_6_gram649_run0_eq

private def box27686_6_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram649_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram649_left : Option (Grid 12) := box27686_6_gram649_leftRows.map Grid.ofRows
private theorem box27686_6_gram649_left_eq : splitChild? row27686Orientation.signs box27686_6_gram649_run0 0 0 1 10 (134486167441727) false = box27686_6_gram649_left := by decide +kernel

private def box27686_6_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram649_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram649_right : Option (Grid 12) := box27686_6_gram649_rightRows.map Grid.ofRows
private theorem box27686_6_gram649_right_eq : splitChild? row27686Orientation.signs box27686_6_gram649_run0 0 0 1 10 (134486167441727) true = box27686_6_gram649_right := by decide +kernel

private def box27686_6_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram649_left.bind (run row27686Orientation.signs 32 0x71a881939873917387a1874197318490819091749783807387a18193984084a787418193984084a791738741a490917497a38493a98398a084a0984084a58493a98385738073a94087a3a073a34154a1a471a051))).map Grid.toRows)
private def box27686_6_gram650_run0 : Option (Grid 12) := box27686_6_gram650_run0Rows.map Grid.ofRows
private theorem box27686_6_gram650_run0_eq : (box27686_6_gram649_left.bind (run row27686Orientation.signs 32 0x71a881939873917387a1874197318490819091749783807387a18193984084a787418193984084a791738741a490917497a38493a98398a084a0984084a58493a98385738073a94087a3a073a34154a1a471a051)) = box27686_6_gram650_run0 := by decide +kernel

private def box27686_6_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram650_run0.bind (run row27686Orientation.signs 10 0x71a881939873917387a187419731849081909174))).map Grid.toRows)
private def box27686_6_gram650_run32 : Option (Grid 12) := box27686_6_gram650_run32Rows.map Grid.ofRows
private theorem box27686_6_gram650_run32_eq : (box27686_6_gram650_run0.bind (run row27686Orientation.signs 10 0x71a881939873917387a187419731849081909174)) = box27686_6_gram650_run32 := by decide +kernel

private theorem box27686_6_gram650_run : box27686_6_gram649_left.bind (run row27686Orientation.signs 42 0x71a881939873917387a1874197318490819091749783807387a18193984084a787418193984084a791738741a490917497a38493a98398a084a0984084a58493a98385738073a94087a3a073a34154a1a471a051) = box27686_6_gram650_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x71a881939873917387a1874197318490819091749783807387a18193984084a787418193984084a791738741a490917497a38493a98398a084a0984084a58493a98385738073a94087a3a073a34154a1a471a051 box27686_6_gram650_run0_eq (box27686_6_gram650_run32_eq)

def box27686_6_gram650 : Tree 12 := .close 42 0x71a881939873917387a1874197318490819091749783807387a18193984084a787418193984084a791738741a490917497a38493a98398a084a0984084a58493a98385738073a94087a3a073a34154a1a471a051
private theorem box27686_6_gram650_checked : box27686_6_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram649_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram650_run (by decide +kernel)

private def box27686_6_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram649_right.bind (run row27686Orientation.signs 10 0x98a39274a34142a0a940a273a073a471a051a341))).map Grid.toRows)
private def box27686_6_gram651_run0 : Option (Grid 12) := box27686_6_gram651_run0Rows.map Grid.ofRows
private theorem box27686_6_gram651_run0_eq : (box27686_6_gram649_right.bind (run row27686Orientation.signs 10 0x98a39274a34142a0a940a273a073a471a051a341)) = box27686_6_gram651_run0 := by decide +kernel

private theorem box27686_6_gram651_run : box27686_6_gram649_right.bind (run row27686Orientation.signs 10 0x98a39274a34142a0a940a273a073a471a051a341) = box27686_6_gram651_run0 :=
  box27686_6_gram651_run0_eq

private def box27686_6_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram651_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram651_left : Option (Grid 12) := box27686_6_gram651_leftRows.map Grid.ofRows
private theorem box27686_6_gram651_left_eq : splitChild? row27686Orientation.signs box27686_6_gram651_run0 0 0 3 7 (48086524654056) false = box27686_6_gram651_left := by decide +kernel

private def box27686_6_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram651_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram651_right : Option (Grid 12) := box27686_6_gram651_rightRows.map Grid.ofRows
private theorem box27686_6_gram651_right_eq : splitChild? row27686Orientation.signs box27686_6_gram651_run0 0 0 3 7 (48086524654056) true = box27686_6_gram651_right := by decide +kernel

private def box27686_6_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram651_left.bind (run row27686Orientation.signs 18 0x984084a78793984084a787939840849398408073974084a787a38493a341403143717031))).map Grid.toRows)
private def box27686_6_gram652_run0 : Option (Grid 12) := box27686_6_gram652_run0Rows.map Grid.ofRows
private theorem box27686_6_gram652_run0_eq : (box27686_6_gram651_left.bind (run row27686Orientation.signs 18 0x984084a78793984084a787939840849398408073974084a787a38493a341403143717031)) = box27686_6_gram652_run0 := by decide +kernel

private theorem box27686_6_gram652_run : box27686_6_gram651_left.bind (run row27686Orientation.signs 18 0x984084a78793984084a787939840849398408073974084a787a38493a341403143717031) = box27686_6_gram652_run0 :=
  box27686_6_gram652_run0_eq

private def box27686_6_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram652_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram652_left : Option (Grid 12) := box27686_6_gram652_leftRows.map Grid.ofRows
private theorem box27686_6_gram652_left_eq : splitChild? row27686Orientation.signs box27686_6_gram652_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram652_left := by decide +kernel

private def box27686_6_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram652_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram652_right : Option (Grid 12) := box27686_6_gram652_rightRows.map Grid.ofRows
private theorem box27686_6_gram652_right_eq : splitChild? row27686Orientation.signs box27686_6_gram652_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram652_right := by decide +kernel

private def box27686_6_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram652_left.bind (run row27686Orientation.signs 19 0xa194a174917497a3a983a341a490a9409840914090a3a983a3414031a940a073a47143717031))).map Grid.toRows)
private def box27686_6_gram653_run0 : Option (Grid 12) := box27686_6_gram653_run0Rows.map Grid.ofRows
private theorem box27686_6_gram653_run0_eq : (box27686_6_gram652_left.bind (run row27686Orientation.signs 19 0xa194a174917497a3a983a341a490a9409840914090a3a983a3414031a940a073a47143717031)) = box27686_6_gram653_run0 := by decide +kernel

private theorem box27686_6_gram653_run : box27686_6_gram652_left.bind (run row27686Orientation.signs 19 0xa194a174917497a3a983a341a490a9409840914090a3a983a3414031a940a073a47143717031) = box27686_6_gram653_run0 :=
  box27686_6_gram653_run0_eq

def box27686_6_gram653 : Tree 12 := .close 19 0xa194a174917497a3a983a341a490a9409840914090a3a983a3414031a940a073a47143717031
private theorem box27686_6_gram653_checked : box27686_6_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram652_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram653_run (by decide +kernel)

private def box27686_6_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram652_right.bind (run row27686Orientation.signs 32 0x7152753252b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79497a392a390a3a9839873a273a073a341a490a940974087a390a3a98352732173a073a34140313270a940a07375a1a47143717031))).map Grid.toRows)
private def box27686_6_gram654_run0 : Option (Grid 12) := box27686_6_gram654_run0Rows.map Grid.ofRows
private theorem box27686_6_gram654_run0_eq : (box27686_6_gram652_right.bind (run row27686Orientation.signs 32 0x7152753252b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79497a392a390a3a9839873a273a073a341a490a940974087a390a3a98352732173a073a34140313270a940a07375a1a47143717031)) = box27686_6_gram654_run0 := by decide +kernel

private def box27686_6_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram654_run0.bind (run row27686Orientation.signs 9 0x7152753252b6b2a3b573a273b792a34192a0))).map Grid.toRows)
private def box27686_6_gram654_run32 : Option (Grid 12) := box27686_6_gram654_run32Rows.map Grid.ofRows
private theorem box27686_6_gram654_run32_eq : (box27686_6_gram654_run0.bind (run row27686Orientation.signs 9 0x7152753252b6b2a3b573a273b792a34192a0)) = box27686_6_gram654_run32 := by decide +kernel

private theorem box27686_6_gram654_run : box27686_6_gram652_right.bind (run row27686Orientation.signs 41 0x7152753252b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79497a392a390a3a9839873a273a073a341a490a940974087a390a3a98352732173a073a34140313270a940a07375a1a47143717031) = box27686_6_gram654_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x7152753252b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79497a392a390a3a9839873a273a073a341a490a940974087a390a3a98352732173a073a34140313270a940a07375a1a47143717031 box27686_6_gram654_run0_eq (box27686_6_gram654_run32_eq)

def box27686_6_gram654 : Tree 12 := .close 41 0x7152753252b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79497a392a390a3a9839873a273a073a341a490a940974087a390a3a98352732173a073a34140313270a940a07375a1a47143717031
private theorem box27686_6_gram654_checked : box27686_6_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram652_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram654_run (by decide +kernel)

def box27686_6_gram652 : Tree 12 := .split 18 0x984084a78793984084a787939840849398408073974084a787a38493a341403143717031 1 7 (-99188796756202) box27686_6_gram653 box27686_6_gram654
private theorem box27686_6_gram652_checked : box27686_6_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram651_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram652_run box27686_6_gram652_left_eq box27686_6_gram652_right_eq box27686_6_gram653_checked box27686_6_gram654_checked

private def box27686_6_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram651_right.bind (run row27686Orientation.signs 6 0x984084a787a3849380734371))).map Grid.toRows)
private def box27686_6_gram655_run0 : Option (Grid 12) := box27686_6_gram655_run0Rows.map Grid.ofRows
private theorem box27686_6_gram655_run0_eq : (box27686_6_gram651_right.bind (run row27686Orientation.signs 6 0x984084a787a3849380734371)) = box27686_6_gram655_run0 := by decide +kernel

private theorem box27686_6_gram655_run : box27686_6_gram651_right.bind (run row27686Orientation.signs 6 0x984084a787a3849380734371) = box27686_6_gram655_run0 :=
  box27686_6_gram655_run0_eq

private def box27686_6_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram655_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram655_left : Option (Grid 12) := box27686_6_gram655_leftRows.map Grid.ofRows
private theorem box27686_6_gram655_left_eq : splitChild? row27686Orientation.signs box27686_6_gram655_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram655_left := by decide +kernel

private def box27686_6_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram655_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram655_right : Option (Grid 12) := box27686_6_gram655_rightRows.map Grid.ofRows
private theorem box27686_6_gram655_right_eq : splitChild? row27686Orientation.signs box27686_6_gram655_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram655_right := by decide +kernel

private def box27686_6_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram655_left.bind (run row27686Orientation.signs 14 0xa98398a0a940984084a7a37587a3a073807375a1a471a37175317031))).map Grid.toRows)
private def box27686_6_gram656_run0 : Option (Grid 12) := box27686_6_gram656_run0Rows.map Grid.ofRows
private theorem box27686_6_gram656_run0_eq : (box27686_6_gram655_left.bind (run row27686Orientation.signs 14 0xa98398a0a940984084a7a37587a3a073807375a1a471a37175317031)) = box27686_6_gram656_run0 := by decide +kernel

private theorem box27686_6_gram656_run : box27686_6_gram655_left.bind (run row27686Orientation.signs 14 0xa98398a0a940984084a7a37587a3a073807375a1a471a37175317031) = box27686_6_gram656_run0 :=
  box27686_6_gram656_run0_eq

def box27686_6_gram656 : Tree 12 := .close 14 0xa98398a0a940984084a7a37587a3a073807375a1a471a37175317031
private theorem box27686_6_gram656_checked : box27686_6_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram655_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram656_run (by decide +kernel)

private def box27686_6_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram655_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273b792537192a032a09740b3a9b398b79490a397839873a940984087a390a3a983a273a073a34140313270a9409840974084a787a38493a073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram657_run0 : Option (Grid 12) := box27686_6_gram657_run0Rows.map Grid.ofRows
private theorem box27686_6_gram657_run0_eq : (box27686_6_gram655_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273b792537192a032a09740b3a9b398b79490a397839873a940984087a390a3a983a273a073a34140313270a9409840974084a787a38493a073807375a1a471a37143717031)) = box27686_6_gram657_run0 := by decide +kernel

private def box27686_6_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram657_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b5735273b7925371))).map Grid.toRows)
private def box27686_6_gram657_run32 : Option (Grid 12) := box27686_6_gram657_run32Rows.map Grid.ofRows
private theorem box27686_6_gram657_run32_eq : (box27686_6_gram657_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b5735273b7925371)) = box27686_6_gram657_run32 := by decide +kernel

private theorem box27686_6_gram657_run : box27686_6_gram655_right.bind (run row27686Orientation.signs 38 0x52b6b2a3b5735273b792537192a032a09740b3a9b398b79490a397839873a940984087a390a3a983a273a073a34140313270a9409840974084a787a38493a073807375a1a471a37143717031) = box27686_6_gram657_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b2a3b5735273b792537192a032a09740b3a9b398b79490a397839873a940984087a390a3a983a273a073a34140313270a9409840974084a787a38493a073807375a1a471a37143717031 box27686_6_gram657_run0_eq (box27686_6_gram657_run32_eq)

def box27686_6_gram657 : Tree 12 := .close 38 0x52b6b2a3b5735273b792537192a032a09740b3a9b398b79490a397839873a940984087a390a3a983a273a073a34140313270a9409840974084a787a38493a073807375a1a471a37143717031
private theorem box27686_6_gram657_checked : box27686_6_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram655_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram657_run (by decide +kernel)

def box27686_6_gram655 : Tree 12 := .split 6 0x984084a787a3849380734371 1 7 (-99188796756202) box27686_6_gram656 box27686_6_gram657
private theorem box27686_6_gram655_checked : box27686_6_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram651_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram655_run box27686_6_gram655_left_eq box27686_6_gram655_right_eq box27686_6_gram656_checked box27686_6_gram657_checked

def box27686_6_gram651 : Tree 12 := .split 10 0x98a39274a34142a0a940a273a073a471a051a341 3 7 (48086524654056) box27686_6_gram652 box27686_6_gram655
private theorem box27686_6_gram651_checked : box27686_6_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram649_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram651_run box27686_6_gram651_left_eq box27686_6_gram651_right_eq box27686_6_gram652_checked box27686_6_gram655_checked

def box27686_6_gram649 : Tree 12 := .split 11 0x403143714351a94197419173507375a1a47154717031 1 10 (134486167441727) box27686_6_gram650 box27686_6_gram651
private theorem box27686_6_gram649_checked : box27686_6_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram648_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram649_run box27686_6_gram649_left_eq box27686_6_gram649_right_eq box27686_6_gram650_checked box27686_6_gram651_checked

private def box27686_6_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram648_right.bind (run row27686Orientation.signs 9 0x9230954143a7a974a4715471a37197317031))).map Grid.toRows)
private def box27686_6_gram658_run0 : Option (Grid 12) := box27686_6_gram658_run0Rows.map Grid.ofRows
private theorem box27686_6_gram658_run0_eq : (box27686_6_gram648_right.bind (run row27686Orientation.signs 9 0x9230954143a7a974a4715471a37197317031)) = box27686_6_gram658_run0 := by decide +kernel

private theorem box27686_6_gram658_run : box27686_6_gram648_right.bind (run row27686Orientation.signs 9 0x9230954143a7a974a4715471a37197317031) = box27686_6_gram658_run0 :=
  box27686_6_gram658_run0_eq

private def box27686_6_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram658_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram658_left : Option (Grid 12) := box27686_6_gram658_leftRows.map Grid.ofRows
private theorem box27686_6_gram658_left_eq : splitChild? row27686Orientation.signs box27686_6_gram658_run0 0 0 1 10 (134486167441727) false = box27686_6_gram658_left := by decide +kernel

private def box27686_6_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram658_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram658_right : Option (Grid 12) := box27686_6_gram658_rightRows.map Grid.ofRows
private theorem box27686_6_gram658_right_eq : splitChild? row27686Orientation.signs box27686_6_gram658_run0 0 0 1 10 (134486167441727) true = box27686_6_gram658_right := by decide +kernel

private def box27686_6_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram658_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_6_gram659_run0 : Option (Grid 12) := box27686_6_gram659_run0Rows.map Grid.ofRows
private theorem box27686_6_gram659_run0_eq : (box27686_6_gram658_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_6_gram659_run0 := by decide +kernel

private theorem box27686_6_gram659_run : box27686_6_gram658_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_6_gram659_run0 :=
  box27686_6_gram659_run0_eq

private def box27686_6_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram659_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram659_left : Option (Grid 12) := box27686_6_gram659_leftRows.map Grid.ofRows
private theorem box27686_6_gram659_left_eq : splitChild? row27686Orientation.signs box27686_6_gram659_run0 0 0 3 7 (48086524654056) false = box27686_6_gram659_left := by decide +kernel

private def box27686_6_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram659_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram659_right : Option (Grid 12) := box27686_6_gram659_rightRows.map Grid.ofRows
private theorem box27686_6_gram659_right_eq : splitChild? row27686Orientation.signs box27686_6_gram659_run0 0 0 3 7 (48086524654056) true = box27686_6_gram659_right := by decide +kernel

private def box27686_6_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram659_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_6_gram660_run0 : Option (Grid 12) := box27686_6_gram660_run0Rows.map Grid.ofRows
private theorem box27686_6_gram660_run0_eq : (box27686_6_gram659_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_6_gram660_run0 := by decide +kernel

private theorem box27686_6_gram660_run : box27686_6_gram659_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_6_gram660_run0 :=
  box27686_6_gram660_run0_eq

private def box27686_6_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram660_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram660_left : Option (Grid 12) := box27686_6_gram660_leftRows.map Grid.ofRows
private theorem box27686_6_gram660_left_eq : splitChild? row27686Orientation.signs box27686_6_gram660_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram660_left := by decide +kernel

private def box27686_6_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram660_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram660_right : Option (Grid 12) := box27686_6_gram660_rightRows.map Grid.ofRows
private theorem box27686_6_gram660_right_eq : splitChild? row27686Orientation.signs box27686_6_gram660_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram660_right := by decide +kernel

private def box27686_6_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram660_left.bind (run row27686Orientation.signs 25 0x10a991a490a4a094a08491748493a98397839873a07380739871a3414031a940974087a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_6_gram661_run0 : Option (Grid 12) := box27686_6_gram661_run0Rows.map Grid.ofRows
private theorem box27686_6_gram661_run0_eq : (box27686_6_gram660_left.bind (run row27686Orientation.signs 25 0x10a991a490a4a094a08491748493a98397839873a07380739871a3414031a940974087a3a0739143a471a371437197317031)) = box27686_6_gram661_run0 := by decide +kernel

private theorem box27686_6_gram661_run : box27686_6_gram660_left.bind (run row27686Orientation.signs 25 0x10a991a490a4a094a08491748493a98397839873a07380739871a3414031a940974087a3a0739143a471a371437197317031) = box27686_6_gram661_run0 :=
  box27686_6_gram661_run0_eq

def box27686_6_gram661 : Tree 12 := .close 25 0x10a991a490a4a094a08491748493a98397839873a07380739871a3414031a940974087a3a0739143a471a371437197317031
private theorem box27686_6_gram661_checked : box27686_6_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram660_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram661_run (by decide +kernel)

private def box27686_6_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram660_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741b398b1989174b19397839173817387419840b398b79498a3807398438471874184a587a38493a9839783857352739871a341973140313270a94087a3a073914375a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_6_gram662_run0 : Option (Grid 12) := box27686_6_gram662_run0Rows.map Grid.ofRows
private theorem box27686_6_gram662_run0_eq : (box27686_6_gram660_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741b398b1989174b19397839173817387419840b398b79498a3807398438471874184a587a38493a9839783857352739871a341973140313270a94087a3a073914375a1a4715471a371537143717031)) = box27686_6_gram662_run0 := by decide +kernel

private def box27686_6_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram662_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3b573a273ba81b7818741b398b1989174b193978391738173))).map Grid.toRows)
private def box27686_6_gram662_run32 : Option (Grid 12) := box27686_6_gram662_run32Rows.map Grid.ofRows
private theorem box27686_6_gram662_run32_eq : (box27686_6_gram662_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3b573a273ba81b7818741b398b1989174b193978391738173)) = box27686_6_gram662_run32 := by decide +kernel

private theorem box27686_6_gram662_run : box27686_6_gram660_right.bind (run row27686Orientation.signs 46 0x52b6b2a3b573a273ba81b7818741b398b1989174b19397839173817387419840b398b79498a3807398438471874184a587a38493a9839783857352739871a341973140313270a94087a3a073914375a1a4715471a371537143717031) = box27686_6_gram662_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b2a3b573a273ba81b7818741b398b1989174b19397839173817387419840b398b79498a3807398438471874184a587a38493a9839783857352739871a341973140313270a94087a3a073914375a1a4715471a371537143717031 box27686_6_gram662_run0_eq (box27686_6_gram662_run32_eq)

def box27686_6_gram662 : Tree 12 := .close 46 0x52b6b2a3b573a273ba81b7818741b398b1989174b19397839173817387419840b398b79498a3807398438471874184a587a38493a9839783857352739871a341973140313270a94087a3a073914375a1a4715471a371537143717031
private theorem box27686_6_gram662_checked : box27686_6_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram660_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram662_run (by decide +kernel)

def box27686_6_gram660 : Tree 12 := .split 3 0x403191434371 1 7 (-75657216299185) box27686_6_gram661 box27686_6_gram662
private theorem box27686_6_gram660_checked : box27686_6_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram659_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram660_run box27686_6_gram660_left_eq box27686_6_gram660_right_eq box27686_6_gram661_checked box27686_6_gram662_checked

private def box27686_6_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram659_right.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_6_gram663_run0 : Option (Grid 12) := box27686_6_gram663_run0Rows.map Grid.ofRows
private theorem box27686_6_gram663_run0_eq : (box27686_6_gram659_right.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_6_gram663_run0 := by decide +kernel

private theorem box27686_6_gram663_run : box27686_6_gram659_right.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_6_gram663_run0 :=
  box27686_6_gram663_run0_eq

private def box27686_6_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram663_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram663_left : Option (Grid 12) := box27686_6_gram663_leftRows.map Grid.ofRows
private theorem box27686_6_gram663_left_eq : splitChild? row27686Orientation.signs box27686_6_gram663_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram663_left := by decide +kernel

private def box27686_6_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram663_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram663_right : Option (Grid 12) := box27686_6_gram663_rightRows.map Grid.ofRows
private theorem box27686_6_gram663_right_eq : splitChild? row27686Orientation.signs box27686_6_gram663_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram663_right := by decide +kernel

private def box27686_6_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram663_left.bind (run row27686Orientation.signs 17 0x93a8a39898a3a98398739871a341a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_6_gram664_run0 : Option (Grid 12) := box27686_6_gram664_run0Rows.map Grid.ofRows
private theorem box27686_6_gram664_run0_eq : (box27686_6_gram663_left.bind (run row27686Orientation.signs 17 0x93a8a39898a3a98398739871a341a940974087a3a0739143a471a371437197417031)) = box27686_6_gram664_run0 := by decide +kernel

private theorem box27686_6_gram664_run : box27686_6_gram663_left.bind (run row27686Orientation.signs 17 0x93a8a39898a3a98398739871a341a940974087a3a0739143a471a371437197417031) = box27686_6_gram664_run0 :=
  box27686_6_gram664_run0_eq

def box27686_6_gram664 : Tree 12 := .close 17 0x93a8a39898a3a98398739871a341a940974087a3a0739143a471a371437197417031
private theorem box27686_6_gram664_checked : box27686_6_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram663_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram664_run (by decide +kernel)

private def box27686_6_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram663_right.bind (run row27686Orientation.signs 26 0x10838091803181a79174978387a1874181939873847187419740914084308493807398714031974087a39143a371437197417031))).map Grid.toRows)
private def box27686_6_gram665_run0 : Option (Grid 12) := box27686_6_gram665_run0Rows.map Grid.ofRows
private theorem box27686_6_gram665_run0_eq : (box27686_6_gram663_right.bind (run row27686Orientation.signs 26 0x10838091803181a79174978387a1874181939873847187419740914084308493807398714031974087a39143a371437197417031)) = box27686_6_gram665_run0 := by decide +kernel

private theorem box27686_6_gram665_run : box27686_6_gram663_right.bind (run row27686Orientation.signs 26 0x10838091803181a79174978387a1874181939873847187419740914084308493807398714031974087a39143a371437197417031) = box27686_6_gram665_run0 :=
  box27686_6_gram665_run0_eq

def box27686_6_gram665 : Tree 12 := .close 26 0x10838091803181a79174978387a1874181939873847187419740914084308493807398714031974087a39143a371437197417031
private theorem box27686_6_gram665_checked : box27686_6_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram663_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram665_run (by decide +kernel)

def box27686_6_gram663 : Tree 12 := .split 4 0x9140403191434371 1 7 (-75657216299185) box27686_6_gram664 box27686_6_gram665
private theorem box27686_6_gram663_checked : box27686_6_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram659_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram663_run box27686_6_gram663_left_eq box27686_6_gram663_right_eq box27686_6_gram664_checked box27686_6_gram665_checked

def box27686_6_gram659 : Tree 12 := .split 3 0xa051507375a1 3 7 (48086524654056) box27686_6_gram660 box27686_6_gram663
private theorem box27686_6_gram659_checked : box27686_6_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram658_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram659_run box27686_6_gram659_left_eq box27686_6_gram659_right_eq box27686_6_gram660_checked box27686_6_gram663_checked

private theorem box27686_6_gram666_run : box27686_6_gram658_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram658_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram658_right

private def box27686_6_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram658_right 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram666_left : Option (Grid 12) := box27686_6_gram666_leftRows.map Grid.ofRows
private theorem box27686_6_gram666_left_eq : splitChild? row27686Orientation.signs box27686_6_gram658_right 0 0 3 7 (48086524654056) false = box27686_6_gram666_left := by decide +kernel

private def box27686_6_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram658_right 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram666_right : Option (Grid 12) := box27686_6_gram666_rightRows.map Grid.ofRows
private theorem box27686_6_gram666_right_eq : splitChild? row27686Orientation.signs box27686_6_gram658_right 0 0 3 7 (48086524654056) true = box27686_6_gram666_right := by decide +kernel

private def box27686_6_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram666_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_6_gram667_run0 : Option (Grid 12) := box27686_6_gram667_run0Rows.map Grid.ofRows
private theorem box27686_6_gram667_run0_eq : (box27686_6_gram666_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_6_gram667_run0 := by decide +kernel

private theorem box27686_6_gram667_run : box27686_6_gram666_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_6_gram667_run0 :=
  box27686_6_gram667_run0_eq

private def box27686_6_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram667_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram667_left : Option (Grid 12) := box27686_6_gram667_leftRows.map Grid.ofRows
private theorem box27686_6_gram667_left_eq : splitChild? row27686Orientation.signs box27686_6_gram667_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram667_left := by decide +kernel

private def box27686_6_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram667_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram667_right : Option (Grid 12) := box27686_6_gram667_rightRows.map Grid.ofRows
private theorem box27686_6_gram667_right_eq : splitChild? row27686Orientation.signs box27686_6_gram667_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram667_right := by decide +kernel

private def box27686_6_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram667_left.bind (run row27686Orientation.signs 25 0x8793a9409840849376a29840974084a787a38493a2732173a0738073a3414031327087a3507375a1a471a371437197317031))).map Grid.toRows)
private def box27686_6_gram668_run0 : Option (Grid 12) := box27686_6_gram668_run0Rows.map Grid.ofRows
private theorem box27686_6_gram668_run0_eq : (box27686_6_gram667_left.bind (run row27686Orientation.signs 25 0x8793a9409840849376a29840974084a787a38493a2732173a0738073a3414031327087a3507375a1a471a371437197317031)) = box27686_6_gram668_run0 := by decide +kernel

private theorem box27686_6_gram668_run : box27686_6_gram667_left.bind (run row27686Orientation.signs 25 0x8793a9409840849376a29840974084a787a38493a2732173a0738073a3414031327087a3507375a1a471a371437197317031) = box27686_6_gram668_run0 :=
  box27686_6_gram668_run0_eq

private def box27686_6_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram668_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram668_left : Option (Grid 12) := box27686_6_gram668_leftRows.map Grid.ofRows
private theorem box27686_6_gram668_left_eq : splitChild? row27686Orientation.signs box27686_6_gram668_run0 0 0 1 10 (146251957670235) false = box27686_6_gram668_left := by decide +kernel

private def box27686_6_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram668_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram668_right : Option (Grid 12) := box27686_6_gram668_rightRows.map Grid.ofRows
private theorem box27686_6_gram668_right_eq : splitChild? row27686Orientation.signs box27686_6_gram668_run0 0 0 1 10 (146251957670235) true = box27686_6_gram668_right := by decide +kernel

private def box27686_6_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram668_left.bind (run row27686Orientation.signs 10 0x93a898a3a9839873a341a94087a3a073a471a371))).map Grid.toRows)
private def box27686_6_gram669_run0 : Option (Grid 12) := box27686_6_gram669_run0Rows.map Grid.ofRows
private theorem box27686_6_gram669_run0_eq : (box27686_6_gram668_left.bind (run row27686Orientation.signs 10 0x93a898a3a9839873a341a94087a3a073a471a371)) = box27686_6_gram669_run0 := by decide +kernel

private theorem box27686_6_gram669_run : box27686_6_gram668_left.bind (run row27686Orientation.signs 10 0x93a898a3a9839873a341a94087a3a073a471a371) = box27686_6_gram669_run0 :=
  box27686_6_gram669_run0_eq

def box27686_6_gram669 : Tree 12 := .close 10 0x93a898a3a9839873a341a94087a3a073a471a371
private theorem box27686_6_gram669_checked : box27686_6_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram669_run (by decide +kernel)

private def box27686_6_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram668_right.bind (run row27686Orientation.signs 32 0x409884a798b696a5987380739562967195718741a6218621762192a0a9409740914086b961a597a387a390a384938193a9839873a273827352732173a0739143769296725371a3414031a62192a032a0a9409740914084a743a761a5a67597a387a390a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_6_gram670_run0 : Option (Grid 12) := box27686_6_gram670_run0Rows.map Grid.ofRows
private theorem box27686_6_gram670_run0_eq : (box27686_6_gram668_right.bind (run row27686Orientation.signs 32 0x409884a798b696a5987380739562967195718741a6218621762192a0a9409740914086b961a597a387a390a384938193a9839873a273827352732173a0739143769296725371a3414031a62192a032a0a9409740914084a743a761a5a67597a387a390a3a983a273a07375a1a471a051a341)) = box27686_6_gram670_run0 := by decide +kernel

private def box27686_6_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram670_run0.bind (run row27686Orientation.signs 25 0x409884a798b696a5987380739562967195718741a6218621762192a0a9409740914086b961a597a387a390a384938193a983))).map Grid.toRows)
private def box27686_6_gram670_run32 : Option (Grid 12) := box27686_6_gram670_run32Rows.map Grid.ofRows
private theorem box27686_6_gram670_run32_eq : (box27686_6_gram670_run0.bind (run row27686Orientation.signs 25 0x409884a798b696a5987380739562967195718741a6218621762192a0a9409740914086b961a597a387a390a384938193a983)) = box27686_6_gram670_run32 := by decide +kernel

private theorem box27686_6_gram670_run : box27686_6_gram668_right.bind (run row27686Orientation.signs 57 0x409884a798b696a5987380739562967195718741a6218621762192a0a9409740914086b961a597a387a390a384938193a9839873a273827352732173a0739143769296725371a3414031a62192a032a0a9409740914084a743a761a5a67597a387a390a3a983a273a07375a1a471a051a341) = box27686_6_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x409884a798b696a5987380739562967195718741a6218621762192a0a9409740914086b961a597a387a390a384938193a9839873a273827352732173a0739143769296725371a3414031a62192a032a0a9409740914084a743a761a5a67597a387a390a3a983a273a07375a1a471a051a341 box27686_6_gram670_run0_eq (box27686_6_gram670_run32_eq)

def box27686_6_gram670 : Tree 12 := .close 57 0x409884a798b696a5987380739562967195718741a6218621762192a0a9409740914086b961a597a387a390a384938193a9839873a273827352732173a0739143769296725371a3414031a62192a032a0a9409740914084a743a761a5a67597a387a390a3a983a273a07375a1a471a051a341
private theorem box27686_6_gram670_checked : box27686_6_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram668_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram670_run (by decide +kernel)

def box27686_6_gram668 : Tree 12 := .split 25 0x8793a9409840849376a29840974084a787a38493a2732173a0738073a3414031327087a3507375a1a471a371437197317031 1 10 (146251957670235) box27686_6_gram669 box27686_6_gram670
private theorem box27686_6_gram668_checked : box27686_6_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram667_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram668_run box27686_6_gram668_left_eq box27686_6_gram668_right_eq box27686_6_gram669_checked box27686_6_gram670_checked

private def box27686_6_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram667_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b984a798b6873296716371826186b998b661a59671a6218621762161a576a2a62161a58493a621984061a5849382738073a6536352973198409740914084a787a3a27352732173807363725371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram671_run0 : Option (Grid 12) := box27686_6_gram671_run0Rows.map Grid.ofRows
private theorem box27686_6_gram671_run0_eq : (box27686_6_gram667_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b984a798b6873296716371826186b998b661a59671a6218621762161a576a2a62161a58493a621984061a5849382738073a6536352973198409740914084a787a3a27352732173807363725371a34197314031327087a3914375a1a471a37143717031)) = box27686_6_gram671_run0 := by decide +kernel

private def box27686_6_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram671_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b68621984086b984a798b6873296716371826186b998b661a59671a6218621762161a576a2a62161a5))).map Grid.toRows)
private def box27686_6_gram671_run32 : Option (Grid 12) := box27686_6_gram671_run32Rows.map Grid.ofRows
private theorem box27686_6_gram671_run32_eq : (box27686_6_gram671_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b68621984086b984a798b6873296716371826186b998b661a59671a6218621762161a576a2a62161a5)) = box27686_6_gram671_run32 := by decide +kernel

private theorem box27686_6_gram671_run : box27686_6_gram667_right.bind (run row27686Orientation.signs 56 0x63b996b8b39898b68621984086b984a798b6873296716371826186b998b661a59671a6218621762161a576a2a62161a58493a621984061a5849382738073a6536352973198409740914084a787a3a27352732173807363725371a34197314031327087a3914375a1a471a37143717031) = box27686_6_gram671_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b68621984086b984a798b6873296716371826186b998b661a59671a6218621762161a576a2a62161a58493a621984061a5849382738073a6536352973198409740914084a787a3a27352732173807363725371a34197314031327087a3914375a1a471a37143717031 box27686_6_gram671_run0_eq (box27686_6_gram671_run32_eq)

def box27686_6_gram671 : Tree 12 := .close 56 0x63b996b8b39898b68621984086b984a798b6873296716371826186b998b661a59671a6218621762161a576a2a62161a58493a621984061a5849382738073a6536352973198409740914084a787a3a27352732173807363725371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_6_gram671_checked : box27686_6_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram667_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram671_run (by decide +kernel)

def box27686_6_gram667 : Tree 12 := .split 2 0x91434371 1 7 (-75657216299185) box27686_6_gram668 box27686_6_gram671
private theorem box27686_6_gram667_checked : box27686_6_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram666_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram667_run box27686_6_gram667_left_eq box27686_6_gram667_right_eq box27686_6_gram668_checked box27686_6_gram671_checked

private theorem box27686_6_gram672_run : box27686_6_gram666_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram666_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram666_right

private def box27686_6_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram666_right 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram672_left : Option (Grid 12) := box27686_6_gram672_leftRows.map Grid.ofRows
private theorem box27686_6_gram672_left_eq : splitChild? row27686Orientation.signs box27686_6_gram666_right 0 0 1 7 (-75657216299185) false = box27686_6_gram672_left := by decide +kernel

private def box27686_6_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram666_right 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram672_right : Option (Grid 12) := box27686_6_gram672_rightRows.map Grid.ofRows
private theorem box27686_6_gram672_right_eq : splitChild? row27686Orientation.signs box27686_6_gram666_right 0 0 1 7 (-75657216299185) true = box27686_6_gram672_right := by decide +kernel

private def box27686_6_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram672_left.bind (run row27686Orientation.signs 21 0xa94076a2984084a787a38493a2732173a07380736372a3414031327087a35073a471a371637143717031))).map Grid.toRows)
private def box27686_6_gram673_run0 : Option (Grid 12) := box27686_6_gram673_run0Rows.map Grid.ofRows
private theorem box27686_6_gram673_run0_eq : (box27686_6_gram672_left.bind (run row27686Orientation.signs 21 0xa94076a2984084a787a38493a2732173a07380736372a3414031327087a35073a471a371637143717031)) = box27686_6_gram673_run0 := by decide +kernel

private theorem box27686_6_gram673_run : box27686_6_gram672_left.bind (run row27686Orientation.signs 21 0xa94076a2984084a787a38493a2732173a07380736372a3414031327087a35073a471a371637143717031) = box27686_6_gram673_run0 :=
  box27686_6_gram673_run0_eq

private def box27686_6_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram673_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram673_left : Option (Grid 12) := box27686_6_gram673_leftRows.map Grid.ofRows
private theorem box27686_6_gram673_left_eq : splitChild? row27686Orientation.signs box27686_6_gram673_run0 0 0 1 10 (146251957670235) false = box27686_6_gram673_left := by decide +kernel

private def box27686_6_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram673_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram673_right : Option (Grid 12) := box27686_6_gram673_rightRows.map Grid.ofRows
private theorem box27686_6_gram673_right_eq : splitChild? row27686Orientation.signs box27686_6_gram673_run0 0 0 1 10 (146251957670235) true = box27686_6_gram673_right := by decide +kernel

private def box27686_6_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram673_left.bind (run row27686Orientation.signs 9 0xa09490a3a983a341984080a3a471a051a341))).map Grid.toRows)
private def box27686_6_gram674_run0 : Option (Grid 12) := box27686_6_gram674_run0Rows.map Grid.ofRows
private theorem box27686_6_gram674_run0_eq : (box27686_6_gram673_left.bind (run row27686Orientation.signs 9 0xa09490a3a983a341984080a3a471a051a341)) = box27686_6_gram674_run0 := by decide +kernel

private theorem box27686_6_gram674_run : box27686_6_gram673_left.bind (run row27686Orientation.signs 9 0xa09490a3a983a341984080a3a471a051a341) = box27686_6_gram674_run0 :=
  box27686_6_gram674_run0_eq

def box27686_6_gram674 : Tree 12 := .close 9 0xa09490a3a983a341984080a3a471a051a341
private theorem box27686_6_gram674_checked : box27686_6_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram673_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram674_run (by decide +kernel)

private def box27686_6_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram673_right.bind (run row27686Orientation.signs 32 0x81628132826186b961a598a396a382a3a9839873a27382732173967263525371a341a62192a032a0a9409840974043a761a5a67597a387a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_6_gram675_run0 : Option (Grid 12) := box27686_6_gram675_run0Rows.map Grid.ofRows
private theorem box27686_6_gram675_run0_eq : (box27686_6_gram673_right.bind (run row27686Orientation.signs 32 0x81628132826186b961a598a396a382a3a9839873a27382732173967263525371a341a62192a032a0a9409840974043a761a5a67597a387a390a3a983a2735273a07375a1a471a051a341)) = box27686_6_gram675_run0 := by decide +kernel

private def box27686_6_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram675_run0.bind (run row27686Orientation.signs 5 0x81628132826186b961a5))).map Grid.toRows)
private def box27686_6_gram675_run32 : Option (Grid 12) := box27686_6_gram675_run32Rows.map Grid.ofRows
private theorem box27686_6_gram675_run32_eq : (box27686_6_gram675_run0.bind (run row27686Orientation.signs 5 0x81628132826186b961a5)) = box27686_6_gram675_run32 := by decide +kernel

private theorem box27686_6_gram675_run : box27686_6_gram673_right.bind (run row27686Orientation.signs 37 0x81628132826186b961a598a396a382a3a9839873a27382732173967263525371a341a62192a032a0a9409840974043a761a5a67597a387a390a3a983a2735273a07375a1a471a051a341) = box27686_6_gram675_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x81628132826186b961a598a396a382a3a9839873a27382732173967263525371a341a62192a032a0a9409840974043a761a5a67597a387a390a3a983a2735273a07375a1a471a051a341 box27686_6_gram675_run0_eq (box27686_6_gram675_run32_eq)

def box27686_6_gram675 : Tree 12 := .close 37 0x81628132826186b961a598a396a382a3a9839873a27382732173967263525371a341a62192a032a0a9409840974043a761a5a67597a387a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_6_gram675_checked : box27686_6_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram673_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram675_run (by decide +kernel)

def box27686_6_gram673 : Tree 12 := .split 21 0xa94076a2984084a787a38493a2732173a07380736372a3414031327087a35073a471a371637143717031 1 10 (146251957670235) box27686_6_gram674 box27686_6_gram675
private theorem box27686_6_gram673_checked : box27686_6_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram672_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram673_run box27686_6_gram673_left_eq box27686_6_gram673_right_eq box27686_6_gram674_checked box27686_6_gram675_checked

private def box27686_6_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram672_right.bind (run row27686Orientation.signs 14 0x9740a073637253719741a341403132709143a07275a1a47143717031))).map Grid.toRows)
private def box27686_6_gram676_run0 : Option (Grid 12) := box27686_6_gram676_run0Rows.map Grid.ofRows
private theorem box27686_6_gram676_run0_eq : (box27686_6_gram672_right.bind (run row27686Orientation.signs 14 0x9740a073637253719741a341403132709143a07275a1a47143717031)) = box27686_6_gram676_run0 := by decide +kernel

private theorem box27686_6_gram676_run : box27686_6_gram672_right.bind (run row27686Orientation.signs 14 0x9740a073637253719741a341403132709143a07275a1a47143717031) = box27686_6_gram676_run0 :=
  box27686_6_gram676_run0_eq

private def box27686_6_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram676_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram676_left : Option (Grid 12) := box27686_6_gram676_leftRows.map Grid.ofRows
private theorem box27686_6_gram676_left_eq : splitChild? row27686Orientation.signs box27686_6_gram676_run0 0 0 1 10 (146251957670235) false = box27686_6_gram676_left := by decide +kernel

private def box27686_6_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram676_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram676_right : Option (Grid 12) := box27686_6_gram676_rightRows.map Grid.ofRows
private theorem box27686_6_gram676_right_eq : splitChild? row27686Orientation.signs box27686_6_gram676_run0 0 0 1 10 (146251957670235) true = box27686_6_gram676_right := by decide +kernel

private def box27686_6_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram676_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a392a3a98397839873a2735273a940984084a787a380a375a1a471a371))).map Grid.toRows)
private def box27686_6_gram677_run0 : Option (Grid 12) := box27686_6_gram677_run0Rows.map Grid.ofRows
private theorem box27686_6_gram677_run0_eq : (box27686_6_gram676_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a392a3a98397839873a2735273a940984084a787a380a375a1a471a371)) = box27686_6_gram677_run0 := by decide +kernel

private theorem box27686_6_gram677_run : box27686_6_gram676_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a392a3a98397839873a2735273a940984084a787a380a375a1a471a371) = box27686_6_gram677_run0 :=
  box27686_6_gram677_run0_eq

def box27686_6_gram677 : Tree 12 := .close 22 0x52b6b2a3b573b79292a0b398b79498a392a3a98397839873a2735273a940984084a787a380a375a1a471a371
private theorem box27686_6_gram677_checked : box27686_6_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram676_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram677_run (by decide +kernel)

private def box27686_6_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram676_right.bind (run row27686Orientation.signs 32 0x826186b996b896a586a561a58193a983987385738273217396719571a62132a0a94098409740914084a761a587a380a3a2732173a65376539143904363525371a341403132a043a7a675a2735273a07375a1a471a341))).map Grid.toRows)
private def box27686_6_gram678_run0 : Option (Grid 12) := box27686_6_gram678_run0Rows.map Grid.ofRows
private theorem box27686_6_gram678_run0_eq : (box27686_6_gram676_right.bind (run row27686Orientation.signs 32 0x826186b996b896a586a561a58193a983987385738273217396719571a62132a0a94098409740914084a761a587a380a3a2732173a65376539143904363525371a341403132a043a7a675a2735273a07375a1a471a341)) = box27686_6_gram678_run0 := by decide +kernel

private def box27686_6_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram678_run0.bind (run row27686Orientation.signs 11 0x826186b996b896a586a561a58193a983987385738273))).map Grid.toRows)
private def box27686_6_gram678_run32 : Option (Grid 12) := box27686_6_gram678_run32Rows.map Grid.ofRows
private theorem box27686_6_gram678_run32_eq : (box27686_6_gram678_run0.bind (run row27686Orientation.signs 11 0x826186b996b896a586a561a58193a983987385738273)) = box27686_6_gram678_run32 := by decide +kernel

private theorem box27686_6_gram678_run : box27686_6_gram676_right.bind (run row27686Orientation.signs 43 0x826186b996b896a586a561a58193a983987385738273217396719571a62132a0a94098409740914084a761a587a380a3a2732173a65376539143904363525371a341403132a043a7a675a2735273a07375a1a471a341) = box27686_6_gram678_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b896a586a561a58193a983987385738273217396719571a62132a0a94098409740914084a761a587a380a3a2732173a65376539143904363525371a341403132a043a7a675a2735273a07375a1a471a341 box27686_6_gram678_run0_eq (box27686_6_gram678_run32_eq)

def box27686_6_gram678 : Tree 12 := .close 43 0x826186b996b896a586a561a58193a983987385738273217396719571a62132a0a94098409740914084a761a587a380a3a2732173a65376539143904363525371a341403132a043a7a675a2735273a07375a1a471a341
private theorem box27686_6_gram678_checked : box27686_6_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram676_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram678_run (by decide +kernel)

def box27686_6_gram676 : Tree 12 := .split 14 0x9740a073637253719741a341403132709143a07275a1a47143717031 1 10 (146251957670235) box27686_6_gram677 box27686_6_gram678
private theorem box27686_6_gram676_checked : box27686_6_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram672_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram676_run box27686_6_gram676_left_eq box27686_6_gram676_right_eq box27686_6_gram677_checked box27686_6_gram678_checked

def box27686_6_gram672 : Tree 12 := .split 0 0x0 1 7 (-75657216299185) box27686_6_gram673 box27686_6_gram676
private theorem box27686_6_gram672_checked : box27686_6_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram666_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram672_run box27686_6_gram672_left_eq box27686_6_gram672_right_eq box27686_6_gram673_checked box27686_6_gram676_checked

def box27686_6_gram666 : Tree 12 := .split 0 0x0 3 7 (48086524654056) box27686_6_gram667 box27686_6_gram672
private theorem box27686_6_gram666_checked : box27686_6_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram666_run box27686_6_gram666_left_eq box27686_6_gram666_right_eq box27686_6_gram667_checked box27686_6_gram672_checked

def box27686_6_gram658 : Tree 12 := .split 9 0x9230954143a7a974a4715471a37197317031 1 10 (134486167441727) box27686_6_gram659 box27686_6_gram666
private theorem box27686_6_gram658_checked : box27686_6_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram648_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram658_run box27686_6_gram658_left_eq box27686_6_gram658_right_eq box27686_6_gram659_checked box27686_6_gram666_checked

def box27686_6_gram648 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram649 box27686_6_gram658
theorem box27686_6_gram648_checked : box27686_6_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram608_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram648_run box27686_6_gram648_left_eq box27686_6_gram648_right_eq box27686_6_gram649_checked box27686_6_gram658_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
