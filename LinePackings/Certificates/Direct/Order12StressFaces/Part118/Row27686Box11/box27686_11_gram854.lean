module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram853_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_11_gram854_run0 : Option (Grid 12) := box27686_11_gram854_run0Rows.map Grid.ofRows
private theorem box27686_11_gram854_run0_eq : (box27686_11_gram853_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_11_gram854_run0 := by decide +kernel

private theorem box27686_11_gram854_run : box27686_11_gram853_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_11_gram854_run0 :=
  box27686_11_gram854_run0_eq

private def box27686_11_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram854_run0 0 0 1 10 (182694384847535) false).map Grid.toRows)
private def box27686_11_gram854_left : Option (Grid 12) := box27686_11_gram854_leftRows.map Grid.ofRows
private theorem box27686_11_gram854_left_eq : splitChild? row27686Orientation.signs box27686_11_gram854_run0 0 0 1 10 (182694384847535) false = box27686_11_gram854_left := by decide +kernel

private def box27686_11_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram854_run0 0 0 1 10 (182694384847535) true).map Grid.toRows)
private def box27686_11_gram854_right : Option (Grid 12) := box27686_11_gram854_rightRows.map Grid.ofRows
private theorem box27686_11_gram854_right_eq : splitChild? row27686Orientation.signs box27686_11_gram854_run0 0 0 1 10 (182694384847535) true = box27686_11_gram854_right := by decide +kernel

private def box27686_11_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram854_left.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
private def box27686_11_gram855_run0 : Option (Grid 12) := box27686_11_gram855_run0Rows.map Grid.ofRows
private theorem box27686_11_gram855_run0_eq : (box27686_11_gram854_left.bind (run row27686Orientation.signs 1 0xa931)) = box27686_11_gram855_run0 := by decide +kernel

private theorem box27686_11_gram855_run : box27686_11_gram854_left.bind (run row27686Orientation.signs 1 0xa931) = box27686_11_gram855_run0 :=
  box27686_11_gram855_run0_eq

private def box27686_11_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram855_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram855_left : Option (Grid 12) := box27686_11_gram855_leftRows.map Grid.ofRows
private theorem box27686_11_gram855_left_eq : splitChild? row27686Orientation.signs box27686_11_gram855_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram855_left := by decide +kernel

private def box27686_11_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram855_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram855_right : Option (Grid 12) := box27686_11_gram855_rightRows.map Grid.ofRows
private theorem box27686_11_gram855_right_eq : splitChild? row27686Orientation.signs box27686_11_gram855_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram855_right := by decide +kernel

private def box27686_11_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram855_left.bind (run row27686Orientation.signs 8 0xa9409230a0739541a341a47143717031))).map Grid.toRows)
private def box27686_11_gram856_run0 : Option (Grid 12) := box27686_11_gram856_run0Rows.map Grid.ofRows
private theorem box27686_11_gram856_run0_eq : (box27686_11_gram855_left.bind (run row27686Orientation.signs 8 0xa9409230a0739541a341a47143717031)) = box27686_11_gram856_run0 := by decide +kernel

private theorem box27686_11_gram856_run : box27686_11_gram855_left.bind (run row27686Orientation.signs 8 0xa9409230a0739541a341a47143717031) = box27686_11_gram856_run0 :=
  box27686_11_gram856_run0_eq

private def box27686_11_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram856_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram856_left : Option (Grid 12) := box27686_11_gram856_leftRows.map Grid.ofRows
private theorem box27686_11_gram856_left_eq : splitChild? row27686Orientation.signs box27686_11_gram856_run0 0 0 3 7 (25887384663013) false = box27686_11_gram856_left := by decide +kernel

private def box27686_11_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram856_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram856_right : Option (Grid 12) := box27686_11_gram856_rightRows.map Grid.ofRows
private theorem box27686_11_gram856_right_eq : splitChild? row27686Orientation.signs box27686_11_gram856_run0 0 0 3 7 (25887384663013) true = box27686_11_gram856_right := by decide +kernel

private def box27686_11_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram856_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_11_gram857_run0 : Option (Grid 12) := box27686_11_gram857_run0Rows.map Grid.ofRows
private theorem box27686_11_gram857_run0_eq : (box27686_11_gram856_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_11_gram857_run0 := by decide +kernel

private theorem box27686_11_gram857_run : box27686_11_gram856_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_11_gram857_run0 :=
  box27686_11_gram857_run0_eq

private def box27686_11_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram857_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram857_left : Option (Grid 12) := box27686_11_gram857_leftRows.map Grid.ofRows
private theorem box27686_11_gram857_left_eq : splitChild? row27686Orientation.signs box27686_11_gram857_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram857_left := by decide +kernel

private def box27686_11_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram857_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram857_right : Option (Grid 12) := box27686_11_gram857_rightRows.map Grid.ofRows
private theorem box27686_11_gram857_right_eq : splitChild? row27686Orientation.signs box27686_11_gram857_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram857_right := by decide +kernel

private def box27686_11_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram857_left.bind (run row27686Orientation.signs 32 0xb253b3a2b562b2a852b6b265b2a3b573ba325371b7a852b6b375b265b2a3b783ba73b57382735273b7a8b39875a38793ba83b78398739740b398879398739073974087a3a273a34140313270981080739143a4715371437197417031))).map Grid.toRows)
private def box27686_11_gram858_run0 : Option (Grid 12) := box27686_11_gram858_run0Rows.map Grid.ofRows
private theorem box27686_11_gram858_run0_eq : (box27686_11_gram857_left.bind (run row27686Orientation.signs 32 0xb253b3a2b562b2a852b6b265b2a3b573ba325371b7a852b6b375b265b2a3b783ba73b57382735273b7a8b39875a38793ba83b78398739740b398879398739073974087a3a273a34140313270981080739143a4715371437197417031)) = box27686_11_gram858_run0 := by decide +kernel

private def box27686_11_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram858_run0.bind (run row27686Orientation.signs 14 0xb253b3a2b562b2a852b6b265b2a3b573ba325371b7a852b6b375b265))).map Grid.toRows)
private def box27686_11_gram858_run32 : Option (Grid 12) := box27686_11_gram858_run32Rows.map Grid.ofRows
private theorem box27686_11_gram858_run32_eq : (box27686_11_gram858_run0.bind (run row27686Orientation.signs 14 0xb253b3a2b562b2a852b6b265b2a3b573ba325371b7a852b6b375b265)) = box27686_11_gram858_run32 := by decide +kernel

private theorem box27686_11_gram858_run : box27686_11_gram857_left.bind (run row27686Orientation.signs 46 0xb253b3a2b562b2a852b6b265b2a3b573ba325371b7a852b6b375b265b2a3b783ba73b57382735273b7a8b39875a38793ba83b78398739740b398879398739073974087a3a273a34140313270981080739143a4715371437197417031) = box27686_11_gram858_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb253b3a2b562b2a852b6b265b2a3b573ba325371b7a852b6b375b265b2a3b783ba73b57382735273b7a8b39875a38793ba83b78398739740b398879398739073974087a3a273a34140313270981080739143a4715371437197417031 box27686_11_gram858_run0_eq (box27686_11_gram858_run32_eq)

def box27686_11_gram858 : Tree 12 := .close 46 0xb253b3a2b562b2a852b6b265b2a3b573ba325371b7a852b6b375b265b2a3b783ba73b57382735273b7a8b39875a38793ba83b78398739740b398879398739073974087a3a273a34140313270981080739143a4715371437197417031
private theorem box27686_11_gram858_checked : box27686_11_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram857_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram858_run (by decide +kernel)

private def box27686_11_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram857_right.bind (run row27686Orientation.signs 18 0xb398987398409740637284714031327084a797a387a3a07380735073a471a37143717031))).map Grid.toRows)
private def box27686_11_gram859_run0 : Option (Grid 12) := box27686_11_gram859_run0Rows.map Grid.ofRows
private theorem box27686_11_gram859_run0_eq : (box27686_11_gram857_right.bind (run row27686Orientation.signs 18 0xb398987398409740637284714031327084a797a387a3a07380735073a471a37143717031)) = box27686_11_gram859_run0 := by decide +kernel

private theorem box27686_11_gram859_run : box27686_11_gram857_right.bind (run row27686Orientation.signs 18 0xb398987398409740637284714031327084a797a387a3a07380735073a471a37143717031) = box27686_11_gram859_run0 :=
  box27686_11_gram859_run0_eq

private def box27686_11_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram859_run0 0 0 1 10 (171039327981248) false).map Grid.toRows)
private def box27686_11_gram859_left : Option (Grid 12) := box27686_11_gram859_leftRows.map Grid.ofRows
private theorem box27686_11_gram859_left_eq : splitChild? row27686Orientation.signs box27686_11_gram859_run0 0 0 1 10 (171039327981248) false = box27686_11_gram859_left := by decide +kernel

private def box27686_11_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram859_run0 0 0 1 10 (171039327981248) true).map Grid.toRows)
private def box27686_11_gram859_right : Option (Grid 12) := box27686_11_gram859_rightRows.map Grid.ofRows
private theorem box27686_11_gram859_right_eq : splitChild? row27686Orientation.signs box27686_11_gram859_run0 0 0 1 10 (171039327981248) true = box27686_11_gram859_right := by decide +kernel

private def box27686_11_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram859_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59873827381739671a651a6218621762132a09740914061a590a38793a273827381732173914376a282a1a62132a0a940974061a5a67587a375a390a38793a2732173a65363525371a051a3415031403132a0a940974043a775a390a3a27352735371a34132a0a940a27375a1a471a051a341))).map Grid.toRows)
private def box27686_11_gram860_run0 : Option (Grid 12) := box27686_11_gram860_run0Rows.map Grid.ofRows
private theorem box27686_11_gram860_run0_eq : (box27686_11_gram859_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59873827381739671a651a6218621762132a09740914061a590a38793a273827381732173914376a282a1a62132a0a940974061a5a67587a375a390a38793a2732173a65363525371a051a3415031403132a0a940974043a775a390a3a27352735371a34132a0a940a27375a1a471a051a341)) = box27686_11_gram860_run0 := by decide +kernel

private def box27686_11_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram860_run0.bind (run row27686Orientation.signs 30 0x826186b996b898b661a59873827381739671a651a6218621762132a09740914061a590a38793a273827381732173914376a282a1a62132a0a9409740))).map Grid.toRows)
private def box27686_11_gram860_run32 : Option (Grid 12) := box27686_11_gram860_run32Rows.map Grid.ofRows
private theorem box27686_11_gram860_run32_eq : (box27686_11_gram860_run0.bind (run row27686Orientation.signs 30 0x826186b996b898b661a59873827381739671a651a6218621762132a09740914061a590a38793a273827381732173914376a282a1a62132a0a9409740)) = box27686_11_gram860_run32 := by decide +kernel

private theorem box27686_11_gram860_run : box27686_11_gram859_left.bind (run row27686Orientation.signs 62 0x826186b996b898b661a59873827381739671a651a6218621762132a09740914061a590a38793a273827381732173914376a282a1a62132a0a940974061a5a67587a375a390a38793a2732173a65363525371a051a3415031403132a0a940974043a775a390a3a27352735371a34132a0a940a27375a1a471a051a341) = box27686_11_gram860_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x826186b996b898b661a59873827381739671a651a6218621762132a09740914061a590a38793a273827381732173914376a282a1a62132a0a940974061a5a67587a375a390a38793a2732173a65363525371a051a3415031403132a0a940974043a775a390a3a27352735371a34132a0a940a27375a1a471a051a341 box27686_11_gram860_run0_eq (box27686_11_gram860_run32_eq)

def box27686_11_gram860 : Tree 12 := .close 62 0x826186b996b898b661a59873827381739671a651a6218621762132a09740914061a590a38793a273827381732173914376a282a1a62132a0a940974061a5a67587a375a390a38793a2732173a65363525371a051a3415031403132a0a940974043a775a390a3a27352735371a34132a0a940a27375a1a471a051a341
private theorem box27686_11_gram860_checked : box27686_11_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram859_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram860_run (by decide +kernel)

private def box27686_11_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram859_right.bind (run row27686Orientation.signs 32 0x85b4b584b4938493b3a2b562ba32b28184715471b26132a0b1a8b398b19843a761a5a675b26581a321a3b1939873b5738573a27382735273a653914363525371a34132a097409140b7a8b3a843a787a375a390a3ba83a983b783a973a273527387a185a175a1a471a341))).map Grid.toRows)
private def box27686_11_gram861_run0 : Option (Grid 12) := box27686_11_gram861_run0Rows.map Grid.ofRows
private theorem box27686_11_gram861_run0_eq : (box27686_11_gram859_right.bind (run row27686Orientation.signs 32 0x85b4b584b4938493b3a2b562ba32b28184715471b26132a0b1a8b398b19843a761a5a675b26581a321a3b1939873b5738573a27382735273a653914363525371a34132a097409140b7a8b3a843a787a375a390a3ba83a983b783a973a273527387a185a175a1a471a341)) = box27686_11_gram861_run0 := by decide +kernel

private def box27686_11_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram861_run0.bind (run row27686Orientation.signs 21 0x85b4b584b4938493b3a2b562ba32b28184715471b26132a0b1a8b398b19843a761a5a675b26581a321a3))).map Grid.toRows)
private def box27686_11_gram861_run32 : Option (Grid 12) := box27686_11_gram861_run32Rows.map Grid.ofRows
private theorem box27686_11_gram861_run32_eq : (box27686_11_gram861_run0.bind (run row27686Orientation.signs 21 0x85b4b584b4938493b3a2b562ba32b28184715471b26132a0b1a8b398b19843a761a5a675b26581a321a3)) = box27686_11_gram861_run32 := by decide +kernel

private theorem box27686_11_gram861_run : box27686_11_gram859_right.bind (run row27686Orientation.signs 53 0x85b4b584b4938493b3a2b562ba32b28184715471b26132a0b1a8b398b19843a761a5a675b26581a321a3b1939873b5738573a27382735273a653914363525371a34132a097409140b7a8b3a843a787a375a390a3ba83a983b783a973a273527387a185a175a1a471a341) = box27686_11_gram861_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x85b4b584b4938493b3a2b562ba32b28184715471b26132a0b1a8b398b19843a761a5a675b26581a321a3b1939873b5738573a27382735273a653914363525371a34132a097409140b7a8b3a843a787a375a390a3ba83a983b783a973a273527387a185a175a1a471a341 box27686_11_gram861_run0_eq (box27686_11_gram861_run32_eq)

def box27686_11_gram861 : Tree 12 := .close 53 0x85b4b584b4938493b3a2b562ba32b28184715471b26132a0b1a8b398b19843a761a5a675b26581a321a3b1939873b5738573a27382735273a653914363525371a34132a097409140b7a8b3a843a787a375a390a3ba83a983b783a973a273527387a185a175a1a471a341
private theorem box27686_11_gram861_checked : box27686_11_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram859_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram861_run (by decide +kernel)

def box27686_11_gram859 : Tree 12 := .split 18 0xb398987398409740637284714031327084a797a387a3a07380735073a471a37143717031 1 10 (171039327981248) box27686_11_gram860 box27686_11_gram861
private theorem box27686_11_gram859_checked : box27686_11_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram857_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram859_run box27686_11_gram859_left_eq box27686_11_gram859_right_eq box27686_11_gram860_checked box27686_11_gram861_checked

def box27686_11_gram857 : Tree 12 := .split 1 0x87a3 1 7 (-101108986783526) box27686_11_gram858 box27686_11_gram859
private theorem box27686_11_gram857_checked : box27686_11_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram856_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram857_run box27686_11_gram857_left_eq box27686_11_gram857_right_eq box27686_11_gram858_checked box27686_11_gram859_checked

private def box27686_11_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram856_right.bind (run row27686Orientation.signs 6 0x403184a743a797a387a35073))).map Grid.toRows)
private def box27686_11_gram862_run0 : Option (Grid 12) := box27686_11_gram862_run0Rows.map Grid.ofRows
private theorem box27686_11_gram862_run0_eq : (box27686_11_gram856_right.bind (run row27686Orientation.signs 6 0x403184a743a797a387a35073)) = box27686_11_gram862_run0 := by decide +kernel

private theorem box27686_11_gram862_run : box27686_11_gram856_right.bind (run row27686Orientation.signs 6 0x403184a743a797a387a35073) = box27686_11_gram862_run0 :=
  box27686_11_gram862_run0_eq

private def box27686_11_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram862_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram862_left : Option (Grid 12) := box27686_11_gram862_leftRows.map Grid.ofRows
private theorem box27686_11_gram862_left_eq : splitChild? row27686Orientation.signs box27686_11_gram862_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram862_left := by decide +kernel

private def box27686_11_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram862_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram862_right : Option (Grid 12) := box27686_11_gram862_rightRows.map Grid.ofRows
private theorem box27686_11_gram862_right_eq : splitChild? row27686Orientation.signs box27686_11_gram862_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram862_right := by decide +kernel

private def box27686_11_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram862_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b3a2b792ba3292a032a0b7a8b398b26575a392a38793a9739873b573a27352739740b7a8ba83b78390735371b39875a387939873974087a3a983a051a341403132709810a07380739143a4715371437175317031))).map Grid.toRows)
private def box27686_11_gram863_run0 : Option (Grid 12) := box27686_11_gram863_run0Rows.map Grid.ofRows
private theorem box27686_11_gram863_run0_eq : (box27686_11_gram862_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b3a2b792ba3292a032a0b7a8b398b26575a392a38793a9739873b573a27352739740b7a8ba83b78390735371b39875a387939873974087a3a983a051a341403132709810a07380739143a4715371437175317031)) = box27686_11_gram863_run0 := by decide +kernel

private def box27686_11_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram863_run0.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a2735273b3a2b792ba3292a032a0b7a8b398b26575a392a3))).map Grid.toRows)
private def box27686_11_gram863_run32 : Option (Grid 12) := box27686_11_gram863_run32Rows.map Grid.ofRows
private theorem box27686_11_gram863_run32_eq : (box27686_11_gram863_run0.bind (run row27686Orientation.signs 15 0x52b6b2a3b573a2735273b3a2b792ba3292a032a0b7a8b398b26575a392a3)) = box27686_11_gram863_run32 := by decide +kernel

private theorem box27686_11_gram863_run : box27686_11_gram862_left.bind (run row27686Orientation.signs 47 0x52b6b2a3b573a2735273b3a2b792ba3292a032a0b7a8b398b26575a392a38793a9739873b573a27352739740b7a8ba83b78390735371b39875a387939873974087a3a983a051a341403132709810a07380739143a4715371437175317031) = box27686_11_gram863_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x52b6b2a3b573a2735273b3a2b792ba3292a032a0b7a8b398b26575a392a38793a9739873b573a27352739740b7a8ba83b78390735371b39875a387939873974087a3a983a051a341403132709810a07380739143a4715371437175317031 box27686_11_gram863_run0_eq (box27686_11_gram863_run32_eq)

def box27686_11_gram863 : Tree 12 := .close 47 0x52b6b2a3b573a2735273b3a2b792ba3292a032a0b7a8b398b26575a392a38793a9739873b573a27352739740b7a8ba83b78390735371b39875a387939873974087a3a983a051a341403132709810a07380739143a4715371437175317031
private theorem box27686_11_gram863_checked : box27686_11_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram862_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram863_run (by decide +kernel)

private def box27686_11_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram862_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a6939683607295627691632186b960a996b861a592a390a3a9739873957391739671a651a621862192a0a9409740914086b996b861a590a39671a651a0515031a621862161a58193a97398738273917376a2a621a9409740914061a54031a62143a761a5a67587a375a390a38793a973a6536352a9409740a27352735371a05175a3537175a32173a0736372a3414031327098408073a47184716371537143717031))).map Grid.toRows)
private def box27686_11_gram864_run0 : Option (Grid 12) := box27686_11_gram864_run0Rows.map Grid.ofRows
private theorem box27686_11_gram864_run0_eq : (box27686_11_gram862_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a6939683607295627691632186b960a996b861a592a390a3a9739873957391739671a651a621862192a0a9409740914086b996b861a590a39671a651a0515031a621862161a58193a97398738273917376a2a621a9409740914061a54031a62143a761a5a67587a375a390a38793a973a6536352a9409740a27352735371a05175a3537175a32173a0736372a3414031327098408073a47184716371537143717031)) = box27686_11_gram864_run0 := by decide +kernel

private def box27686_11_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram864_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a6939683607295627691632186b960a996b861a592a390a3a9739873957391739671a651a621862192a0a9409740914086b996b861a590a39671a651a0515031a621862161a58193a97398738273917376a2a621a9409740914061a54031a62143a7))).map Grid.toRows)
private def box27686_11_gram864_run32 : Option (Grid 12) := box27686_11_gram864_run32Rows.map Grid.ofRows
private theorem box27686_11_gram864_run32_eq : (box27686_11_gram864_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a6939683607295627691632186b960a996b861a592a390a3a9739873957391739671a651a621862192a0a9409740914086b996b861a590a39671a651a0515031a621862161a58193a97398738273917376a2a621a9409740914061a54031a62143a7)) = box27686_11_gram864_run32 := by decide +kernel

private def box27686_11_gram864_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram864_run32.bind (run row27686Orientation.signs 21 0xa09696a5a695a965a6939683607295627691632186b960a996b861a592a390a3a9739873957391739671))).map Grid.toRows)
private def box27686_11_gram864_run64 : Option (Grid 12) := box27686_11_gram864_run64Rows.map Grid.ofRows
private theorem box27686_11_gram864_run64_eq : (box27686_11_gram864_run32.bind (run row27686Orientation.signs 21 0xa09696a5a695a965a6939683607295627691632186b960a996b861a592a390a3a9739873957391739671)) = box27686_11_gram864_run64 := by decide +kernel

private theorem box27686_11_gram864_run : box27686_11_gram862_right.bind (run row27686Orientation.signs 85 0xa09696a5a695a965a6939683607295627691632186b960a996b861a592a390a3a9739873957391739671a651a621862192a0a9409740914086b996b861a590a39671a651a0515031a621862161a58193a97398738273917376a2a621a9409740914061a54031a62143a761a5a67587a375a390a38793a973a6536352a9409740a27352735371a05175a3537175a32173a0736372a3414031327098408073a47184716371537143717031) = box27686_11_gram864_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0xa09696a5a695a965a6939683607295627691632186b960a996b861a592a390a3a9739873957391739671a651a621862192a0a9409740914086b996b861a590a39671a651a0515031a621862161a58193a97398738273917376a2a621a9409740914061a54031a62143a761a5a67587a375a390a38793a973a6536352a9409740a27352735371a05175a3537175a32173a0736372a3414031327098408073a47184716371537143717031 box27686_11_gram864_run0_eq (run_from_eq row27686Orientation.signs 32 21 0xa09696a5a695a965a6939683607295627691632186b960a996b861a592a390a3a9739873957391739671a651a621862192a0a9409740914086b996b861a590a39671a651a0515031a621862161a58193a97398738273917376a2a621a9409740914061a54031a62143a7 box27686_11_gram864_run32_eq (box27686_11_gram864_run64_eq))

def box27686_11_gram864 : Tree 12 := .close 85 0xa09696a5a695a965a6939683607295627691632186b960a996b861a592a390a3a9739873957391739671a651a621862192a0a9409740914086b996b861a590a39671a651a0515031a621862161a58193a97398738273917376a2a621a9409740914061a54031a62143a761a5a67587a375a390a38793a973a6536352a9409740a27352735371a05175a3537175a32173a0736372a3414031327098408073a47184716371537143717031
private theorem box27686_11_gram864_checked : box27686_11_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram862_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram864_run (by decide +kernel)

def box27686_11_gram862 : Tree 12 := .split 6 0x403184a743a797a387a35073 1 7 (-101108986783526) box27686_11_gram863 box27686_11_gram864
private theorem box27686_11_gram862_checked : box27686_11_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram856_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram862_run box27686_11_gram862_left_eq box27686_11_gram862_right_eq box27686_11_gram863_checked box27686_11_gram864_checked

def box27686_11_gram856 : Tree 12 := .split 8 0xa9409230a0739541a341a47143717031 3 7 (25887384663013) box27686_11_gram857 box27686_11_gram862
private theorem box27686_11_gram856_checked : box27686_11_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram855_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram856_run box27686_11_gram856_left_eq box27686_11_gram856_right_eq box27686_11_gram857_checked box27686_11_gram862_checked

private def box27686_11_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram855_right.bind (run row27686Orientation.signs 5 0x9230a34187a1a4714371))).map Grid.toRows)
private def box27686_11_gram865_run0 : Option (Grid 12) := box27686_11_gram865_run0Rows.map Grid.ofRows
private theorem box27686_11_gram865_run0_eq : (box27686_11_gram855_right.bind (run row27686Orientation.signs 5 0x9230a34187a1a4714371)) = box27686_11_gram865_run0 := by decide +kernel

private theorem box27686_11_gram865_run : box27686_11_gram855_right.bind (run row27686Orientation.signs 5 0x9230a34187a1a4714371) = box27686_11_gram865_run0 :=
  box27686_11_gram865_run0_eq

private def box27686_11_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram865_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram865_left : Option (Grid 12) := box27686_11_gram865_leftRows.map Grid.ofRows
private theorem box27686_11_gram865_left_eq : splitChild? row27686Orientation.signs box27686_11_gram865_run0 0 0 3 7 (25887384663013) false = box27686_11_gram865_left := by decide +kernel

private def box27686_11_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram865_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram865_right : Option (Grid 12) := box27686_11_gram865_rightRows.map Grid.ofRows
private theorem box27686_11_gram865_right_eq : splitChild? row27686Orientation.signs box27686_11_gram865_run0 0 0 3 7 (25887384663013) true = box27686_11_gram865_right := by decide +kernel

private def box27686_11_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram865_left.bind (run row27686Orientation.signs 20 0x32a084a7a273527332a0a94087a375a3a27363725371a341a031403132a043a7a273a07332707031))).map Grid.toRows)
private def box27686_11_gram866_run0 : Option (Grid 12) := box27686_11_gram866_run0Rows.map Grid.ofRows
private theorem box27686_11_gram866_run0_eq : (box27686_11_gram865_left.bind (run row27686Orientation.signs 20 0x32a084a7a273527332a0a94087a375a3a27363725371a341a031403132a043a7a273a07332707031)) = box27686_11_gram866_run0 := by decide +kernel

private theorem box27686_11_gram866_run : box27686_11_gram865_left.bind (run row27686Orientation.signs 20 0x32a084a7a273527332a0a94087a375a3a27363725371a341a031403132a043a7a273a07332707031) = box27686_11_gram866_run0 :=
  box27686_11_gram866_run0_eq

private def box27686_11_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram866_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram866_left : Option (Grid 12) := box27686_11_gram866_leftRows.map Grid.ofRows
private theorem box27686_11_gram866_left_eq : splitChild? row27686Orientation.signs box27686_11_gram866_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram866_left := by decide +kernel

private def box27686_11_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram866_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram866_right : Option (Grid 12) := box27686_11_gram866_rightRows.map Grid.ofRows
private theorem box27686_11_gram866_right_eq : splitChild? row27686Orientation.signs box27686_11_gram866_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram866_right := by decide +kernel

private def box27686_11_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram866_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66352967186217621914086b996b861a597a390a3987382735273217391437692a621862196a032a0a940974043a761a5a67597a387a375a392a390a3a27382732173605282a1a471a051a34150314031a62132a0a940984043a761a5a6755273a1732173a07380735073a6536352a4718471537143717031))).map Grid.toRows)
private def box27686_11_gram867_run0 : Option (Grid 12) := box27686_11_gram867_run0Rows.map Grid.ofRows
private theorem box27686_11_gram867_run0_eq : (box27686_11_gram866_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66352967186217621914086b996b861a597a390a3987382735273217391437692a621862196a032a0a940974043a761a5a67597a387a375a392a390a3a27382732173605282a1a471a051a34150314031a62132a0a940984043a761a5a6755273a1732173a07380735073a6536352a4718471537143717031)) = box27686_11_gram867_run0 := by decide +kernel

private def box27686_11_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram867_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66352967186217621914086b996b861a597a390a3987382735273217391437692a621862196a032a0a940974043a761a5a67597a387a375a3))).map Grid.toRows)
private def box27686_11_gram867_run32 : Option (Grid 12) := box27686_11_gram867_run32Rows.map Grid.ofRows
private theorem box27686_11_gram867_run32_eq : (box27686_11_gram867_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66352967186217621914086b996b861a597a390a3987382735273217391437692a621862196a032a0a940974043a761a5a67597a387a375a3)) = box27686_11_gram867_run32 := by decide +kernel

private theorem box27686_11_gram867_run : box27686_11_gram866_left.bind (run row27686Orientation.signs 64 0x63b996b8b39898b66352967186217621914086b996b861a597a390a3987382735273217391437692a621862196a032a0a940974043a761a5a67597a387a375a392a390a3a27382732173605282a1a471a051a34150314031a62132a0a940984043a761a5a6755273a1732173a07380735073a6536352a4718471537143717031) = box27686_11_gram867_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x63b996b8b39898b66352967186217621914086b996b861a597a390a3987382735273217391437692a621862196a032a0a940974043a761a5a67597a387a375a392a390a3a27382732173605282a1a471a051a34150314031a62132a0a940984043a761a5a6755273a1732173a07380735073a6536352a4718471537143717031 box27686_11_gram867_run0_eq (box27686_11_gram867_run32_eq)

def box27686_11_gram867 : Tree 12 := .close 64 0x63b996b8b39898b66352967186217621914086b996b861a597a390a3987382735273217391437692a621862196a032a0a940974043a761a5a67597a387a375a392a390a3a27382732173605282a1a471a051a34150314031a62132a0a940984043a761a5a6755273a1732173a07380735073a6536352a4718471537143717031
private theorem box27686_11_gram867_checked : box27686_11_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram866_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram867_run (by decide +kernel)

private def box27686_11_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram866_right.bind (run row27686Orientation.signs 32 0x76a5a69576959675a96595749754a693a953975376929562965263529571547196a092a032a0a94097409540914075a392a390a3a27352736052a47154715371a3419731a0315031403132a0a94043a7a675957475a390a3a2735273a173a07350739143a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_11_gram868_run0 : Option (Grid 12) := box27686_11_gram868_run0Rows.map Grid.ofRows
private theorem box27686_11_gram868_run0_eq : (box27686_11_gram866_right.bind (run row27686Orientation.signs 32 0x76a5a69576959675a96595749754a693a953975376929562965263529571547196a092a032a0a94097409540914075a392a390a3a27352736052a47154715371a3419731a0315031403132a0a94043a7a675957475a390a3a2735273a173a07350739143a4715471a3716371537143717031)) = box27686_11_gram868_run0 := by decide +kernel

private def box27686_11_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram868_run0.bind (run row27686Orientation.signs 25 0x76a5a69576959675a96595749754a693a953975376929562965263529571547196a092a032a0a94097409540914075a392a3))).map Grid.toRows)
private def box27686_11_gram868_run32 : Option (Grid 12) := box27686_11_gram868_run32Rows.map Grid.ofRows
private theorem box27686_11_gram868_run32_eq : (box27686_11_gram868_run0.bind (run row27686Orientation.signs 25 0x76a5a69576959675a96595749754a693a953975376929562965263529571547196a092a032a0a94097409540914075a392a3)) = box27686_11_gram868_run32 := by decide +kernel

private theorem box27686_11_gram868_run : box27686_11_gram866_right.bind (run row27686Orientation.signs 57 0x76a5a69576959675a96595749754a693a953975376929562965263529571547196a092a032a0a94097409540914075a392a390a3a27352736052a47154715371a3419731a0315031403132a0a94043a7a675957475a390a3a2735273a173a07350739143a4715471a3716371537143717031) = box27686_11_gram868_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x76a5a69576959675a96595749754a693a953975376929562965263529571547196a092a032a0a94097409540914075a392a390a3a27352736052a47154715371a3419731a0315031403132a0a94043a7a675957475a390a3a2735273a173a07350739143a4715471a3716371537143717031 box27686_11_gram868_run0_eq (box27686_11_gram868_run32_eq)

def box27686_11_gram868 : Tree 12 := .close 57 0x76a5a69576959675a96595749754a693a953975376929562965263529571547196a092a032a0a94097409540914075a392a390a3a27352736052a47154715371a3419731a0315031403132a0a94043a7a675957475a390a3a2735273a173a07350739143a4715471a3716371537143717031
private theorem box27686_11_gram868_checked : box27686_11_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram866_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram868_run (by decide +kernel)

def box27686_11_gram866 : Tree 12 := .split 20 0x32a084a7a273527332a0a94087a375a3a27363725371a341a031403132a043a7a273a07332707031 1 7 (-77798873050952) box27686_11_gram867 box27686_11_gram868
private theorem box27686_11_gram866_checked : box27686_11_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram865_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram866_run box27686_11_gram866_left_eq box27686_11_gram866_right_eq box27686_11_gram867_checked box27686_11_gram868_checked

private def box27686_11_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram865_right.bind (run row27686Orientation.signs 19 0x32a0a273a051504132a075a3a2735471537132a0a273403132a043a787a375a3a273a0737031))).map Grid.toRows)
private def box27686_11_gram869_run0 : Option (Grid 12) := box27686_11_gram869_run0Rows.map Grid.ofRows
private theorem box27686_11_gram869_run0_eq : (box27686_11_gram865_right.bind (run row27686Orientation.signs 19 0x32a0a273a051504132a075a3a2735471537132a0a273403132a043a787a375a3a273a0737031)) = box27686_11_gram869_run0 := by decide +kernel

private theorem box27686_11_gram869_run : box27686_11_gram865_right.bind (run row27686Orientation.signs 19 0x32a0a273a051504132a075a3a2735471537132a0a273403132a043a787a375a3a273a0737031) = box27686_11_gram869_run0 :=
  box27686_11_gram869_run0_eq

private def box27686_11_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram869_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram869_left : Option (Grid 12) := box27686_11_gram869_leftRows.map Grid.ofRows
private theorem box27686_11_gram869_left_eq : splitChild? row27686Orientation.signs box27686_11_gram869_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram869_left := by decide +kernel

private def box27686_11_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram869_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram869_right : Option (Grid 12) := box27686_11_gram869_rightRows.map Grid.ofRows
private theorem box27686_11_gram869_right_eq : splitChild? row27686Orientation.signs box27686_11_gram869_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram869_right := by decide +kernel

private def box27686_11_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram869_left.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a59671a62186217621974086b961a582a390a3819376929671a621a9409740914061a590a3a9739873a27382732173914376a24031a62132a0a940974043a761a5a67587a375a392a390a3a973a2732173a073a65363525371a051a3415031403132a0a940974043a775a3a2735273a073904363725371a0519741a341503140313270984084a743a775a380739143a471537143717031))).map Grid.toRows)
private def box27686_11_gram870_run0 : Option (Grid 12) := box27686_11_gram870_run0Rows.map Grid.ofRows
private theorem box27686_11_gram870_run0_eq : (box27686_11_gram869_left.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a59671a62186217621974086b961a582a390a3819376929671a621a9409740914061a590a3a9739873a27382732173914376a24031a62132a0a940974043a761a5a67587a375a392a390a3a973a2732173a073a65363525371a051a3415031403132a0a940974043a775a3a2735273a073904363725371a0519741a341503140313270984084a743a775a380739143a471537143717031)) = box27686_11_gram870_run0 := by decide +kernel

private def box27686_11_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram870_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a59671a62186217621974086b961a582a390a3819376929671a621a9409740914061a590a3a9739873a27382732173914376a24031a62132a0a940974043a761a5a67587a375a392a390a3a973a2732173a073a6536352))).map Grid.toRows)
private def box27686_11_gram870_run32 : Option (Grid 12) := box27686_11_gram870_run32Rows.map Grid.ofRows
private theorem box27686_11_gram870_run32_eq : (box27686_11_gram870_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a59671a62186217621974086b961a582a390a3819376929671a621a9409740914061a590a3a9739873a27382732173914376a24031a62132a0a940974043a761a5a67587a375a392a390a3a973a2732173a073a6536352)) = box27686_11_gram870_run32 := by decide +kernel

private def box27686_11_gram870_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram870_run32.bind (run row27686Orientation.signs 19 0x9762769196719761762196b898b661a59671a62186217621974086b961a582a390a381937692))).map Grid.toRows)
private def box27686_11_gram870_run64 : Option (Grid 12) := box27686_11_gram870_run64Rows.map Grid.ofRows
private theorem box27686_11_gram870_run64_eq : (box27686_11_gram870_run32.bind (run row27686Orientation.signs 19 0x9762769196719761762196b898b661a59671a62186217621974086b961a582a390a381937692)) = box27686_11_gram870_run64 := by decide +kernel

private theorem box27686_11_gram870_run : box27686_11_gram869_left.bind (run row27686Orientation.signs 83 0x9762769196719761762196b898b661a59671a62186217621974086b961a582a390a3819376929671a621a9409740914061a590a3a9739873a27382732173914376a24031a62132a0a940974043a761a5a67587a375a392a390a3a973a2732173a073a65363525371a051a3415031403132a0a940974043a775a3a2735273a073904363725371a0519741a341503140313270984084a743a775a380739143a471537143717031) = box27686_11_gram870_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x9762769196719761762196b898b661a59671a62186217621974086b961a582a390a3819376929671a621a9409740914061a590a3a9739873a27382732173914376a24031a62132a0a940974043a761a5a67587a375a392a390a3a973a2732173a073a65363525371a051a3415031403132a0a940974043a775a3a2735273a073904363725371a0519741a341503140313270984084a743a775a380739143a471537143717031 box27686_11_gram870_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x9762769196719761762196b898b661a59671a62186217621974086b961a582a390a3819376929671a621a9409740914061a590a3a9739873a27382732173914376a24031a62132a0a940974043a761a5a67587a375a392a390a3a973a2732173a073a6536352 box27686_11_gram870_run32_eq (box27686_11_gram870_run64_eq))

def box27686_11_gram870 : Tree 12 := .close 83 0x9762769196719761762196b898b661a59671a62186217621974086b961a582a390a3819376929671a621a9409740914061a590a3a9739873a27382732173914376a24031a62132a0a940974043a761a5a67587a375a392a390a3a973a2732173a073a65363525371a051a3415031403132a0a940974043a775a3a2735273a073904363725371a0519741a341503140313270984084a743a775a380739143a471537143717031
private theorem box27686_11_gram870_checked : box27686_11_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram869_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram870_run (by decide +kernel)

private def box27686_11_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram869_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759675637575a39873975395629671957153718621762192a0a9409740617592a381a390a3a27382735273217391437692956282a1a05197315031403196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a380a3a273217363726052a47184715371a051a3415031403132a0a94084a743a775a3a2735273a173a072a471a3716371537143717031))).map Grid.toRows)
private def box27686_11_gram871_run0 : Option (Grid 12) := box27686_11_gram871_run0Rows.map Grid.ofRows
private theorem box27686_11_gram871_run0_eq : (box27686_11_gram869_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759675637575a39873975395629671957153718621762192a0a9409740617592a381a390a3a27382735273217391437692956282a1a05197315031403196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a380a3a273217363726052a47184715371a051a3415031403132a0a94084a743a775a3a2735273a173a072a471a3716371537143717031)) = box27686_11_gram871_run0 := by decide +kernel

private def box27686_11_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram871_run0.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759675637575a39873975395629671957153718621762192a0a9409740617592a381a390a3a27382735273217391437692956282a1a05197315031403196a092a032a0a94098409740914043a761a5a675))).map Grid.toRows)
private def box27686_11_gram871_run32 : Option (Grid 12) := box27686_11_gram871_run32Rows.map Grid.ofRows
private theorem box27686_11_gram871_run32_eq : (box27686_11_gram871_run0.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759675637575a39873975395629671957153718621762192a0a9409740617592a381a390a3a27382735273217391437692956282a1a05197315031403196a092a032a0a94098409740914043a761a5a675)) = box27686_11_gram871_run32 := by decide +kernel

private def box27686_11_gram871_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram871_run32.bind (run row27686Orientation.signs 12 0x63a996b898b6a6759675637575a398739753956296719571))).map Grid.toRows)
private def box27686_11_gram871_run64 : Option (Grid 12) := box27686_11_gram871_run64Rows.map Grid.ofRows
private theorem box27686_11_gram871_run64_eq : (box27686_11_gram871_run32.bind (run row27686Orientation.signs 12 0x63a996b898b6a6759675637575a398739753956296719571)) = box27686_11_gram871_run64 := by decide +kernel

private theorem box27686_11_gram871_run : box27686_11_gram869_right.bind (run row27686Orientation.signs 76 0x63a996b898b6a6759675637575a39873975395629671957153718621762192a0a9409740617592a381a390a3a27382735273217391437692956282a1a05197315031403196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a380a3a273217363726052a47184715371a051a3415031403132a0a94084a743a775a3a2735273a173a072a471a3716371537143717031) = box27686_11_gram871_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x63a996b898b6a6759675637575a39873975395629671957153718621762192a0a9409740617592a381a390a3a27382735273217391437692956282a1a05197315031403196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a380a3a273217363726052a47184715371a051a3415031403132a0a94084a743a775a3a2735273a173a072a471a3716371537143717031 box27686_11_gram871_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x63a996b898b6a6759675637575a39873975395629671957153718621762192a0a9409740617592a381a390a3a27382735273217391437692956282a1a05197315031403196a092a032a0a94098409740914043a761a5a675 box27686_11_gram871_run32_eq (box27686_11_gram871_run64_eq))

def box27686_11_gram871 : Tree 12 := .close 76 0x63a996b898b6a6759675637575a39873975395629671957153718621762192a0a9409740617592a381a390a3a27382735273217391437692956282a1a05197315031403196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a380a3a273217363726052a47184715371a051a3415031403132a0a94084a743a775a3a2735273a173a072a471a3716371537143717031
private theorem box27686_11_gram871_checked : box27686_11_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram869_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram871_run (by decide +kernel)

def box27686_11_gram869 : Tree 12 := .split 19 0x32a0a273a051504132a075a3a2735471537132a0a273403132a043a787a375a3a273a0737031 1 7 (-77798873050952) box27686_11_gram870 box27686_11_gram871
private theorem box27686_11_gram869_checked : box27686_11_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram865_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram869_run box27686_11_gram869_left_eq box27686_11_gram869_right_eq box27686_11_gram870_checked box27686_11_gram871_checked

def box27686_11_gram865 : Tree 12 := .split 5 0x9230a34187a1a4714371 3 7 (25887384663013) box27686_11_gram866 box27686_11_gram869
private theorem box27686_11_gram865_checked : box27686_11_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram855_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram865_run box27686_11_gram865_left_eq box27686_11_gram865_right_eq box27686_11_gram866_checked box27686_11_gram869_checked

def box27686_11_gram855 : Tree 12 := .split 1 0xa931 1 7 (-89453929917239) box27686_11_gram856 box27686_11_gram865
private theorem box27686_11_gram855_checked : box27686_11_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram854_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram855_run box27686_11_gram855_left_eq box27686_11_gram855_right_eq box27686_11_gram856_checked box27686_11_gram865_checked

private def box27686_11_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram854_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_11_gram872_run0 : Option (Grid 12) := box27686_11_gram872_run0Rows.map Grid.ofRows
private theorem box27686_11_gram872_run0_eq : (box27686_11_gram854_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_11_gram872_run0 := by decide +kernel

private theorem box27686_11_gram872_run : box27686_11_gram854_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_11_gram872_run0 :=
  box27686_11_gram872_run0_eq

def box27686_11_gram872 : Tree 12 := .close 1 0xa031
private theorem box27686_11_gram872_checked : box27686_11_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram854_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram872_run (by decide +kernel)

def box27686_11_gram854 : Tree 12 := .split 2 0x437575a3 1 10 (182694384847535) box27686_11_gram855 box27686_11_gram872
theorem box27686_11_gram854_checked : box27686_11_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram853_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram854_run box27686_11_gram854_left_eq box27686_11_gram854_right_eq box27686_11_gram855_checked box27686_11_gram872_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
