module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram612_right.bind (run row27686Orientation.signs 3 0x507397317031))).map Grid.toRows)
private def box27686_23_gram628_run0 : Option (Grid 12) := box27686_23_gram628_run0Rows.map Grid.ofRows
private theorem box27686_23_gram628_run0_eq : (box27686_23_gram612_right.bind (run row27686Orientation.signs 3 0x507397317031)) = box27686_23_gram628_run0 := by decide +kernel

private theorem box27686_23_gram628_run : box27686_23_gram612_right.bind (run row27686Orientation.signs 3 0x507397317031) = box27686_23_gram628_run0 :=
  box27686_23_gram628_run0_eq

private def box27686_23_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram628_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram628_left : Option (Grid 12) := box27686_23_gram628_leftRows.map Grid.ofRows
private theorem box27686_23_gram628_left_eq : splitChild? row27686Orientation.signs box27686_23_gram628_run0 0 0 1 10 (151290085734442) false = box27686_23_gram628_left := by decide +kernel

private def box27686_23_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram628_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram628_right : Option (Grid 12) := box27686_23_gram628_rightRows.map Grid.ofRows
private theorem box27686_23_gram628_right_eq : splitChild? row27686Orientation.signs box27686_23_gram628_run0 0 0 1 10 (151290085734442) true = box27686_23_gram628_right := by decide +kernel

private def box27686_23_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram628_left.bind (run row27686Orientation.signs 3 0x87a3a341a471))).map Grid.toRows)
private def box27686_23_gram629_run0 : Option (Grid 12) := box27686_23_gram629_run0Rows.map Grid.ofRows
private theorem box27686_23_gram629_run0_eq : (box27686_23_gram628_left.bind (run row27686Orientation.signs 3 0x87a3a341a471)) = box27686_23_gram629_run0 := by decide +kernel

private theorem box27686_23_gram629_run : box27686_23_gram628_left.bind (run row27686Orientation.signs 3 0x87a3a341a471) = box27686_23_gram629_run0 :=
  box27686_23_gram629_run0_eq

private def box27686_23_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram629_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram629_left : Option (Grid 12) := box27686_23_gram629_leftRows.map Grid.ofRows
private theorem box27686_23_gram629_left_eq : splitChild? row27686Orientation.signs box27686_23_gram629_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram629_left := by decide +kernel

private def box27686_23_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram629_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram629_right : Option (Grid 12) := box27686_23_gram629_rightRows.map Grid.ofRows
private theorem box27686_23_gram629_right_eq : splitChild? row27686Orientation.signs box27686_23_gram629_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram629_right := by decide +kernel

private def box27686_23_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram629_left.bind (run row27686Orientation.signs 30 0xb398a94097a390a38793a9839873a0515031a9409840974084a787a390a38493a9835371a051a3414031a9409810a0738073914375a1a47143717031))).map Grid.toRows)
private def box27686_23_gram630_run0 : Option (Grid 12) := box27686_23_gram630_run0Rows.map Grid.ofRows
private theorem box27686_23_gram630_run0_eq : (box27686_23_gram629_left.bind (run row27686Orientation.signs 30 0xb398a94097a390a38793a9839873a0515031a9409840974084a787a390a38493a9835371a051a3414031a9409810a0738073914375a1a47143717031)) = box27686_23_gram630_run0 := by decide +kernel

private theorem box27686_23_gram630_run : box27686_23_gram629_left.bind (run row27686Orientation.signs 30 0xb398a94097a390a38793a9839873a0515031a9409840974084a787a390a38493a9835371a051a3414031a9409810a0738073914375a1a47143717031) = box27686_23_gram630_run0 :=
  box27686_23_gram630_run0_eq

private def box27686_23_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram630_run0 0 0 3 7 (12924204380441) false).map Grid.toRows)
private def box27686_23_gram630_left : Option (Grid 12) := box27686_23_gram630_leftRows.map Grid.ofRows
private theorem box27686_23_gram630_left_eq : splitChild? row27686Orientation.signs box27686_23_gram630_run0 0 0 3 7 (12924204380441) false = box27686_23_gram630_left := by decide +kernel

private def box27686_23_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram630_run0 0 0 3 7 (12924204380441) true).map Grid.toRows)
private def box27686_23_gram630_right : Option (Grid 12) := box27686_23_gram630_rightRows.map Grid.ofRows
private theorem box27686_23_gram630_right_eq : splitChild? row27686Orientation.signs box27686_23_gram630_run0 0 0 3 7 (12924204380441) true = box27686_23_gram630_right := by decide +kernel

private def box27686_23_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram630_left.bind (run row27686Orientation.signs 25 0xb753b562b732b3a9b7a852b6b265b2a3ba83b573a2735273a3413270a940b3a9b398b79497a3b7839873a073907343717031))).map Grid.toRows)
private def box27686_23_gram631_run0 : Option (Grid 12) := box27686_23_gram631_run0Rows.map Grid.ofRows
private theorem box27686_23_gram631_run0_eq : (box27686_23_gram630_left.bind (run row27686Orientation.signs 25 0xb753b562b732b3a9b7a852b6b265b2a3ba83b573a2735273a3413270a940b3a9b398b79497a3b7839873a073907343717031)) = box27686_23_gram631_run0 := by decide +kernel

private theorem box27686_23_gram631_run : box27686_23_gram630_left.bind (run row27686Orientation.signs 25 0xb753b562b732b3a9b7a852b6b265b2a3ba83b573a2735273a3413270a940b3a9b398b79497a3b7839873a073907343717031) = box27686_23_gram631_run0 :=
  box27686_23_gram631_run0_eq

def box27686_23_gram631 : Tree 12 := .close 25 0xb753b562b732b3a9b7a852b6b265b2a3ba83b573a2735273a3413270a940b3a9b398b79497a3b7839873a073907343717031
private theorem box27686_23_gram631_checked : box27686_23_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram630_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram631_run (by decide +kernel)

private def box27686_23_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram630_right.bind (run row27686Orientation.signs 24 0xb265b573b253b562b732b3a9b7a852b6b265b2a3ba83a983b573a2735273a3413270b3a9b398b794b783987343717031))).map Grid.toRows)
private def box27686_23_gram632_run0 : Option (Grid 12) := box27686_23_gram632_run0Rows.map Grid.ofRows
private theorem box27686_23_gram632_run0_eq : (box27686_23_gram630_right.bind (run row27686Orientation.signs 24 0xb265b573b253b562b732b3a9b7a852b6b265b2a3ba83a983b573a2735273a3413270b3a9b398b794b783987343717031)) = box27686_23_gram632_run0 := by decide +kernel

private theorem box27686_23_gram632_run : box27686_23_gram630_right.bind (run row27686Orientation.signs 24 0xb265b573b253b562b732b3a9b7a852b6b265b2a3ba83a983b573a2735273a3413270b3a9b398b794b783987343717031) = box27686_23_gram632_run0 :=
  box27686_23_gram632_run0_eq

def box27686_23_gram632 : Tree 12 := .close 24 0xb265b573b253b562b732b3a9b7a852b6b265b2a3ba83a983b573a2735273a3413270b3a9b398b794b783987343717031
private theorem box27686_23_gram632_checked : box27686_23_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram630_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram632_run (by decide +kernel)

def box27686_23_gram630 : Tree 12 := .split 30 0xb398a94097a390a38793a9839873a0515031a9409840974084a787a390a38493a9835371a051a3414031a9409810a0738073914375a1a47143717031 3 7 (12924204380441) box27686_23_gram631 box27686_23_gram632
private theorem box27686_23_gram630_checked : box27686_23_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram629_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram630_run box27686_23_gram630_left_eq box27686_23_gram630_right_eq box27686_23_gram631_checked box27686_23_gram632_checked

private def box27686_23_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram629_right.bind (run row27686Orientation.signs 14 0x98408493927384713270981084a78073914387a175a1a47143717031))).map Grid.toRows)
private def box27686_23_gram633_run0 : Option (Grid 12) := box27686_23_gram633_run0Rows.map Grid.ofRows
private theorem box27686_23_gram633_run0_eq : (box27686_23_gram629_right.bind (run row27686Orientation.signs 14 0x98408493927384713270981084a78073914387a175a1a47143717031)) = box27686_23_gram633_run0 := by decide +kernel

private theorem box27686_23_gram633_run : box27686_23_gram629_right.bind (run row27686Orientation.signs 14 0x98408493927384713270981084a78073914387a175a1a47143717031) = box27686_23_gram633_run0 :=
  box27686_23_gram633_run0_eq

private def box27686_23_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram633_run0 0 0 3 7 (12924204380441) false).map Grid.toRows)
private def box27686_23_gram633_left : Option (Grid 12) := box27686_23_gram633_leftRows.map Grid.ofRows
private theorem box27686_23_gram633_left_eq : splitChild? row27686Orientation.signs box27686_23_gram633_run0 0 0 3 7 (12924204380441) false = box27686_23_gram633_left := by decide +kernel

private def box27686_23_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram633_run0 0 0 3 7 (12924204380441) true).map Grid.toRows)
private def box27686_23_gram633_right : Option (Grid 12) := box27686_23_gram633_rightRows.map Grid.ofRows
private theorem box27686_23_gram633_right_eq : splitChild? row27686Orientation.signs box27686_23_gram633_run0 0 0 3 7 (12924204380441) true = box27686_23_gram633_right := by decide +kernel

private def box27686_23_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram633_left.bind (run row27686Orientation.signs 24 0xb7949740b7839073a9409740b3988793987387939073974087a390a3a9836372a34140313270a940a073a37143717031))).map Grid.toRows)
private def box27686_23_gram634_run0 : Option (Grid 12) := box27686_23_gram634_run0Rows.map Grid.ofRows
private theorem box27686_23_gram634_run0_eq : (box27686_23_gram633_left.bind (run row27686Orientation.signs 24 0xb7949740b7839073a9409740b3988793987387939073974087a390a3a9836372a34140313270a940a073a37143717031)) = box27686_23_gram634_run0 := by decide +kernel

private theorem box27686_23_gram634_run : box27686_23_gram633_left.bind (run row27686Orientation.signs 24 0xb7949740b7839073a9409740b3988793987387939073974087a390a3a9836372a34140313270a940a073a37143717031) = box27686_23_gram634_run0 :=
  box27686_23_gram634_run0_eq

private def box27686_23_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram634_run0 0 0 1 7 (-100052160275907) false).map Grid.toRows)
private def box27686_23_gram634_left : Option (Grid 12) := box27686_23_gram634_leftRows.map Grid.ofRows
private theorem box27686_23_gram634_left_eq : splitChild? row27686Orientation.signs box27686_23_gram634_run0 0 0 1 7 (-100052160275907) false = box27686_23_gram634_left := by decide +kernel

private def box27686_23_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram634_run0 0 0 1 7 (-100052160275907) true).map Grid.toRows)
private def box27686_23_gram634_right : Option (Grid 12) := box27686_23_gram634_rightRows.map Grid.ofRows
private theorem box27686_23_gram634_right_eq : splitChild? row27686Orientation.signs box27686_23_gram634_run0 0 0 1 7 (-100052160275907) true = box27686_23_gram634_right := by decide +kernel

private def box27686_23_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram634_left.bind (run row27686Orientation.signs 32 0x85b9b59895b698739673b5739573857376929672635285715371874192a0974084a7b79497a387a392a390a38493a983a27352738173a073765375a1a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram635_run0 : Option (Grid 12) := box27686_23_gram635_run0Rows.map Grid.ofRows
private theorem box27686_23_gram635_run0_eq : (box27686_23_gram634_left.bind (run row27686Orientation.signs 32 0x85b9b59895b698739673b5739573857376929672635285715371874192a0974084a7b79497a387a392a390a38493a983a27352738173a073765375a1a3716371537143717031)) = box27686_23_gram635_run0 := by decide +kernel

private def box27686_23_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram635_run0.bind (run row27686Orientation.signs 3 0x85b9b59895b6))).map Grid.toRows)
private def box27686_23_gram635_run32 : Option (Grid 12) := box27686_23_gram635_run32Rows.map Grid.ofRows
private theorem box27686_23_gram635_run32_eq : (box27686_23_gram635_run0.bind (run row27686Orientation.signs 3 0x85b9b59895b6)) = box27686_23_gram635_run32 := by decide +kernel

private theorem box27686_23_gram635_run : box27686_23_gram634_left.bind (run row27686Orientation.signs 35 0x85b9b59895b698739673b5739573857376929672635285715371874192a0974084a7b79497a387a392a390a38493a983a27352738173a073765375a1a3716371537143717031) = box27686_23_gram635_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x85b9b59895b698739673b5739573857376929672635285715371874192a0974084a7b79497a387a392a390a38493a983a27352738173a073765375a1a3716371537143717031 box27686_23_gram635_run0_eq (box27686_23_gram635_run32_eq)

def box27686_23_gram635 : Tree 12 := .close 35 0x85b9b59895b698739673b5739573857376929672635285715371874192a0974084a7b79497a387a392a390a38493a983a27352738173a073765375a1a3716371537143717031
private theorem box27686_23_gram635_checked : box27686_23_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram634_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram635_run (by decide +kernel)

private def box27686_23_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram634_right.bind (run row27686Orientation.signs 32 0xb562b532b261b3a9b2a8b398b19861a5b184a9839873a2738273527381732173a653ba92635284715371a34192a03270a9409740b26587a390a38493b193a983b573a27352738173a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram636_run0 : Option (Grid 12) := box27686_23_gram636_run0Rows.map Grid.ofRows
private theorem box27686_23_gram636_run0_eq : (box27686_23_gram634_right.bind (run row27686Orientation.signs 32 0xb562b532b261b3a9b2a8b398b19861a5b184a9839873a2738273527381732173a653ba92635284715371a34192a03270a9409740b26587a390a38493b193a983b573a27352738173a073914375a1a471a371537143717031)) = box27686_23_gram636_run0 := by decide +kernel

private def box27686_23_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram636_run0.bind (run row27686Orientation.signs 12 0xb562b532b261b3a9b2a8b398b19861a5b184a9839873a273))).map Grid.toRows)
private def box27686_23_gram636_run32 : Option (Grid 12) := box27686_23_gram636_run32Rows.map Grid.ofRows
private theorem box27686_23_gram636_run32_eq : (box27686_23_gram636_run0.bind (run row27686Orientation.signs 12 0xb562b532b261b3a9b2a8b398b19861a5b184a9839873a273)) = box27686_23_gram636_run32 := by decide +kernel

private theorem box27686_23_gram636_run : box27686_23_gram634_right.bind (run row27686Orientation.signs 44 0xb562b532b261b3a9b2a8b398b19861a5b184a9839873a2738273527381732173a653ba92635284715371a34192a03270a9409740b26587a390a38493b193a983b573a27352738173a073914375a1a471a371537143717031) = box27686_23_gram636_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb562b532b261b3a9b2a8b398b19861a5b184a9839873a2738273527381732173a653ba92635284715371a34192a03270a9409740b26587a390a38493b193a983b573a27352738173a073914375a1a471a371537143717031 box27686_23_gram636_run0_eq (box27686_23_gram636_run32_eq)

def box27686_23_gram636 : Tree 12 := .close 44 0xb562b532b261b3a9b2a8b398b19861a5b184a9839873a2738273527381732173a653ba92635284715371a34192a03270a9409740b26587a390a38493b193a983b573a27352738173a073914375a1a471a371537143717031
private theorem box27686_23_gram636_checked : box27686_23_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram634_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram636_run (by decide +kernel)

def box27686_23_gram634 : Tree 12 := .split 24 0xb7949740b7839073a9409740b3988793987387939073974087a390a3a9836372a34140313270a940a073a37143717031 1 7 (-100052160275907) box27686_23_gram635 box27686_23_gram636
private theorem box27686_23_gram634_checked : box27686_23_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram633_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram634_run box27686_23_gram634_left_eq box27686_23_gram634_right_eq box27686_23_gram635_checked box27686_23_gram636_checked

private def box27686_23_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram633_right.bind (run row27686Orientation.signs 21 0xb794b7839740b39890a387939873a940974087a390a3a9836372a34140313270a940a073a37143717031))).map Grid.toRows)
private def box27686_23_gram637_run0 : Option (Grid 12) := box27686_23_gram637_run0Rows.map Grid.ofRows
private theorem box27686_23_gram637_run0_eq : (box27686_23_gram633_right.bind (run row27686Orientation.signs 21 0xb794b7839740b39890a387939873a940974087a390a3a9836372a34140313270a940a073a37143717031)) = box27686_23_gram637_run0 := by decide +kernel

private theorem box27686_23_gram637_run : box27686_23_gram633_right.bind (run row27686Orientation.signs 21 0xb794b7839740b39890a387939873a940974087a390a3a9836372a34140313270a940a073a37143717031) = box27686_23_gram637_run0 :=
  box27686_23_gram637_run0_eq

private def box27686_23_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram637_run0 0 0 1 7 (-100052160275907) false).map Grid.toRows)
private def box27686_23_gram637_left : Option (Grid 12) := box27686_23_gram637_leftRows.map Grid.ofRows
private theorem box27686_23_gram637_left_eq : splitChild? row27686Orientation.signs box27686_23_gram637_run0 0 0 1 7 (-100052160275907) false = box27686_23_gram637_left := by decide +kernel

private def box27686_23_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram637_run0 0 0 1 7 (-100052160275907) true).map Grid.toRows)
private def box27686_23_gram637_right : Option (Grid 12) := box27686_23_gram637_rightRows.map Grid.ofRows
private theorem box27686_23_gram637_right_eq : splitChild? row27686Orientation.signs box27686_23_gram637_run0 0 0 1 7 (-100052160275907) true = box27686_23_gram637_right := by decide +kernel

private def box27686_23_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram637_left.bind (run row27686Orientation.signs 21 0x85b995b8b59885a49873b5739573857395715471537184a797a387a38493a983914375a1a471a3714371))).map Grid.toRows)
private def box27686_23_gram638_run0 : Option (Grid 12) := box27686_23_gram638_run0Rows.map Grid.ofRows
private theorem box27686_23_gram638_run0_eq : (box27686_23_gram637_left.bind (run row27686Orientation.signs 21 0x85b995b8b59885a49873b5739573857395715471537184a797a387a38493a983914375a1a471a3714371)) = box27686_23_gram638_run0 := by decide +kernel

private theorem box27686_23_gram638_run : box27686_23_gram637_left.bind (run row27686Orientation.signs 21 0x85b995b8b59885a49873b5739573857395715471537184a797a387a38493a983914375a1a471a3714371) = box27686_23_gram638_run0 :=
  box27686_23_gram638_run0_eq

def box27686_23_gram638 : Tree 12 := .close 21 0x85b995b8b59885a49873b5739573857395715471537184a797a387a38493a983914375a1a471a3714371
private theorem box27686_23_gram638_checked : box27686_23_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram637_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram638_run (by decide +kernel)

private def box27686_23_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram637_right.bind (run row27686Orientation.signs 32 0xb162b132b261b3a9b2a8b19861a5a9839873a2738273917381732173a653ba9263525371a34192a03270a9409740b265b18487a392a38493b193a983b573a2735273a073907375a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram639_run0 : Option (Grid 12) := box27686_23_gram639_run0Rows.map Grid.ofRows
private theorem box27686_23_gram639_run0_eq : (box27686_23_gram637_right.bind (run row27686Orientation.signs 32 0xb162b132b261b3a9b2a8b19861a5a9839873a2738273917381732173a653ba9263525371a34192a03270a9409740b265b18487a392a38493b193a983b573a2735273a073907375a1a471a371537143717031)) = box27686_23_gram639_run0 := by decide +kernel

private def box27686_23_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram639_run0.bind (run row27686Orientation.signs 9 0xb162b132b261b3a9b2a8b19861a5a9839873))).map Grid.toRows)
private def box27686_23_gram639_run32 : Option (Grid 12) := box27686_23_gram639_run32Rows.map Grid.ofRows
private theorem box27686_23_gram639_run32_eq : (box27686_23_gram639_run0.bind (run row27686Orientation.signs 9 0xb162b132b261b3a9b2a8b19861a5a9839873)) = box27686_23_gram639_run32 := by decide +kernel

private theorem box27686_23_gram639_run : box27686_23_gram637_right.bind (run row27686Orientation.signs 41 0xb162b132b261b3a9b2a8b19861a5a9839873a2738273917381732173a653ba9263525371a34192a03270a9409740b265b18487a392a38493b193a983b573a2735273a073907375a1a471a371537143717031) = box27686_23_gram639_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb162b132b261b3a9b2a8b19861a5a9839873a2738273917381732173a653ba9263525371a34192a03270a9409740b265b18487a392a38493b193a983b573a2735273a073907375a1a471a371537143717031 box27686_23_gram639_run0_eq (box27686_23_gram639_run32_eq)

def box27686_23_gram639 : Tree 12 := .close 41 0xb162b132b261b3a9b2a8b19861a5a9839873a2738273917381732173a653ba9263525371a34192a03270a9409740b265b18487a392a38493b193a983b573a2735273a073907375a1a471a371537143717031
private theorem box27686_23_gram639_checked : box27686_23_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram637_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram639_run (by decide +kernel)

def box27686_23_gram637 : Tree 12 := .split 21 0xb794b7839740b39890a387939873a940974087a390a3a9836372a34140313270a940a073a37143717031 1 7 (-100052160275907) box27686_23_gram638 box27686_23_gram639
private theorem box27686_23_gram637_checked : box27686_23_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram633_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram637_run box27686_23_gram637_left_eq box27686_23_gram637_right_eq box27686_23_gram638_checked box27686_23_gram639_checked

def box27686_23_gram633 : Tree 12 := .split 14 0x98408493927384713270981084a78073914387a175a1a47143717031 3 7 (12924204380441) box27686_23_gram634 box27686_23_gram637
private theorem box27686_23_gram633_checked : box27686_23_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram633_run box27686_23_gram633_left_eq box27686_23_gram633_right_eq box27686_23_gram634_checked box27686_23_gram637_checked

def box27686_23_gram629 : Tree 12 := .split 3 0x87a3a341a471 1 7 (-105745263104633) box27686_23_gram630 box27686_23_gram633
private theorem box27686_23_gram629_checked : box27686_23_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram628_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram629_run box27686_23_gram629_left_eq box27686_23_gram629_right_eq box27686_23_gram630_checked box27686_23_gram633_checked

private def box27686_23_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram628_right.bind (run row27686Orientation.signs 10 0x98a387a3a341a94084a787a387a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram640_run0 : Option (Grid 12) := box27686_23_gram640_run0Rows.map Grid.ofRows
private theorem box27686_23_gram640_run0_eq : (box27686_23_gram628_right.bind (run row27686Orientation.signs 10 0x98a387a3a341a94084a787a387a1a471a051a341)) = box27686_23_gram640_run0 := by decide +kernel

private theorem box27686_23_gram640_run : box27686_23_gram628_right.bind (run row27686Orientation.signs 10 0x98a387a3a341a94084a787a387a1a471a051a341) = box27686_23_gram640_run0 :=
  box27686_23_gram640_run0_eq

private def box27686_23_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram640_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram640_left : Option (Grid 12) := box27686_23_gram640_leftRows.map Grid.ofRows
private theorem box27686_23_gram640_left_eq : splitChild? row27686Orientation.signs box27686_23_gram640_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram640_left := by decide +kernel

private def box27686_23_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram640_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram640_right : Option (Grid 12) := box27686_23_gram640_rightRows.map Grid.ofRows
private theorem box27686_23_gram640_right_eq : splitChild? row27686Orientation.signs box27686_23_gram640_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram640_right := by decide +kernel

private def box27686_23_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram640_left.bind (run row27686Orientation.signs 12 0x974087a3a341403198408493807375a1a471847143717031))).map Grid.toRows)
private def box27686_23_gram641_run0 : Option (Grid 12) := box27686_23_gram641_run0Rows.map Grid.ofRows
private theorem box27686_23_gram641_run0_eq : (box27686_23_gram640_left.bind (run row27686Orientation.signs 12 0x974087a3a341403198408493807375a1a471847143717031)) = box27686_23_gram641_run0 := by decide +kernel

private theorem box27686_23_gram641_run : box27686_23_gram640_left.bind (run row27686Orientation.signs 12 0x974087a3a341403198408493807375a1a471847143717031) = box27686_23_gram641_run0 :=
  box27686_23_gram641_run0_eq

private def box27686_23_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram641_run0 0 0 3 7 (12924204380441) false).map Grid.toRows)
private def box27686_23_gram641_left : Option (Grid 12) := box27686_23_gram641_leftRows.map Grid.ofRows
private theorem box27686_23_gram641_left_eq : splitChild? row27686Orientation.signs box27686_23_gram641_run0 0 0 3 7 (12924204380441) false = box27686_23_gram641_left := by decide +kernel

private def box27686_23_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram641_run0 0 0 3 7 (12924204380441) true).map Grid.toRows)
private def box27686_23_gram641_right : Option (Grid 12) := box27686_23_gram641_rightRows.map Grid.ofRows
private theorem box27686_23_gram641_right_eq : splitChild? row27686Orientation.signs box27686_23_gram641_run0 0 0 3 7 (12924204380441) true = box27686_23_gram641_right := by decide +kernel

private def box27686_23_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram641_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b781a940b7a8b398b1988793b193ba83987391738173a073907332709740b39887a387939873a273907370313270))).map Grid.toRows)
private def box27686_23_gram642_run0 : Option (Grid 12) := box27686_23_gram642_run0Rows.map Grid.ofRows
private theorem box27686_23_gram642_run0_eq : (box27686_23_gram641_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b781a940b7a8b398b1988793b193ba83987391738173a073907332709740b39887a387939873a273907370313270)) = box27686_23_gram642_run0 := by decide +kernel

private def box27686_23_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram642_run0.bind (run row27686Orientation.signs 5 0xb753b562b732b3a9a9b8))).map Grid.toRows)
private def box27686_23_gram642_run32 : Option (Grid 12) := box27686_23_gram642_run32Rows.map Grid.ofRows
private theorem box27686_23_gram642_run32_eq : (box27686_23_gram642_run0.bind (run row27686Orientation.signs 5 0xb753b562b732b3a9a9b8)) = box27686_23_gram642_run32 := by decide +kernel

private theorem box27686_23_gram642_run : box27686_23_gram641_left.bind (run row27686Orientation.signs 37 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b781a940b7a8b398b1988793b193ba83987391738173a073907332709740b39887a387939873a273907370313270) = box27686_23_gram642_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b781a940b7a8b398b1988793b193ba83987391738173a073907332709740b39887a387939873a273907370313270 box27686_23_gram642_run0_eq (box27686_23_gram642_run32_eq)

def box27686_23_gram642 : Tree 12 := .close 37 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b781a940b7a8b398b1988793b193ba83987391738173a073907332709740b39887a387939873a273907370313270
private theorem box27686_23_gram642_checked : box27686_23_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram641_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram642_run (by decide +kernel)

private def box27686_23_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram641_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b573a273527391738173217332a09740b7a8b39887a375a38793ba83b7839873a0739073a341403132709740b398879398739073537143717031))).map Grid.toRows)
private def box27686_23_gram643_run0 : Option (Grid 12) := box27686_23_gram643_run0Rows.map Grid.ofRows
private theorem box27686_23_gram643_run0_eq : (box27686_23_gram641_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b573a273527391738173217332a09740b7a8b39887a375a38793ba83b7839873a0739073a341403132709740b398879398739073537143717031)) = box27686_23_gram643_run0 := by decide +kernel

private def box27686_23_gram643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram643_run0.bind (run row27686Orientation.signs 12 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793))).map Grid.toRows)
private def box27686_23_gram643_run32 : Option (Grid 12) := box27686_23_gram643_run32Rows.map Grid.ofRows
private theorem box27686_23_gram643_run32_eq : (box27686_23_gram643_run0.bind (run row27686Orientation.signs 12 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793)) = box27686_23_gram643_run32 := by decide +kernel

private theorem box27686_23_gram643_run : box27686_23_gram641_right.bind (run row27686Orientation.signs 44 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b573a273527391738173217332a09740b7a8b39887a375a38793ba83b7839873a0739073a341403132709740b398879398739073537143717031) = box27686_23_gram643_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b573a273527391738173217332a09740b7a8b39887a375a38793ba83b7839873a0739073a341403132709740b398879398739073537143717031 box27686_23_gram643_run0_eq (box27686_23_gram643_run32_eq)

def box27686_23_gram643 : Tree 12 := .close 44 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b573a273527391738173217332a09740b7a8b39887a375a38793ba83b7839873a0739073a341403132709740b398879398739073537143717031
private theorem box27686_23_gram643_checked : box27686_23_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram641_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram643_run (by decide +kernel)

def box27686_23_gram641 : Tree 12 := .split 12 0x974087a3a341403198408493807375a1a471847143717031 3 7 (12924204380441) box27686_23_gram642 box27686_23_gram643
private theorem box27686_23_gram641_checked : box27686_23_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram640_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram641_run box27686_23_gram641_left_eq box27686_23_gram641_right_eq box27686_23_gram642_checked box27686_23_gram643_checked

private def box27686_23_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram640_right.bind (run row27686Orientation.signs 20 0xa94075a390a3a9839273a0735371a34140313270a94098408493a073807375a1a471847143717031))).map Grid.toRows)
private def box27686_23_gram644_run0 : Option (Grid 12) := box27686_23_gram644_run0Rows.map Grid.ofRows
private theorem box27686_23_gram644_run0_eq : (box27686_23_gram640_right.bind (run row27686Orientation.signs 20 0xa94075a390a3a9839273a0735371a34140313270a94098408493a073807375a1a471847143717031)) = box27686_23_gram644_run0 := by decide +kernel

private theorem box27686_23_gram644_run : box27686_23_gram640_right.bind (run row27686Orientation.signs 20 0xa94075a390a3a9839273a0735371a34140313270a94098408493a073807375a1a471847143717031) = box27686_23_gram644_run0 :=
  box27686_23_gram644_run0_eq

private def box27686_23_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram644_run0 0 0 3 7 (12924204380441) false).map Grid.toRows)
private def box27686_23_gram644_left : Option (Grid 12) := box27686_23_gram644_leftRows.map Grid.ofRows
private theorem box27686_23_gram644_left_eq : splitChild? row27686Orientation.signs box27686_23_gram644_run0 0 0 3 7 (12924204380441) false = box27686_23_gram644_left := by decide +kernel

private def box27686_23_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram644_run0 0 0 3 7 (12924204380441) true).map Grid.toRows)
private def box27686_23_gram644_right : Option (Grid 12) := box27686_23_gram644_rightRows.map Grid.ofRows
private theorem box27686_23_gram644_right_eq : splitChild? row27686Orientation.signs box27686_23_gram644_run0 0 0 3 7 (12924204380441) true = box27686_23_gram644_right := by decide +kernel

private def box27686_23_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram644_left.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b19861a5b175b165ba93b793b1939873b57391738173b792a6219740b7a8b2a8b39861a5b375b26590a387939873b573ba92b792ba32a62192a0a940974061a5a675b26575a392a390a3b573827352735371a621a940b7a8b39890a38793ba83b78398736152a9409740b39887a375a390a387939873a27352732173a0735371a34140313270a940974087a375a390a3a073537143717031))).map Grid.toRows)
private def box27686_23_gram645_run0 : Option (Grid 12) := box27686_23_gram645_run0Rows.map Grid.ofRows
private theorem box27686_23_gram645_run0_eq : (box27686_23_gram644_left.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b19861a5b175b165ba93b793b1939873b57391738173b792a6219740b7a8b2a8b39861a5b375b26590a387939873b573ba92b792ba32a62192a0a940974061a5a675b26575a392a390a3b573827352735371a621a940b7a8b39890a38793ba83b78398736152a9409740b39887a375a390a387939873a27352732173a0735371a34140313270a940974087a375a390a3a073537143717031)) = box27686_23_gram645_run0 := by decide +kernel

private def box27686_23_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram645_run0.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b19861a5b175b165ba93b793b1939873b57391738173b792a6219740b7a8b2a8b39861a5b375b26590a387939873b573ba92b792ba32a62192a0a940974061a5a675b26575a392a390a3b573827352735371a621a940b7a8))).map Grid.toRows)
private def box27686_23_gram645_run32 : Option (Grid 12) := box27686_23_gram645_run32Rows.map Grid.ofRows
private theorem box27686_23_gram645_run32_eq : (box27686_23_gram645_run0.bind (run row27686Orientation.signs 32 0xb182b16282b1b261b2a8b19861a5b175b165ba93b793b1939873b57391738173b792a6219740b7a8b2a8b39861a5b375b26590a387939873b573ba92b792ba32a62192a0a940974061a5a675b26575a392a390a3b573827352735371a621a940b7a8)) = box27686_23_gram645_run32 := by decide +kernel

private def box27686_23_gram645_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram645_run32.bind (run row27686Orientation.signs 17 0xb182b16282b1b261b2a8b19861a5b175b165ba93b793b1939873b57391738173b792))).map Grid.toRows)
private def box27686_23_gram645_run64 : Option (Grid 12) := box27686_23_gram645_run64Rows.map Grid.ofRows
private theorem box27686_23_gram645_run64_eq : (box27686_23_gram645_run32.bind (run row27686Orientation.signs 17 0xb182b16282b1b261b2a8b19861a5b175b165ba93b793b1939873b57391738173b792)) = box27686_23_gram645_run64 := by decide +kernel

private theorem box27686_23_gram645_run : box27686_23_gram644_left.bind (run row27686Orientation.signs 81 0xb182b16282b1b261b2a8b19861a5b175b165ba93b793b1939873b57391738173b792a6219740b7a8b2a8b39861a5b375b26590a387939873b573ba92b792ba32a62192a0a940974061a5a675b26575a392a390a3b573827352735371a621a940b7a8b39890a38793ba83b78398736152a9409740b39887a375a390a387939873a27352732173a0735371a34140313270a940974087a375a390a3a073537143717031) = box27686_23_gram645_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb182b16282b1b261b2a8b19861a5b175b165ba93b793b1939873b57391738173b792a6219740b7a8b2a8b39861a5b375b26590a387939873b573ba92b792ba32a62192a0a940974061a5a675b26575a392a390a3b573827352735371a621a940b7a8b39890a38793ba83b78398736152a9409740b39887a375a390a387939873a27352732173a0735371a34140313270a940974087a375a390a3a073537143717031 box27686_23_gram645_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb182b16282b1b261b2a8b19861a5b175b165ba93b793b1939873b57391738173b792a6219740b7a8b2a8b39861a5b375b26590a387939873b573ba92b792ba32a62192a0a940974061a5a675b26575a392a390a3b573827352735371a621a940b7a8 box27686_23_gram645_run32_eq (box27686_23_gram645_run64_eq))

def box27686_23_gram645 : Tree 12 := .close 81 0xb182b16282b1b261b2a8b19861a5b175b165ba93b793b1939873b57391738173b792a6219740b7a8b2a8b39861a5b375b26590a387939873b573ba92b792ba32a62192a0a940974061a5a675b26575a392a390a3b573827352735371a621a940b7a8b39890a38793ba83b78398736152a9409740b39887a375a390a387939873a27352732173a0735371a34140313270a940974087a375a390a3a073537143717031
private theorem box27686_23_gram645_checked : box27686_23_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram644_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram645_run (by decide +kernel)

private def box27686_23_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram644_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8ba93ba32a9b8b375b265b5738273ba92b792ba3292a0a940b26592a390a3b573b7a8b398ba83b7839873a9409740b39890a3879398735273a940974087a390a3a273a073a3414031327043717031))).map Grid.toRows)
private def box27686_23_gram646_run0 : Option (Grid 12) := box27686_23_gram646_run0Rows.map Grid.ofRows
private theorem box27686_23_gram646_run0_eq : (box27686_23_gram644_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8ba93ba32a9b8b375b265b5738273ba92b792ba3292a0a940b26592a390a3b573b7a8b398ba83b7839873a9409740b39890a3879398735273a940974087a390a3a273a073a3414031327043717031)) = box27686_23_gram646_run0 := by decide +kernel

private def box27686_23_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram646_run0.bind (run row27686Orientation.signs 12 0x52b6b573b732b7a8b2a8ba93ba32a9b8b375b265b5738273))).map Grid.toRows)
private def box27686_23_gram646_run32 : Option (Grid 12) := box27686_23_gram646_run32Rows.map Grid.ofRows
private theorem box27686_23_gram646_run32_eq : (box27686_23_gram646_run0.bind (run row27686Orientation.signs 12 0x52b6b573b732b7a8b2a8ba93ba32a9b8b375b265b5738273)) = box27686_23_gram646_run32 := by decide +kernel

private theorem box27686_23_gram646_run : box27686_23_gram644_right.bind (run row27686Orientation.signs 44 0x52b6b573b732b7a8b2a8ba93ba32a9b8b375b265b5738273ba92b792ba3292a0a940b26592a390a3b573b7a8b398ba83b7839873a9409740b39890a3879398735273a940974087a390a3a273a073a3414031327043717031) = box27686_23_gram646_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b573b732b7a8b2a8ba93ba32a9b8b375b265b5738273ba92b792ba3292a0a940b26592a390a3b573b7a8b398ba83b7839873a9409740b39890a3879398735273a940974087a390a3a273a073a3414031327043717031 box27686_23_gram646_run0_eq (box27686_23_gram646_run32_eq)

def box27686_23_gram646 : Tree 12 := .close 44 0x52b6b573b732b7a8b2a8ba93ba32a9b8b375b265b5738273ba92b792ba3292a0a940b26592a390a3b573b7a8b398ba83b7839873a9409740b39890a3879398735273a940974087a390a3a273a073a3414031327043717031
private theorem box27686_23_gram646_checked : box27686_23_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram644_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram646_run (by decide +kernel)

def box27686_23_gram644 : Tree 12 := .split 20 0xa94075a390a3a9839273a0735371a34140313270a94098408493a073807375a1a471847143717031 3 7 (12924204380441) box27686_23_gram645 box27686_23_gram646
private theorem box27686_23_gram644_checked : box27686_23_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram640_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram644_run box27686_23_gram644_left_eq box27686_23_gram644_right_eq box27686_23_gram645_checked box27686_23_gram646_checked

def box27686_23_gram640 : Tree 12 := .split 10 0x98a387a3a341a94084a787a387a1a471a051a341 1 7 (-105745263104633) box27686_23_gram641 box27686_23_gram644
private theorem box27686_23_gram640_checked : box27686_23_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram628_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram640_run box27686_23_gram640_left_eq box27686_23_gram640_right_eq box27686_23_gram641_checked box27686_23_gram644_checked

def box27686_23_gram628 : Tree 12 := .split 3 0x507397317031 1 10 (151290085734442) box27686_23_gram629 box27686_23_gram640
theorem box27686_23_gram628_checked : box27686_23_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram612_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram628_run box27686_23_gram628_left_eq box27686_23_gram628_right_eq box27686_23_gram629_checked box27686_23_gram640_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
