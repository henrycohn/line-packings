module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram604_run : box27686_4_gram570_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram570_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram570_right

private def box27686_4_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram570_right 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram604_left : Option (Grid 12) := box27686_4_gram604_leftRows.map Grid.ofRows
private theorem box27686_4_gram604_left_eq : splitChild? row27686Orientation.signs box27686_4_gram570_right 0 0 1 7 (-86612758542121) false = box27686_4_gram604_left := by decide +kernel

private def box27686_4_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram570_right 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram604_right : Option (Grid 12) := box27686_4_gram604_rightRows.map Grid.ofRows
private theorem box27686_4_gram604_right_eq : splitChild? row27686Orientation.signs box27686_4_gram570_right 0 0 1 7 (-86612758542121) true = box27686_4_gram604_right := by decide +kernel

private def box27686_4_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram604_left.bind (run row27686Orientation.signs 12 0x91739740974191405041403143714351a941a47154717031))).map Grid.toRows)
private def box27686_4_gram605_run0 : Option (Grid 12) := box27686_4_gram605_run0Rows.map Grid.ofRows
private theorem box27686_4_gram605_run0_eq : (box27686_4_gram604_left.bind (run row27686Orientation.signs 12 0x91739740974191405041403143714351a941a47154717031)) = box27686_4_gram605_run0 := by decide +kernel

private theorem box27686_4_gram605_run : box27686_4_gram604_left.bind (run row27686Orientation.signs 12 0x91739740974191405041403143714351a941a47154717031) = box27686_4_gram605_run0 :=
  box27686_4_gram605_run0_eq

private def box27686_4_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram605_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram605_left : Option (Grid 12) := box27686_4_gram605_leftRows.map Grid.ofRows
private theorem box27686_4_gram605_left_eq : splitChild? row27686Orientation.signs box27686_4_gram605_run0 0 0 1 10 (133852244287610) false = box27686_4_gram605_left := by decide +kernel

private def box27686_4_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram605_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram605_right : Option (Grid 12) := box27686_4_gram605_rightRows.map Grid.ofRows
private theorem box27686_4_gram605_right_eq : splitChild? row27686Orientation.signs box27686_4_gram605_run0 0 0 1 10 (133852244287610) true = box27686_4_gram605_right := by decide +kernel

private def box27686_4_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram605_left.bind (run row27686Orientation.signs 32 0x817487a184908190981080a991a498a3a9839873a073807387a18091a471a341a1749174819397839173a490984084a7917487a38493a98397838741a34198a084a0a4908490984084a58493a983857380739871a94087a3a073a341a471a051))).map Grid.toRows)
private def box27686_4_gram606_run0 : Option (Grid 12) := box27686_4_gram606_run0Rows.map Grid.ofRows
private theorem box27686_4_gram606_run0_eq : (box27686_4_gram605_left.bind (run row27686Orientation.signs 32 0x817487a184908190981080a991a498a3a9839873a073807387a18091a471a341a1749174819397839173a490984084a7917487a38493a98397838741a34198a084a0a4908490984084a58493a983857380739871a94087a3a073a341a471a051)) = box27686_4_gram606_run0 := by decide +kernel

private def box27686_4_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram606_run0.bind (run row27686Orientation.signs 16 0x817487a184908190981080a991a498a3a9839873a073807387a18091a471a341))).map Grid.toRows)
private def box27686_4_gram606_run32 : Option (Grid 12) := box27686_4_gram606_run32Rows.map Grid.ofRows
private theorem box27686_4_gram606_run32_eq : (box27686_4_gram606_run0.bind (run row27686Orientation.signs 16 0x817487a184908190981080a991a498a3a9839873a073807387a18091a471a341)) = box27686_4_gram606_run32 := by decide +kernel

private theorem box27686_4_gram606_run : box27686_4_gram605_left.bind (run row27686Orientation.signs 48 0x817487a184908190981080a991a498a3a9839873a073807387a18091a471a341a1749174819397839173a490984084a7917487a38493a98397838741a34198a084a0a4908490984084a58493a983857380739871a94087a3a073a341a471a051) = box27686_4_gram606_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x817487a184908190981080a991a498a3a9839873a073807387a18091a471a341a1749174819397839173a490984084a7917487a38493a98397838741a34198a084a0a4908490984084a58493a983857380739871a94087a3a073a341a471a051 box27686_4_gram606_run0_eq (box27686_4_gram606_run32_eq)

def box27686_4_gram606 : Tree 12 := .close 48 0x817487a184908190981080a991a498a3a9839873a073807387a18091a471a341a1749174819397839173a490984084a7917487a38493a98397838741a34198a084a0a4908490984084a58493a983857380739871a94087a3a073a341a471a051
private theorem box27686_4_gram606_checked : box27686_4_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram605_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram606_run (by decide +kernel)

private def box27686_4_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram605_right.bind (run row27686Orientation.signs 8 0x9274a34142a061a5a273a471a051a341))).map Grid.toRows)
private def box27686_4_gram607_run0 : Option (Grid 12) := box27686_4_gram607_run0Rows.map Grid.ofRows
private theorem box27686_4_gram607_run0_eq : (box27686_4_gram605_right.bind (run row27686Orientation.signs 8 0x9274a34142a061a5a273a471a051a341)) = box27686_4_gram607_run0 := by decide +kernel

private theorem box27686_4_gram607_run : box27686_4_gram605_right.bind (run row27686Orientation.signs 8 0x9274a34142a061a5a273a471a051a341) = box27686_4_gram607_run0 :=
  box27686_4_gram607_run0_eq

private def box27686_4_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram607_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram607_left : Option (Grid 12) := box27686_4_gram607_leftRows.map Grid.ofRows
private theorem box27686_4_gram607_left_eq : splitChild? row27686Orientation.signs box27686_4_gram607_run0 0 0 3 7 (47365958713137) false = box27686_4_gram607_left := by decide +kernel

private def box27686_4_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram607_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram607_right : Option (Grid 12) := box27686_4_gram607_rightRows.map Grid.ofRows
private theorem box27686_4_gram607_right_eq : splitChild? row27686Orientation.signs box27686_4_gram607_run0 0 0 3 7 (47365958713137) true = box27686_4_gram607_right := by decide +kernel

private def box27686_4_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram607_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_4_gram608_run0 : Option (Grid 12) := box27686_4_gram608_run0Rows.map Grid.ofRows
private theorem box27686_4_gram608_run0_eq : (box27686_4_gram607_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_4_gram608_run0 := by decide +kernel

private theorem box27686_4_gram608_run : box27686_4_gram607_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_4_gram608_run0 :=
  box27686_4_gram608_run0_eq

private def box27686_4_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram608_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram608_left : Option (Grid 12) := box27686_4_gram608_leftRows.map Grid.ofRows
private theorem box27686_4_gram608_left_eq : splitChild? row27686Orientation.signs box27686_4_gram608_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram608_left := by decide +kernel

private def box27686_4_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram608_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram608_right : Option (Grid 12) := box27686_4_gram608_rightRows.map Grid.ofRows
private theorem box27686_4_gram608_right_eq : splitChild? row27686Orientation.signs box27686_4_gram608_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram608_right := by decide +kernel

private def box27686_4_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram608_left.bind (run row27686Orientation.signs 19 0xa09490a3a983a341a490a940984084a78493a983a073a3414031981080739143a47143717031))).map Grid.toRows)
private def box27686_4_gram609_run0 : Option (Grid 12) := box27686_4_gram609_run0Rows.map Grid.ofRows
private theorem box27686_4_gram609_run0_eq : (box27686_4_gram608_left.bind (run row27686Orientation.signs 19 0xa09490a3a983a341a490a940984084a78493a983a073a3414031981080739143a47143717031)) = box27686_4_gram609_run0 := by decide +kernel

private theorem box27686_4_gram609_run : box27686_4_gram608_left.bind (run row27686Orientation.signs 19 0xa09490a3a983a341a490a940984084a78493a983a073a3414031981080739143a47143717031) = box27686_4_gram609_run0 :=
  box27686_4_gram609_run0_eq

def box27686_4_gram609 : Tree 12 := .close 19 0xa09490a3a983a341a490a940984084a78493a983a073a3414031981080739143a47143717031
private theorem box27686_4_gram609_checked : box27686_4_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram608_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram609_run (by decide +kernel)

private def box27686_4_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram608_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573b79292a0b3a9b398b79497a392a3a9839873a273a9409840974084a787a380a384935273a073a3414031327075a1a47143717031))).map Grid.toRows)
private def box27686_4_gram610_run0 : Option (Grid 12) := box27686_4_gram610_run0Rows.map Grid.ofRows
private theorem box27686_4_gram610_run0_eq : (box27686_4_gram608_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573b79292a0b3a9b398b79497a392a3a9839873a273a9409840974084a787a380a384935273a073a3414031327075a1a47143717031)) = box27686_4_gram610_run0 := by decide +kernel

private theorem box27686_4_gram610_run : box27686_4_gram608_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b573b79292a0b3a9b398b79497a392a3a9839873a273a9409840974084a787a380a384935273a073a3414031327075a1a47143717031) = box27686_4_gram610_run0 :=
  box27686_4_gram610_run0_eq

def box27686_4_gram610 : Tree 12 := .close 29 0x52b6b2a3b573b79292a0b3a9b398b79497a392a3a9839873a273a9409840974084a787a380a384935273a073a3414031327075a1a47143717031
private theorem box27686_4_gram610_checked : box27686_4_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram608_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram610_run (by decide +kernel)

def box27686_4_gram608 : Tree 12 := .split 1 0x87a3 1 7 (-98422629978494) box27686_4_gram609 box27686_4_gram610
private theorem box27686_4_gram608_checked : box27686_4_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram607_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram608_run box27686_4_gram608_left_eq box27686_4_gram608_right_eq box27686_4_gram609_checked box27686_4_gram610_checked

private def box27686_4_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram607_right.bind (run row27686Orientation.signs 12 0x9840849384a09840a0738073403184a787a3849343717031))).map Grid.toRows)
private def box27686_4_gram611_run0 : Option (Grid 12) := box27686_4_gram611_run0Rows.map Grid.ofRows
private theorem box27686_4_gram611_run0_eq : (box27686_4_gram607_right.bind (run row27686Orientation.signs 12 0x9840849384a09840a0738073403184a787a3849343717031)) = box27686_4_gram611_run0 := by decide +kernel

private theorem box27686_4_gram611_run : box27686_4_gram607_right.bind (run row27686Orientation.signs 12 0x9840849384a09840a0738073403184a787a3849343717031) = box27686_4_gram611_run0 :=
  box27686_4_gram611_run0_eq

private def box27686_4_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram611_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram611_left : Option (Grid 12) := box27686_4_gram611_leftRows.map Grid.ofRows
private theorem box27686_4_gram611_left_eq : splitChild? row27686Orientation.signs box27686_4_gram611_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram611_left := by decide +kernel

private def box27686_4_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram611_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram611_right : Option (Grid 12) := box27686_4_gram611_rightRows.map Grid.ofRows
private theorem box27686_4_gram611_right_eq : splitChild? row27686Orientation.signs box27686_4_gram611_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram611_right := by decide +kernel

private def box27686_4_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram611_left.bind (run row27686Orientation.signs 7 0xa983a341a940a37575a1a4717531))).map Grid.toRows)
private def box27686_4_gram612_run0 : Option (Grid 12) := box27686_4_gram612_run0Rows.map Grid.ofRows
private theorem box27686_4_gram612_run0_eq : (box27686_4_gram611_left.bind (run row27686Orientation.signs 7 0xa983a341a940a37575a1a4717531)) = box27686_4_gram612_run0 := by decide +kernel

private theorem box27686_4_gram612_run : box27686_4_gram611_left.bind (run row27686Orientation.signs 7 0xa983a341a940a37575a1a4717531) = box27686_4_gram612_run0 :=
  box27686_4_gram612_run0_eq

def box27686_4_gram612 : Tree 12 := .close 7 0xa983a341a940a37575a1a4717531
private theorem box27686_4_gram612_checked : box27686_4_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram611_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram612_run (by decide +kernel)

private def box27686_4_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram611_right.bind (run row27686Orientation.signs 32 0x21b621a6b1a561a5a695a685b26585a4a174b2a3b193a983ba73b5738573a273b79275a19571a471a3415431a62192a032a021a0a49086b9b3a995b8b398a39884a761a585a4b794a084a174917475a390a3978398738573a27380739672857154715371a62192a032a0a490a9409740914084a797a387a375a390a38793a983a27352732173a073a341543140313270a940984097408493a47143717031))).map Grid.toRows)
private def box27686_4_gram613_run0 : Option (Grid 12) := box27686_4_gram613_run0Rows.map Grid.ofRows
private theorem box27686_4_gram613_run0_eq : (box27686_4_gram611_right.bind (run row27686Orientation.signs 32 0x21b621a6b1a561a5a695a685b26585a4a174b2a3b193a983ba73b5738573a273b79275a19571a471a3415431a62192a032a021a0a49086b9b3a995b8b398a39884a761a585a4b794a084a174917475a390a3978398738573a27380739672857154715371a62192a032a0a490a9409740914084a797a387a375a390a38793a983a27352732173a073a341543140313270a940984097408493a47143717031)) = box27686_4_gram613_run0 := by decide +kernel

private def box27686_4_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram613_run0.bind (run row27686Orientation.signs 32 0x21b621a6b1a561a5a695a685b26585a4a174b2a3b193a983ba73b5738573a273b79275a19571a471a3415431a62192a032a021a0a49086b9b3a995b8b398a39884a761a585a4b794a084a174917475a390a3978398738573a27380739672))).map Grid.toRows)
private def box27686_4_gram613_run32 : Option (Grid 12) := box27686_4_gram613_run32Rows.map Grid.ofRows
private theorem box27686_4_gram613_run32_eq : (box27686_4_gram613_run0.bind (run row27686Orientation.signs 32 0x21b621a6b1a561a5a695a685b26585a4a174b2a3b193a983ba73b5738573a273b79275a19571a471a3415431a62192a032a021a0a49086b9b3a995b8b398a39884a761a585a4b794a084a174917475a390a3978398738573a27380739672)) = box27686_4_gram613_run32 := by decide +kernel

private def box27686_4_gram613_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram613_run32.bind (run row27686Orientation.signs 15 0x21b621a6b1a561a5a695a685b26585a4a174b2a3b193a983ba73b5738573))).map Grid.toRows)
private def box27686_4_gram613_run64 : Option (Grid 12) := box27686_4_gram613_run64Rows.map Grid.ofRows
private theorem box27686_4_gram613_run64_eq : (box27686_4_gram613_run32.bind (run row27686Orientation.signs 15 0x21b621a6b1a561a5a695a685b26585a4a174b2a3b193a983ba73b5738573)) = box27686_4_gram613_run64 := by decide +kernel

private theorem box27686_4_gram613_run : box27686_4_gram611_right.bind (run row27686Orientation.signs 79 0x21b621a6b1a561a5a695a685b26585a4a174b2a3b193a983ba73b5738573a273b79275a19571a471a3415431a62192a032a021a0a49086b9b3a995b8b398a39884a761a585a4b794a084a174917475a390a3978398738573a27380739672857154715371a62192a032a0a490a9409740914084a797a387a375a390a38793a983a27352732173a073a341543140313270a940984097408493a47143717031) = box27686_4_gram613_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x21b621a6b1a561a5a695a685b26585a4a174b2a3b193a983ba73b5738573a273b79275a19571a471a3415431a62192a032a021a0a49086b9b3a995b8b398a39884a761a585a4b794a084a174917475a390a3978398738573a27380739672857154715371a62192a032a0a490a9409740914084a797a387a375a390a38793a983a27352732173a073a341543140313270a940984097408493a47143717031 box27686_4_gram613_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x21b621a6b1a561a5a695a685b26585a4a174b2a3b193a983ba73b5738573a273b79275a19571a471a3415431a62192a032a021a0a49086b9b3a995b8b398a39884a761a585a4b794a084a174917475a390a3978398738573a27380739672 box27686_4_gram613_run32_eq (box27686_4_gram613_run64_eq))

def box27686_4_gram613 : Tree 12 := .close 79 0x21b621a6b1a561a5a695a685b26585a4a174b2a3b193a983ba73b5738573a273b79275a19571a471a3415431a62192a032a021a0a49086b9b3a995b8b398a39884a761a585a4b794a084a174917475a390a3978398738573a27380739672857154715371a62192a032a0a490a9409740914084a797a387a375a390a38793a983a27352732173a073a341543140313270a940984097408493a47143717031
private theorem box27686_4_gram613_checked : box27686_4_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram611_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram613_run (by decide +kernel)

def box27686_4_gram611 : Tree 12 := .split 12 0x9840849384a09840a0738073403184a787a3849343717031 1 7 (-98422629978494) box27686_4_gram612 box27686_4_gram613
private theorem box27686_4_gram611_checked : box27686_4_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram607_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram611_run box27686_4_gram611_left_eq box27686_4_gram611_right_eq box27686_4_gram612_checked box27686_4_gram613_checked

def box27686_4_gram607 : Tree 12 := .split 8 0x9274a34142a061a5a273a471a051a341 3 7 (47365958713137) box27686_4_gram608 box27686_4_gram611
private theorem box27686_4_gram607_checked : box27686_4_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram605_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram607_run box27686_4_gram607_left_eq box27686_4_gram607_right_eq box27686_4_gram608_checked box27686_4_gram611_checked

def box27686_4_gram605 : Tree 12 := .split 12 0x91739740974191405041403143714351a941a47154717031 1 10 (133852244287610) box27686_4_gram606 box27686_4_gram607
private theorem box27686_4_gram605_checked : box27686_4_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram604_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram605_run box27686_4_gram605_left_eq box27686_4_gram605_right_eq box27686_4_gram606_checked box27686_4_gram607_checked

private def box27686_4_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram604_right.bind (run row27686Orientation.signs 7 0x40314371a941954143a7a471a371))).map Grid.toRows)
private def box27686_4_gram614_run0 : Option (Grid 12) := box27686_4_gram614_run0Rows.map Grid.ofRows
private theorem box27686_4_gram614_run0_eq : (box27686_4_gram604_right.bind (run row27686Orientation.signs 7 0x40314371a941954143a7a471a371)) = box27686_4_gram614_run0 := by decide +kernel

private theorem box27686_4_gram614_run : box27686_4_gram604_right.bind (run row27686Orientation.signs 7 0x40314371a941954143a7a471a371) = box27686_4_gram614_run0 :=
  box27686_4_gram614_run0_eq

private def box27686_4_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram614_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram614_left : Option (Grid 12) := box27686_4_gram614_leftRows.map Grid.ofRows
private theorem box27686_4_gram614_left_eq : splitChild? row27686Orientation.signs box27686_4_gram614_run0 0 0 1 10 (133852244287610) false = box27686_4_gram614_left := by decide +kernel

private def box27686_4_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram614_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram614_right : Option (Grid 12) := box27686_4_gram614_rightRows.map Grid.ofRows
private theorem box27686_4_gram614_right_eq : splitChild? row27686Orientation.signs box27686_4_gram614_run0 0 0 1 10 (133852244287610) true = box27686_4_gram614_right := by decide +kernel

private def box27686_4_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram614_left.bind (run row27686Orientation.signs 5 0xa0515041a34154a1a471))).map Grid.toRows)
private def box27686_4_gram615_run0 : Option (Grid 12) := box27686_4_gram615_run0Rows.map Grid.ofRows
private theorem box27686_4_gram615_run0_eq : (box27686_4_gram614_left.bind (run row27686Orientation.signs 5 0xa0515041a34154a1a471)) = box27686_4_gram615_run0 := by decide +kernel

private theorem box27686_4_gram615_run : box27686_4_gram614_left.bind (run row27686Orientation.signs 5 0xa0515041a34154a1a471) = box27686_4_gram615_run0 :=
  box27686_4_gram615_run0_eq

private def box27686_4_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram615_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram615_left : Option (Grid 12) := box27686_4_gram615_leftRows.map Grid.ofRows
private theorem box27686_4_gram615_left_eq : splitChild? row27686Orientation.signs box27686_4_gram615_run0 0 0 3 7 (47365958713137) false = box27686_4_gram615_left := by decide +kernel

private def box27686_4_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram615_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram615_right : Option (Grid 12) := box27686_4_gram615_rightRows.map Grid.ofRows
private theorem box27686_4_gram615_right_eq : splitChild? row27686Orientation.signs box27686_4_gram615_run0 0 0 3 7 (47365958713137) true = box27686_4_gram615_right := by decide +kernel

private def box27686_4_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram615_left.bind (run row27686Orientation.signs 9 0x984084938430807387a187a3a37143717031))).map Grid.toRows)
private def box27686_4_gram616_run0 : Option (Grid 12) := box27686_4_gram616_run0Rows.map Grid.ofRows
private theorem box27686_4_gram616_run0_eq : (box27686_4_gram615_left.bind (run row27686Orientation.signs 9 0x984084938430807387a187a3a37143717031)) = box27686_4_gram616_run0 := by decide +kernel

private theorem box27686_4_gram616_run : box27686_4_gram615_left.bind (run row27686Orientation.signs 9 0x984084938430807387a187a3a37143717031) = box27686_4_gram616_run0 :=
  box27686_4_gram616_run0_eq

private def box27686_4_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram616_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram616_left : Option (Grid 12) := box27686_4_gram616_leftRows.map Grid.ofRows
private theorem box27686_4_gram616_left_eq : splitChild? row27686Orientation.signs box27686_4_gram616_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram616_left := by decide +kernel

private def box27686_4_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram616_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram616_right : Option (Grid 12) := box27686_4_gram616_rightRows.map Grid.ofRows
private theorem box27686_4_gram616_right_eq : splitChild? row27686Orientation.signs box27686_4_gram616_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram616_right := by decide +kernel

private def box27686_4_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram616_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983a07380738091a341403184a09810a0739143a471a37143717031))).map Grid.toRows)
private def box27686_4_gram617_run0 : Option (Grid 12) := box27686_4_gram617_run0Rows.map Grid.ofRows
private theorem box27686_4_gram617_run0_eq : (box27686_4_gram616_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983a07380738091a341403184a09810a0739143a471a37143717031)) = box27686_4_gram617_run0 := by decide +kernel

private theorem box27686_4_gram617_run : box27686_4_gram616_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983a07380738091a341403184a09810a0739143a471a37143717031) = box27686_4_gram617_run0 :=
  box27686_4_gram617_run0_eq

def box27686_4_gram617 : Tree 12 := .close 17 0xa094a0848493a983a07380738091a341403184a09810a0739143a471a37143717031
private theorem box27686_4_gram617_checked : box27686_4_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram616_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram617_run (by decide +kernel)

private def box27686_4_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram616_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b1939783a9409140b398b79498a387a38493a98397835273984384715371a341403184a03270a940981087a38493a0738073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram618_run0 : Option (Grid 12) := box27686_4_gram618_run0Rows.map Grid.ofRows
private theorem box27686_4_gram618_run0_eq : (box27686_4_gram616_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b1939783a9409140b398b79498a387a38493a98397835273984384715371a341403184a03270a940981087a38493a0738073914375a1a471a37143717031)) = box27686_4_gram618_run0 := by decide +kernel

private def box27686_4_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram618_run0.bind (run row27686Orientation.signs 10 0x52b6b2a3b573a273ba81b7818741b398b1989174))).map Grid.toRows)
private def box27686_4_gram618_run32 : Option (Grid 12) := box27686_4_gram618_run32Rows.map Grid.ofRows
private theorem box27686_4_gram618_run32_eq : (box27686_4_gram618_run0.bind (run row27686Orientation.signs 10 0x52b6b2a3b573a273ba81b7818741b398b1989174)) = box27686_4_gram618_run32 := by decide +kernel

private theorem box27686_4_gram618_run : box27686_4_gram616_right.bind (run row27686Orientation.signs 42 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b1939783a9409140b398b79498a387a38493a98397835273984384715371a341403184a03270a940981087a38493a0738073914375a1a471a37143717031) = box27686_4_gram618_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b1939783a9409140b398b79498a387a38493a98397835273984384715371a341403184a03270a940981087a38493a0738073914375a1a471a37143717031 box27686_4_gram618_run0_eq (box27686_4_gram618_run32_eq)

def box27686_4_gram618 : Tree 12 := .close 42 0x52b6b2a3b573a273ba81b7818741b398b198917498a3b1939783a9409140b398b79498a387a38493a98397835273984384715371a341403184a03270a940981087a38493a0738073914375a1a471a37143717031
private theorem box27686_4_gram618_checked : box27686_4_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram616_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram618_run (by decide +kernel)

def box27686_4_gram616 : Tree 12 := .split 9 0x984084938430807387a187a3a37143717031 1 7 (-74802887105749) box27686_4_gram617 box27686_4_gram618
private theorem box27686_4_gram616_checked : box27686_4_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram615_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram616_run box27686_4_gram616_left_eq box27686_4_gram616_right_eq box27686_4_gram617_checked box27686_4_gram618_checked

private def box27686_4_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram615_right.bind (run row27686Orientation.signs 24 0x84a7874184a7874184a78741a4908493a983984084939840849384a0a940914084308073403187a3a073a37143717031))).map Grid.toRows)
private def box27686_4_gram619_run0 : Option (Grid 12) := box27686_4_gram619_run0Rows.map Grid.ofRows
private theorem box27686_4_gram619_run0_eq : (box27686_4_gram615_right.bind (run row27686Orientation.signs 24 0x84a7874184a7874184a78741a4908493a983984084939840849384a0a940914084308073403187a3a073a37143717031)) = box27686_4_gram619_run0 := by decide +kernel

private theorem box27686_4_gram619_run : box27686_4_gram615_right.bind (run row27686Orientation.signs 24 0x84a7874184a7874184a78741a4908493a983984084939840849384a0a940914084308073403187a3a073a37143717031) = box27686_4_gram619_run0 :=
  box27686_4_gram619_run0_eq

private def box27686_4_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram619_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram619_left : Option (Grid 12) := box27686_4_gram619_leftRows.map Grid.ofRows
private theorem box27686_4_gram619_left_eq : splitChild? row27686Orientation.signs box27686_4_gram619_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram619_left := by decide +kernel

private def box27686_4_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram619_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram619_right : Option (Grid 12) := box27686_4_gram619_rightRows.map Grid.ofRows
private theorem box27686_4_gram619_right_eq : splitChild? row27686Orientation.signs box27686_4_gram619_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram619_right := by decide +kernel

private def box27686_4_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram619_left.bind (run row27686Orientation.signs 16 0x913090a4a094a0848493a983a07380739143a4718471a3714371874170319840))).map Grid.toRows)
private def box27686_4_gram620_run0 : Option (Grid 12) := box27686_4_gram620_run0Rows.map Grid.ofRows
private theorem box27686_4_gram620_run0_eq : (box27686_4_gram619_left.bind (run row27686Orientation.signs 16 0x913090a4a094a0848493a983a07380739143a4718471a3714371874170319840)) = box27686_4_gram620_run0 := by decide +kernel

private theorem box27686_4_gram620_run : box27686_4_gram619_left.bind (run row27686Orientation.signs 16 0x913090a4a094a0848493a983a07380739143a4718471a3714371874170319840) = box27686_4_gram620_run0 :=
  box27686_4_gram620_run0_eq

def box27686_4_gram620 : Tree 12 := .close 16 0x913090a4a094a0848493a983a07380739143a4718471a3714371874170319840
private theorem box27686_4_gram620_checked : box27686_4_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram619_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram620_run (by decide +kernel)

private def box27686_4_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram619_right.bind (run row27686Orientation.signs 32 0xa094a084a983807387a1a0918091a481903184a7a38791748193a983978387a18741a3419840914084a7917497838173a07380738741403184a787a38493a471a3714371874170319840))).map Grid.toRows)
private def box27686_4_gram621_run0 : Option (Grid 12) := box27686_4_gram621_run0Rows.map Grid.ofRows
private theorem box27686_4_gram621_run0_eq : (box27686_4_gram619_right.bind (run row27686Orientation.signs 32 0xa094a084a983807387a1a0918091a481903184a7a38791748193a983978387a18741a3419840914084a7917497838173a07380738741403184a787a38493a471a3714371874170319840)) = box27686_4_gram621_run0 := by decide +kernel

private def box27686_4_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram621_run0.bind (run row27686Orientation.signs 5 0xa094a084a983807387a1))).map Grid.toRows)
private def box27686_4_gram621_run32 : Option (Grid 12) := box27686_4_gram621_run32Rows.map Grid.ofRows
private theorem box27686_4_gram621_run32_eq : (box27686_4_gram621_run0.bind (run row27686Orientation.signs 5 0xa094a084a983807387a1)) = box27686_4_gram621_run32 := by decide +kernel

private theorem box27686_4_gram621_run : box27686_4_gram619_right.bind (run row27686Orientation.signs 37 0xa094a084a983807387a1a0918091a481903184a7a38791748193a983978387a18741a3419840914084a7917497838173a07380738741403184a787a38493a471a3714371874170319840) = box27686_4_gram621_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa094a084a983807387a1a0918091a481903184a7a38791748193a983978387a18741a3419840914084a7917497838173a07380738741403184a787a38493a471a3714371874170319840 box27686_4_gram621_run0_eq (box27686_4_gram621_run32_eq)

def box27686_4_gram621 : Tree 12 := .close 37 0xa094a084a983807387a1a0918091a481903184a7a38791748193a983978387a18741a3419840914084a7917497838173a07380738741403184a787a38493a471a3714371874170319840
private theorem box27686_4_gram621_checked : box27686_4_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram619_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram621_run (by decide +kernel)

def box27686_4_gram619 : Tree 12 := .split 24 0x84a7874184a7874184a78741a4908493a983984084939840849384a0a940914084308073403187a3a073a37143717031 1 7 (-74802887105749) box27686_4_gram620 box27686_4_gram621
private theorem box27686_4_gram619_checked : box27686_4_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram615_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram619_run box27686_4_gram619_left_eq box27686_4_gram619_right_eq box27686_4_gram620_checked box27686_4_gram621_checked

def box27686_4_gram615 : Tree 12 := .split 5 0xa0515041a34154a1a471 3 7 (47365958713137) box27686_4_gram616 box27686_4_gram619
private theorem box27686_4_gram615_checked : box27686_4_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram614_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram615_run box27686_4_gram615_left_eq box27686_4_gram615_right_eq box27686_4_gram616_checked box27686_4_gram619_checked

private theorem box27686_4_gram622_run : box27686_4_gram614_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram614_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram614_right

private def box27686_4_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram614_right 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram622_left : Option (Grid 12) := box27686_4_gram622_leftRows.map Grid.ofRows
private theorem box27686_4_gram622_left_eq : splitChild? row27686Orientation.signs box27686_4_gram614_right 0 0 3 7 (47365958713137) false = box27686_4_gram622_left := by decide +kernel

private def box27686_4_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram614_right 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram622_right : Option (Grid 12) := box27686_4_gram622_rightRows.map Grid.ofRows
private theorem box27686_4_gram622_right_eq : splitChild? row27686Orientation.signs box27686_4_gram614_right 0 0 3 7 (47365958713137) true = box27686_4_gram622_right := by decide +kernel

private theorem box27686_4_gram623_run : box27686_4_gram622_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram622_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram622_left

private def box27686_4_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram622_left 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram623_left : Option (Grid 12) := box27686_4_gram623_leftRows.map Grid.ofRows
private theorem box27686_4_gram623_left_eq : splitChild? row27686Orientation.signs box27686_4_gram622_left 0 0 1 7 (-74802887105749) false = box27686_4_gram623_left := by decide +kernel

private def box27686_4_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram622_left 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram623_right : Option (Grid 12) := box27686_4_gram623_rightRows.map Grid.ofRows
private theorem box27686_4_gram623_right_eq : splitChild? row27686Orientation.signs box27686_4_gram622_left 0 0 1 7 (-74802887105749) true = box27686_4_gram623_right := by decide +kernel

private def box27686_4_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram623_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896a561a59671a6218621a94061a59873827376a2a62161a58793a9839571a6219840914084a761a587938493a65363529840974084a797a387a38493a27352732173a073807363725371a34140313270a94087a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram624_run0 : Option (Grid 12) := box27686_4_gram624_run0Rows.map Grid.ofRows
private theorem box27686_4_gram624_run0_eq : (box27686_4_gram623_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896a561a59671a6218621a94061a59873827376a2a62161a58793a9839571a6219840914084a761a587938493a65363529840974084a797a387a38493a27352732173a073807363725371a34140313270a94087a3a073914375a1a471a37143717031)) = box27686_4_gram624_run0 := by decide +kernel

private def box27686_4_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram624_run0.bind (run row27686Orientation.signs 23 0x98b696718621762186b996b896a561a59671a6218621a94061a59873827376a2a62161a58793a9839571a6219840))).map Grid.toRows)
private def box27686_4_gram624_run32 : Option (Grid 12) := box27686_4_gram624_run32Rows.map Grid.ofRows
private theorem box27686_4_gram624_run32_eq : (box27686_4_gram624_run0.bind (run row27686Orientation.signs 23 0x98b696718621762186b996b896a561a59671a6218621a94061a59873827376a2a62161a58793a9839571a6219840)) = box27686_4_gram624_run32 := by decide +kernel

private theorem box27686_4_gram624_run : box27686_4_gram623_left.bind (run row27686Orientation.signs 55 0x98b696718621762186b996b896a561a59671a6218621a94061a59873827376a2a62161a58793a9839571a6219840914084a761a587938493a65363529840974084a797a387a38493a27352732173a073807363725371a34140313270a94087a3a073914375a1a471a37143717031) = box27686_4_gram624_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b696718621762186b996b896a561a59671a6218621a94061a59873827376a2a62161a58793a9839571a6219840914084a761a587938493a65363529840974084a797a387a38493a27352732173a073807363725371a34140313270a94087a3a073914375a1a471a37143717031 box27686_4_gram624_run0_eq (box27686_4_gram624_run32_eq)

def box27686_4_gram624 : Tree 12 := .close 55 0x98b696718621762186b996b896a561a59671a6218621a94061a59873827376a2a62161a58793a9839571a6219840914084a761a587938493a65363529840974084a797a387a38493a27352732173a073807363725371a34140313270a94087a3a073914375a1a471a37143717031
private theorem box27686_4_gram624_checked : box27686_4_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram623_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram624_run (by decide +kernel)

private def box27686_4_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram623_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b998b696718261862186b961a59671a621762161a576a2a621984061a5849382738073a6536352973198409740914084a787a38493a27352732173807363725371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram625_run0 : Option (Grid 12) := box27686_4_gram625_run0Rows.map Grid.ofRows
private theorem box27686_4_gram625_run0_eq : (box27686_4_gram623_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b998b696718261862186b961a59671a621762161a576a2a621984061a5849382738073a6536352973198409740914084a787a38493a27352732173807363725371a34197314031327087a3914375a1a471a37143717031)) = box27686_4_gram625_run0 := by decide +kernel

private def box27686_4_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram625_run0.bind (run row27686Orientation.signs 20 0x409884a798b687a3a38287328261862186b998b696718261862186b961a59671a621762161a576a2))).map Grid.toRows)
private def box27686_4_gram625_run32 : Option (Grid 12) := box27686_4_gram625_run32Rows.map Grid.ofRows
private theorem box27686_4_gram625_run32_eq : (box27686_4_gram625_run0.bind (run row27686Orientation.signs 20 0x409884a798b687a3a38287328261862186b998b696718261862186b961a59671a621762161a576a2)) = box27686_4_gram625_run32 := by decide +kernel

private theorem box27686_4_gram625_run : box27686_4_gram623_right.bind (run row27686Orientation.signs 52 0x409884a798b687a3a38287328261862186b998b696718261862186b961a59671a621762161a576a2a621984061a5849382738073a6536352973198409740914084a787a38493a27352732173807363725371a34197314031327087a3914375a1a471a37143717031) = box27686_4_gram625_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409884a798b687a3a38287328261862186b998b696718261862186b961a59671a621762161a576a2a621984061a5849382738073a6536352973198409740914084a787a38493a27352732173807363725371a34197314031327087a3914375a1a471a37143717031 box27686_4_gram625_run0_eq (box27686_4_gram625_run32_eq)

def box27686_4_gram625 : Tree 12 := .close 52 0x409884a798b687a3a38287328261862186b998b696718261862186b961a59671a621762161a576a2a621984061a5849382738073a6536352973198409740914084a787a38493a27352732173807363725371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_4_gram625_checked : box27686_4_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram623_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram625_run (by decide +kernel)

def box27686_4_gram623 : Tree 12 := .split 0 0x0 1 7 (-74802887105749) box27686_4_gram624 box27686_4_gram625
private theorem box27686_4_gram623_checked : box27686_4_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram622_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram623_run box27686_4_gram623_left_eq box27686_4_gram623_right_eq box27686_4_gram624_checked box27686_4_gram625_checked

private theorem box27686_4_gram626_run : box27686_4_gram622_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram622_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram622_right

private def box27686_4_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram622_right 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram626_left : Option (Grid 12) := box27686_4_gram626_leftRows.map Grid.ofRows
private theorem box27686_4_gram626_left_eq : splitChild? row27686Orientation.signs box27686_4_gram622_right 0 0 1 7 (-74802887105749) false = box27686_4_gram626_left := by decide +kernel

private def box27686_4_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram622_right 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram626_right : Option (Grid 12) := box27686_4_gram626_rightRows.map Grid.ofRows
private theorem box27686_4_gram626_right_eq : splitChild? row27686Orientation.signs box27686_4_gram622_right 0 0 1 7 (-74802887105749) true = box27686_4_gram626_right := by decide +kernel

private def box27686_4_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram626_left.bind (run row27686Orientation.signs 30 0x84a787938493a9409840974084a787a3849392732173a07380736372a051a34140313270984084a787a3849380735073a471a3716371437197317031))).map Grid.toRows)
private def box27686_4_gram627_run0 : Option (Grid 12) := box27686_4_gram627_run0Rows.map Grid.ofRows
private theorem box27686_4_gram627_run0_eq : (box27686_4_gram626_left.bind (run row27686Orientation.signs 30 0x84a787938493a9409840974084a787a3849392732173a07380736372a051a34140313270984084a787a3849380735073a471a3716371437197317031)) = box27686_4_gram627_run0 := by decide +kernel

private theorem box27686_4_gram627_run : box27686_4_gram626_left.bind (run row27686Orientation.signs 30 0x84a787938493a9409840974084a787a3849392732173a07380736372a051a34140313270984084a787a3849380735073a471a3716371437197317031) = box27686_4_gram627_run0 :=
  box27686_4_gram627_run0_eq

private def box27686_4_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram627_run0 0 0 1 10 (145662115723982) false).map Grid.toRows)
private def box27686_4_gram627_left : Option (Grid 12) := box27686_4_gram627_leftRows.map Grid.ofRows
private theorem box27686_4_gram627_left_eq : splitChild? row27686Orientation.signs box27686_4_gram627_run0 0 0 1 10 (145662115723982) false = box27686_4_gram627_left := by decide +kernel

private def box27686_4_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram627_run0 0 0 1 10 (145662115723982) true).map Grid.toRows)
private def box27686_4_gram627_right : Option (Grid 12) := box27686_4_gram627_rightRows.map Grid.ofRows
private theorem box27686_4_gram627_right_eq : splitChild? row27686Orientation.signs box27686_4_gram627_run0 0 0 1 10 (145662115723982) true = box27686_4_gram627_right := by decide +kernel

private def box27686_4_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram627_left.bind (run row27686Orientation.signs 15 0x941040a991a490a4a084917497a390a380a3a493a983a471a051a3419840))).map Grid.toRows)
private def box27686_4_gram628_run0 : Option (Grid 12) := box27686_4_gram628_run0Rows.map Grid.ofRows
private theorem box27686_4_gram628_run0_eq : (box27686_4_gram627_left.bind (run row27686Orientation.signs 15 0x941040a991a490a4a084917497a390a380a3a493a983a471a051a3419840)) = box27686_4_gram628_run0 := by decide +kernel

private theorem box27686_4_gram628_run : box27686_4_gram627_left.bind (run row27686Orientation.signs 15 0x941040a991a490a4a084917497a390a380a3a493a983a471a051a3419840) = box27686_4_gram628_run0 :=
  box27686_4_gram628_run0_eq

def box27686_4_gram628 : Tree 12 := .close 15 0x941040a991a490a4a084917497a390a380a3a493a983a471a051a3419840
private theorem box27686_4_gram628_checked : box27686_4_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram627_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram628_run (by decide +kernel)

private def box27686_4_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram627_right.bind (run row27686Orientation.signs 32 0x862186b982a996b8617598a396a382a38193a983a27321737692967263525371a341a621862192a082a032a0a490a9409840914084a743a782a761a5a675917497a387a390a380a3a983a2735273a07375a1a471a051a3419840))).map Grid.toRows)
private def box27686_4_gram629_run0 : Option (Grid 12) := box27686_4_gram629_run0Rows.map Grid.ofRows
private theorem box27686_4_gram629_run0_eq : (box27686_4_gram627_right.bind (run row27686Orientation.signs 32 0x862186b982a996b8617598a396a382a38193a983a27321737692967263525371a341a621862192a082a032a0a490a9409840914084a743a782a761a5a675917497a387a390a380a3a983a2735273a07375a1a471a051a3419840)) = box27686_4_gram629_run0 := by decide +kernel

private def box27686_4_gram629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram629_run0.bind (run row27686Orientation.signs 13 0x862186b982a996b8617598a396a382a38193a983a27321737692))).map Grid.toRows)
private def box27686_4_gram629_run32 : Option (Grid 12) := box27686_4_gram629_run32Rows.map Grid.ofRows
private theorem box27686_4_gram629_run32_eq : (box27686_4_gram629_run0.bind (run row27686Orientation.signs 13 0x862186b982a996b8617598a396a382a38193a983a27321737692)) = box27686_4_gram629_run32 := by decide +kernel

private theorem box27686_4_gram629_run : box27686_4_gram627_right.bind (run row27686Orientation.signs 45 0x862186b982a996b8617598a396a382a38193a983a27321737692967263525371a341a621862192a082a032a0a490a9409840914084a743a782a761a5a675917497a387a390a380a3a983a2735273a07375a1a471a051a3419840) = box27686_4_gram629_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862186b982a996b8617598a396a382a38193a983a27321737692967263525371a341a621862192a082a032a0a490a9409840914084a743a782a761a5a675917497a387a390a380a3a983a2735273a07375a1a471a051a3419840 box27686_4_gram629_run0_eq (box27686_4_gram629_run32_eq)

def box27686_4_gram629 : Tree 12 := .close 45 0x862186b982a996b8617598a396a382a38193a983a27321737692967263525371a341a621862192a082a032a0a490a9409840914084a743a782a761a5a675917497a387a390a380a3a983a2735273a07375a1a471a051a3419840
private theorem box27686_4_gram629_checked : box27686_4_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram627_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram629_run (by decide +kernel)

def box27686_4_gram627 : Tree 12 := .split 30 0x84a787938493a9409840974084a787a3849392732173a07380736372a051a34140313270984084a787a3849380735073a471a3716371437197317031 1 10 (145662115723982) box27686_4_gram628 box27686_4_gram629
private theorem box27686_4_gram627_checked : box27686_4_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram626_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram627_run box27686_4_gram627_left_eq box27686_4_gram627_right_eq box27686_4_gram628_checked box27686_4_gram629_checked

private def box27686_4_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram626_right.bind (run row27686Orientation.signs 32 0x8691968186717621984091408130213086b980a996b832a8409884a798b687a390a380a38493a983a273a073a382873296718261862186b998b661a59671a6218621762161a576a2a621a9409840974061a5849397319031a621914061a59031a621914061a5a65363526372903198408273807376a2914084a787a3a27352732173a0735371a341403132709143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram630_run0 : Option (Grid 12) := box27686_4_gram630_run0Rows.map Grid.ofRows
private theorem box27686_4_gram630_run0_eq : (box27686_4_gram626_right.bind (run row27686Orientation.signs 32 0x8691968186717621984091408130213086b980a996b832a8409884a798b687a390a380a38493a983a273a073a382873296718261862186b998b661a59671a6218621762161a576a2a621a9409840974061a5849397319031a621914061a59031a621914061a5a65363526372903198408273807376a2914084a787a3a27352732173a0735371a341403132709143a07275a1a471a37143717031)) = box27686_4_gram630_run0 := by decide +kernel

private def box27686_4_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram630_run0.bind (run row27686Orientation.signs 32 0x8691968186717621984091408130213086b980a996b832a8409884a798b687a390a380a38493a983a273a073a382873296718261862186b998b661a59671a6218621762161a576a2a621a9409840974061a5849397319031a621))).map Grid.toRows)
private def box27686_4_gram630_run32 : Option (Grid 12) := box27686_4_gram630_run32Rows.map Grid.ofRows
private theorem box27686_4_gram630_run32_eq : (box27686_4_gram630_run0.bind (run row27686Orientation.signs 32 0x8691968186717621984091408130213086b980a996b832a8409884a798b687a390a380a38493a983a273a073a382873296718261862186b998b661a59671a6218621762161a576a2a621a9409840974061a5849397319031a621)) = box27686_4_gram630_run32 := by decide +kernel

private def box27686_4_gram630_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram630_run32.bind (run row27686Orientation.signs 13 0x8691968186717621984091408130213086b980a996b832a84098))).map Grid.toRows)
private def box27686_4_gram630_run64 : Option (Grid 12) := box27686_4_gram630_run64Rows.map Grid.ofRows
private theorem box27686_4_gram630_run64_eq : (box27686_4_gram630_run32.bind (run row27686Orientation.signs 13 0x8691968186717621984091408130213086b980a996b832a84098)) = box27686_4_gram630_run64 := by decide +kernel

private theorem box27686_4_gram630_run : box27686_4_gram626_right.bind (run row27686Orientation.signs 77 0x8691968186717621984091408130213086b980a996b832a8409884a798b687a390a380a38493a983a273a073a382873296718261862186b998b661a59671a6218621762161a576a2a621a9409840974061a5849397319031a621914061a59031a621914061a5a65363526372903198408273807376a2914084a787a3a27352732173a0735371a341403132709143a07275a1a471a37143717031) = box27686_4_gram630_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x8691968186717621984091408130213086b980a996b832a8409884a798b687a390a380a38493a983a273a073a382873296718261862186b998b661a59671a6218621762161a576a2a621a9409840974061a5849397319031a621914061a59031a621914061a5a65363526372903198408273807376a2914084a787a3a27352732173a0735371a341403132709143a07275a1a471a37143717031 box27686_4_gram630_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x8691968186717621984091408130213086b980a996b832a8409884a798b687a390a380a38493a983a273a073a382873296718261862186b998b661a59671a6218621762161a576a2a621a9409840974061a5849397319031a621 box27686_4_gram630_run32_eq (box27686_4_gram630_run64_eq))

def box27686_4_gram630 : Tree 12 := .close 77 0x8691968186717621984091408130213086b980a996b832a8409884a798b687a390a380a38493a983a273a073a382873296718261862186b998b661a59671a6218621762161a576a2a621a9409840974061a5849397319031a621914061a59031a621914061a5a65363526372903198408273807376a2914084a787a3a27352732173a0735371a341403132709143a07275a1a471a37143717031
private theorem box27686_4_gram630_checked : box27686_4_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram630_run (by decide +kernel)

def box27686_4_gram626 : Tree 12 := .split 0 0x0 1 7 (-74802887105749) box27686_4_gram627 box27686_4_gram630
private theorem box27686_4_gram626_checked : box27686_4_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram622_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram626_run box27686_4_gram626_left_eq box27686_4_gram626_right_eq box27686_4_gram627_checked box27686_4_gram630_checked

def box27686_4_gram622 : Tree 12 := .split 0 0x0 3 7 (47365958713137) box27686_4_gram623 box27686_4_gram626
private theorem box27686_4_gram622_checked : box27686_4_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram614_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram622_run box27686_4_gram622_left_eq box27686_4_gram622_right_eq box27686_4_gram623_checked box27686_4_gram626_checked

def box27686_4_gram614 : Tree 12 := .split 7 0x40314371a941954143a7a471a371 1 10 (133852244287610) box27686_4_gram615 box27686_4_gram622
private theorem box27686_4_gram614_checked : box27686_4_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram604_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram614_run box27686_4_gram614_left_eq box27686_4_gram614_right_eq box27686_4_gram615_checked box27686_4_gram622_checked

def box27686_4_gram604 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram605 box27686_4_gram614
theorem box27686_4_gram604_checked : box27686_4_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram570_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram604_run box27686_4_gram604_left_eq box27686_4_gram604_right_eq box27686_4_gram605_checked box27686_4_gram614_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
