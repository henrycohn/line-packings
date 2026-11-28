module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram604_right.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
private def box27686_30_gram636_run0 : Option (Grid 12) := box27686_30_gram636_run0Rows.map Grid.ofRows
private theorem box27686_30_gram636_run0_eq : (box27686_30_gram604_right.bind (run row27686Orientation.signs 1 0xa931)) = box27686_30_gram636_run0 := by decide +kernel

private theorem box27686_30_gram636_run : box27686_30_gram604_right.bind (run row27686Orientation.signs 1 0xa931) = box27686_30_gram636_run0 :=
  box27686_30_gram636_run0_eq

private def box27686_30_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram636_run0 0 0 1 7 (-101636715934457) false).map Grid.toRows)
private def box27686_30_gram636_left : Option (Grid 12) := box27686_30_gram636_leftRows.map Grid.ofRows
private theorem box27686_30_gram636_left_eq : splitChild? row27686Orientation.signs box27686_30_gram636_run0 0 0 1 7 (-101636715934457) false = box27686_30_gram636_left := by decide +kernel

private def box27686_30_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram636_run0 0 0 1 7 (-101636715934457) true).map Grid.toRows)
private def box27686_30_gram636_right : Option (Grid 12) := box27686_30_gram636_rightRows.map Grid.ofRows
private theorem box27686_30_gram636_right_eq : splitChild? row27686Orientation.signs box27686_30_gram636_run0 0 0 1 7 (-101636715934457) true = box27686_30_gram636_right := by decide +kernel

private def box27686_30_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram636_left.bind (run row27686Orientation.signs 10 0x8493847198318431403187a39143a37143717341))).map Grid.toRows)
private def box27686_30_gram637_run0 : Option (Grid 12) := box27686_30_gram637_run0Rows.map Grid.ofRows
private theorem box27686_30_gram637_run0_eq : (box27686_30_gram636_left.bind (run row27686Orientation.signs 10 0x8493847198318431403187a39143a37143717341)) = box27686_30_gram637_run0 := by decide +kernel

private theorem box27686_30_gram637_run : box27686_30_gram636_left.bind (run row27686Orientation.signs 10 0x8493847198318431403187a39143a37143717341) = box27686_30_gram637_run0 :=
  box27686_30_gram637_run0_eq

private def box27686_30_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram637_run0 0 0 1 10 (149100198838636) false).map Grid.toRows)
private def box27686_30_gram637_left : Option (Grid 12) := box27686_30_gram637_leftRows.map Grid.ofRows
private theorem box27686_30_gram637_left_eq : splitChild? row27686Orientation.signs box27686_30_gram637_run0 0 0 1 10 (149100198838636) false = box27686_30_gram637_left := by decide +kernel

private def box27686_30_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram637_run0 0 0 1 10 (149100198838636) true).map Grid.toRows)
private def box27686_30_gram637_right : Option (Grid 12) := box27686_30_gram637_rightRows.map Grid.ofRows
private theorem box27686_30_gram637_right_eq : splitChild? row27686Orientation.signs box27686_30_gram637_run0 0 0 1 10 (149100198838636) true = box27686_30_gram637_right := by decide +kernel

private def box27686_30_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram637_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471))).map Grid.toRows)
private def box27686_30_gram638_run0 : Option (Grid 12) := box27686_30_gram638_run0Rows.map Grid.ofRows
private theorem box27686_30_gram638_run0_eq : (box27686_30_gram637_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471)) = box27686_30_gram638_run0 := by decide +kernel

private theorem box27686_30_gram638_run : box27686_30_gram637_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471) = box27686_30_gram638_run0 :=
  box27686_30_gram638_run0_eq

private def box27686_30_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram638_run0 0 0 3 7 (-34762663430956) false).map Grid.toRows)
private def box27686_30_gram638_left : Option (Grid 12) := box27686_30_gram638_leftRows.map Grid.ofRows
private theorem box27686_30_gram638_left_eq : splitChild? row27686Orientation.signs box27686_30_gram638_run0 0 0 3 7 (-34762663430956) false = box27686_30_gram638_left := by decide +kernel

private def box27686_30_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram638_run0 0 0 3 7 (-34762663430956) true).map Grid.toRows)
private def box27686_30_gram638_right : Option (Grid 12) := box27686_30_gram638_rightRows.map Grid.ofRows
private theorem box27686_30_gram638_right_eq : splitChild? row27686Orientation.signs box27686_30_gram638_run0 0 0 3 7 (-34762663430956) true = box27686_30_gram638_right := by decide +kernel

private def box27686_30_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram638_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_30_gram639_run0 : Option (Grid 12) := box27686_30_gram639_run0Rows.map Grid.ofRows
private theorem box27686_30_gram639_run0_eq : (box27686_30_gram638_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_30_gram639_run0 := by decide +kernel

private theorem box27686_30_gram639_run : box27686_30_gram638_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_30_gram639_run0 :=
  box27686_30_gram639_run0_eq

def box27686_30_gram639 : Tree 12 := .close 3 0x417371434371
private theorem box27686_30_gram639_checked : box27686_30_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram638_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram639_run (by decide +kernel)

private theorem box27686_30_gram640_run : box27686_30_gram638_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram638_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram638_right

private def box27686_30_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram638_right 0 0 1 7 (-110665985879622) false).map Grid.toRows)
private def box27686_30_gram640_left : Option (Grid 12) := box27686_30_gram640_leftRows.map Grid.ofRows
private theorem box27686_30_gram640_left_eq : splitChild? row27686Orientation.signs box27686_30_gram638_right 0 0 1 7 (-110665985879622) false = box27686_30_gram640_left := by decide +kernel

private def box27686_30_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram638_right 0 0 1 7 (-110665985879622) true).map Grid.toRows)
private def box27686_30_gram640_right : Option (Grid 12) := box27686_30_gram640_rightRows.map Grid.ofRows
private theorem box27686_30_gram640_right_eq : splitChild? row27686Orientation.signs box27686_30_gram638_right 0 0 1 7 (-110665985879622) true = box27686_30_gram640_right := by decide +kernel

private def box27686_30_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram640_left.bind (run row27686Orientation.signs 32 0x98b1b1a5b573ba32b732b3a9a9b8b7a8b375b265b5738173ba81b781a940b7a8b398b1988793b193ba8390839873527391738173537180419740b39875a380a3879384939873a27390435371a0419731403132709740914087a3a07375a1a471a371437197317031))).map Grid.toRows)
private def box27686_30_gram641_run0 : Option (Grid 12) := box27686_30_gram641_run0Rows.map Grid.ofRows
private theorem box27686_30_gram641_run0_eq : (box27686_30_gram640_left.bind (run row27686Orientation.signs 32 0x98b1b1a5b573ba32b732b3a9a9b8b7a8b375b265b5738173ba81b781a940b7a8b398b1988793b193ba8390839873527391738173537180419740b39875a380a3879384939873a27390435371a0419731403132709740914087a3a07375a1a471a371437197317031)) = box27686_30_gram641_run0 := by decide +kernel

private def box27686_30_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram641_run0.bind (run row27686Orientation.signs 20 0x98b1b1a5b573ba32b732b3a9a9b8b7a8b375b265b5738173ba81b781a940b7a8b398b1988793b193))).map Grid.toRows)
private def box27686_30_gram641_run32 : Option (Grid 12) := box27686_30_gram641_run32Rows.map Grid.ofRows
private theorem box27686_30_gram641_run32_eq : (box27686_30_gram641_run0.bind (run row27686Orientation.signs 20 0x98b1b1a5b573ba32b732b3a9a9b8b7a8b375b265b5738173ba81b781a940b7a8b398b1988793b193)) = box27686_30_gram641_run32 := by decide +kernel

private theorem box27686_30_gram641_run : box27686_30_gram640_left.bind (run row27686Orientation.signs 52 0x98b1b1a5b573ba32b732b3a9a9b8b7a8b375b265b5738173ba81b781a940b7a8b398b1988793b193ba8390839873527391738173537180419740b39875a380a3879384939873a27390435371a0419731403132709740914087a3a07375a1a471a371437197317031) = box27686_30_gram641_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b1b1a5b573ba32b732b3a9a9b8b7a8b375b265b5738173ba81b781a940b7a8b398b1988793b193ba8390839873527391738173537180419740b39875a380a3879384939873a27390435371a0419731403132709740914087a3a07375a1a471a371437197317031 box27686_30_gram641_run0_eq (box27686_30_gram641_run32_eq)

def box27686_30_gram641 : Tree 12 := .close 52 0x98b1b1a5b573ba32b732b3a9a9b8b7a8b375b265b5738173ba81b781a940b7a8b398b1988793b193ba8390839873527391738173537180419740b39875a380a3879384939873a27390435371a0419731403132709740914087a3a07375a1a471a371437197317031
private theorem box27686_30_gram641_checked : box27686_30_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram640_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram641_run (by decide +kernel)

private def box27686_30_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram640_right.bind (run row27686Orientation.signs 32 0x7165758484936173985376536352763285b963b995b65296b37596a392a3b793b573a653b352b73263b995b6b375b265b573b79296a192a0a620a9b8b7a861a5b26590a3b573a6536352ba81b7816320b7a8b398b198b193ba8398739573527391738173605253719731a94097409140b39875a390a387939873a27392735273857154715371a041503140313270a940974087a3a07375a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_30_gram642_run0 : Option (Grid 12) := box27686_30_gram642_run0Rows.map Grid.ofRows
private theorem box27686_30_gram642_run0_eq : (box27686_30_gram640_right.bind (run row27686Orientation.signs 32 0x7165758484936173985376536352763285b963b995b65296b37596a392a3b793b573a653b352b73263b995b6b375b265b573b79296a192a0a620a9b8b7a861a5b26590a3b573a6536352ba81b7816320b7a8b398b198b193ba8398739573527391738173605253719731a94097409140b39875a390a387939873a27392735273857154715371a041503140313270a940974087a3a07375a1a471a3715371437197317031)) = box27686_30_gram642_run0 := by decide +kernel

private def box27686_30_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram642_run0.bind (run row27686Orientation.signs 32 0x7165758484936173985376536352763285b963b995b65296b37596a392a3b793b573a653b352b73263b995b6b375b265b573b79296a192a0a620a9b8b7a861a5b26590a3b573a6536352ba81b7816320b7a8b398b198b193ba8398739573527391738173))).map Grid.toRows)
private def box27686_30_gram642_run32 : Option (Grid 12) := box27686_30_gram642_run32Rows.map Grid.ofRows
private theorem box27686_30_gram642_run32_eq : (box27686_30_gram642_run0.bind (run row27686Orientation.signs 32 0x7165758484936173985376536352763285b963b995b65296b37596a392a3b793b573a653b352b73263b995b6b375b265b573b79296a192a0a620a9b8b7a861a5b26590a3b573a6536352ba81b7816320b7a8b398b198b193ba8398739573527391738173)) = box27686_30_gram642_run32 := by decide +kernel

private def box27686_30_gram642_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram642_run32.bind (run row27686Orientation.signs 18 0x7165758484936173985376536352763285b963b995b65296b37596a392a3b793b573a653))).map Grid.toRows)
private def box27686_30_gram642_run64 : Option (Grid 12) := box27686_30_gram642_run64Rows.map Grid.ofRows
private theorem box27686_30_gram642_run64_eq : (box27686_30_gram642_run32.bind (run row27686Orientation.signs 18 0x7165758484936173985376536352763285b963b995b65296b37596a392a3b793b573a653)) = box27686_30_gram642_run64 := by decide +kernel

private theorem box27686_30_gram642_run : box27686_30_gram640_right.bind (run row27686Orientation.signs 82 0x7165758484936173985376536352763285b963b995b65296b37596a392a3b793b573a653b352b73263b995b6b375b265b573b79296a192a0a620a9b8b7a861a5b26590a3b573a6536352ba81b7816320b7a8b398b198b193ba8398739573527391738173605253719731a94097409140b39875a390a387939873a27392735273857154715371a041503140313270a940974087a3a07375a1a471a3715371437197317031) = box27686_30_gram642_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x7165758484936173985376536352763285b963b995b65296b37596a392a3b793b573a653b352b73263b995b6b375b265b573b79296a192a0a620a9b8b7a861a5b26590a3b573a6536352ba81b7816320b7a8b398b198b193ba8398739573527391738173605253719731a94097409140b39875a390a387939873a27392735273857154715371a041503140313270a940974087a3a07375a1a471a3715371437197317031 box27686_30_gram642_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x7165758484936173985376536352763285b963b995b65296b37596a392a3b793b573a653b352b73263b995b6b375b265b573b79296a192a0a620a9b8b7a861a5b26590a3b573a6536352ba81b7816320b7a8b398b198b193ba8398739573527391738173 box27686_30_gram642_run32_eq (box27686_30_gram642_run64_eq))

def box27686_30_gram642 : Tree 12 := .close 82 0x7165758484936173985376536352763285b963b995b65296b37596a392a3b793b573a653b352b73263b995b6b375b265b573b79296a192a0a620a9b8b7a861a5b26590a3b573a6536352ba81b7816320b7a8b398b198b193ba8398739573527391738173605253719731a94097409140b39875a390a387939873a27392735273857154715371a041503140313270a940974087a3a07375a1a471a3715371437197317031
private theorem box27686_30_gram642_checked : box27686_30_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram640_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram642_run (by decide +kernel)

def box27686_30_gram640 : Tree 12 := .split 0 0x0 1 7 (-110665985879622) box27686_30_gram641 box27686_30_gram642
private theorem box27686_30_gram640_checked : box27686_30_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram638_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram640_run box27686_30_gram640_left_eq box27686_30_gram640_right_eq box27686_30_gram641_checked box27686_30_gram642_checked

def box27686_30_gram638 : Tree 12 := .split 4 0x984080a3a041a471 3 7 (-34762663430956) box27686_30_gram639 box27686_30_gram640
private theorem box27686_30_gram638_checked : box27686_30_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram637_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram638_run box27686_30_gram638_left_eq box27686_30_gram638_right_eq box27686_30_gram639_checked box27686_30_gram640_checked

private def box27686_30_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram637_right.bind (run row27686Orientation.signs 6 0x9731a940984080a3a471a031))).map Grid.toRows)
private def box27686_30_gram643_run0 : Option (Grid 12) := box27686_30_gram643_run0Rows.map Grid.ofRows
private theorem box27686_30_gram643_run0_eq : (box27686_30_gram637_right.bind (run row27686Orientation.signs 6 0x9731a940984080a3a471a031)) = box27686_30_gram643_run0 := by decide +kernel

private theorem box27686_30_gram643_run : box27686_30_gram637_right.bind (run row27686Orientation.signs 6 0x9731a940984080a3a471a031) = box27686_30_gram643_run0 :=
  box27686_30_gram643_run0_eq

private def box27686_30_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram643_run0 0 0 3 7 (-34762663430956) false).map Grid.toRows)
private def box27686_30_gram643_left : Option (Grid 12) := box27686_30_gram643_leftRows.map Grid.ofRows
private theorem box27686_30_gram643_left_eq : splitChild? row27686Orientation.signs box27686_30_gram643_run0 0 0 3 7 (-34762663430956) false = box27686_30_gram643_left := by decide +kernel

private def box27686_30_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram643_run0 0 0 3 7 (-34762663430956) true).map Grid.toRows)
private def box27686_30_gram643_right : Option (Grid 12) := box27686_30_gram643_rightRows.map Grid.ofRows
private theorem box27686_30_gram643_right_eq : splitChild? row27686Orientation.signs box27686_30_gram643_run0 0 0 3 7 (-34762663430956) true = box27686_30_gram643_right := by decide +kernel

private def box27686_30_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram643_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_30_gram644_run0 : Option (Grid 12) := box27686_30_gram644_run0Rows.map Grid.ofRows
private theorem box27686_30_gram644_run0_eq : (box27686_30_gram643_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_30_gram644_run0 := by decide +kernel

private theorem box27686_30_gram644_run : box27686_30_gram643_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_30_gram644_run0 :=
  box27686_30_gram644_run0_eq

def box27686_30_gram644 : Tree 12 := .close 3 0x417371434371
private theorem box27686_30_gram644_checked : box27686_30_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram644_run (by decide +kernel)

private def box27686_30_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram643_right.bind (run row27686Orientation.signs 9 0xb3989873974087a390a3a983a073a3717031))).map Grid.toRows)
private def box27686_30_gram645_run0 : Option (Grid 12) := box27686_30_gram645_run0Rows.map Grid.ofRows
private theorem box27686_30_gram645_run0_eq : (box27686_30_gram643_right.bind (run row27686Orientation.signs 9 0xb3989873974087a390a3a983a073a3717031)) = box27686_30_gram645_run0 := by decide +kernel

private theorem box27686_30_gram645_run : box27686_30_gram643_right.bind (run row27686Orientation.signs 9 0xb3989873974087a390a3a983a073a3717031) = box27686_30_gram645_run0 :=
  box27686_30_gram645_run0_eq

private def box27686_30_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram645_run0 0 0 1 7 (-110665985879622) false).map Grid.toRows)
private def box27686_30_gram645_left : Option (Grid 12) := box27686_30_gram645_leftRows.map Grid.ofRows
private theorem box27686_30_gram645_left_eq : splitChild? row27686Orientation.signs box27686_30_gram645_run0 0 0 1 7 (-110665985879622) false = box27686_30_gram645_left := by decide +kernel

private def box27686_30_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram645_run0 0 0 1 7 (-110665985879622) true).map Grid.toRows)
private def box27686_30_gram645_right : Option (Grid 12) := box27686_30_gram645_rightRows.map Grid.ofRows
private theorem box27686_30_gram645_right_eq : splitChild? row27686Orientation.signs box27686_30_gram645_run0 0 0 1 7 (-110665985879622) true = box27686_30_gram645_right := by decide +kernel

private def box27686_30_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram645_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b265a973b5735273ba81b78153719740b7a8b398b19875a38793b193ba8398735371403132709740914375a1a37143717031))).map Grid.toRows)
private def box27686_30_gram646_run0 : Option (Grid 12) := box27686_30_gram646_run0Rows.map Grid.ofRows
private theorem box27686_30_gram646_run0_eq : (box27686_30_gram645_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b265a973b5735273ba81b78153719740b7a8b398b19875a38793b193ba8398735371403132709740914375a1a37143717031)) = box27686_30_gram646_run0 := by decide +kernel

private def box27686_30_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram646_run0.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_30_gram646_run32 : Option (Grid 12) := box27686_30_gram646_run32Rows.map Grid.ofRows
private theorem box27686_30_gram646_run32_eq : (box27686_30_gram646_run0.bind (run row27686Orientation.signs 1 0xb265)) = box27686_30_gram646_run32 := by decide +kernel

private theorem box27686_30_gram646_run : box27686_30_gram645_left.bind (run row27686Orientation.signs 33 0xb265b573b273b753b732b3a9a9b8b7a8b265a973b5735273ba81b78153719740b7a8b398b19875a38793b193ba8398735371403132709740914375a1a37143717031) = box27686_30_gram646_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb265b573b273b753b732b3a9a9b8b7a8b265a973b5735273ba81b78153719740b7a8b398b19875a38793b193ba8398735371403132709740914375a1a37143717031 box27686_30_gram646_run0_eq (box27686_30_gram646_run32_eq)

def box27686_30_gram646 : Tree 12 := .close 33 0xb265b573b273b753b732b3a9a9b8b7a8b265a973b5735273ba81b78153719740b7a8b398b19875a38793b193ba8398735371403132709740914375a1a37143717031
private theorem box27686_30_gram646_checked : box27686_30_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram645_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram646_run (by decide +kernel)

private def box27686_30_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram645_right.bind (run row27686Orientation.signs 32 0xb753b562b790b7a8b2a8b398b375b265b06590a39873b573a2738273527360a2b792605282a1ba8153715041503192a032a0a9409740b7a8b398b198b26575a390a3b193ba83b083a9739873b573a2735273217387a154715371a0314031927032709740b7a8b3a887a381a3ba83a983b783a07387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram647_run0 : Option (Grid 12) := box27686_30_gram647_run0Rows.map Grid.ofRows
private theorem box27686_30_gram647_run0_eq : (box27686_30_gram645_right.bind (run row27686Orientation.signs 32 0xb753b562b790b7a8b2a8b398b375b265b06590a39873b573a2738273527360a2b792605282a1ba8153715041503192a032a0a9409740b7a8b398b198b26575a390a3b193ba83b083a9739873b573a2735273217387a154715371a0314031927032709740b7a8b3a887a381a3ba83a983b783a07387a175a1a471a37143717031)) = box27686_30_gram647_run0 := by decide +kernel

private def box27686_30_gram647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram647_run0.bind (run row27686Orientation.signs 32 0xb753b562b790b7a8b2a8b398b375b265b06590a39873b573a2738273527360a2b792605282a1ba8153715041503192a032a0a9409740b7a8b398b198b26575a3))).map Grid.toRows)
private def box27686_30_gram647_run32 : Option (Grid 12) := box27686_30_gram647_run32Rows.map Grid.ofRows
private theorem box27686_30_gram647_run32_eq : (box27686_30_gram647_run0.bind (run row27686Orientation.signs 32 0xb753b562b790b7a8b2a8b398b375b265b06590a39873b573a2738273527360a2b792605282a1ba8153715041503192a032a0a9409740b7a8b398b198b26575a3)) = box27686_30_gram647_run32 := by decide +kernel

private theorem box27686_30_gram647_run : box27686_30_gram645_right.bind (run row27686Orientation.signs 64 0xb753b562b790b7a8b2a8b398b375b265b06590a39873b573a2738273527360a2b792605282a1ba8153715041503192a032a0a9409740b7a8b398b198b26575a390a3b193ba83b083a9739873b573a2735273217387a154715371a0314031927032709740b7a8b3a887a381a3ba83a983b783a07387a175a1a471a37143717031) = box27686_30_gram647_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb753b562b790b7a8b2a8b398b375b265b06590a39873b573a2738273527360a2b792605282a1ba8153715041503192a032a0a9409740b7a8b398b198b26575a390a3b193ba83b083a9739873b573a2735273217387a154715371a0314031927032709740b7a8b3a887a381a3ba83a983b783a07387a175a1a471a37143717031 box27686_30_gram647_run0_eq (box27686_30_gram647_run32_eq)

def box27686_30_gram647 : Tree 12 := .close 64 0xb753b562b790b7a8b2a8b398b375b265b06590a39873b573a2738273527360a2b792605282a1ba8153715041503192a032a0a9409740b7a8b398b198b26575a390a3b193ba83b083a9739873b573a2735273217387a154715371a0314031927032709740b7a8b3a887a381a3ba83a983b783a07387a175a1a471a37143717031
private theorem box27686_30_gram647_checked : box27686_30_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram645_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram647_run (by decide +kernel)

def box27686_30_gram645 : Tree 12 := .split 9 0xb3989873974087a390a3a983a073a3717031 1 7 (-110665985879622) box27686_30_gram646 box27686_30_gram647
private theorem box27686_30_gram645_checked : box27686_30_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram645_run box27686_30_gram645_left_eq box27686_30_gram645_right_eq box27686_30_gram646_checked box27686_30_gram647_checked

def box27686_30_gram643 : Tree 12 := .split 6 0x9731a940984080a3a471a031 3 7 (-34762663430956) box27686_30_gram644 box27686_30_gram645
private theorem box27686_30_gram643_checked : box27686_30_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram637_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram643_run box27686_30_gram643_left_eq box27686_30_gram643_right_eq box27686_30_gram644_checked box27686_30_gram645_checked

def box27686_30_gram637 : Tree 12 := .split 10 0x8493847198318431403187a39143a37143717341 1 10 (149100198838636) box27686_30_gram638 box27686_30_gram643
private theorem box27686_30_gram637_checked : box27686_30_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram636_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram637_run box27686_30_gram637_left_eq box27686_30_gram637_right_eq box27686_30_gram638_checked box27686_30_gram643_checked

private def box27686_30_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram636_right.bind (run row27686Orientation.signs 19 0x8493928382738471537198318431a03150314031327087a3914375a1a3715371437173417031))).map Grid.toRows)
private def box27686_30_gram648_run0 : Option (Grid 12) := box27686_30_gram648_run0Rows.map Grid.ofRows
private theorem box27686_30_gram648_run0_eq : (box27686_30_gram636_right.bind (run row27686Orientation.signs 19 0x8493928382738471537198318431a03150314031327087a3914375a1a3715371437173417031)) = box27686_30_gram648_run0 := by decide +kernel

private theorem box27686_30_gram648_run : box27686_30_gram636_right.bind (run row27686Orientation.signs 19 0x8493928382738471537198318431a03150314031327087a3914375a1a3715371437173417031) = box27686_30_gram648_run0 :=
  box27686_30_gram648_run0_eq

private def box27686_30_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram648_run0 0 0 3 7 (-35695119866414) false).map Grid.toRows)
private def box27686_30_gram648_left : Option (Grid 12) := box27686_30_gram648_leftRows.map Grid.ofRows
private theorem box27686_30_gram648_left_eq : splitChild? row27686Orientation.signs box27686_30_gram648_run0 0 0 3 7 (-35695119866414) false = box27686_30_gram648_left := by decide +kernel

private def box27686_30_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram648_run0 0 0 3 7 (-35695119866414) true).map Grid.toRows)
private def box27686_30_gram648_right : Option (Grid 12) := box27686_30_gram648_rightRows.map Grid.ofRows
private theorem box27686_30_gram648_right_eq : splitChild? row27686Orientation.signs box27686_30_gram648_run0 0 0 3 7 (-35695119866414) true = box27686_30_gram648_right := by decide +kernel

private def box27686_30_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram648_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_30_gram649_run0 : Option (Grid 12) := box27686_30_gram649_run0Rows.map Grid.ofRows
private theorem box27686_30_gram649_run0_eq : (box27686_30_gram648_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_30_gram649_run0 := by decide +kernel

private theorem box27686_30_gram649_run : box27686_30_gram648_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_30_gram649_run0 :=
  box27686_30_gram649_run0_eq

def box27686_30_gram649 : Tree 12 := .close 1 0x3174
private theorem box27686_30_gram649_checked : box27686_30_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram648_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram649_run (by decide +kernel)

private def box27686_30_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram648_right.bind (run row27686Orientation.signs 11 0x527332a0a27332a0a2733270984080a3a073a3717031))).map Grid.toRows)
private def box27686_30_gram650_run0 : Option (Grid 12) := box27686_30_gram650_run0Rows.map Grid.ofRows
private theorem box27686_30_gram650_run0_eq : (box27686_30_gram648_right.bind (run row27686Orientation.signs 11 0x527332a0a27332a0a2733270984080a3a073a3717031)) = box27686_30_gram650_run0 := by decide +kernel

private theorem box27686_30_gram650_run : box27686_30_gram648_right.bind (run row27686Orientation.signs 11 0x527332a0a27332a0a2733270984080a3a073a3717031) = box27686_30_gram650_run0 :=
  box27686_30_gram650_run0_eq

private def box27686_30_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram650_run0 0 0 1 10 (149100198838636) false).map Grid.toRows)
private def box27686_30_gram650_left : Option (Grid 12) := box27686_30_gram650_leftRows.map Grid.ofRows
private theorem box27686_30_gram650_left_eq : splitChild? row27686Orientation.signs box27686_30_gram650_run0 0 0 1 10 (149100198838636) false = box27686_30_gram650_left := by decide +kernel

private def box27686_30_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram650_run0 0 0 1 10 (149100198838636) true).map Grid.toRows)
private def box27686_30_gram650_right : Option (Grid 12) := box27686_30_gram650_rightRows.map Grid.ofRows
private theorem box27686_30_gram650_right_eq : splitChild? row27686Orientation.signs box27686_30_gram650_run0 0 0 1 10 (149100198838636) true = box27686_30_gram650_right := by decide +kernel

private def box27686_30_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram650_left.bind (run row27686Orientation.signs 15 0xa273527332a0a940632090a36052a940b783a273527387a175a1a471a031))).map Grid.toRows)
private def box27686_30_gram651_run0 : Option (Grid 12) := box27686_30_gram651_run0Rows.map Grid.ofRows
private theorem box27686_30_gram651_run0_eq : (box27686_30_gram650_left.bind (run row27686Orientation.signs 15 0xa273527332a0a940632090a36052a940b783a273527387a175a1a471a031)) = box27686_30_gram651_run0 := by decide +kernel

private theorem box27686_30_gram651_run : box27686_30_gram650_left.bind (run row27686Orientation.signs 15 0xa273527332a0a940632090a36052a940b783a273527387a175a1a471a031) = box27686_30_gram651_run0 :=
  box27686_30_gram651_run0_eq

private def box27686_30_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram651_run0 0 0 1 7 (-92607445989292) false).map Grid.toRows)
private def box27686_30_gram651_left : Option (Grid 12) := box27686_30_gram651_leftRows.map Grid.ofRows
private theorem box27686_30_gram651_left_eq : splitChild? row27686Orientation.signs box27686_30_gram651_run0 0 0 1 7 (-92607445989292) false = box27686_30_gram651_left := by decide +kernel

private def box27686_30_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram651_run0 0 0 1 7 (-92607445989292) true).map Grid.toRows)
private def box27686_30_gram651_right : Option (Grid 12) := box27686_30_gram651_rightRows.map Grid.ofRows
private theorem box27686_30_gram651_right_eq : splitChild? row27686Orientation.signs box27686_30_gram651_run0 0 0 1 7 (-92607445989292) true = box27686_30_gram651_right := by decide +kernel

private def box27686_30_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram651_left.bind (run row27686Orientation.signs 32 0x9265957492a3a2735273a9539753965295b6529696a3b573a6536352b78132a0a940b398b19895b65296a675b79496a392a390a3b1939873b5739573a273527391738173a6536352763287a195716371973132a0a940974091409610b39861a5a675b79490a39873a273527391738173a6536352605276325471a041503140313270a9409740b3a887a390a35273a073635275a1a471a371537143719741703132a0))).map Grid.toRows)
private def box27686_30_gram652_run0 : Option (Grid 12) := box27686_30_gram652_run0Rows.map Grid.ofRows
private theorem box27686_30_gram652_run0_eq : (box27686_30_gram651_left.bind (run row27686Orientation.signs 32 0x9265957492a3a2735273a9539753965295b6529696a3b573a6536352b78132a0a940b398b19895b65296a675b79496a392a390a3b1939873b5739573a273527391738173a6536352763287a195716371973132a0a940974091409610b39861a5a675b79490a39873a273527391738173a6536352605276325471a041503140313270a9409740b3a887a390a35273a073635275a1a471a371537143719741703132a0)) = box27686_30_gram652_run0 := by decide +kernel

private def box27686_30_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram652_run0.bind (run row27686Orientation.signs 32 0x9265957492a3a2735273a9539753965295b6529696a3b573a6536352b78132a0a940b398b19895b65296a675b79496a392a390a3b1939873b5739573a273527391738173a6536352763287a195716371973132a0a940974091409610b39861a5a675))).map Grid.toRows)
private def box27686_30_gram652_run32 : Option (Grid 12) := box27686_30_gram652_run32Rows.map Grid.ofRows
private theorem box27686_30_gram652_run32_eq : (box27686_30_gram652_run0.bind (run row27686Orientation.signs 32 0x9265957492a3a2735273a9539753965295b6529696a3b573a6536352b78132a0a940b398b19895b65296a675b79496a392a390a3b1939873b5739573a273527391738173a6536352763287a195716371973132a0a940974091409610b39861a5a675)) = box27686_30_gram652_run32 := by decide +kernel

private def box27686_30_gram652_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram652_run32.bind (run row27686Orientation.signs 17 0x9265957492a3a2735273a9539753965295b6529696a3b573a6536352b78132a0a940))).map Grid.toRows)
private def box27686_30_gram652_run64 : Option (Grid 12) := box27686_30_gram652_run64Rows.map Grid.ofRows
private theorem box27686_30_gram652_run64_eq : (box27686_30_gram652_run32.bind (run row27686Orientation.signs 17 0x9265957492a3a2735273a9539753965295b6529696a3b573a6536352b78132a0a940)) = box27686_30_gram652_run64 := by decide +kernel

private theorem box27686_30_gram652_run : box27686_30_gram651_left.bind (run row27686Orientation.signs 81 0x9265957492a3a2735273a9539753965295b6529696a3b573a6536352b78132a0a940b398b19895b65296a675b79496a392a390a3b1939873b5739573a273527391738173a6536352763287a195716371973132a0a940974091409610b39861a5a675b79490a39873a273527391738173a6536352605276325471a041503140313270a9409740b3a887a390a35273a073635275a1a471a371537143719741703132a0) = box27686_30_gram652_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x9265957492a3a2735273a9539753965295b6529696a3b573a6536352b78132a0a940b398b19895b65296a675b79496a392a390a3b1939873b5739573a273527391738173a6536352763287a195716371973132a0a940974091409610b39861a5a675b79490a39873a273527391738173a6536352605276325471a041503140313270a9409740b3a887a390a35273a073635275a1a471a371537143719741703132a0 box27686_30_gram652_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x9265957492a3a2735273a9539753965295b6529696a3b573a6536352b78132a0a940b398b19895b65296a675b79496a392a390a3b1939873b5739573a273527391738173a6536352763287a195716371973132a0a940974091409610b39861a5a675 box27686_30_gram652_run32_eq (box27686_30_gram652_run64_eq))

def box27686_30_gram652 : Tree 12 := .close 81 0x9265957492a3a2735273a9539753965295b6529696a3b573a6536352b78132a0a940b398b19895b65296a675b79496a392a390a3b1939873b5739573a273527391738173a6536352763287a195716371973132a0a940974091409610b39861a5a675b79490a39873a273527391738173a6536352605276325471a041503140313270a9409740b3a887a390a35273a073635275a1a471a371537143719741703132a0
private theorem box27686_30_gram652_checked : box27686_30_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram651_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram652_run (by decide +kernel)

private def box27686_30_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram651_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a2735273a95395629652635295719731962132a097409140961061a592a390a3a27352732173a65363526052403132a0a94050a3a2735273a073914375a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_30_gram653_run0 : Option (Grid 12) := box27686_30_gram653_run0Rows.map Grid.ofRows
private theorem box27686_30_gram653_run0_eq : (box27686_30_gram651_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a2735273a95395629652635295719731962132a097409140961061a592a390a3a27352732173a65363526052403132a0a94050a3a2735273a073914375a1a471a3715371437197417031)) = box27686_30_gram653_run0 := by decide +kernel

private def box27686_30_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram653_run0.bind (run row27686Orientation.signs 11 0x529696a5a67592a3a6939573a2735273a95395629652))).map Grid.toRows)
private def box27686_30_gram653_run32 : Option (Grid 12) := box27686_30_gram653_run32Rows.map Grid.ofRows
private theorem box27686_30_gram653_run32_eq : (box27686_30_gram653_run0.bind (run row27686Orientation.signs 11 0x529696a5a67592a3a6939573a2735273a95395629652)) = box27686_30_gram653_run32 := by decide +kernel

private theorem box27686_30_gram653_run : box27686_30_gram651_right.bind (run row27686Orientation.signs 43 0x529696a5a67592a3a6939573a2735273a95395629652635295719731962132a097409140961061a592a390a3a27352732173a65363526052403132a0a94050a3a2735273a073914375a1a471a3715371437197417031) = box27686_30_gram653_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x529696a5a67592a3a6939573a2735273a95395629652635295719731962132a097409140961061a592a390a3a27352732173a65363526052403132a0a94050a3a2735273a073914375a1a471a3715371437197417031 box27686_30_gram653_run0_eq (box27686_30_gram653_run32_eq)

def box27686_30_gram653 : Tree 12 := .close 43 0x529696a5a67592a3a6939573a2735273a95395629652635295719731962132a097409140961061a592a390a3a27352732173a65363526052403132a0a94050a3a2735273a073914375a1a471a3715371437197417031
private theorem box27686_30_gram653_checked : box27686_30_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram651_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram653_run (by decide +kernel)

def box27686_30_gram651 : Tree 12 := .split 15 0xa273527332a0a940632090a36052a940b783a273527387a175a1a471a031 1 7 (-92607445989292) box27686_30_gram652 box27686_30_gram653
private theorem box27686_30_gram651_checked : box27686_30_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram650_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram651_run box27686_30_gram651_left_eq box27686_30_gram651_right_eq box27686_30_gram652_checked box27686_30_gram653_checked

private def box27686_30_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram650_right.bind (run row27686Orientation.signs 32 0x926596a392a35273a653a94395436352964264a1a4715471a37163715371437192a042a032a06450a940a620632042a764a561a5a67571a390a350a3a983a2735273a1735073605275a154a173a1a471a371a931a431a031))).map Grid.toRows)
private def box27686_30_gram654_run0 : Option (Grid 12) := box27686_30_gram654_run0Rows.map Grid.ofRows
private theorem box27686_30_gram654_run0_eq : (box27686_30_gram650_right.bind (run row27686Orientation.signs 32 0x926596a392a35273a653a94395436352964264a1a4715471a37163715371437192a042a032a06450a940a620632042a764a561a5a67571a390a350a3a983a2735273a1735073605275a154a173a1a471a371a931a431a031)) = box27686_30_gram654_run0 := by decide +kernel

private def box27686_30_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram654_run0.bind (run row27686Orientation.signs 12 0x926596a392a35273a653a94395436352964264a1a4715471))).map Grid.toRows)
private def box27686_30_gram654_run32 : Option (Grid 12) := box27686_30_gram654_run32Rows.map Grid.ofRows
private theorem box27686_30_gram654_run32_eq : (box27686_30_gram654_run0.bind (run row27686Orientation.signs 12 0x926596a392a35273a653a94395436352964264a1a4715471)) = box27686_30_gram654_run32 := by decide +kernel

private theorem box27686_30_gram654_run : box27686_30_gram650_right.bind (run row27686Orientation.signs 44 0x926596a392a35273a653a94395436352964264a1a4715471a37163715371437192a042a032a06450a940a620632042a764a561a5a67571a390a350a3a983a2735273a1735073605275a154a173a1a471a371a931a431a031) = box27686_30_gram654_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x926596a392a35273a653a94395436352964264a1a4715471a37163715371437192a042a032a06450a940a620632042a764a561a5a67571a390a350a3a983a2735273a1735073605275a154a173a1a471a371a931a431a031 box27686_30_gram654_run0_eq (box27686_30_gram654_run32_eq)

def box27686_30_gram654 : Tree 12 := .close 44 0x926596a392a35273a653a94395436352964264a1a4715471a37163715371437192a042a032a06450a940a620632042a764a561a5a67571a390a350a3a983a2735273a1735073605275a154a173a1a471a371a931a431a031
private theorem box27686_30_gram654_checked : box27686_30_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram650_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram654_run (by decide +kernel)

def box27686_30_gram650 : Tree 12 := .split 11 0x527332a0a27332a0a2733270984080a3a073a3717031 1 10 (149100198838636) box27686_30_gram651 box27686_30_gram654
private theorem box27686_30_gram650_checked : box27686_30_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram648_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram650_run box27686_30_gram650_left_eq box27686_30_gram650_right_eq box27686_30_gram651_checked box27686_30_gram654_checked

def box27686_30_gram648 : Tree 12 := .split 19 0x8493928382738471537198318431a03150314031327087a3914375a1a3715371437173417031 3 7 (-35695119866414) box27686_30_gram649 box27686_30_gram650
private theorem box27686_30_gram648_checked : box27686_30_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram636_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram648_run box27686_30_gram648_left_eq box27686_30_gram648_right_eq box27686_30_gram649_checked box27686_30_gram650_checked

def box27686_30_gram636 : Tree 12 := .split 1 0xa931 1 7 (-101636715934457) box27686_30_gram637 box27686_30_gram648
theorem box27686_30_gram636_checked : box27686_30_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram604_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram636_run box27686_30_gram636_left_eq box27686_30_gram636_right_eq box27686_30_gram637_checked box27686_30_gram648_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
