module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram339_left.bind (run row27686Orientation.signs 6 0x9230a94140319143a4714371))).map Grid.toRows)
private def box27686_13_gram340_run0 : Option (Grid 12) := box27686_13_gram340_run0Rows.map Grid.ofRows
private theorem box27686_13_gram340_run0_eq : (box27686_13_gram339_left.bind (run row27686Orientation.signs 6 0x9230a94140319143a4714371)) = box27686_13_gram340_run0 := by decide +kernel

private theorem box27686_13_gram340_run : box27686_13_gram339_left.bind (run row27686Orientation.signs 6 0x9230a94140319143a4714371) = box27686_13_gram340_run0 :=
  box27686_13_gram340_run0_eq

private def box27686_13_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram340_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram340_left : Option (Grid 12) := box27686_13_gram340_leftRows.map Grid.ofRows
private theorem box27686_13_gram340_left_eq : splitChild? row27686Orientation.signs box27686_13_gram340_run0 0 0 1 10 (136710626180799) false = box27686_13_gram340_left := by decide +kernel

private def box27686_13_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram340_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram340_right : Option (Grid 12) := box27686_13_gram340_rightRows.map Grid.ofRows
private theorem box27686_13_gram340_right_eq : splitChild? row27686Orientation.signs box27686_13_gram340_run0 0 0 1 10 (136710626180799) true = box27686_13_gram340_right := by decide +kernel

private theorem box27686_13_gram341_run : box27686_13_gram340_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram340_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram340_left

private def box27686_13_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram340_left 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram341_left : Option (Grid 12) := box27686_13_gram341_leftRows.map Grid.ofRows
private theorem box27686_13_gram341_left_eq : splitChild? row27686Orientation.signs box27686_13_gram340_left 0 0 3 7 (2716152159483) false = box27686_13_gram341_left := by decide +kernel

private def box27686_13_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram340_left 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram341_right : Option (Grid 12) := box27686_13_gram341_rightRows.map Grid.ofRows
private theorem box27686_13_gram341_right_eq : splitChild? row27686Orientation.signs box27686_13_gram340_left 0 0 3 7 (2716152159483) true = box27686_13_gram341_right := by decide +kernel

private def box27686_13_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram341_left.bind (run row27686Orientation.signs 3 0x914040314371))).map Grid.toRows)
private def box27686_13_gram342_run0 : Option (Grid 12) := box27686_13_gram342_run0Rows.map Grid.ofRows
private theorem box27686_13_gram342_run0_eq : (box27686_13_gram341_left.bind (run row27686Orientation.signs 3 0x914040314371)) = box27686_13_gram342_run0 := by decide +kernel

private theorem box27686_13_gram342_run : box27686_13_gram341_left.bind (run row27686Orientation.signs 3 0x914040314371) = box27686_13_gram342_run0 :=
  box27686_13_gram342_run0_eq

private def box27686_13_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram342_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram342_left : Option (Grid 12) := box27686_13_gram342_leftRows.map Grid.ofRows
private theorem box27686_13_gram342_left_eq : splitChild? row27686Orientation.signs box27686_13_gram342_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram342_left := by decide +kernel

private def box27686_13_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram342_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram342_right : Option (Grid 12) := box27686_13_gram342_rightRows.map Grid.ofRows
private theorem box27686_13_gram342_right_eq : splitChild? row27686Orientation.signs box27686_13_gram342_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram342_right := by decide +kernel

private def box27686_13_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram342_left.bind (run row27686Orientation.signs 14 0x817487a38493a371437173a8a38787939871974087a3a37197417031))).map Grid.toRows)
private def box27686_13_gram343_run0 : Option (Grid 12) := box27686_13_gram343_run0Rows.map Grid.ofRows
private theorem box27686_13_gram343_run0_eq : (box27686_13_gram342_left.bind (run row27686Orientation.signs 14 0x817487a38493a371437173a8a38787939871974087a3a37197417031)) = box27686_13_gram343_run0 := by decide +kernel

private theorem box27686_13_gram343_run : box27686_13_gram342_left.bind (run row27686Orientation.signs 14 0x817487a38493a371437173a8a38787939871974087a3a37197417031) = box27686_13_gram343_run0 :=
  box27686_13_gram343_run0_eq

def box27686_13_gram343 : Tree 12 := .close 14 0x817487a38493a371437173a8a38787939871974087a3a37197417031
private theorem box27686_13_gram343_checked : box27686_13_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram342_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram343_run (by decide +kernel)

private def box27686_13_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram342_right.bind (run row27686Orientation.signs 32 0xb273b753b562b732b3a8b2a852b6b265b573b2738273ba3287a1b7818741b7a8b3a8b2a8b198b265b57382738173ba3287a1b78184718741b398b198b2659873b57352738173b7818471537187419740b398b19875a3b1939083987391738173537180419740b398b794917475a390a387938493a98397839873a27380739871847140313270a9409740843087a380a3a073807375a1a471a371437197417031))).map Grid.toRows)
private def box27686_13_gram344_run0 : Option (Grid 12) := box27686_13_gram344_run0Rows.map Grid.ofRows
private theorem box27686_13_gram344_run0_eq : (box27686_13_gram342_right.bind (run row27686Orientation.signs 32 0xb273b753b562b732b3a8b2a852b6b265b573b2738273ba3287a1b7818741b7a8b3a8b2a8b198b265b57382738173ba3287a1b78184718741b398b198b2659873b57352738173b7818471537187419740b398b19875a3b1939083987391738173537180419740b398b794917475a390a387938493a98397839873a27380739871847140313270a9409740843087a380a3a073807375a1a471a371437197417031)) = box27686_13_gram344_run0 := by decide +kernel

private def box27686_13_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram344_run0.bind (run row27686Orientation.signs 32 0xb273b753b562b732b3a8b2a852b6b265b573b2738273ba3287a1b7818741b7a8b3a8b2a8b198b265b57382738173ba3287a1b78184718741b398b198b2659873b57352738173b7818471537187419740b398b19875a3b1939083987391738173))).map Grid.toRows)
private def box27686_13_gram344_run32 : Option (Grid 12) := box27686_13_gram344_run32Rows.map Grid.ofRows
private theorem box27686_13_gram344_run32_eq : (box27686_13_gram344_run0.bind (run row27686Orientation.signs 32 0xb273b753b562b732b3a8b2a852b6b265b573b2738273ba3287a1b7818741b7a8b3a8b2a8b198b265b57382738173ba3287a1b78184718741b398b198b2659873b57352738173b7818471537187419740b398b19875a3b1939083987391738173)) = box27686_13_gram344_run32 := by decide +kernel

private def box27686_13_gram344_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram344_run32.bind (run row27686Orientation.signs 16 0xb273b753b562b732b3a8b2a852b6b265b573b2738273ba3287a1b7818741b7a8))).map Grid.toRows)
private def box27686_13_gram344_run64 : Option (Grid 12) := box27686_13_gram344_run64Rows.map Grid.ofRows
private theorem box27686_13_gram344_run64_eq : (box27686_13_gram344_run32.bind (run row27686Orientation.signs 16 0xb273b753b562b732b3a8b2a852b6b265b573b2738273ba3287a1b7818741b7a8)) = box27686_13_gram344_run64 := by decide +kernel

private theorem box27686_13_gram344_run : box27686_13_gram342_right.bind (run row27686Orientation.signs 80 0xb273b753b562b732b3a8b2a852b6b265b573b2738273ba3287a1b7818741b7a8b3a8b2a8b198b265b57382738173ba3287a1b78184718741b398b198b2659873b57352738173b7818471537187419740b398b19875a3b1939083987391738173537180419740b398b794917475a390a387938493a98397839873a27380739871847140313270a9409740843087a380a3a073807375a1a471a371437197417031) = box27686_13_gram344_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xb273b753b562b732b3a8b2a852b6b265b573b2738273ba3287a1b7818741b7a8b3a8b2a8b198b265b57382738173ba3287a1b78184718741b398b198b2659873b57352738173b7818471537187419740b398b19875a3b1939083987391738173537180419740b398b794917475a390a387938493a98397839873a27380739871847140313270a9409740843087a380a3a073807375a1a471a371437197417031 box27686_13_gram344_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xb273b753b562b732b3a8b2a852b6b265b573b2738273ba3287a1b7818741b7a8b3a8b2a8b198b265b57382738173ba3287a1b78184718741b398b198b2659873b57352738173b7818471537187419740b398b19875a3b1939083987391738173 box27686_13_gram344_run32_eq (box27686_13_gram344_run64_eq))

def box27686_13_gram344 : Tree 12 := .close 80 0xb273b753b562b732b3a8b2a852b6b265b573b2738273ba3287a1b7818741b7a8b3a8b2a8b198b265b57382738173ba3287a1b78184718741b398b198b2659873b57352738173b7818471537187419740b398b19875a3b1939083987391738173537180419740b398b794917475a390a387938493a98397839873a27380739871847140313270a9409740843087a380a3a073807375a1a471a371437197417031
private theorem box27686_13_gram344_checked : box27686_13_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram342_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram344_run (by decide +kernel)

def box27686_13_gram342 : Tree 12 := .split 3 0x914040314371 1 7 (-101878972027680) box27686_13_gram343 box27686_13_gram344
private theorem box27686_13_gram342_checked : box27686_13_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram341_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram342_run box27686_13_gram342_left_eq box27686_13_gram342_right_eq box27686_13_gram343_checked box27686_13_gram344_checked

private theorem box27686_13_gram345_run : box27686_13_gram341_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram341_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram341_right

private def box27686_13_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram341_right 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram345_left : Option (Grid 12) := box27686_13_gram345_leftRows.map Grid.ofRows
private theorem box27686_13_gram345_left_eq : splitChild? row27686Orientation.signs box27686_13_gram341_right 0 0 1 7 (-101878972027680) false = box27686_13_gram345_left := by decide +kernel

private def box27686_13_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram341_right 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram345_right : Option (Grid 12) := box27686_13_gram345_rightRows.map Grid.ofRows
private theorem box27686_13_gram345_right_eq : splitChild? row27686Orientation.signs box27686_13_gram341_right 0 0 1 7 (-101878972027680) true = box27686_13_gram345_right := by decide +kernel

private def box27686_13_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram345_left.bind (run row27686Orientation.signs 17 0x40a880a4a0948493a9839873a073807398714031974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_13_gram346_run0 : Option (Grid 12) := box27686_13_gram346_run0Rows.map Grid.ofRows
private theorem box27686_13_gram346_run0_eq : (box27686_13_gram345_left.bind (run row27686Orientation.signs 17 0x40a880a4a0948493a9839873a073807398714031974087a3a471a371437197417031)) = box27686_13_gram346_run0 := by decide +kernel

private theorem box27686_13_gram346_run : box27686_13_gram345_left.bind (run row27686Orientation.signs 17 0x40a880a4a0948493a9839873a073807398714031974087a3a471a371437197417031) = box27686_13_gram346_run0 :=
  box27686_13_gram346_run0_eq

def box27686_13_gram346 : Tree 12 := .close 17 0x40a880a4a0948493a9839873a073807398714031974087a3a471a371437197417031
private theorem box27686_13_gram346_checked : box27686_13_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram345_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram346_run (by decide +kernel)

private def box27686_13_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram345_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b7a8b398b198b265917497839873b573817387a1ba81b781847187419740b19887a3b193817390738471a341a490a940b398b794917487938493a98397839873974098105273a07380735371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_13_gram347_run0 : Option (Grid 12) := box27686_13_gram347_run0Rows.map Grid.ofRows
private theorem box27686_13_gram347_run0_eq : (box27686_13_gram345_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b7a8b398b198b265917497839873b573817387a1ba81b781847187419740b19887a3b193817390738471a341a490a940b398b794917487938493a98397839873974098105273a07380735371a34197314031327087a3914375a1a471a37143717031)) = box27686_13_gram347_run0 := by decide +kernel

private def box27686_13_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram347_run0.bind (run row27686Orientation.signs 23 0x52b6b573b273b732b7818741b7a8b398b198b265917497839873b573817387a1ba81b781847187419740b19887a3))).map Grid.toRows)
private def box27686_13_gram347_run32 : Option (Grid 12) := box27686_13_gram347_run32Rows.map Grid.ofRows
private theorem box27686_13_gram347_run32_eq : (box27686_13_gram347_run0.bind (run row27686Orientation.signs 23 0x52b6b573b273b732b7818741b7a8b398b198b265917497839873b573817387a1ba81b781847187419740b19887a3)) = box27686_13_gram347_run32 := by decide +kernel

private theorem box27686_13_gram347_run : box27686_13_gram345_right.bind (run row27686Orientation.signs 55 0x52b6b573b273b732b7818741b7a8b398b198b265917497839873b573817387a1ba81b781847187419740b19887a3b193817390738471a341a490a940b398b794917487938493a98397839873974098105273a07380735371a34197314031327087a3914375a1a471a37143717031) = box27686_13_gram347_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b6b573b273b732b7818741b7a8b398b198b265917497839873b573817387a1ba81b781847187419740b19887a3b193817390738471a341a490a940b398b794917487938493a98397839873974098105273a07380735371a34197314031327087a3914375a1a471a37143717031 box27686_13_gram347_run0_eq (box27686_13_gram347_run32_eq)

def box27686_13_gram347 : Tree 12 := .close 55 0x52b6b573b273b732b7818741b7a8b398b198b265917497839873b573817387a1ba81b781847187419740b19887a3b193817390738471a341a490a940b398b794917487938493a98397839873974098105273a07380735371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_13_gram347_checked : box27686_13_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram345_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram347_run (by decide +kernel)

def box27686_13_gram345 : Tree 12 := .split 0 0x0 1 7 (-101878972027680) box27686_13_gram346 box27686_13_gram347
private theorem box27686_13_gram345_checked : box27686_13_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram341_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram345_run box27686_13_gram345_left_eq box27686_13_gram345_right_eq box27686_13_gram346_checked box27686_13_gram347_checked

def box27686_13_gram341 : Tree 12 := .split 0 0x0 3 7 (2716152159483) box27686_13_gram342 box27686_13_gram345
private theorem box27686_13_gram341_checked : box27686_13_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram340_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram341_run box27686_13_gram341_left_eq box27686_13_gram341_right_eq box27686_13_gram342_checked box27686_13_gram345_checked

private theorem box27686_13_gram348_run : box27686_13_gram340_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram340_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram340_right

private def box27686_13_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram340_right 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram348_left : Option (Grid 12) := box27686_13_gram348_leftRows.map Grid.ofRows
private theorem box27686_13_gram348_left_eq : splitChild? row27686Orientation.signs box27686_13_gram340_right 0 0 3 7 (2716152159483) false = box27686_13_gram348_left := by decide +kernel

private def box27686_13_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram340_right 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram348_right : Option (Grid 12) := box27686_13_gram348_rightRows.map Grid.ofRows
private theorem box27686_13_gram348_right_eq : splitChild? row27686Orientation.signs box27686_13_gram340_right 0 0 3 7 (2716152159483) true = box27686_13_gram348_right := by decide +kernel

private def box27686_13_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram348_left.bind (run row27686Orientation.signs 1 0x5073))).map Grid.toRows)
private def box27686_13_gram349_run0 : Option (Grid 12) := box27686_13_gram349_run0Rows.map Grid.ofRows
private theorem box27686_13_gram349_run0_eq : (box27686_13_gram348_left.bind (run row27686Orientation.signs 1 0x5073)) = box27686_13_gram349_run0 := by decide +kernel

private theorem box27686_13_gram349_run : box27686_13_gram348_left.bind (run row27686Orientation.signs 1 0x5073) = box27686_13_gram349_run0 :=
  box27686_13_gram349_run0_eq

private def box27686_13_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram349_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram349_left : Option (Grid 12) := box27686_13_gram349_leftRows.map Grid.ofRows
private theorem box27686_13_gram349_left_eq : splitChild? row27686Orientation.signs box27686_13_gram349_run0 0 0 1 10 (148321177565173) false = box27686_13_gram349_left := by decide +kernel

private def box27686_13_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram349_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram349_right : Option (Grid 12) := box27686_13_gram349_rightRows.map Grid.ofRows
private theorem box27686_13_gram349_right_eq : splitChild? row27686Orientation.signs box27686_13_gram349_run0 0 0 1 10 (148321177565173) true = box27686_13_gram349_right := by decide +kernel

private def box27686_13_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram349_left.bind (run row27686Orientation.signs 4 0xa940a041a471a051))).map Grid.toRows)
private def box27686_13_gram350_run0 : Option (Grid 12) := box27686_13_gram350_run0Rows.map Grid.ofRows
private theorem box27686_13_gram350_run0_eq : (box27686_13_gram349_left.bind (run row27686Orientation.signs 4 0xa940a041a471a051)) = box27686_13_gram350_run0 := by decide +kernel

private theorem box27686_13_gram350_run : box27686_13_gram349_left.bind (run row27686Orientation.signs 4 0xa940a041a471a051) = box27686_13_gram350_run0 :=
  box27686_13_gram350_run0_eq

private def box27686_13_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram350_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram350_left : Option (Grid 12) := box27686_13_gram350_leftRows.map Grid.ofRows
private theorem box27686_13_gram350_left_eq : splitChild? row27686Orientation.signs box27686_13_gram350_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram350_left := by decide +kernel

private def box27686_13_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram350_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram350_right : Option (Grid 12) := box27686_13_gram350_rightRows.map Grid.ofRows
private theorem box27686_13_gram350_right_eq : splitChild? row27686Orientation.signs box27686_13_gram350_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram350_right := by decide +kernel

private def box27686_13_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram350_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a940984087938493a2735273907380739871a04140313270974097a387a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_13_gram351_run0 : Option (Grid 12) := box27686_13_gram351_run0Rows.map Grid.ofRows
private theorem box27686_13_gram351_run0_eq : (box27686_13_gram350_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a940984087938493a2735273907380739871a04140313270974097a387a3914375a1a471a37143717031)) = box27686_13_gram351_run0 := by decide +kernel

private theorem box27686_13_gram351_run : box27686_13_gram350_left.bind (run row27686Orientation.signs 31 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a940984087938493a2735273907380739871a04140313270974097a387a3914375a1a471a37143717031) = box27686_13_gram351_run0 :=
  box27686_13_gram351_run0_eq

def box27686_13_gram351 : Tree 12 := .close 31 0x52b6b2a3b573b3a9b398b79497a3a983b7839873a940984087938493a2735273907380739871a04140313270974097a387a3914375a1a471a37143717031
private theorem box27686_13_gram351_checked : box27686_13_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram350_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram351_run (by decide +kernel)

private def box27686_13_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram350_right.bind (run row27686Orientation.signs 32 0x76a3a69376939673769263727691967196b87692862186b996b861a59671a621862186b961a59671a62161a576929671a62161a5a62161a5a62161a58273a6537653635292a0a9409140632097a392a390a38793a983987391736052a05150319840974097a387a390a38493a983a273527321738073507384715371a341a04140313270a94084a798a387a387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_13_gram352_run0 : Option (Grid 12) := box27686_13_gram352_run0Rows.map Grid.ofRows
private theorem box27686_13_gram352_run0_eq : (box27686_13_gram350_right.bind (run row27686Orientation.signs 32 0x76a3a69376939673769263727691967196b87692862186b996b861a59671a621862186b961a59671a62161a576929671a62161a5a62161a5a62161a58273a6537653635292a0a9409140632097a392a390a38793a983987391736052a05150319840974097a387a390a38493a983a273527321738073507384715371a341a04140313270a94084a798a387a387a175a1a471a371637143717031)) = box27686_13_gram352_run0 := by decide +kernel

private def box27686_13_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram352_run0.bind (run row27686Orientation.signs 32 0x76a3a69376939673769263727691967196b87692862186b996b861a59671a621862186b961a59671a62161a576929671a62161a5a62161a5a62161a58273a6537653635292a0a9409140632097a392a390a38793a98398739173))).map Grid.toRows)
private def box27686_13_gram352_run32 : Option (Grid 12) := box27686_13_gram352_run32Rows.map Grid.ofRows
private theorem box27686_13_gram352_run32_eq : (box27686_13_gram352_run0.bind (run row27686Orientation.signs 32 0x76a3a69376939673769263727691967196b87692862186b996b861a59671a621862186b961a59671a62161a576929671a62161a5a62161a5a62161a58273a6537653635292a0a9409140632097a392a390a38793a98398739173)) = box27686_13_gram352_run32 := by decide +kernel

private def box27686_13_gram352_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram352_run32.bind (run row27686Orientation.signs 13 0x76a3a69376939673769263727691967196b87692862186b996b8))).map Grid.toRows)
private def box27686_13_gram352_run64 : Option (Grid 12) := box27686_13_gram352_run64Rows.map Grid.ofRows
private theorem box27686_13_gram352_run64_eq : (box27686_13_gram352_run32.bind (run row27686Orientation.signs 13 0x76a3a69376939673769263727691967196b87692862186b996b8)) = box27686_13_gram352_run64 := by decide +kernel

private theorem box27686_13_gram352_run : box27686_13_gram350_right.bind (run row27686Orientation.signs 77 0x76a3a69376939673769263727691967196b87692862186b996b861a59671a621862186b961a59671a62161a576929671a62161a5a62161a5a62161a58273a6537653635292a0a9409140632097a392a390a38793a983987391736052a05150319840974097a387a390a38493a983a273527321738073507384715371a341a04140313270a94084a798a387a387a175a1a471a371637143717031) = box27686_13_gram352_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x76a3a69376939673769263727691967196b87692862186b996b861a59671a621862186b961a59671a62161a576929671a62161a5a62161a5a62161a58273a6537653635292a0a9409140632097a392a390a38793a983987391736052a05150319840974097a387a390a38493a983a273527321738073507384715371a341a04140313270a94084a798a387a387a175a1a471a371637143717031 box27686_13_gram352_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x76a3a69376939673769263727691967196b87692862186b996b861a59671a621862186b961a59671a62161a576929671a62161a5a62161a5a62161a58273a6537653635292a0a9409140632097a392a390a38793a98398739173 box27686_13_gram352_run32_eq (box27686_13_gram352_run64_eq))

def box27686_13_gram352 : Tree 12 := .close 77 0x76a3a69376939673769263727691967196b87692862186b996b861a59671a621862186b961a59671a62161a576929671a62161a5a62161a5a62161a58273a6537653635292a0a9409140632097a392a390a38793a983987391736052a05150319840974097a387a390a38493a983a273527321738073507384715371a341a04140313270a94084a798a387a387a175a1a471a371637143717031
private theorem box27686_13_gram352_checked : box27686_13_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram350_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram352_run (by decide +kernel)

def box27686_13_gram350 : Tree 12 := .split 4 0xa940a041a471a051 1 7 (-101878972027680) box27686_13_gram351 box27686_13_gram352
private theorem box27686_13_gram350_checked : box27686_13_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram349_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram350_run box27686_13_gram350_left_eq box27686_13_gram350_right_eq box27686_13_gram351_checked box27686_13_gram352_checked

private def box27686_13_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram349_right.bind (run row27686Orientation.signs 16 0x84938471a94098a387a3a341a041a94084a787a380a387a1a471a051a341a041))).map Grid.toRows)
private def box27686_13_gram353_run0 : Option (Grid 12) := box27686_13_gram353_run0Rows.map Grid.ofRows
private theorem box27686_13_gram353_run0_eq : (box27686_13_gram349_right.bind (run row27686Orientation.signs 16 0x84938471a94098a387a3a341a041a94084a787a380a387a1a471a051a341a041)) = box27686_13_gram353_run0 := by decide +kernel

private theorem box27686_13_gram353_run : box27686_13_gram349_right.bind (run row27686Orientation.signs 16 0x84938471a94098a387a3a341a041a94084a787a380a387a1a471a051a341a041) = box27686_13_gram353_run0 :=
  box27686_13_gram353_run0_eq

private def box27686_13_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram353_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram353_left : Option (Grid 12) := box27686_13_gram353_leftRows.map Grid.ofRows
private theorem box27686_13_gram353_left_eq : splitChild? row27686Orientation.signs box27686_13_gram353_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram353_left := by decide +kernel

private def box27686_13_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram353_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram353_right : Option (Grid 12) := box27686_13_gram353_rightRows.map Grid.ofRows
private theorem box27686_13_gram353_right_eq : splitChild? row27686Orientation.signs box27686_13_gram353_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram353_right := by decide +kernel

private def box27686_13_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram353_left.bind (run row27686Orientation.signs 10 0x403198409740807375a18471a371437197417031))).map Grid.toRows)
private def box27686_13_gram354_run0 : Option (Grid 12) := box27686_13_gram354_run0Rows.map Grid.ofRows
private theorem box27686_13_gram354_run0_eq : (box27686_13_gram353_left.bind (run row27686Orientation.signs 10 0x403198409740807375a18471a371437197417031)) = box27686_13_gram354_run0 := by decide +kernel

private theorem box27686_13_gram354_run : box27686_13_gram353_left.bind (run row27686Orientation.signs 10 0x403198409740807375a18471a371437197417031) = box27686_13_gram354_run0 :=
  box27686_13_gram354_run0_eq

private def box27686_13_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram354_run0 0 0 3 7 (-3273782614857) false).map Grid.toRows)
private def box27686_13_gram354_left : Option (Grid 12) := box27686_13_gram354_leftRows.map Grid.ofRows
private theorem box27686_13_gram354_left_eq : splitChild? row27686Orientation.signs box27686_13_gram354_run0 0 0 3 7 (-3273782614857) false = box27686_13_gram354_left := by decide +kernel

private def box27686_13_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram354_run0 0 0 3 7 (-3273782614857) true).map Grid.toRows)
private def box27686_13_gram354_right : Option (Grid 12) := box27686_13_gram354_rightRows.map Grid.ofRows
private theorem box27686_13_gram354_right_eq : splitChild? row27686Orientation.signs box27686_13_gram354_run0 0 0 3 7 (-3273782614857) true = box27686_13_gram354_right := by decide +kernel

private def box27686_13_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram354_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b573b398b794b78397839873a27352733270974087a38793a3717031))).map Grid.toRows)
private def box27686_13_gram355_run0 : Option (Grid 12) := box27686_13_gram355_run0Rows.map Grid.ofRows
private theorem box27686_13_gram355_run0_eq : (box27686_13_gram354_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b573b398b794b78397839873a27352733270974087a38793a3717031)) = box27686_13_gram355_run0 := by decide +kernel

private theorem box27686_13_gram355_run : box27686_13_gram354_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b573b398b794b78397839873a27352733270974087a38793a3717031) = box27686_13_gram355_run0 :=
  box27686_13_gram355_run0_eq

def box27686_13_gram355 : Tree 12 := .close 16 0x52b6b2a3b573b398b794b78397839873a27352733270974087a38793a3717031
private theorem box27686_13_gram355_checked : box27686_13_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram354_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram355_run (by decide +kernel)

private def box27686_13_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram354_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573ba81b781b398b198b794b19397839873a273527391738173327097409140b39887a387939873907353717031))).map Grid.toRows)
private def box27686_13_gram356_run0 : Option (Grid 12) := box27686_13_gram356_run0Rows.map Grid.ofRows
private theorem box27686_13_gram356_run0_eq : (box27686_13_gram354_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573ba81b781b398b198b794b19397839873a273527391738173327097409140b39887a387939873907353717031)) = box27686_13_gram356_run0 := by decide +kernel

private theorem box27686_13_gram356_run : box27686_13_gram354_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573ba81b781b398b198b794b19397839873a273527391738173327097409140b39887a387939873907353717031) = box27686_13_gram356_run0 :=
  box27686_13_gram356_run0_eq

def box27686_13_gram356 : Tree 12 := .close 25 0x52b6b2a3b573ba81b781b398b198b794b19397839873a273527391738173327097409140b39887a387939873907353717031
private theorem box27686_13_gram356_checked : box27686_13_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram354_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram356_run (by decide +kernel)

def box27686_13_gram354 : Tree 12 := .split 10 0x403198409740807375a18471a371437197417031 3 7 (-3273782614857) box27686_13_gram355 box27686_13_gram356
private theorem box27686_13_gram354_checked : box27686_13_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram353_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram354_run box27686_13_gram354_left_eq box27686_13_gram354_right_eq box27686_13_gram355_checked box27686_13_gram356_checked

private def box27686_13_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram353_right.bind (run row27686Orientation.signs 32 0x76a3a693769396836372769186b996b89681862186b996b861a59671a621862186b961a59873827376a29671a621914061a58793917376a2a621a940974061a5a65363526320a67590a39783527360525371a051503187a375a3a273527321735371a34140313270984097a38493a9838073507375a1a4718471a3716371437170319840))).map Grid.toRows)
private def box27686_13_gram357_run0 : Option (Grid 12) := box27686_13_gram357_run0Rows.map Grid.ofRows
private theorem box27686_13_gram357_run0_eq : (box27686_13_gram353_right.bind (run row27686Orientation.signs 32 0x76a3a693769396836372769186b996b89681862186b996b861a59671a621862186b961a59873827376a29671a621914061a58793917376a2a621a940974061a5a65363526320a67590a39783527360525371a051503187a375a3a273527321735371a34140313270984097a38493a9838073507375a1a4718471a3716371437170319840)) = box27686_13_gram357_run0 := by decide +kernel

private def box27686_13_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram357_run0.bind (run row27686Orientation.signs 32 0x76a3a693769396836372769186b996b89681862186b996b861a59671a621862186b961a59873827376a29671a621914061a58793917376a2a621a940974061a5a6536352))).map Grid.toRows)
private def box27686_13_gram357_run32 : Option (Grid 12) := box27686_13_gram357_run32Rows.map Grid.ofRows
private theorem box27686_13_gram357_run32_eq : (box27686_13_gram357_run0.bind (run row27686Orientation.signs 32 0x76a3a693769396836372769186b996b89681862186b996b861a59671a621862186b961a59873827376a29671a621914061a58793917376a2a621a940974061a5a6536352)) = box27686_13_gram357_run32 := by decide +kernel

private def box27686_13_gram357_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram357_run32.bind (run row27686Orientation.signs 2 0x76a3a693))).map Grid.toRows)
private def box27686_13_gram357_run64 : Option (Grid 12) := box27686_13_gram357_run64Rows.map Grid.ofRows
private theorem box27686_13_gram357_run64_eq : (box27686_13_gram357_run32.bind (run row27686Orientation.signs 2 0x76a3a693)) = box27686_13_gram357_run64 := by decide +kernel

private theorem box27686_13_gram357_run : box27686_13_gram353_right.bind (run row27686Orientation.signs 66 0x76a3a693769396836372769186b996b89681862186b996b861a59671a621862186b961a59873827376a29671a621914061a58793917376a2a621a940974061a5a65363526320a67590a39783527360525371a051503187a375a3a273527321735371a34140313270984097a38493a9838073507375a1a4718471a3716371437170319840) = box27686_13_gram357_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x76a3a693769396836372769186b996b89681862186b996b861a59671a621862186b961a59873827376a29671a621914061a58793917376a2a621a940974061a5a65363526320a67590a39783527360525371a051503187a375a3a273527321735371a34140313270984097a38493a9838073507375a1a4718471a3716371437170319840 box27686_13_gram357_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x76a3a693769396836372769186b996b89681862186b996b861a59671a621862186b961a59873827376a29671a621914061a58793917376a2a621a940974061a5a6536352 box27686_13_gram357_run32_eq (box27686_13_gram357_run64_eq))

def box27686_13_gram357 : Tree 12 := .close 66 0x76a3a693769396836372769186b996b89681862186b996b861a59671a621862186b961a59873827376a29671a621914061a58793917376a2a621a940974061a5a65363526320a67590a39783527360525371a051503187a375a3a273527321735371a34140313270984097a38493a9838073507375a1a4718471a3716371437170319840
private theorem box27686_13_gram357_checked : box27686_13_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram353_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram357_run (by decide +kernel)

def box27686_13_gram353 : Tree 12 := .split 16 0x84938471a94098a387a3a341a041a94084a787a380a387a1a471a051a341a041 1 7 (-101878972027680) box27686_13_gram354 box27686_13_gram357
private theorem box27686_13_gram353_checked : box27686_13_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram349_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram353_run box27686_13_gram353_left_eq box27686_13_gram353_right_eq box27686_13_gram354_checked box27686_13_gram357_checked

def box27686_13_gram349 : Tree 12 := .split 1 0x5073 1 10 (148321177565173) box27686_13_gram350 box27686_13_gram353
private theorem box27686_13_gram349_checked : box27686_13_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram348_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram349_run box27686_13_gram349_left_eq box27686_13_gram349_right_eq box27686_13_gram350_checked box27686_13_gram353_checked

private def box27686_13_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram348_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_13_gram358_run0 : Option (Grid 12) := box27686_13_gram358_run0Rows.map Grid.ofRows
private theorem box27686_13_gram358_run0_eq : (box27686_13_gram348_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_13_gram358_run0 := by decide +kernel

private theorem box27686_13_gram358_run : box27686_13_gram348_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_13_gram358_run0 :=
  box27686_13_gram358_run0_eq

private def box27686_13_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram358_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram358_left : Option (Grid 12) := box27686_13_gram358_leftRows.map Grid.ofRows
private theorem box27686_13_gram358_left_eq : splitChild? row27686Orientation.signs box27686_13_gram358_run0 0 0 1 10 (148321177565173) false = box27686_13_gram358_left := by decide +kernel

private def box27686_13_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram358_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram358_right : Option (Grid 12) := box27686_13_gram358_rightRows.map Grid.ofRows
private theorem box27686_13_gram358_right_eq : splitChild? row27686Orientation.signs box27686_13_gram358_run0 0 0 1 10 (148321177565173) true = box27686_13_gram358_right := by decide +kernel

private def box27686_13_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram358_left.bind (run row27686Orientation.signs 6 0xa940a051a341507375a1a471))).map Grid.toRows)
private def box27686_13_gram359_run0 : Option (Grid 12) := box27686_13_gram359_run0Rows.map Grid.ofRows
private theorem box27686_13_gram359_run0_eq : (box27686_13_gram358_left.bind (run row27686Orientation.signs 6 0xa940a051a341507375a1a471)) = box27686_13_gram359_run0 := by decide +kernel

private theorem box27686_13_gram359_run : box27686_13_gram358_left.bind (run row27686Orientation.signs 6 0xa940a051a341507375a1a471) = box27686_13_gram359_run0 :=
  box27686_13_gram359_run0_eq

private def box27686_13_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram359_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram359_left : Option (Grid 12) := box27686_13_gram359_leftRows.map Grid.ofRows
private theorem box27686_13_gram359_left_eq : splitChild? row27686Orientation.signs box27686_13_gram359_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram359_left := by decide +kernel

private def box27686_13_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram359_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram359_right : Option (Grid 12) := box27686_13_gram359_rightRows.map Grid.ofRows
private theorem box27686_13_gram359_right_eq : splitChild? row27686Orientation.signs box27686_13_gram359_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram359_right := by decide +kernel

private def box27686_13_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram359_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a273b792a34192a0a490a9409740b3a9b398b79492a390a3a98397839873a27352739871a051a341503140313270a940974087a39173a073914375a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_13_gram360_run0 : Option (Grid 12) := box27686_13_gram360_run0Rows.map Grid.ofRows
private theorem box27686_13_gram360_run0_eq : (box27686_13_gram359_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a273b792a34192a0a490a9409740b3a9b398b79492a390a3a98397839873a27352739871a051a341503140313270a940974087a39173a073914375a1a471a3715371437197417031)) = box27686_13_gram360_run0 := by decide +kernel

private def box27686_13_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram360_run0.bind (run row27686Orientation.signs 8 0x52b6b2a3ba83b573a273b792a34192a0))).map Grid.toRows)
private def box27686_13_gram360_run32 : Option (Grid 12) := box27686_13_gram360_run32Rows.map Grid.ofRows
private theorem box27686_13_gram360_run32_eq : (box27686_13_gram360_run0.bind (run row27686Orientation.signs 8 0x52b6b2a3ba83b573a273b792a34192a0)) = box27686_13_gram360_run32 := by decide +kernel

private theorem box27686_13_gram360_run : box27686_13_gram359_left.bind (run row27686Orientation.signs 40 0x52b6b2a3ba83b573a273b792a34192a0a490a9409740b3a9b398b79492a390a3a98397839873a27352739871a051a341503140313270a940974087a39173a073914375a1a471a3715371437197417031) = box27686_13_gram360_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b2a3ba83b573a273b792a34192a0a490a9409740b3a9b398b79492a390a3a98397839873a27352739871a051a341503140313270a940974087a39173a073914375a1a471a3715371437197417031 box27686_13_gram360_run0_eq (box27686_13_gram360_run32_eq)

def box27686_13_gram360 : Tree 12 := .close 40 0x52b6b2a3ba83b573a273b792a34192a0a490a9409740b3a9b398b79492a390a3a98397839873a27352739871a051a341503140313270a940974087a39173a073914375a1a471a3715371437197417031
private theorem box27686_13_gram360_checked : box27686_13_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram359_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram360_run (by decide +kernel)

private def box27686_13_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram359_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b2a8b265b573b792ba32b7a8b265b573b792ba32b265b5738273b398b78398739740b398b79497a392a390a38793a983987392a0a9409840974097a387a38493a2735273a073807384715371a3414031327084a798a387a387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_13_gram361_run0 : Option (Grid 12) := box27686_13_gram361_run0Rows.map Grid.ofRows
private theorem box27686_13_gram361_run0_eq : (box27686_13_gram359_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b2a8b265b573b792ba32b7a8b265b573b792ba32b265b5738273b398b78398739740b398b79497a392a390a38793a983987392a0a9409840974097a387a38493a2735273a073807384715371a3414031327084a798a387a387a175a1a471a37143717031)) = box27686_13_gram361_run0 := by decide +kernel

private def box27686_13_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram361_run0.bind (run row27686Orientation.signs 21 0x52b6b573b732b2a8b265b573b792ba32b7a8b265b573b792ba32b265b5738273b398b78398739740b398))).map Grid.toRows)
private def box27686_13_gram361_run32 : Option (Grid 12) := box27686_13_gram361_run32Rows.map Grid.ofRows
private theorem box27686_13_gram361_run32_eq : (box27686_13_gram361_run0.bind (run row27686Orientation.signs 21 0x52b6b573b732b2a8b265b573b792ba32b7a8b265b573b792ba32b265b5738273b398b78398739740b398)) = box27686_13_gram361_run32 := by decide +kernel

private theorem box27686_13_gram361_run : box27686_13_gram359_right.bind (run row27686Orientation.signs 53 0x52b6b573b732b2a8b265b573b792ba32b7a8b265b573b792ba32b265b5738273b398b78398739740b398b79497a392a390a38793a983987392a0a9409840974097a387a38493a2735273a073807384715371a3414031327084a798a387a387a175a1a471a37143717031) = box27686_13_gram361_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b573b732b2a8b265b573b792ba32b7a8b265b573b792ba32b265b5738273b398b78398739740b398b79497a392a390a38793a983987392a0a9409840974097a387a38493a2735273a073807384715371a3414031327084a798a387a387a175a1a471a37143717031 box27686_13_gram361_run0_eq (box27686_13_gram361_run32_eq)

def box27686_13_gram361 : Tree 12 := .close 53 0x52b6b573b732b2a8b265b573b792ba32b7a8b265b573b792ba32b265b5738273b398b78398739740b398b79497a392a390a38793a983987392a0a9409840974097a387a38493a2735273a073807384715371a3414031327084a798a387a387a175a1a471a37143717031
private theorem box27686_13_gram361_checked : box27686_13_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram359_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram361_run (by decide +kernel)

def box27686_13_gram359 : Tree 12 := .split 6 0xa940a051a341507375a1a471 1 7 (-101878972027680) box27686_13_gram360 box27686_13_gram361
private theorem box27686_13_gram359_checked : box27686_13_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram358_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram359_run box27686_13_gram359_left_eq box27686_13_gram359_right_eq box27686_13_gram360_checked box27686_13_gram361_checked

private def box27686_13_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram358_right.bind (run row27686Orientation.signs 8 0x84a798a387a3a341a94087a1a471a041))).map Grid.toRows)
private def box27686_13_gram362_run0 : Option (Grid 12) := box27686_13_gram362_run0Rows.map Grid.ofRows
private theorem box27686_13_gram362_run0_eq : (box27686_13_gram358_right.bind (run row27686Orientation.signs 8 0x84a798a387a3a341a94087a1a471a041)) = box27686_13_gram362_run0 := by decide +kernel

private theorem box27686_13_gram362_run : box27686_13_gram358_right.bind (run row27686Orientation.signs 8 0x84a798a387a3a341a94087a1a471a041) = box27686_13_gram362_run0 :=
  box27686_13_gram362_run0_eq

private def box27686_13_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram362_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram362_left : Option (Grid 12) := box27686_13_gram362_leftRows.map Grid.ofRows
private theorem box27686_13_gram362_left_eq : splitChild? row27686Orientation.signs box27686_13_gram362_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram362_left := by decide +kernel

private def box27686_13_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram362_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram362_right : Option (Grid 12) := box27686_13_gram362_rightRows.map Grid.ofRows
private theorem box27686_13_gram362_right_eq : splitChild? row27686Orientation.signs box27686_13_gram362_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram362_right := by decide +kernel

private def box27686_13_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram362_left.bind (run row27686Orientation.signs 20 0x9740b39887a387939873a051a34140319840974061a584938073507375a1a4718471437197417031))).map Grid.toRows)
private def box27686_13_gram363_run0 : Option (Grid 12) := box27686_13_gram363_run0Rows.map Grid.ofRows
private theorem box27686_13_gram363_run0_eq : (box27686_13_gram362_left.bind (run row27686Orientation.signs 20 0x9740b39887a387939873a051a34140319840974061a584938073507375a1a4718471437197417031)) = box27686_13_gram363_run0 := by decide +kernel

private theorem box27686_13_gram363_run : box27686_13_gram362_left.bind (run row27686Orientation.signs 20 0x9740b39887a387939873a051a34140319840974061a584938073507375a1a4718471437197417031) = box27686_13_gram363_run0 :=
  box27686_13_gram363_run0_eq

private def box27686_13_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram363_run0 0 0 3 7 (8706086933823) false).map Grid.toRows)
private def box27686_13_gram363_left : Option (Grid 12) := box27686_13_gram363_leftRows.map Grid.ofRows
private theorem box27686_13_gram363_left_eq : splitChild? row27686Orientation.signs box27686_13_gram363_run0 0 0 3 7 (8706086933823) false = box27686_13_gram363_left := by decide +kernel

private def box27686_13_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram363_run0 0 0 3 7 (8706086933823) true).map Grid.toRows)
private def box27686_13_gram363_right : Option (Grid 12) := box27686_13_gram363_rightRows.map Grid.ofRows
private theorem box27686_13_gram363_right_eq : splitChild? row27686Orientation.signs box27686_13_gram363_run0 0 0 3 7 (8706086933823) true = box27686_13_gram363_right := by decide +kernel

private def box27686_13_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram363_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573b398b794b78397839873a2735273a3413270974087a3879343717031))).map Grid.toRows)
private def box27686_13_gram364_run0 : Option (Grid 12) := box27686_13_gram364_run0Rows.map Grid.ofRows
private theorem box27686_13_gram364_run0_eq : (box27686_13_gram363_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573b398b794b78397839873a2735273a3413270974087a3879343717031)) = box27686_13_gram364_run0 := by decide +kernel

private theorem box27686_13_gram364_run : box27686_13_gram363_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573b398b794b78397839873a2735273a3413270974087a3879343717031) = box27686_13_gram364_run0 :=
  box27686_13_gram364_run0_eq

def box27686_13_gram364 : Tree 12 := .close 17 0x52b6b2a3b573b398b794b78397839873a2735273a3413270974087a3879343717031
private theorem box27686_13_gram364_checked : box27686_13_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram363_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram364_run (by decide +kernel)

private def box27686_13_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram363_right.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b375b26587a3b193a983b7839873b573a273527391738173a341a6213270a9409740b398b794b18487a387938493b78397839873a2732173a0739073a3715371437170313270))).map Grid.toRows)
private def box27686_13_gram365_run0 : Option (Grid 12) := box27686_13_gram365_run0Rows.map Grid.ofRows
private theorem box27686_13_gram365_run0_eq : (box27686_13_gram363_right.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b375b26587a3b193a983b7839873b573a273527391738173a341a6213270a9409740b398b794b18487a387938493b78397839873a2732173a0739073a3715371437170313270)) = box27686_13_gram365_run0 := by decide +kernel

private def box27686_13_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram365_run0.bind (run row27686Orientation.signs 18 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b375b26587a3))).map Grid.toRows)
private def box27686_13_gram365_run32 : Option (Grid 12) := box27686_13_gram365_run32Rows.map Grid.ofRows
private theorem box27686_13_gram365_run32_eq : (box27686_13_gram365_run0.bind (run row27686Orientation.signs 18 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b375b26587a3)) = box27686_13_gram365_run32 := by decide +kernel

private theorem box27686_13_gram365_run : box27686_13_gram363_right.bind (run row27686Orientation.signs 50 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b375b26587a3b193a983b7839873b573a273527391738173a341a6213270a9409740b398b794b18487a387938493b78397839873a2732173a0739073a3715371437170313270) = box27686_13_gram365_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b375b26587a3b193a983b7839873b573a273527391738173a341a6213270a9409740b398b794b18487a387938493b78397839873a2732173a0739073a3715371437170313270 box27686_13_gram365_run0_eq (box27686_13_gram365_run32_eq)

def box27686_13_gram365 : Tree 12 := .close 50 0x21b661a5b175b7a3b2a3b7939783b573ba32b732a621b3a9b398b19861a5b375b26587a3b193a983b7839873b573a273527391738173a341a6213270a9409740b398b794b18487a387938493b78397839873a2732173a0739073a3715371437170313270
private theorem box27686_13_gram365_checked : box27686_13_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram363_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram365_run (by decide +kernel)

def box27686_13_gram363 : Tree 12 := .split 20 0x9740b39887a387939873a051a34140319840974061a584938073507375a1a4718471437197417031 3 7 (8706086933823) box27686_13_gram364 box27686_13_gram365
private theorem box27686_13_gram363_checked : box27686_13_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram362_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram363_run box27686_13_gram363_left_eq box27686_13_gram363_right_eq box27686_13_gram364_checked box27686_13_gram365_checked

private def box27686_13_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram362_right.bind (run row27686Orientation.signs 15 0x87418493a3414031984097a38493807387a175a1a4718471a37143717031))).map Grid.toRows)
private def box27686_13_gram366_run0 : Option (Grid 12) := box27686_13_gram366_run0Rows.map Grid.ofRows
private theorem box27686_13_gram366_run0_eq : (box27686_13_gram362_right.bind (run row27686Orientation.signs 15 0x87418493a3414031984097a38493807387a175a1a4718471a37143717031)) = box27686_13_gram366_run0 := by decide +kernel

private theorem box27686_13_gram366_run : box27686_13_gram362_right.bind (run row27686Orientation.signs 15 0x87418493a3414031984097a38493807387a175a1a4718471a37143717031) = box27686_13_gram366_run0 :=
  box27686_13_gram366_run0_eq

private def box27686_13_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram366_run0 0 0 3 7 (8706086933823) false).map Grid.toRows)
private def box27686_13_gram366_left : Option (Grid 12) := box27686_13_gram366_leftRows.map Grid.ofRows
private theorem box27686_13_gram366_left_eq : splitChild? row27686Orientation.signs box27686_13_gram366_run0 0 0 3 7 (8706086933823) false = box27686_13_gram366_left := by decide +kernel

private def box27686_13_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram366_run0 0 0 3 7 (8706086933823) true).map Grid.toRows)
private def box27686_13_gram366_right : Option (Grid 12) := box27686_13_gram366_rightRows.map Grid.ofRows
private theorem box27686_13_gram366_right_eq : splitChild? row27686Orientation.signs box27686_13_gram366_run0 0 0 3 7 (8706086933823) true = box27686_13_gram366_right := by decide +kernel

private def box27686_13_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram366_left.bind (run row27686Orientation.signs 30 0x706276916091914096b861a5a6759783987391739073a6218621974061a5a273827381732173a65363524031327087a3527363725371437170313270))).map Grid.toRows)
private def box27686_13_gram367_run0 : Option (Grid 12) := box27686_13_gram367_run0Rows.map Grid.ofRows
private theorem box27686_13_gram367_run0_eq : (box27686_13_gram366_left.bind (run row27686Orientation.signs 30 0x706276916091914096b861a5a6759783987391739073a6218621974061a5a273827381732173a65363524031327087a3527363725371437170313270)) = box27686_13_gram367_run0 := by decide +kernel

private theorem box27686_13_gram367_run : box27686_13_gram366_left.bind (run row27686Orientation.signs 30 0x706276916091914096b861a5a6759783987391739073a6218621974061a5a273827381732173a65363524031327087a3527363725371437170313270) = box27686_13_gram367_run0 :=
  box27686_13_gram367_run0_eq

def box27686_13_gram367 : Tree 12 := .close 30 0x706276916091914096b861a5a6759783987391739073a6218621974061a5a273827381732173a65363524031327087a3527363725371437170313270
private theorem box27686_13_gram367_checked : box27686_13_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram366_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram367_run (by decide +kernel)

private def box27686_13_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram366_right.bind (run row27686Orientation.signs 32 0x70627691609197617621914096b861a598739173907376a2a6218621974061a5a67587a397839873a273827321739073a65363525371a34140313270974087a375a3527363725371437170313270))).map Grid.toRows)
private def box27686_13_gram368_run0 : Option (Grid 12) := box27686_13_gram368_run0Rows.map Grid.ofRows
private theorem box27686_13_gram368_run0_eq : (box27686_13_gram366_right.bind (run row27686Orientation.signs 32 0x70627691609197617621914096b861a598739173907376a2a6218621974061a5a67587a397839873a273827321739073a65363525371a34140313270974087a375a3527363725371437170313270)) = box27686_13_gram368_run0 := by decide +kernel

private def box27686_13_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram368_run0.bind (run row27686Orientation.signs 7 0x70627691609197617621914096b8))).map Grid.toRows)
private def box27686_13_gram368_run32 : Option (Grid 12) := box27686_13_gram368_run32Rows.map Grid.ofRows
private theorem box27686_13_gram368_run32_eq : (box27686_13_gram368_run0.bind (run row27686Orientation.signs 7 0x70627691609197617621914096b8)) = box27686_13_gram368_run32 := by decide +kernel

private theorem box27686_13_gram368_run : box27686_13_gram366_right.bind (run row27686Orientation.signs 39 0x70627691609197617621914096b861a598739173907376a2a6218621974061a5a67587a397839873a273827321739073a65363525371a34140313270974087a375a3527363725371437170313270) = box27686_13_gram368_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x70627691609197617621914096b861a598739173907376a2a6218621974061a5a67587a397839873a273827321739073a65363525371a34140313270974087a375a3527363725371437170313270 box27686_13_gram368_run0_eq (box27686_13_gram368_run32_eq)

def box27686_13_gram368 : Tree 12 := .close 39 0x70627691609197617621914096b861a598739173907376a2a6218621974061a5a67587a397839873a273827321739073a65363525371a34140313270974087a375a3527363725371437170313270
private theorem box27686_13_gram368_checked : box27686_13_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram366_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram368_run (by decide +kernel)

def box27686_13_gram366 : Tree 12 := .split 15 0x87418493a3414031984097a38493807387a175a1a4718471a37143717031 3 7 (8706086933823) box27686_13_gram367 box27686_13_gram368
private theorem box27686_13_gram366_checked : box27686_13_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram362_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram366_run box27686_13_gram366_left_eq box27686_13_gram366_right_eq box27686_13_gram367_checked box27686_13_gram368_checked

def box27686_13_gram362 : Tree 12 := .split 8 0x84a798a387a3a341a94087a1a471a041 1 7 (-101878972027680) box27686_13_gram363 box27686_13_gram366
private theorem box27686_13_gram362_checked : box27686_13_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram358_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram362_run box27686_13_gram362_left_eq box27686_13_gram362_right_eq box27686_13_gram363_checked box27686_13_gram366_checked

def box27686_13_gram358 : Tree 12 := .split 1 0xa051 1 10 (148321177565173) box27686_13_gram359 box27686_13_gram362
private theorem box27686_13_gram358_checked : box27686_13_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram348_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram358_run box27686_13_gram358_left_eq box27686_13_gram358_right_eq box27686_13_gram359_checked box27686_13_gram362_checked

def box27686_13_gram348 : Tree 12 := .split 0 0x0 3 7 (2716152159483) box27686_13_gram349 box27686_13_gram358
private theorem box27686_13_gram348_checked : box27686_13_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram340_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram348_run box27686_13_gram348_left_eq box27686_13_gram348_right_eq box27686_13_gram349_checked box27686_13_gram358_checked

def box27686_13_gram340 : Tree 12 := .split 6 0x9230a94140319143a4714371 1 10 (136710626180799) box27686_13_gram341 box27686_13_gram348
theorem box27686_13_gram340_checked : box27686_13_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram339_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram340_run box27686_13_gram340_left_eq box27686_13_gram340_right_eq box27686_13_gram341_checked box27686_13_gram348_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
