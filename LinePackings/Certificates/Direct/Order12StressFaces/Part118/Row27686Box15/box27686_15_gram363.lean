module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram363_run : box27686_15_gram362_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram362_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram362_left

private def box27686_15_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram362_left 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram363_left : Option (Grid 12) := box27686_15_gram363_leftRows.map Grid.ofRows
private theorem box27686_15_gram363_left_eq : splitChild? row27686Orientation.signs box27686_15_gram362_left 0 0 3 7 (3565060736462) false = box27686_15_gram363_left := by decide +kernel

private def box27686_15_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram362_left 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram363_right : Option (Grid 12) := box27686_15_gram363_rightRows.map Grid.ofRows
private theorem box27686_15_gram363_right_eq : splitChild? row27686Orientation.signs box27686_15_gram362_left 0 0 3 7 (3565060736462) true = box27686_15_gram363_right := by decide +kernel

private def box27686_15_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram363_left.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_15_gram364_run0 : Option (Grid 12) := box27686_15_gram364_run0Rows.map Grid.ofRows
private theorem box27686_15_gram364_run0_eq : (box27686_15_gram363_left.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_15_gram364_run0 := by decide +kernel

private theorem box27686_15_gram364_run : box27686_15_gram363_left.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_15_gram364_run0 :=
  box27686_15_gram364_run0_eq

private def box27686_15_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram364_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram364_left : Option (Grid 12) := box27686_15_gram364_leftRows.map Grid.ofRows
private theorem box27686_15_gram364_left_eq : splitChild? row27686Orientation.signs box27686_15_gram364_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram364_left := by decide +kernel

private def box27686_15_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram364_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram364_right : Option (Grid 12) := box27686_15_gram364_rightRows.map Grid.ofRows
private theorem box27686_15_gram364_right_eq : splitChild? row27686Orientation.signs box27686_15_gram364_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram364_right := by decide +kernel

private def box27686_15_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram364_left.bind (run row27686Orientation.signs 26 0xa094a0848493a9839873a0738073a371437173a8a38787a38793974073a8a387879398714031974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_15_gram365_run0 : Option (Grid 12) := box27686_15_gram365_run0Rows.map Grid.ofRows
private theorem box27686_15_gram365_run0_eq : (box27686_15_gram364_left.bind (run row27686Orientation.signs 26 0xa094a0848493a9839873a0738073a371437173a8a38787a38793974073a8a387879398714031974087a3a471a371437197417031)) = box27686_15_gram365_run0 := by decide +kernel

private theorem box27686_15_gram365_run : box27686_15_gram364_left.bind (run row27686Orientation.signs 26 0xa094a0848493a9839873a0738073a371437173a8a38787a38793974073a8a387879398714031974087a3a471a371437197417031) = box27686_15_gram365_run0 :=
  box27686_15_gram365_run0_eq

def box27686_15_gram365 : Tree 12 := .close 26 0xa094a0848493a9839873a0738073a371437173a8a38787a38793974073a8a387879398714031974087a3a471a371437197417031
private theorem box27686_15_gram365_checked : box27686_15_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram365_run (by decide +kernel)

private def box27686_15_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram364_right.bind (run row27686Orientation.signs 15 0xb3988493a983987398713270974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_15_gram366_run0 : Option (Grid 12) := box27686_15_gram366_run0Rows.map Grid.ofRows
private theorem box27686_15_gram366_run0_eq : (box27686_15_gram364_right.bind (run row27686Orientation.signs 15 0xb3988493a983987398713270974087a3a0739143a471a371437197417031)) = box27686_15_gram366_run0 := by decide +kernel

private theorem box27686_15_gram366_run : box27686_15_gram364_right.bind (run row27686Orientation.signs 15 0xb3988493a983987398713270974087a3a0739143a471a371437197417031) = box27686_15_gram366_run0 :=
  box27686_15_gram366_run0_eq

private def box27686_15_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram366_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram366_left : Option (Grid 12) := box27686_15_gram366_leftRows.map Grid.ofRows
private theorem box27686_15_gram366_left_eq : splitChild? row27686Orientation.signs box27686_15_gram366_run0 0 0 1 10 (125781897624851) false = box27686_15_gram366_left := by decide +kernel

private def box27686_15_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram366_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram366_right : Option (Grid 12) := box27686_15_gram366_rightRows.map Grid.ofRows
private theorem box27686_15_gram366_right_eq : splitChild? row27686Orientation.signs box27686_15_gram366_run0 0 0 1 10 (125781897624851) true = box27686_15_gram366_right := by decide +kernel

private def box27686_15_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram366_left.bind (run row27686Orientation.signs 11 0x40a884a780a7a09487a3a983807387a1a471a3718741))).map Grid.toRows)
private def box27686_15_gram367_run0 : Option (Grid 12) := box27686_15_gram367_run0Rows.map Grid.ofRows
private theorem box27686_15_gram367_run0_eq : (box27686_15_gram366_left.bind (run row27686Orientation.signs 11 0x40a884a780a7a09487a3a983807387a1a471a3718741)) = box27686_15_gram367_run0 := by decide +kernel

private theorem box27686_15_gram367_run : box27686_15_gram366_left.bind (run row27686Orientation.signs 11 0x40a884a780a7a09487a3a983807387a1a471a3718741) = box27686_15_gram367_run0 :=
  box27686_15_gram367_run0_eq

def box27686_15_gram367 : Tree 12 := .close 11 0x40a884a780a7a09487a3a983807387a1a471a3718741
private theorem box27686_15_gram367_checked : box27686_15_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram366_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram367_run (by decide +kernel)

private def box27686_15_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram366_right.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a273b7818741b398b198b794917498a3b193a9839783987352738173a341a940917497a387a390a375a1a471a3718741a041a940))).map Grid.toRows)
private def box27686_15_gram368_run0 : Option (Grid 12) := box27686_15_gram368_run0Rows.map Grid.ofRows
private theorem box27686_15_gram368_run0_eq : (box27686_15_gram366_right.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a273b7818741b398b198b794917498a3b193a9839783987352738173a341a940917497a387a390a375a1a471a3718741a041a940)) = box27686_15_gram368_run0 := by decide +kernel

private theorem box27686_15_gram368_run : box27686_15_gram366_right.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a273b7818741b398b198b794917498a3b193a9839783987352738173a341a940917497a387a390a375a1a471a3718741a041a940) = box27686_15_gram368_run0 :=
  box27686_15_gram368_run0_eq

def box27686_15_gram368 : Tree 12 := .close 30 0x52b6b265b2a3b573a273b7818741b398b198b794917498a3b193a9839783987352738173a341a940917497a387a390a375a1a471a3718741a041a940
private theorem box27686_15_gram368_checked : box27686_15_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram366_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram368_run (by decide +kernel)

def box27686_15_gram366 : Tree 12 := .split 15 0xb3988493a983987398713270974087a3a0739143a471a371437197417031 1 10 (125781897624851) box27686_15_gram367 box27686_15_gram368
private theorem box27686_15_gram366_checked : box27686_15_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram364_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram366_run box27686_15_gram366_left_eq box27686_15_gram366_right_eq box27686_15_gram367_checked box27686_15_gram368_checked

def box27686_15_gram364 : Tree 12 := .split 4 0x9140403191434371 1 7 (-102650048262245) box27686_15_gram365 box27686_15_gram366
private theorem box27686_15_gram364_checked : box27686_15_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram363_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram364_run box27686_15_gram364_left_eq box27686_15_gram364_right_eq box27686_15_gram365_checked box27686_15_gram366_checked

private theorem box27686_15_gram369_run : box27686_15_gram363_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram363_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram363_right

private def box27686_15_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram363_right 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram369_left : Option (Grid 12) := box27686_15_gram369_leftRows.map Grid.ofRows
private theorem box27686_15_gram369_left_eq : splitChild? row27686Orientation.signs box27686_15_gram363_right 0 0 1 7 (-102650048262245) false = box27686_15_gram369_left := by decide +kernel

private def box27686_15_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram363_right 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram369_right : Option (Grid 12) := box27686_15_gram369_rightRows.map Grid.ofRows
private theorem box27686_15_gram369_right_eq : splitChild? row27686Orientation.signs box27686_15_gram363_right 0 0 1 7 (-102650048262245) true = box27686_15_gram369_right := by decide +kernel

private def box27686_15_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram369_left.bind (run row27686Orientation.signs 23 0x40a880a4a094a983a341a490a9408493a9839873a0739073807398714031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_15_gram370_run0 : Option (Grid 12) := box27686_15_gram370_run0Rows.map Grid.ofRows
private theorem box27686_15_gram370_run0_eq : (box27686_15_gram369_left.bind (run row27686Orientation.signs 23 0x40a880a4a094a983a341a490a9408493a9839873a0739073807398714031974087a39143a471a371437197417031)) = box27686_15_gram370_run0 := by decide +kernel

private theorem box27686_15_gram370_run : box27686_15_gram369_left.bind (run row27686Orientation.signs 23 0x40a880a4a094a983a341a490a9408493a9839873a0739073807398714031974087a39143a471a371437197417031) = box27686_15_gram370_run0 :=
  box27686_15_gram370_run0_eq

def box27686_15_gram370 : Tree 12 := .close 23 0x40a880a4a094a983a341a490a9408493a9839873a0739073807398714031974087a39143a471a371437197417031
private theorem box27686_15_gram370_checked : box27686_15_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram370_run (by decide +kernel)

private def box27686_15_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram369_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398b198b265917487a3a98397839873b573a2738173a073ba32b78184718741a341a4909740b398b198b26587a3a9839873b573a2738173a0739073b78184718741a341a490a9409740b198b19381739073b398b794917487938493a9839783987398719740914087a35273a0735371a34197314031327075a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram371_run0 : Option (Grid 12) := box27686_15_gram371_run0Rows.map Grid.ofRows
private theorem box27686_15_gram371_run0_eq : (box27686_15_gram369_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398b198b265917487a3a98397839873b573a2738173a073ba32b78184718741a341a4909740b398b198b26587a3a9839873b573a2738173a0739073b78184718741a341a490a9409740b198b19381739073b398b794917487938493a9839783987398719740914087a35273a0735371a34197314031327075a1a471a37143717031)) = box27686_15_gram371_run0 := by decide +kernel

private def box27686_15_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram371_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398b198b265917487a3a98397839873b573a2738173a073ba32b78184718741a341a4909740b398b198b26587a3a9839873b573a2738173a0739073b78184718741))).map Grid.toRows)
private def box27686_15_gram371_run32 : Option (Grid 12) := box27686_15_gram371_run32Rows.map Grid.ofRows
private theorem box27686_15_gram371_run32_eq : (box27686_15_gram371_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398b198b265917487a3a98397839873b573a2738173a073ba32b78184718741a341a4909740b398b198b26587a3a9839873b573a2738173a0739073b78184718741)) = box27686_15_gram371_run32 := by decide +kernel

private def box27686_15_gram371_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram371_run32.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398))).map Grid.toRows)
private def box27686_15_gram371_run64 : Option (Grid 12) := box27686_15_gram371_run64Rows.map Grid.ofRows
private theorem box27686_15_gram371_run64_eq : (box27686_15_gram371_run32.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398)) = box27686_15_gram371_run64 := by decide +kernel

private def box27686_15_gram371_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram371_run64.bind (run row27686Orientation.signs 20 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471))).map Grid.toRows)
private def box27686_15_gram371_run96 : Option (Grid 12) := box27686_15_gram371_run96Rows.map Grid.ofRows
private theorem box27686_15_gram371_run96_eq : (box27686_15_gram371_run64.bind (run row27686Orientation.signs 20 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471)) = box27686_15_gram371_run96 := by decide +kernel

private theorem box27686_15_gram371_run : box27686_15_gram369_right.bind (run row27686Orientation.signs 116 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398b198b265917487a3a98397839873b573a2738173a073ba32b78184718741a341a4909740b398b198b26587a3a9839873b573a2738173a0739073b78184718741a341a490a9409740b198b19381739073b398b794917487938493a9839783987398719740914087a35273a0735371a34197314031327075a1a471a37143717031) = box27686_15_gram371_run96 :=
  run_from_eq row27686Orientation.signs 32 84 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398b198b265917487a3a98397839873b573a2738173a073ba32b78184718741a341a4909740b398b198b26587a3a9839873b573a2738173a0739073b78184718741a341a490a9409740b198b19381739073b398b794917487938493a9839783987398719740914087a35273a0735371a34197314031327075a1a471a37143717031 box27686_15_gram371_run0_eq (run_from_eq row27686Orientation.signs 32 52 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398b198b265917487a3a98397839873b573a2738173a073ba32b78184718741a341a4909740b398b198b26587a3a9839873b573a2738173a0739073b78184718741 box27686_15_gram371_run32_eq (run_from_eq row27686Orientation.signs 32 20 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398 box27686_15_gram371_run64_eq (box27686_15_gram371_run96_eq)))

def box27686_15_gram371 : Tree 12 := .close 116 0x52b6b573b273b732b7818741b2a8b398b198b265917497839873b57382738173ba3287a1b7818471b19852b6b265917497839873b573b273a273817387a1b7818741b7a8b398b19852b6917487a397839873b573b2738173ba32b78184718741a341a490b7a8b398b198b265917487a3a98397839873b573a2738173a073ba32b78184718741a341a4909740b398b198b26587a3a9839873b573a2738173a0739073b78184718741a341a490a9409740b198b19381739073b398b794917487938493a9839783987398719740914087a35273a0735371a34197314031327075a1a471a37143717031
private theorem box27686_15_gram371_checked : box27686_15_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram369_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram371_run (by decide +kernel)

def box27686_15_gram369 : Tree 12 := .split 0 0x0 1 7 (-102650048262245) box27686_15_gram370 box27686_15_gram371
private theorem box27686_15_gram369_checked : box27686_15_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram363_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram369_run box27686_15_gram369_left_eq box27686_15_gram369_right_eq box27686_15_gram370_checked box27686_15_gram371_checked

def box27686_15_gram363 : Tree 12 := .split 0 0x0 3 7 (3565060736462) box27686_15_gram364 box27686_15_gram369
theorem box27686_15_gram363_checked : box27686_15_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram362_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram363_run box27686_15_gram363_left_eq box27686_15_gram363_right_eq box27686_15_gram364_checked box27686_15_gram369_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
