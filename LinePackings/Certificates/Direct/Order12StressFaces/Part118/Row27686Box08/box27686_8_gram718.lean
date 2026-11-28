module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram704_right.bind (run row27686Orientation.signs 8 0x9230954143a7a974a4715471a3717031))).map Grid.toRows)
private def box27686_8_gram718_run0 : Option (Grid 12) := box27686_8_gram718_run0Rows.map Grid.ofRows
private theorem box27686_8_gram718_run0_eq : (box27686_8_gram704_right.bind (run row27686Orientation.signs 8 0x9230954143a7a974a4715471a3717031)) = box27686_8_gram718_run0 := by decide +kernel

private theorem box27686_8_gram718_run : box27686_8_gram704_right.bind (run row27686Orientation.signs 8 0x9230954143a7a974a4715471a3717031) = box27686_8_gram718_run0 :=
  box27686_8_gram718_run0_eq

private def box27686_8_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram718_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram718_left : Option (Grid 12) := box27686_8_gram718_leftRows.map Grid.ofRows
private theorem box27686_8_gram718_left_eq : splitChild? row27686Orientation.signs box27686_8_gram718_run0 0 0 1 10 (135120817922785) false = box27686_8_gram718_left := by decide +kernel

private def box27686_8_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram718_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram718_right : Option (Grid 12) := box27686_8_gram718_rightRows.map Grid.ofRows
private theorem box27686_8_gram718_right_eq : splitChild? row27686Orientation.signs box27686_8_gram718_run0 0 0 1 10 (135120817922785) true = box27686_8_gram718_right := by decide +kernel

private def box27686_8_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram718_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_8_gram719_run0 : Option (Grid 12) := box27686_8_gram719_run0Rows.map Grid.ofRows
private theorem box27686_8_gram719_run0_eq : (box27686_8_gram718_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_8_gram719_run0 := by decide +kernel

private theorem box27686_8_gram719_run : box27686_8_gram718_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_8_gram719_run0 :=
  box27686_8_gram719_run0_eq

private def box27686_8_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram719_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram719_left : Option (Grid 12) := box27686_8_gram719_leftRows.map Grid.ofRows
private theorem box27686_8_gram719_left_eq : splitChild? row27686Orientation.signs box27686_8_gram719_run0 0 0 3 7 (48810529857805) false = box27686_8_gram719_left := by decide +kernel

private def box27686_8_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram719_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram719_right : Option (Grid 12) := box27686_8_gram719_rightRows.map Grid.ofRows
private theorem box27686_8_gram719_right_eq : splitChild? row27686Orientation.signs box27686_8_gram719_run0 0 0 3 7 (48810529857805) true = box27686_8_gram719_right := by decide +kernel

private def box27686_8_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram719_left.bind (run row27686Orientation.signs 6 0x914087a3a3414031a3714371))).map Grid.toRows)
private def box27686_8_gram720_run0 : Option (Grid 12) := box27686_8_gram720_run0Rows.map Grid.ofRows
private theorem box27686_8_gram720_run0_eq : (box27686_8_gram719_left.bind (run row27686Orientation.signs 6 0x914087a3a3414031a3714371)) = box27686_8_gram720_run0 := by decide +kernel

private theorem box27686_8_gram720_run : box27686_8_gram719_left.bind (run row27686Orientation.signs 6 0x914087a3a3414031a3714371) = box27686_8_gram720_run0 :=
  box27686_8_gram720_run0_eq

private def box27686_8_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram720_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram720_left : Option (Grid 12) := box27686_8_gram720_leftRows.map Grid.ofRows
private theorem box27686_8_gram720_left_eq : splitChild? row27686Orientation.signs box27686_8_gram720_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram720_left := by decide +kernel

private def box27686_8_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram720_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram720_right : Option (Grid 12) := box27686_8_gram720_rightRows.map Grid.ofRows
private theorem box27686_8_gram720_right_eq : splitChild? row27686Orientation.signs box27686_8_gram720_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram720_right := by decide +kernel

private def box27686_8_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram720_left.bind (run row27686Orientation.signs 27 0xa91090a4a094a08491748493a98397839873a073807398718471a341403184a09740843087a3a07380739143a471a371437197417031))).map Grid.toRows)
private def box27686_8_gram721_run0 : Option (Grid 12) := box27686_8_gram721_run0Rows.map Grid.ofRows
private theorem box27686_8_gram721_run0_eq : (box27686_8_gram720_left.bind (run row27686Orientation.signs 27 0xa91090a4a094a08491748493a98397839873a073807398718471a341403184a09740843087a3a07380739143a471a371437197417031)) = box27686_8_gram721_run0 := by decide +kernel

private theorem box27686_8_gram721_run : box27686_8_gram720_left.bind (run row27686Orientation.signs 27 0xa91090a4a094a08491748493a98397839873a073807398718471a341403184a09740843087a3a07380739143a471a371437197417031) = box27686_8_gram721_run0 :=
  box27686_8_gram721_run0_eq

def box27686_8_gram721 : Tree 12 := .close 27 0xa91090a4a094a08491748493a98397839873a073807398718471a341403184a09740843087a3a07380739143a471a371437197417031
private theorem box27686_8_gram721_checked : box27686_8_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram720_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram721_run (by decide +kernel)

private def box27686_8_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram720_right.bind (run row27686Orientation.signs 32 0x21b6b273b753b562b162b35261527532b7a8b398b19852b6b265b2a3b573ba81b78187419840b398b19884a7b7949174b19397838173807387a187419031a4909840b398917498a384938193a98397839873a273807384718741a341903184a0a490a9409740914087a38493a98352732173a073807380919871a34197314031327087a3914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram722_run0 : Option (Grid 12) := box27686_8_gram722_run0Rows.map Grid.ofRows
private theorem box27686_8_gram722_run0_eq : (box27686_8_gram720_right.bind (run row27686Orientation.signs 32 0x21b6b273b753b562b162b35261527532b7a8b398b19852b6b265b2a3b573ba81b78187419840b398b19884a7b7949174b19397838173807387a187419031a4909840b398917498a384938193a98397839873a273807384718741a341903184a0a490a9409740914087a38493a98352732173a073807380919871a34197314031327087a3914375a1a471a371537143717031)) = box27686_8_gram722_run0 := by decide +kernel

private def box27686_8_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram722_run0.bind (run row27686Orientation.signs 32 0x21b6b273b753b562b162b35261527532b7a8b398b19852b6b265b2a3b573ba81b78187419840b398b19884a7b7949174b19397838173807387a187419031a4909840b398917498a384938193a98397839873))).map Grid.toRows)
private def box27686_8_gram722_run32 : Option (Grid 12) := box27686_8_gram722_run32Rows.map Grid.ofRows
private theorem box27686_8_gram722_run32_eq : (box27686_8_gram722_run0.bind (run row27686Orientation.signs 32 0x21b6b273b753b562b162b35261527532b7a8b398b19852b6b265b2a3b573ba81b78187419840b398b19884a7b7949174b19397838173807387a187419031a4909840b398917498a384938193a98397839873)) = box27686_8_gram722_run32 := by decide +kernel

private def box27686_8_gram722_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram722_run32.bind (run row27686Orientation.signs 9 0x21b6b273b753b562b162b35261527532b7a8))).map Grid.toRows)
private def box27686_8_gram722_run64 : Option (Grid 12) := box27686_8_gram722_run64Rows.map Grid.ofRows
private theorem box27686_8_gram722_run64_eq : (box27686_8_gram722_run32.bind (run row27686Orientation.signs 9 0x21b6b273b753b562b162b35261527532b7a8)) = box27686_8_gram722_run64 := by decide +kernel

private theorem box27686_8_gram722_run : box27686_8_gram720_right.bind (run row27686Orientation.signs 73 0x21b6b273b753b562b162b35261527532b7a8b398b19852b6b265b2a3b573ba81b78187419840b398b19884a7b7949174b19397838173807387a187419031a4909840b398917498a384938193a98397839873a273807384718741a341903184a0a490a9409740914087a38493a98352732173a073807380919871a34197314031327087a3914375a1a471a371537143717031) = box27686_8_gram722_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x21b6b273b753b562b162b35261527532b7a8b398b19852b6b265b2a3b573ba81b78187419840b398b19884a7b7949174b19397838173807387a187419031a4909840b398917498a384938193a98397839873a273807384718741a341903184a0a490a9409740914087a38493a98352732173a073807380919871a34197314031327087a3914375a1a471a371537143717031 box27686_8_gram722_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x21b6b273b753b562b162b35261527532b7a8b398b19852b6b265b2a3b573ba81b78187419840b398b19884a7b7949174b19397838173807387a187419031a4909840b398917498a384938193a98397839873 box27686_8_gram722_run32_eq (box27686_8_gram722_run64_eq))

def box27686_8_gram722 : Tree 12 := .close 73 0x21b6b273b753b562b162b35261527532b7a8b398b19852b6b265b2a3b573ba81b78187419840b398b19884a7b7949174b19397838173807387a187419031a4909840b398917498a384938193a98397839873a273807384718741a341903184a0a490a9409740914087a38493a98352732173a073807380919871a34197314031327087a3914375a1a471a371537143717031
private theorem box27686_8_gram722_checked : box27686_8_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram720_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram722_run (by decide +kernel)

def box27686_8_gram720 : Tree 12 := .split 6 0x914087a3a3414031a3714371 1 7 (-76512878925349) box27686_8_gram721 box27686_8_gram722
private theorem box27686_8_gram720_checked : box27686_8_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram719_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram720_run box27686_8_gram720_left_eq box27686_8_gram720_right_eq box27686_8_gram721_checked box27686_8_gram722_checked

private def box27686_8_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram719_right.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_8_gram723_run0 : Option (Grid 12) := box27686_8_gram723_run0Rows.map Grid.ofRows
private theorem box27686_8_gram723_run0_eq : (box27686_8_gram719_right.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_8_gram723_run0 := by decide +kernel

private theorem box27686_8_gram723_run : box27686_8_gram719_right.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_8_gram723_run0 :=
  box27686_8_gram723_run0_eq

private def box27686_8_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram723_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram723_left : Option (Grid 12) := box27686_8_gram723_leftRows.map Grid.ofRows
private theorem box27686_8_gram723_left_eq : splitChild? row27686Orientation.signs box27686_8_gram723_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram723_left := by decide +kernel

private def box27686_8_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram723_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram723_right : Option (Grid 12) := box27686_8_gram723_rightRows.map Grid.ofRows
private theorem box27686_8_gram723_right_eq : splitChild? row27686Orientation.signs box27686_8_gram723_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram723_right := by decide +kernel

private def box27686_8_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram723_left.bind (run row27686Orientation.signs 22 0xa91090a4a094a084917497a38493a98380739871a3414031a940974087a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_8_gram724_run0 : Option (Grid 12) := box27686_8_gram724_run0Rows.map Grid.ofRows
private theorem box27686_8_gram724_run0_eq : (box27686_8_gram723_left.bind (run row27686Orientation.signs 22 0xa91090a4a094a084917497a38493a98380739871a3414031a940974087a3a0739143a471a371437197317031)) = box27686_8_gram724_run0 := by decide +kernel

private theorem box27686_8_gram724_run : box27686_8_gram723_left.bind (run row27686Orientation.signs 22 0xa91090a4a094a084917497a38493a98380739871a3414031a940974087a3a0739143a471a371437197317031) = box27686_8_gram724_run0 :=
  box27686_8_gram724_run0_eq

def box27686_8_gram724 : Tree 12 := .close 22 0xa91090a4a094a084917497a38493a98380739871a3414031a940974087a3a0739143a471a371437197317031
private theorem box27686_8_gram724_checked : box27686_8_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram723_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram724_run (by decide +kernel)

private def box27686_8_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram723_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a770949174b793b19397839873807387a1b39881939873903198a0a9409740914087a3a0738073987153719741a341403187a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram725_run0 : Option (Grid 12) := box27686_8_gram725_run0Rows.map Grid.ofRows
private theorem box27686_8_gram725_run0_eq : (box27686_8_gram723_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a770949174b793b19397839873807387a1b39881939873903198a0a9409740914087a3a0738073987153719741a341403187a3914375a1a471a37143717031)) = box27686_8_gram725_run0 := by decide +kernel

private def box27686_8_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram725_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b198))).map Grid.toRows)
private def box27686_8_gram725_run32 : Option (Grid 12) := box27686_8_gram725_run32Rows.map Grid.ofRows
private theorem box27686_8_gram725_run32_eq : (box27686_8_gram725_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b198)) = box27686_8_gram725_run32 := by decide +kernel

private theorem box27686_8_gram725_run : box27686_8_gram723_right.bind (run row27686Orientation.signs 45 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a770949174b793b19397839873807387a1b39881939873903198a0a9409740914087a3a0738073987153719741a341403187a3914375a1a471a37143717031) = box27686_8_gram725_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a770949174b793b19397839873807387a1b39881939873903198a0a9409740914087a3a0738073987153719741a341403187a3914375a1a471a37143717031 box27686_8_gram725_run0_eq (box27686_8_gram725_run32_eq)

def box27686_8_gram725 : Tree 12 := .close 45 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a770949174b793b19397839873807387a1b39881939873903198a0a9409740914087a3a0738073987153719741a341403187a3914375a1a471a37143717031
private theorem box27686_8_gram725_checked : box27686_8_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram723_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram725_run (by decide +kernel)

def box27686_8_gram723 : Tree 12 := .split 3 0x403191434371 1 7 (-76512878925349) box27686_8_gram724 box27686_8_gram725
private theorem box27686_8_gram723_checked : box27686_8_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram719_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram723_run box27686_8_gram723_left_eq box27686_8_gram723_right_eq box27686_8_gram724_checked box27686_8_gram725_checked

def box27686_8_gram719 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (48810529857805) box27686_8_gram720 box27686_8_gram723
private theorem box27686_8_gram719_checked : box27686_8_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram718_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram719_run box27686_8_gram719_left_eq box27686_8_gram719_right_eq box27686_8_gram720_checked box27686_8_gram723_checked

private theorem box27686_8_gram726_run : box27686_8_gram718_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram718_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram718_right

private def box27686_8_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram718_right 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram726_left : Option (Grid 12) := box27686_8_gram726_leftRows.map Grid.ofRows
private theorem box27686_8_gram726_left_eq : splitChild? row27686Orientation.signs box27686_8_gram718_right 0 0 3 7 (48810529857805) false = box27686_8_gram726_left := by decide +kernel

private def box27686_8_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram718_right 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram726_right : Option (Grid 12) := box27686_8_gram726_rightRows.map Grid.ofRows
private theorem box27686_8_gram726_right_eq : splitChild? row27686Orientation.signs box27686_8_gram718_right 0 0 3 7 (48810529857805) true = box27686_8_gram726_right := by decide +kernel

private theorem box27686_8_gram727_run : box27686_8_gram726_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram726_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram726_left

private def box27686_8_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram726_left 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram727_left : Option (Grid 12) := box27686_8_gram727_leftRows.map Grid.ofRows
private theorem box27686_8_gram727_left_eq : splitChild? row27686Orientation.signs box27686_8_gram726_left 0 0 1 7 (-76512878925349) false = box27686_8_gram727_left := by decide +kernel

private def box27686_8_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram726_left 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram727_right : Option (Grid 12) := box27686_8_gram727_rightRows.map Grid.ofRows
private theorem box27686_8_gram727_right_eq : splitChild? row27686Orientation.signs box27686_8_gram726_left 0 0 1 7 (-76512878925349) true = box27686_8_gram727_right := by decide +kernel

private def box27686_8_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram727_left.bind (run row27686Orientation.signs 17 0xa9409840a0738073765363724031327084a787a38493507375a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram728_run0 : Option (Grid 12) := box27686_8_gram728_run0Rows.map Grid.ofRows
private theorem box27686_8_gram728_run0_eq : (box27686_8_gram727_left.bind (run row27686Orientation.signs 17 0xa9409840a0738073765363724031327084a787a38493507375a1a471a37143717031)) = box27686_8_gram728_run0 := by decide +kernel

private theorem box27686_8_gram728_run : box27686_8_gram727_left.bind (run row27686Orientation.signs 17 0xa9409840a0738073765363724031327084a787a38493507375a1a471a37143717031) = box27686_8_gram728_run0 :=
  box27686_8_gram728_run0_eq

private def box27686_8_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram728_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram728_left : Option (Grid 12) := box27686_8_gram728_leftRows.map Grid.ofRows
private theorem box27686_8_gram728_left_eq : splitChild? row27686Orientation.signs box27686_8_gram728_run0 0 0 1 10 (146842405722272) false = box27686_8_gram728_left := by decide +kernel

private def box27686_8_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram728_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram728_right : Option (Grid 12) := box27686_8_gram728_rightRows.map Grid.ofRows
private theorem box27686_8_gram728_right_eq : splitChild? row27686Orientation.signs box27686_8_gram728_run0 0 0 1 10 (146842405722272) true = box27686_8_gram728_right := by decide +kernel

private def box27686_8_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram728_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a797a387a3a073a471a051a341))).map Grid.toRows)
private def box27686_8_gram729_run0 : Option (Grid 12) := box27686_8_gram729_run0Rows.map Grid.ofRows
private theorem box27686_8_gram729_run0_eq : (box27686_8_gram728_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a797a387a3a073a471a051a341)) = box27686_8_gram729_run0 := by decide +kernel

private theorem box27686_8_gram729_run : box27686_8_gram728_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a797a387a3a073a471a051a341) = box27686_8_gram729_run0 :=
  box27686_8_gram729_run0_eq

def box27686_8_gram729 : Tree 12 := .close 15 0x93a898a3a9839873a341a9409840974084a797a387a3a073a471a051a341
private theorem box27686_8_gram729_checked : box27686_8_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram728_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram729_run (by decide +kernel)

private def box27686_8_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram728_right.bind (run row27686Orientation.signs 32 0x862186b996b896a561a58193987382732173967195718741a621862132a0a9409740914084a761a597a387a390a3879384938193a9839873a27382732173a65391437692967263525371a341403192a032a0a94098409740914084a743a7a67597a387a392a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_8_gram730_run0 : Option (Grid 12) := box27686_8_gram730_run0Rows.map Grid.ofRows
private theorem box27686_8_gram730_run0_eq : (box27686_8_gram728_right.bind (run row27686Orientation.signs 32 0x862186b996b896a561a58193987382732173967195718741a621862132a0a9409740914084a761a597a387a390a3879384938193a9839873a27382732173a65391437692967263525371a341403192a032a0a94098409740914084a743a7a67597a387a392a390a3a983a2735273a07375a1a471a051a341)) = box27686_8_gram730_run0 := by decide +kernel

private def box27686_8_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram730_run0.bind (run row27686Orientation.signs 28 0x862186b996b896a561a58193987382732173967195718741a621862132a0a9409740914084a761a597a387a390a3879384938193a9839873))).map Grid.toRows)
private def box27686_8_gram730_run32 : Option (Grid 12) := box27686_8_gram730_run32Rows.map Grid.ofRows
private theorem box27686_8_gram730_run32_eq : (box27686_8_gram730_run0.bind (run row27686Orientation.signs 28 0x862186b996b896a561a58193987382732173967195718741a621862132a0a9409740914084a761a597a387a390a3879384938193a9839873)) = box27686_8_gram730_run32 := by decide +kernel

private theorem box27686_8_gram730_run : box27686_8_gram728_right.bind (run row27686Orientation.signs 60 0x862186b996b896a561a58193987382732173967195718741a621862132a0a9409740914084a761a597a387a390a3879384938193a9839873a27382732173a65391437692967263525371a341403192a032a0a94098409740914084a743a7a67597a387a392a390a3a983a2735273a07375a1a471a051a341) = box27686_8_gram730_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x862186b996b896a561a58193987382732173967195718741a621862132a0a9409740914084a761a597a387a390a3879384938193a9839873a27382732173a65391437692967263525371a341403192a032a0a94098409740914084a743a7a67597a387a392a390a3a983a2735273a07375a1a471a051a341 box27686_8_gram730_run0_eq (box27686_8_gram730_run32_eq)

def box27686_8_gram730 : Tree 12 := .close 60 0x862186b996b896a561a58193987382732173967195718741a621862132a0a9409740914084a761a597a387a390a3879384938193a9839873a27382732173a65391437692967263525371a341403192a032a0a94098409740914084a743a7a67597a387a392a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_8_gram730_checked : box27686_8_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram728_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram730_run (by decide +kernel)

def box27686_8_gram728 : Tree 12 := .split 17 0xa9409840a0738073765363724031327084a787a38493507375a1a471a37143717031 1 10 (146842405722272) box27686_8_gram729 box27686_8_gram730
private theorem box27686_8_gram728_checked : box27686_8_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram727_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram728_run box27686_8_gram728_left_eq box27686_8_gram728_right_eq box27686_8_gram729_checked box27686_8_gram730_checked

private def box27686_8_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram727_right.bind (run row27686Orientation.signs 32 0x917661a59765917497a395a375a3a693a983a382763276819861826186b963b996b8b39898b68621984086b984a798b680738732826186b998b6849396718621632186b998b661a596719571a6218621762186b961a59671a6217621a9409840974061a5849376a2a621984061a59731a621914061a582738073a653635284a787a3a27352732173a07363725371a341403132709143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram731_run0 : Option (Grid 12) := box27686_8_gram731_run0Rows.map Grid.ofRows
private theorem box27686_8_gram731_run0_eq : (box27686_8_gram727_right.bind (run row27686Orientation.signs 32 0x917661a59765917497a395a375a3a693a983a382763276819861826186b963b996b8b39898b68621984086b984a798b680738732826186b998b6849396718621632186b998b661a596719571a6218621762186b961a59671a6217621a9409840974061a5849376a2a621984061a59731a621914061a582738073a653635284a787a3a27352732173a07363725371a341403132709143a07275a1a471a37143717031)) = box27686_8_gram731_run0 := by decide +kernel

private def box27686_8_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram731_run0.bind (run row27686Orientation.signs 32 0x917661a59765917497a395a375a3a693a983a382763276819861826186b963b996b8b39898b68621984086b984a798b680738732826186b998b6849396718621632186b998b661a596719571a6218621762186b961a59671a6217621a94098409740))).map Grid.toRows)
private def box27686_8_gram731_run32 : Option (Grid 12) := box27686_8_gram731_run32Rows.map Grid.ofRows
private theorem box27686_8_gram731_run32_eq : (box27686_8_gram731_run0.bind (run row27686Orientation.signs 32 0x917661a59765917497a395a375a3a693a983a382763276819861826186b963b996b8b39898b68621984086b984a798b680738732826186b998b6849396718621632186b998b661a596719571a6218621762186b961a59671a6217621a94098409740)) = box27686_8_gram731_run32 := by decide +kernel

private def box27686_8_gram731_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram731_run32.bind (run row27686Orientation.signs 17 0x917661a59765917497a395a375a3a693a983a382763276819861826186b963b996b8))).map Grid.toRows)
private def box27686_8_gram731_run64 : Option (Grid 12) := box27686_8_gram731_run64Rows.map Grid.ofRows
private theorem box27686_8_gram731_run64_eq : (box27686_8_gram731_run32.bind (run row27686Orientation.signs 17 0x917661a59765917497a395a375a3a693a983a382763276819861826186b963b996b8)) = box27686_8_gram731_run64 := by decide +kernel

private theorem box27686_8_gram731_run : box27686_8_gram727_right.bind (run row27686Orientation.signs 81 0x917661a59765917497a395a375a3a693a983a382763276819861826186b963b996b8b39898b68621984086b984a798b680738732826186b998b6849396718621632186b998b661a596719571a6218621762186b961a59671a6217621a9409840974061a5849376a2a621984061a59731a621914061a582738073a653635284a787a3a27352732173a07363725371a341403132709143a07275a1a471a37143717031) = box27686_8_gram731_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x917661a59765917497a395a375a3a693a983a382763276819861826186b963b996b8b39898b68621984086b984a798b680738732826186b998b6849396718621632186b998b661a596719571a6218621762186b961a59671a6217621a9409840974061a5849376a2a621984061a59731a621914061a582738073a653635284a787a3a27352732173a07363725371a341403132709143a07275a1a471a37143717031 box27686_8_gram731_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x917661a59765917497a395a375a3a693a983a382763276819861826186b963b996b8b39898b68621984086b984a798b680738732826186b998b6849396718621632186b998b661a596719571a6218621762186b961a59671a6217621a94098409740 box27686_8_gram731_run32_eq (box27686_8_gram731_run64_eq))

def box27686_8_gram731 : Tree 12 := .close 81 0x917661a59765917497a395a375a3a693a983a382763276819861826186b963b996b8b39898b68621984086b984a798b680738732826186b998b6849396718621632186b998b661a596719571a6218621762186b961a59671a6217621a9409840974061a5849376a2a621984061a59731a621914061a582738073a653635284a787a3a27352732173a07363725371a341403132709143a07275a1a471a37143717031
private theorem box27686_8_gram731_checked : box27686_8_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram727_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram731_run (by decide +kernel)

def box27686_8_gram727 : Tree 12 := .split 0 0x0 1 7 (-76512878925349) box27686_8_gram728 box27686_8_gram731
private theorem box27686_8_gram727_checked : box27686_8_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram726_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram727_run box27686_8_gram727_left_eq box27686_8_gram727_right_eq box27686_8_gram728_checked box27686_8_gram731_checked

private theorem box27686_8_gram732_run : box27686_8_gram726_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram726_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram726_right

private def box27686_8_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram726_right 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram732_left : Option (Grid 12) := box27686_8_gram732_leftRows.map Grid.ofRows
private theorem box27686_8_gram732_left_eq : splitChild? row27686Orientation.signs box27686_8_gram726_right 0 0 1 7 (-76512878925349) false = box27686_8_gram732_left := by decide +kernel

private def box27686_8_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram726_right 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram732_right : Option (Grid 12) := box27686_8_gram732_rightRows.map Grid.ofRows
private theorem box27686_8_gram732_right_eq : splitChild? row27686Orientation.signs box27686_8_gram726_right 0 0 1 7 (-76512878925349) true = box27686_8_gram732_right := by decide +kernel

private def box27686_8_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram732_left.bind (run row27686Orientation.signs 29 0x984084a787938493807376a26372a9409840974084a787a38493a2735371a051a34140313270a0738073507375a1a471a3716371437197317031))).map Grid.toRows)
private def box27686_8_gram733_run0 : Option (Grid 12) := box27686_8_gram733_run0Rows.map Grid.ofRows
private theorem box27686_8_gram733_run0_eq : (box27686_8_gram732_left.bind (run row27686Orientation.signs 29 0x984084a787938493807376a26372a9409840974084a787a38493a2735371a051a34140313270a0738073507375a1a471a3716371437197317031)) = box27686_8_gram733_run0 := by decide +kernel

private theorem box27686_8_gram733_run : box27686_8_gram732_left.bind (run row27686Orientation.signs 29 0x984084a787938493807376a26372a9409840974084a787a38493a2735371a051a34140313270a0738073507375a1a471a3716371437197317031) = box27686_8_gram733_run0 :=
  box27686_8_gram733_run0_eq

private def box27686_8_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram733_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram733_left : Option (Grid 12) := box27686_8_gram733_leftRows.map Grid.ofRows
private theorem box27686_8_gram733_left_eq : splitChild? row27686Orientation.signs box27686_8_gram733_run0 0 0 1 10 (146842405722272) false = box27686_8_gram733_left := by decide +kernel

private def box27686_8_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram733_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram733_right : Option (Grid 12) := box27686_8_gram733_rightRows.map Grid.ofRows
private theorem box27686_8_gram733_right_eq : splitChild? row27686Orientation.signs box27686_8_gram733_run0 0 0 1 10 (146842405722272) true = box27686_8_gram733_right := by decide +kernel

private def box27686_8_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram733_left.bind (run row27686Orientation.signs 9 0x93a898a3a9839873a341a94087a3a471a341))).map Grid.toRows)
private def box27686_8_gram734_run0 : Option (Grid 12) := box27686_8_gram734_run0Rows.map Grid.ofRows
private theorem box27686_8_gram734_run0_eq : (box27686_8_gram733_left.bind (run row27686Orientation.signs 9 0x93a898a3a9839873a341a94087a3a471a341)) = box27686_8_gram734_run0 := by decide +kernel

private theorem box27686_8_gram734_run : box27686_8_gram733_left.bind (run row27686Orientation.signs 9 0x93a898a3a9839873a341a94087a3a471a341) = box27686_8_gram734_run0 :=
  box27686_8_gram734_run0_eq

def box27686_8_gram734 : Tree 12 := .close 9 0x93a898a3a9839873a341a94087a3a471a341
private theorem box27686_8_gram734_checked : box27686_8_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram733_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram734_run (by decide +kernel)

private def box27686_8_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram733_right.bind (run row27686Orientation.signs 32 0x21656182826186b961a596a382a38193a9839873a273827352732173a6539143967263525371a34192a032a0a940914043a7a67597a387a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_8_gram735_run0 : Option (Grid 12) := box27686_8_gram735_run0Rows.map Grid.ofRows
private theorem box27686_8_gram735_run0_eq : (box27686_8_gram733_right.bind (run row27686Orientation.signs 32 0x21656182826186b961a596a382a38193a9839873a273827352732173a6539143967263525371a34192a032a0a940914043a7a67597a387a390a3a983a2735273a07375a1a471a051a341)) = box27686_8_gram735_run0 := by decide +kernel

private def box27686_8_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram735_run0.bind (run row27686Orientation.signs 5 0x21656182826186b961a5))).map Grid.toRows)
private def box27686_8_gram735_run32 : Option (Grid 12) := box27686_8_gram735_run32Rows.map Grid.ofRows
private theorem box27686_8_gram735_run32_eq : (box27686_8_gram735_run0.bind (run row27686Orientation.signs 5 0x21656182826186b961a5)) = box27686_8_gram735_run32 := by decide +kernel

private theorem box27686_8_gram735_run : box27686_8_gram733_right.bind (run row27686Orientation.signs 37 0x21656182826186b961a596a382a38193a9839873a273827352732173a6539143967263525371a34192a032a0a940914043a7a67597a387a390a3a983a2735273a07375a1a471a051a341) = box27686_8_gram735_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21656182826186b961a596a382a38193a9839873a273827352732173a6539143967263525371a34192a032a0a940914043a7a67597a387a390a3a983a2735273a07375a1a471a051a341 box27686_8_gram735_run0_eq (box27686_8_gram735_run32_eq)

def box27686_8_gram735 : Tree 12 := .close 37 0x21656182826186b961a596a382a38193a9839873a273827352732173a6539143967263525371a34192a032a0a940914043a7a67597a387a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_8_gram735_checked : box27686_8_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram733_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram735_run (by decide +kernel)

def box27686_8_gram733 : Tree 12 := .split 29 0x984084a787938493807376a26372a9409840974084a787a38493a2735371a051a34140313270a0738073507375a1a471a3716371437197317031 1 10 (146842405722272) box27686_8_gram734 box27686_8_gram735
private theorem box27686_8_gram733_checked : box27686_8_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram732_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram733_run box27686_8_gram733_left_eq box27686_8_gram733_right_eq box27686_8_gram734_checked box27686_8_gram735_checked

private def box27686_8_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram732_right.bind (run row27686Orientation.signs 13 0x2173765363725371403132705073914375a1a471637143717031))).map Grid.toRows)
private def box27686_8_gram736_run0 : Option (Grid 12) := box27686_8_gram736_run0Rows.map Grid.ofRows
private theorem box27686_8_gram736_run0_eq : (box27686_8_gram732_right.bind (run row27686Orientation.signs 13 0x2173765363725371403132705073914375a1a471637143717031)) = box27686_8_gram736_run0 := by decide +kernel

private theorem box27686_8_gram736_run : box27686_8_gram732_right.bind (run row27686Orientation.signs 13 0x2173765363725371403132705073914375a1a471637143717031) = box27686_8_gram736_run0 :=
  box27686_8_gram736_run0_eq

private def box27686_8_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram736_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram736_left : Option (Grid 12) := box27686_8_gram736_leftRows.map Grid.ofRows
private theorem box27686_8_gram736_left_eq : splitChild? row27686Orientation.signs box27686_8_gram736_run0 0 0 1 10 (146842405722272) false = box27686_8_gram736_left := by decide +kernel

private def box27686_8_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram736_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram736_right : Option (Grid 12) := box27686_8_gram736_rightRows.map Grid.ofRows
private theorem box27686_8_gram736_right_eq : splitChild? row27686Orientation.signs box27686_8_gram736_run0 0 0 1 10 (146842405722272) true = box27686_8_gram736_right := by decide +kernel

private def box27686_8_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram736_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a598a396a38193987396729571a621862192a0a9409740914061a597a387a392a382a390a3a983a2738273a073a65363525371a341a940984084a7a67587a380a3527375a1a471a371a051a341))).map Grid.toRows)
private def box27686_8_gram737_run0 : Option (Grid 12) := box27686_8_gram737_run0Rows.map Grid.ofRows
private theorem box27686_8_gram737_run0_eq : (box27686_8_gram736_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a598a396a38193987396729571a621862192a0a9409740914061a597a387a392a382a390a3a983a2738273a073a65363525371a341a940984084a7a67587a380a3527375a1a471a371a051a341)) = box27686_8_gram737_run0 := by decide +kernel

private def box27686_8_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram737_run0.bind (run row27686Orientation.signs 11 0x862186b996b896a561a598a396a38193987396729571))).map Grid.toRows)
private def box27686_8_gram737_run32 : Option (Grid 12) := box27686_8_gram737_run32Rows.map Grid.ofRows
private theorem box27686_8_gram737_run32_eq : (box27686_8_gram737_run0.bind (run row27686Orientation.signs 11 0x862186b996b896a561a598a396a38193987396729571)) = box27686_8_gram737_run32 := by decide +kernel

private theorem box27686_8_gram737_run : box27686_8_gram736_left.bind (run row27686Orientation.signs 43 0x862186b996b896a561a598a396a38193987396729571a621862192a0a9409740914061a597a387a392a382a390a3a983a2738273a073a65363525371a341a940984084a7a67587a380a3527375a1a471a371a051a341) = box27686_8_gram737_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862186b996b896a561a598a396a38193987396729571a621862192a0a9409740914061a597a387a392a382a390a3a983a2738273a073a65363525371a341a940984084a7a67587a380a3527375a1a471a371a051a341 box27686_8_gram737_run0_eq (box27686_8_gram737_run32_eq)

def box27686_8_gram737 : Tree 12 := .close 43 0x862186b996b896a561a598a396a38193987396729571a621862192a0a9409740914061a597a387a392a382a390a3a983a2738273a073a65363525371a341a940984084a7a67587a380a3527375a1a471a371a051a341
private theorem box27686_8_gram737_checked : box27686_8_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram736_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram737_run (by decide +kernel)

private def box27686_8_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram736_right.bind (run row27686Orientation.signs 32 0x218661a5a67575a382a3a273827381732173a38287328261a621862132a086b996a561a58193a9839873a2738273217396719571a3419731a62132a0a94098409740914084a743a761a587a382a380a3a2732173a653765391439043635253719741a341403132a043a7a675a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_8_gram738_run0 : Option (Grid 12) := box27686_8_gram738_run0Rows.map Grid.ofRows
private theorem box27686_8_gram738_run0_eq : (box27686_8_gram736_right.bind (run row27686Orientation.signs 32 0x218661a5a67575a382a3a273827381732173a38287328261a621862132a086b996a561a58193a9839873a2738273217396719571a3419731a62132a0a94098409740914084a743a761a587a382a380a3a2732173a653765391439043635253719741a341403132a043a7a675a2735273a07375a1a471a051a341)) = box27686_8_gram738_run0 := by decide +kernel

private def box27686_8_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram738_run0.bind (run row27686Orientation.signs 29 0x218661a5a67575a382a3a273827381732173a38287328261a621862132a086b996a561a58193a9839873a2738273217396719571a3419731a621))).map Grid.toRows)
private def box27686_8_gram738_run32 : Option (Grid 12) := box27686_8_gram738_run32Rows.map Grid.ofRows
private theorem box27686_8_gram738_run32_eq : (box27686_8_gram738_run0.bind (run row27686Orientation.signs 29 0x218661a5a67575a382a3a273827381732173a38287328261a621862132a086b996a561a58193a9839873a2738273217396719571a3419731a621)) = box27686_8_gram738_run32 := by decide +kernel

private theorem box27686_8_gram738_run : box27686_8_gram736_right.bind (run row27686Orientation.signs 61 0x218661a5a67575a382a3a273827381732173a38287328261a621862132a086b996a561a58193a9839873a2738273217396719571a3419731a62132a0a94098409740914084a743a761a587a382a380a3a2732173a653765391439043635253719741a341403132a043a7a675a2735273a07375a1a471a051a341) = box27686_8_gram738_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x218661a5a67575a382a3a273827381732173a38287328261a621862132a086b996a561a58193a9839873a2738273217396719571a3419731a62132a0a94098409740914084a743a761a587a382a380a3a2732173a653765391439043635253719741a341403132a043a7a675a2735273a07375a1a471a051a341 box27686_8_gram738_run0_eq (box27686_8_gram738_run32_eq)

def box27686_8_gram738 : Tree 12 := .close 61 0x218661a5a67575a382a3a273827381732173a38287328261a621862132a086b996a561a58193a9839873a2738273217396719571a3419731a62132a0a94098409740914084a743a761a587a382a380a3a2732173a653765391439043635253719741a341403132a043a7a675a2735273a07375a1a471a051a341
private theorem box27686_8_gram738_checked : box27686_8_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram736_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram738_run (by decide +kernel)

def box27686_8_gram736 : Tree 12 := .split 13 0x2173765363725371403132705073914375a1a471637143717031 1 10 (146842405722272) box27686_8_gram737 box27686_8_gram738
private theorem box27686_8_gram736_checked : box27686_8_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram732_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram736_run box27686_8_gram736_left_eq box27686_8_gram736_right_eq box27686_8_gram737_checked box27686_8_gram738_checked

def box27686_8_gram732 : Tree 12 := .split 0 0x0 1 7 (-76512878925349) box27686_8_gram733 box27686_8_gram736
private theorem box27686_8_gram732_checked : box27686_8_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram726_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram732_run box27686_8_gram732_left_eq box27686_8_gram732_right_eq box27686_8_gram733_checked box27686_8_gram736_checked

def box27686_8_gram726 : Tree 12 := .split 0 0x0 3 7 (48810529857805) box27686_8_gram727 box27686_8_gram732
private theorem box27686_8_gram726_checked : box27686_8_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram718_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram726_run box27686_8_gram726_left_eq box27686_8_gram726_right_eq box27686_8_gram727_checked box27686_8_gram732_checked

def box27686_8_gram718 : Tree 12 := .split 8 0x9230954143a7a974a4715471a3717031 1 10 (135120817922785) box27686_8_gram719 box27686_8_gram726
theorem box27686_8_gram718_checked : box27686_8_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram704_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram718_run box27686_8_gram718_left_eq box27686_8_gram718_right_eq box27686_8_gram719_checked box27686_8_gram726_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
