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
private def box27686_27_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram766_left.bind (run row27686Orientation.signs 4 0x9230914343713270))).map Grid.toRows)
private def box27686_27_gram767_run0 : Option (Grid 12) := box27686_27_gram767_run0Rows.map Grid.ofRows
private theorem box27686_27_gram767_run0_eq : (box27686_27_gram766_left.bind (run row27686Orientation.signs 4 0x9230914343713270)) = box27686_27_gram767_run0 := by decide +kernel

private theorem box27686_27_gram767_run : box27686_27_gram766_left.bind (run row27686Orientation.signs 4 0x9230914343713270) = box27686_27_gram767_run0 :=
  box27686_27_gram767_run0_eq

private def box27686_27_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram767_run0 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram767_left : Option (Grid 12) := box27686_27_gram767_leftRows.map Grid.ofRows
private theorem box27686_27_gram767_left_eq : splitChild? row27686Orientation.signs box27686_27_gram767_run0 0 0 1 7 (-107299416468304) false = box27686_27_gram767_left := by decide +kernel

private def box27686_27_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram767_run0 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram767_right : Option (Grid 12) := box27686_27_gram767_rightRows.map Grid.ofRows
private theorem box27686_27_gram767_right_eq : splitChild? row27686Orientation.signs box27686_27_gram767_run0 0 0 1 7 (-107299416468304) true = box27686_27_gram767_right := by decide +kernel

private def box27686_27_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram767_left.bind (run row27686Orientation.signs 16 0x984084a7879384939073807398719740914087a34031a471a371437197417031))).map Grid.toRows)
private def box27686_27_gram768_run0 : Option (Grid 12) := box27686_27_gram768_run0Rows.map Grid.ofRows
private theorem box27686_27_gram768_run0_eq : (box27686_27_gram767_left.bind (run row27686Orientation.signs 16 0x984084a7879384939073807398719740914087a34031a471a371437197417031)) = box27686_27_gram768_run0 := by decide +kernel

private theorem box27686_27_gram768_run : box27686_27_gram767_left.bind (run row27686Orientation.signs 16 0x984084a7879384939073807398719740914087a34031a471a371437197417031) = box27686_27_gram768_run0 :=
  box27686_27_gram768_run0_eq

private def box27686_27_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram768_run0 0 0 1 10 (151925859858502) false).map Grid.toRows)
private def box27686_27_gram768_left : Option (Grid 12) := box27686_27_gram768_leftRows.map Grid.ofRows
private theorem box27686_27_gram768_left_eq : splitChild? row27686Orientation.signs box27686_27_gram768_run0 0 0 1 10 (151925859858502) false = box27686_27_gram768_left := by decide +kernel

private def box27686_27_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram768_run0 0 0 1 10 (151925859858502) true).map Grid.toRows)
private def box27686_27_gram768_right : Option (Grid 12) := box27686_27_gram768_rightRows.map Grid.ofRows
private theorem box27686_27_gram768_right_eq : splitChild? row27686Orientation.signs box27686_27_gram768_run0 0 0 1 10 (151925859858502) true = box27686_27_gram768_right := by decide +kernel

private def box27686_27_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram768_left.bind (run row27686Orientation.signs 5 0xa051507375a1a471a341))).map Grid.toRows)
private def box27686_27_gram769_run0 : Option (Grid 12) := box27686_27_gram769_run0Rows.map Grid.ofRows
private theorem box27686_27_gram769_run0_eq : (box27686_27_gram768_left.bind (run row27686Orientation.signs 5 0xa051507375a1a471a341)) = box27686_27_gram769_run0 := by decide +kernel

private theorem box27686_27_gram769_run : box27686_27_gram768_left.bind (run row27686Orientation.signs 5 0xa051507375a1a471a341) = box27686_27_gram769_run0 :=
  box27686_27_gram769_run0_eq

private def box27686_27_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram769_run0 0 0 3 7 (2865599171173) false).map Grid.toRows)
private def box27686_27_gram769_left : Option (Grid 12) := box27686_27_gram769_leftRows.map Grid.ofRows
private theorem box27686_27_gram769_left_eq : splitChild? row27686Orientation.signs box27686_27_gram769_run0 0 0 3 7 (2865599171173) false = box27686_27_gram769_left := by decide +kernel

private def box27686_27_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram769_run0 0 0 3 7 (2865599171173) true).map Grid.toRows)
private def box27686_27_gram769_right : Option (Grid 12) := box27686_27_gram769_rightRows.map Grid.ofRows
private theorem box27686_27_gram769_right_eq : splitChild? row27686Orientation.signs box27686_27_gram769_run0 0 0 3 7 (2865599171173) true = box27686_27_gram769_right := by decide +kernel

private def box27686_27_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram769_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b2a852b6b265b573b273ba32b73282b1a940b7a8b39752b6b1a5b265ba73b573b27382739073b732b397b26597a3b573a9b8b7a8b3988793ba81b781a9409740b198b19398739173817390739740b39887a38793a9839873a27352732173a0739073a34140313270974087a387939073537143717031))).map Grid.toRows)
private def box27686_27_gram770_run0 : Option (Grid 12) := box27686_27_gram770_run0Rows.map Grid.ofRows
private theorem box27686_27_gram770_run0_eq : (box27686_27_gram769_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b2a852b6b265b573b273ba32b73282b1a940b7a8b39752b6b1a5b265ba73b573b27382739073b732b397b26597a3b573a9b8b7a8b3988793ba81b781a9409740b198b19398739173817390739740b39887a38793a9839873a27352732173a0739073a34140313270974087a387939073537143717031)) = box27686_27_gram770_run0 := by decide +kernel

private def box27686_27_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram770_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b2a852b6b265b573b273ba32b73282b1a940b7a8b39752b6b1a5b265ba73b573b27382739073b732b397b26597a3b573a9b8b7a8b398))).map Grid.toRows)
private def box27686_27_gram770_run32 : Option (Grid 12) := box27686_27_gram770_run32Rows.map Grid.ofRows
private theorem box27686_27_gram770_run32_eq : (box27686_27_gram770_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b2a852b6b265b573b273ba32b73282b1a940b7a8b39752b6b1a5b265ba73b573b27382739073b732b397b26597a3b573a9b8b7a8b398)) = box27686_27_gram770_run32 := by decide +kernel

private theorem box27686_27_gram770_run : box27686_27_gram769_left.bind (run row27686Orientation.signs 64 0xb753b562b732b3a9a9b8b2a852b6b265b573b273ba32b73282b1a940b7a8b39752b6b1a5b265ba73b573b27382739073b732b397b26597a3b573a9b8b7a8b3988793ba81b781a9409740b198b19398739173817390739740b39887a38793a9839873a27352732173a0739073a34140313270974087a387939073537143717031) = box27686_27_gram770_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb753b562b732b3a9a9b8b2a852b6b265b573b273ba32b73282b1a940b7a8b39752b6b1a5b265ba73b573b27382739073b732b397b26597a3b573a9b8b7a8b3988793ba81b781a9409740b198b19398739173817390739740b39887a38793a9839873a27352732173a0739073a34140313270974087a387939073537143717031 box27686_27_gram770_run0_eq (box27686_27_gram770_run32_eq)

def box27686_27_gram770 : Tree 12 := .close 64 0xb753b562b732b3a9a9b8b2a852b6b265b573b273ba32b73282b1a940b7a8b39752b6b1a5b265ba73b573b27382739073b732b397b26597a3b573a9b8b7a8b3988793ba81b781a9409740b198b19398739173817390739740b39887a38793a9839873a27352732173a0739073a34140313270974087a387939073537143717031
private theorem box27686_27_gram770_checked : box27686_27_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram769_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram770_run (by decide +kernel)

private def box27686_27_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram769_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398739173817390739740b398879398739073974087a3a27352732173a0739073a34140313270974043717031))).map Grid.toRows)
private def box27686_27_gram771_run0 : Option (Grid 12) := box27686_27_gram771_run0Rows.map Grid.ofRows
private theorem box27686_27_gram771_run0_eq : (box27686_27_gram769_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398739173817390739740b398879398739073974087a3a27352732173a0739073a34140313270974043717031)) = box27686_27_gram771_run0 := by decide +kernel

private def box27686_27_gram771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram771_run0.bind (run row27686Orientation.signs 5 0xa152a25152b6b265b573))).map Grid.toRows)
private def box27686_27_gram771_run32 : Option (Grid 12) := box27686_27_gram771_run32Rows.map Grid.ofRows
private theorem box27686_27_gram771_run32_eq : (box27686_27_gram771_run0.bind (run row27686Orientation.signs 5 0xa152a25152b6b265b573)) = box27686_27_gram771_run32 := by decide +kernel

private theorem box27686_27_gram771_run : box27686_27_gram769_right.bind (run row27686Orientation.signs 37 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398739173817390739740b398879398739073974087a3a27352732173a0739073a34140313270974043717031) = box27686_27_gram771_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398739173817390739740b398879398739073974087a3a27352732173a0739073a34140313270974043717031 box27686_27_gram771_run0_eq (box27686_27_gram771_run32_eq)

def box27686_27_gram771 : Tree 12 := .close 37 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398739173817390739740b398879398739073974087a3a27352732173a0739073a34140313270974043717031
private theorem box27686_27_gram771_checked : box27686_27_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram769_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram771_run (by decide +kernel)

def box27686_27_gram769 : Tree 12 := .split 5 0xa051507375a1a471a341 3 7 (2865599171173) box27686_27_gram770 box27686_27_gram771
private theorem box27686_27_gram769_checked : box27686_27_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram768_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram769_run box27686_27_gram769_left_eq box27686_27_gram769_right_eq box27686_27_gram770_checked box27686_27_gram771_checked

private def box27686_27_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram768_right.bind (run row27686Orientation.signs 2 0x75a1a341))).map Grid.toRows)
private def box27686_27_gram772_run0 : Option (Grid 12) := box27686_27_gram772_run0Rows.map Grid.ofRows
private theorem box27686_27_gram772_run0_eq : (box27686_27_gram768_right.bind (run row27686Orientation.signs 2 0x75a1a341)) = box27686_27_gram772_run0 := by decide +kernel

private theorem box27686_27_gram772_run : box27686_27_gram768_right.bind (run row27686Orientation.signs 2 0x75a1a341) = box27686_27_gram772_run0 :=
  box27686_27_gram772_run0_eq

private def box27686_27_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram772_run0 0 0 3 7 (2865599171173) false).map Grid.toRows)
private def box27686_27_gram772_left : Option (Grid 12) := box27686_27_gram772_leftRows.map Grid.ofRows
private theorem box27686_27_gram772_left_eq : splitChild? row27686Orientation.signs box27686_27_gram772_run0 0 0 3 7 (2865599171173) false = box27686_27_gram772_left := by decide +kernel

private def box27686_27_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram772_run0 0 0 3 7 (2865599171173) true).map Grid.toRows)
private def box27686_27_gram772_right : Option (Grid 12) := box27686_27_gram772_rightRows.map Grid.ofRows
private theorem box27686_27_gram772_right_eq : splitChild? row27686Orientation.signs box27686_27_gram772_run0 0 0 3 7 (2865599171173) true = box27686_27_gram772_right := by decide +kernel

private def box27686_27_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram772_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba8398739740b3989873a27352739173817340313270974087a375a38793907343717031))).map Grid.toRows)
private def box27686_27_gram773_run0 : Option (Grid 12) := box27686_27_gram773_run0Rows.map Grid.ofRows
private theorem box27686_27_gram773_run0_eq : (box27686_27_gram772_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba8398739740b3989873a27352739173817340313270974087a375a38793907343717031)) = box27686_27_gram773_run0 := by decide +kernel

private def box27686_27_gram773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram773_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_27_gram773_run32 : Option (Grid 12) := box27686_27_gram773_run32Rows.map Grid.ofRows
private theorem box27686_27_gram773_run32_eq : (box27686_27_gram773_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_27_gram773_run32 := by decide +kernel

private theorem box27686_27_gram773_run : box27686_27_gram772_left.bind (run row27686Orientation.signs 33 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba8398739740b3989873a27352739173817340313270974087a375a38793907343717031) = box27686_27_gram773_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba8398739740b3989873a27352739173817340313270974087a375a38793907343717031 box27686_27_gram773_run0_eq (box27686_27_gram773_run32_eq)

def box27686_27_gram773 : Tree 12 := .close 33 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba8398739740b3989873a27352739173817340313270974087a375a38793907343717031
private theorem box27686_27_gram773_checked : box27686_27_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram772_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram773_run (by decide +kernel)

private def box27686_27_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram772_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b265b573ba81b781b7a8b398b1988793b193ba8398735273917381739740b39887a375a39873a34140313270974087a387939073537143717031))).map Grid.toRows)
private def box27686_27_gram774_run0 : Option (Grid 12) := box27686_27_gram774_run0Rows.map Grid.ofRows
private theorem box27686_27_gram774_run0_eq : (box27686_27_gram772_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b265b573ba81b781b7a8b398b1988793b193ba8398735273917381739740b39887a375a39873a34140313270974087a387939073537143717031)) = box27686_27_gram774_run0 := by decide +kernel

private def box27686_27_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram774_run0.bind (run row27686Orientation.signs 2 0x52b6b573))).map Grid.toRows)
private def box27686_27_gram774_run32 : Option (Grid 12) := box27686_27_gram774_run32Rows.map Grid.ofRows
private theorem box27686_27_gram774_run32_eq : (box27686_27_gram774_run0.bind (run row27686Orientation.signs 2 0x52b6b573)) = box27686_27_gram774_run32 := by decide +kernel

private theorem box27686_27_gram774_run : box27686_27_gram772_right.bind (run row27686Orientation.signs 34 0x52b6b573b273b732b7a8b265b573ba81b781b7a8b398b1988793b193ba8398735273917381739740b39887a375a39873a34140313270974087a387939073537143717031) = box27686_27_gram774_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b573b273b732b7a8b265b573ba81b781b7a8b398b1988793b193ba8398735273917381739740b39887a375a39873a34140313270974087a387939073537143717031 box27686_27_gram774_run0_eq (box27686_27_gram774_run32_eq)

def box27686_27_gram774 : Tree 12 := .close 34 0x52b6b573b273b732b7a8b265b573ba81b781b7a8b398b1988793b193ba8398735273917381739740b39887a375a39873a34140313270974087a387939073537143717031
private theorem box27686_27_gram774_checked : box27686_27_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram772_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram774_run (by decide +kernel)

def box27686_27_gram772 : Tree 12 := .split 2 0x75a1a341 3 7 (2865599171173) box27686_27_gram773 box27686_27_gram774
private theorem box27686_27_gram772_checked : box27686_27_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram768_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram772_run box27686_27_gram772_left_eq box27686_27_gram772_right_eq box27686_27_gram773_checked box27686_27_gram774_checked

def box27686_27_gram768 : Tree 12 := .split 16 0x984084a7879384939073807398719740914087a34031a471a371437197417031 1 10 (151925859858502) box27686_27_gram769 box27686_27_gram772
private theorem box27686_27_gram768_checked : box27686_27_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram767_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram768_run box27686_27_gram768_left_eq box27686_27_gram768_right_eq box27686_27_gram769_checked box27686_27_gram772_checked

private def box27686_27_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram767_right.bind (run row27686Orientation.signs 16 0x98408493847198108073403184a787a3914387a1a471a3716371437197317031))).map Grid.toRows)
private def box27686_27_gram775_run0 : Option (Grid 12) := box27686_27_gram775_run0Rows.map Grid.ofRows
private theorem box27686_27_gram775_run0_eq : (box27686_27_gram767_right.bind (run row27686Orientation.signs 16 0x98408493847198108073403184a787a3914387a1a471a3716371437197317031)) = box27686_27_gram775_run0 := by decide +kernel

private theorem box27686_27_gram775_run : box27686_27_gram767_right.bind (run row27686Orientation.signs 16 0x98408493847198108073403184a787a3914387a1a471a3716371437197317031) = box27686_27_gram775_run0 :=
  box27686_27_gram775_run0_eq

private def box27686_27_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram775_run0 0 0 1 10 (151925859858502) false).map Grid.toRows)
private def box27686_27_gram775_left : Option (Grid 12) := box27686_27_gram775_leftRows.map Grid.ofRows
private theorem box27686_27_gram775_left_eq : splitChild? row27686Orientation.signs box27686_27_gram775_run0 0 0 1 10 (151925859858502) false = box27686_27_gram775_left := by decide +kernel

private def box27686_27_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram775_run0 0 0 1 10 (151925859858502) true).map Grid.toRows)
private def box27686_27_gram775_right : Option (Grid 12) := box27686_27_gram775_rightRows.map Grid.ofRows
private theorem box27686_27_gram775_right_eq : splitChild? row27686Orientation.signs box27686_27_gram775_run0 0 0 1 10 (151925859858502) true = box27686_27_gram775_right := by decide +kernel

private def box27686_27_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram775_left.bind (run row27686Orientation.signs 3 0x75a1a471a341))).map Grid.toRows)
private def box27686_27_gram776_run0 : Option (Grid 12) := box27686_27_gram776_run0Rows.map Grid.ofRows
private theorem box27686_27_gram776_run0_eq : (box27686_27_gram775_left.bind (run row27686Orientation.signs 3 0x75a1a471a341)) = box27686_27_gram776_run0 := by decide +kernel

private theorem box27686_27_gram776_run : box27686_27_gram775_left.bind (run row27686Orientation.signs 3 0x75a1a471a341) = box27686_27_gram776_run0 :=
  box27686_27_gram776_run0_eq

private def box27686_27_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram776_run0 0 0 3 7 (2865599171173) false).map Grid.toRows)
private def box27686_27_gram776_left : Option (Grid 12) := box27686_27_gram776_leftRows.map Grid.ofRows
private theorem box27686_27_gram776_left_eq : splitChild? row27686Orientation.signs box27686_27_gram776_run0 0 0 3 7 (2865599171173) false = box27686_27_gram776_left := by decide +kernel

private def box27686_27_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram776_run0 0 0 3 7 (2865599171173) true).map Grid.toRows)
private def box27686_27_gram776_right : Option (Grid 12) := box27686_27_gram776_rightRows.map Grid.ofRows
private theorem box27686_27_gram776_right_eq : splitChild? row27686Orientation.signs box27686_27_gram776_run0 0 0 3 7 (2865599171173) true = box27686_27_gram776_right := by decide +kernel

private def box27686_27_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram776_left.bind (run row27686Orientation.signs 31 0x61a5a62161a59873a621974061a5a62161a5a62161a5a65363526320527360525371503187a375a3a273527321735371a3414031327075a3537143717031))).map Grid.toRows)
private def box27686_27_gram777_run0 : Option (Grid 12) := box27686_27_gram777_run0Rows.map Grid.ofRows
private theorem box27686_27_gram777_run0_eq : (box27686_27_gram776_left.bind (run row27686Orientation.signs 31 0x61a5a62161a59873a621974061a5a62161a5a62161a5a65363526320527360525371503187a375a3a273527321735371a3414031327075a3537143717031)) = box27686_27_gram777_run0 := by decide +kernel

private theorem box27686_27_gram777_run : box27686_27_gram776_left.bind (run row27686Orientation.signs 31 0x61a5a62161a59873a621974061a5a62161a5a62161a5a65363526320527360525371503187a375a3a273527321735371a3414031327075a3537143717031) = box27686_27_gram777_run0 :=
  box27686_27_gram777_run0_eq

private def box27686_27_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram777_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram777_left : Option (Grid 12) := box27686_27_gram777_leftRows.map Grid.ofRows
private theorem box27686_27_gram777_left_eq : splitChild? row27686Orientation.signs box27686_27_gram777_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram777_left := by decide +kernel

private def box27686_27_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram777_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram777_right : Option (Grid 12) := box27686_27_gram777_rightRows.map Grid.ofRows
private theorem box27686_27_gram777_right_eq : splitChild? row27686Orientation.signs box27686_27_gram777_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram777_right := by decide +kernel

private def box27686_27_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram777_left.bind (run row27686Orientation.signs 32 0x98b696a59873957395625371a6219621862192a0a9409740914086b961a575a392a390a3a98398739673a2738273527381732173635296714031a6213270a940974061a587a3a27352732173a073765391439043635275a1a471a3716371537143717031a621))).map Grid.toRows)
private def box27686_27_gram778_run0 : Option (Grid 12) := box27686_27_gram778_run0Rows.map Grid.ofRows
private theorem box27686_27_gram778_run0_eq : (box27686_27_gram777_left.bind (run row27686Orientation.signs 32 0x98b696a59873957395625371a6219621862192a0a9409740914086b961a575a392a390a3a98398739673a2738273527381732173635296714031a6213270a940974061a587a3a27352732173a073765391439043635275a1a471a3716371537143717031a621)) = box27686_27_gram778_run0 := by decide +kernel

private def box27686_27_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram778_run0.bind (run row27686Orientation.signs 19 0x98b696a59873957395625371a6219621862192a0a9409740914086b961a575a392a390a3a983))).map Grid.toRows)
private def box27686_27_gram778_run32 : Option (Grid 12) := box27686_27_gram778_run32Rows.map Grid.ofRows
private theorem box27686_27_gram778_run32_eq : (box27686_27_gram778_run0.bind (run row27686Orientation.signs 19 0x98b696a59873957395625371a6219621862192a0a9409740914086b961a575a392a390a3a983)) = box27686_27_gram778_run32 := by decide +kernel

private theorem box27686_27_gram778_run : box27686_27_gram777_left.bind (run row27686Orientation.signs 51 0x98b696a59873957395625371a6219621862192a0a9409740914086b961a575a392a390a3a98398739673a2738273527381732173635296714031a6213270a940974061a587a3a27352732173a073765391439043635275a1a471a3716371537143717031a621) = box27686_27_gram778_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696a59873957395625371a6219621862192a0a9409740914086b961a575a392a390a3a98398739673a2738273527381732173635296714031a6213270a940974061a587a3a27352732173a073765391439043635275a1a471a3716371537143717031a621 box27686_27_gram778_run0_eq (box27686_27_gram778_run32_eq)

def box27686_27_gram778 : Tree 12 := .close 51 0x98b696a59873957395625371a6219621862192a0a9409740914086b961a575a392a390a3a98398739673a2738273527381732173635296714031a6213270a940974061a587a3a27352732173a073765391439043635275a1a471a3716371537143717031a621
private theorem box27686_27_gram778_checked : box27686_27_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram777_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram778_run (by decide +kernel)

private def box27686_27_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram777_right.bind (run row27686Orientation.signs 32 0x98b69873967363527632862176216321974086b961a587a390a398739673827352738173217376536352967153718741a3414031a6213270a940974061a587a375a38493a273527381732173a073765391439043635275a1a471a3716371537143717031a621))).map Grid.toRows)
private def box27686_27_gram779_run0 : Option (Grid 12) := box27686_27_gram779_run0Rows.map Grid.ofRows
private theorem box27686_27_gram779_run0_eq : (box27686_27_gram777_right.bind (run row27686Orientation.signs 32 0x98b69873967363527632862176216321974086b961a587a390a398739673827352738173217376536352967153718741a3414031a6213270a940974061a587a375a38493a273527381732173a073765391439043635275a1a471a3716371537143717031a621)) = box27686_27_gram779_run0 := by decide +kernel

private def box27686_27_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram779_run0.bind (run row27686Orientation.signs 19 0x98b69873967363527632862176216321974086b961a587a390a3987396738273527381732173))).map Grid.toRows)
private def box27686_27_gram779_run32 : Option (Grid 12) := box27686_27_gram779_run32Rows.map Grid.ofRows
private theorem box27686_27_gram779_run32_eq : (box27686_27_gram779_run0.bind (run row27686Orientation.signs 19 0x98b69873967363527632862176216321974086b961a587a390a3987396738273527381732173)) = box27686_27_gram779_run32 := by decide +kernel

private theorem box27686_27_gram779_run : box27686_27_gram777_right.bind (run row27686Orientation.signs 51 0x98b69873967363527632862176216321974086b961a587a390a398739673827352738173217376536352967153718741a3414031a6213270a940974061a587a375a38493a273527381732173a073765391439043635275a1a471a3716371537143717031a621) = box27686_27_gram779_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b69873967363527632862176216321974086b961a587a390a398739673827352738173217376536352967153718741a3414031a6213270a940974061a587a375a38493a273527381732173a073765391439043635275a1a471a3716371537143717031a621 box27686_27_gram779_run0_eq (box27686_27_gram779_run32_eq)

def box27686_27_gram779 : Tree 12 := .close 51 0x98b69873967363527632862176216321974086b961a587a390a398739673827352738173217376536352967153718741a3414031a6213270a940974061a587a375a38493a273527381732173a073765391439043635275a1a471a3716371537143717031a621
private theorem box27686_27_gram779_checked : box27686_27_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram777_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram779_run (by decide +kernel)

def box27686_27_gram777 : Tree 12 := .split 31 0x61a5a62161a59873a621974061a5a62161a5a62161a5a65363526320527360525371503187a375a3a273527321735371a3414031327075a3537143717031 1 7 (-101651607059011) box27686_27_gram778 box27686_27_gram779
private theorem box27686_27_gram777_checked : box27686_27_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram776_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram777_run box27686_27_gram777_left_eq box27686_27_gram777_right_eq box27686_27_gram778_checked box27686_27_gram779_checked

private def box27686_27_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram776_right.bind (run row27686Orientation.signs 21 0xb7949740b7839073a940b3988793987397409073974087a3a07390736372a34140313270974043717031))).map Grid.toRows)
private def box27686_27_gram780_run0 : Option (Grid 12) := box27686_27_gram780_run0Rows.map Grid.ofRows
private theorem box27686_27_gram780_run0_eq : (box27686_27_gram776_right.bind (run row27686Orientation.signs 21 0xb7949740b7839073a940b3988793987397409073974087a3a07390736372a34140313270974043717031)) = box27686_27_gram780_run0 := by decide +kernel

private theorem box27686_27_gram780_run : box27686_27_gram776_right.bind (run row27686Orientation.signs 21 0xb7949740b7839073a940b3988793987397409073974087a3a07390736372a34140313270974043717031) = box27686_27_gram780_run0 :=
  box27686_27_gram780_run0_eq

private def box27686_27_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram780_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram780_left : Option (Grid 12) := box27686_27_gram780_leftRows.map Grid.ofRows
private theorem box27686_27_gram780_left_eq : splitChild? row27686Orientation.signs box27686_27_gram780_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram780_left := by decide +kernel

private def box27686_27_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram780_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram780_right : Option (Grid 12) := box27686_27_gram780_rightRows.map Grid.ofRows
private theorem box27686_27_gram780_right_eq : splitChild? row27686Orientation.signs box27686_27_gram780_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram780_right := by decide +kernel

private def box27686_27_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram780_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273b3a9b398b794a9839873a3413270a940974087a390a3a983a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram781_run0 : Option (Grid 12) := box27686_27_gram781_run0Rows.map Grid.ofRows
private theorem box27686_27_gram781_run0_eq : (box27686_27_gram780_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273b3a9b398b794a9839873a3413270a940974087a390a3a983a07375a1a471a371537143717031)) = box27686_27_gram781_run0 := by decide +kernel

private theorem box27686_27_gram781_run : box27686_27_gram780_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573a2735273b3a9b398b794a9839873a3413270a940974087a390a3a983a07375a1a471a371537143717031) = box27686_27_gram781_run0 :=
  box27686_27_gram781_run0_eq

def box27686_27_gram781 : Tree 12 := .close 24 0x52b6b2a3b573a2735273b3a9b398b794a9839873a3413270a940974087a390a3a983a07375a1a471a371537143717031
private theorem box27686_27_gram781_checked : box27686_27_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram780_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram781_run (by decide +kernel)

private def box27686_27_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram780_right.bind (run row27686Orientation.signs 32 0x7632769196719761762163a996b863b8b39896a561a5a675b37575a3987395739173b792956296529571a6219621862192a09670a9409740914061a5b26587a392a390a3a983b573a2738273527381732173a073a6537653635260525371a34150314031327087a35273914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram782_run0 : Option (Grid 12) := box27686_27_gram782_run0Rows.map Grid.ofRows
private theorem box27686_27_gram782_run0_eq : (box27686_27_gram780_right.bind (run row27686Orientation.signs 32 0x7632769196719761762163a996b863b8b39896a561a5a675b37575a3987395739173b792956296529571a6219621862192a09670a9409740914061a5b26587a392a390a3a983b573a2738273527381732173a073a6537653635260525371a34150314031327087a35273914375a1a471a371537143717031)) = box27686_27_gram782_run0 := by decide +kernel

private def box27686_27_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram782_run0.bind (run row27686Orientation.signs 28 0x7632769196719761762163a996b863b8b39896a561a5a675b37575a3987395739173b792956296529571a6219621862192a09670a9409740))).map Grid.toRows)
private def box27686_27_gram782_run32 : Option (Grid 12) := box27686_27_gram782_run32Rows.map Grid.ofRows
private theorem box27686_27_gram782_run32_eq : (box27686_27_gram782_run0.bind (run row27686Orientation.signs 28 0x7632769196719761762163a996b863b8b39896a561a5a675b37575a3987395739173b792956296529571a6219621862192a09670a9409740)) = box27686_27_gram782_run32 := by decide +kernel

private theorem box27686_27_gram782_run : box27686_27_gram780_right.bind (run row27686Orientation.signs 60 0x7632769196719761762163a996b863b8b39896a561a5a675b37575a3987395739173b792956296529571a6219621862192a09670a9409740914061a5b26587a392a390a3a983b573a2738273527381732173a073a6537653635260525371a34150314031327087a35273914375a1a471a371537143717031) = box27686_27_gram782_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x7632769196719761762163a996b863b8b39896a561a5a675b37575a3987395739173b792956296529571a6219621862192a09670a9409740914061a5b26587a392a390a3a983b573a2738273527381732173a073a6537653635260525371a34150314031327087a35273914375a1a471a371537143717031 box27686_27_gram782_run0_eq (box27686_27_gram782_run32_eq)

def box27686_27_gram782 : Tree 12 := .close 60 0x7632769196719761762163a996b863b8b39896a561a5a675b37575a3987395739173b792956296529571a6219621862192a09670a9409740914061a5b26587a392a390a3a983b573a2738273527381732173a073a6537653635260525371a34150314031327087a35273914375a1a471a371537143717031
private theorem box27686_27_gram782_checked : box27686_27_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram780_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram782_run (by decide +kernel)

def box27686_27_gram780 : Tree 12 := .split 21 0xb7949740b7839073a940b3988793987397409073974087a3a07390736372a34140313270974043717031 1 7 (-101651607059011) box27686_27_gram781 box27686_27_gram782
private theorem box27686_27_gram780_checked : box27686_27_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram780_run box27686_27_gram780_left_eq box27686_27_gram780_right_eq box27686_27_gram781_checked box27686_27_gram782_checked

def box27686_27_gram776 : Tree 12 := .split 3 0x75a1a471a341 3 7 (2865599171173) box27686_27_gram777 box27686_27_gram780
private theorem box27686_27_gram776_checked : box27686_27_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram775_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram776_run box27686_27_gram776_left_eq box27686_27_gram776_right_eq box27686_27_gram777_checked box27686_27_gram780_checked

private def box27686_27_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram775_right.bind (run row27686Orientation.signs 13 0xa94090a3a0515031a94075a3a07350735371a341a98375a1a471))).map Grid.toRows)
private def box27686_27_gram783_run0 : Option (Grid 12) := box27686_27_gram783_run0Rows.map Grid.ofRows
private theorem box27686_27_gram783_run0_eq : (box27686_27_gram775_right.bind (run row27686Orientation.signs 13 0xa94090a3a0515031a94075a3a07350735371a341a98375a1a471)) = box27686_27_gram783_run0 := by decide +kernel

private theorem box27686_27_gram783_run : box27686_27_gram775_right.bind (run row27686Orientation.signs 13 0xa94090a3a0515031a94075a3a07350735371a341a98375a1a471) = box27686_27_gram783_run0 :=
  box27686_27_gram783_run0_eq

private def box27686_27_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram783_run0 0 0 3 7 (2865599171173) false).map Grid.toRows)
private def box27686_27_gram783_left : Option (Grid 12) := box27686_27_gram783_leftRows.map Grid.ofRows
private theorem box27686_27_gram783_left_eq : splitChild? row27686Orientation.signs box27686_27_gram783_run0 0 0 3 7 (2865599171173) false = box27686_27_gram783_left := by decide +kernel

private def box27686_27_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram783_run0 0 0 3 7 (2865599171173) true).map Grid.toRows)
private def box27686_27_gram783_right : Option (Grid 12) := box27686_27_gram783_rightRows.map Grid.ofRows
private theorem box27686_27_gram783_right_eq : splitChild? row27686Orientation.signs box27686_27_gram783_run0 0 0 3 7 (2865599171173) true = box27686_27_gram783_right := by decide +kernel

private def box27686_27_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram783_left.bind (run row27686Orientation.signs 32 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a390a3b5739573a2738273527381732173b79287a196715371a62132a0b7a8b39861a5a675b265ba839873b573a2735273917381732173a6537692635292a032a0a940974091406320b3a8b398b79487a375a392a390a3b7839873a273527360525371a341503140313270a940974087a375a390a35273a0735371437170313270))).map Grid.toRows)
private def box27686_27_gram784_run0 : Option (Grid 12) := box27686_27_gram784_run0Rows.map Grid.ofRows
private theorem box27686_27_gram784_run0_eq : (box27686_27_gram783_left.bind (run row27686Orientation.signs 32 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a390a3b5739573a2738273527381732173b79287a196715371a62132a0b7a8b39861a5a675b265ba839873b573a2735273917381732173a6537692635292a032a0a940974091406320b3a8b398b79487a375a392a390a3b7839873a273527360525371a341503140313270a940974087a375a390a35273a0735371437170313270)) = box27686_27_gram784_run0 := by decide +kernel

private def box27686_27_gram784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram784_run0.bind (run row27686Orientation.signs 32 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a390a3b5739573a2738273527381732173b79287a196715371a62132a0b7a8b39861a5a675b265ba839873b573a2735273917381732173a6537692635292a032a0))).map Grid.toRows)
private def box27686_27_gram784_run32 : Option (Grid 12) := box27686_27_gram784_run32Rows.map Grid.ofRows
private theorem box27686_27_gram784_run32_eq : (box27686_27_gram784_run0.bind (run row27686Orientation.signs 32 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a390a3b5739573a2738273527381732173b79287a196715371a62132a0b7a8b39861a5a675b265ba839873b573a2735273917381732173a6537692635292a032a0)) = box27686_27_gram784_run32 := by decide +kernel

private def box27686_27_gram784_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram784_run32.bind (run row27686Orientation.signs 32 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a3))).map Grid.toRows)
private def box27686_27_gram784_run64 : Option (Grid 12) := box27686_27_gram784_run64Rows.map Grid.ofRows
private theorem box27686_27_gram784_run64_eq : (box27686_27_gram784_run32.bind (run row27686Orientation.signs 32 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a3)) = box27686_27_gram784_run64 := by decide +kernel

private def box27686_27_gram784_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram784_run64.bind (run row27686Orientation.signs 5 0x219691a561a59265a673))).map Grid.toRows)
private def box27686_27_gram784_run96 : Option (Grid 12) := box27686_27_gram784_run96Rows.map Grid.ofRows
private theorem box27686_27_gram784_run96_eq : (box27686_27_gram784_run64.bind (run row27686Orientation.signs 5 0x219691a561a59265a673)) = box27686_27_gram784_run96 := by decide +kernel

private theorem box27686_27_gram784_run : box27686_27_gram783_left.bind (run row27686Orientation.signs 101 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a390a3b5739573a2738273527381732173b79287a196715371a62132a0b7a8b39861a5a675b265ba839873b573a2735273917381732173a6537692635292a032a0a940974091406320b3a8b398b79487a375a392a390a3b7839873a273527360525371a341503140313270a940974087a375a390a35273a0735371437170313270) = box27686_27_gram784_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a390a3b5739573a2738273527381732173b79287a196715371a62132a0b7a8b39861a5a675b265ba839873b573a2735273917381732173a6537692635292a032a0a940974091406320b3a8b398b79487a375a392a390a3b7839873a273527360525371a341503140313270a940974087a375a390a35273a0735371437170313270 box27686_27_gram784_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a390a3b5739573a2738273527381732173b79287a196715371a62132a0b7a8b39861a5a675b265ba839873b573a2735273917381732173a6537692635292a032a0 box27686_27_gram784_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a3 box27686_27_gram784_run64_eq (box27686_27_gram784_run96_eq)))

def box27686_27_gram784 : Tree 12 := .close 101 0x219691a561a59265a6739673527397537653956296527632632163b996b895b661a5b37592a39673b5732173b792769263529671a621862192a032a0a940974086b9b7a861a5b26592a390a3b5739573a2738273527381732173b79287a196715371a62132a0b7a8b39861a5a675b265ba839873b573a2735273917381732173a6537692635292a032a0a940974091406320b3a8b398b79487a375a392a390a3b7839873a273527360525371a341503140313270a940974087a375a390a35273a0735371437170313270
private theorem box27686_27_gram784_checked : box27686_27_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram783_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram784_run (by decide +kernel)

private def box27686_27_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram783_right.bind (run row27686Orientation.signs 32 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a94097409140b7a8b39861a5a675b26592a390a38793ba839873b5739173a653769263529670a94097406320b398b79492a390a3b78398738273527360a27692605287a1503192a0a9409740b3a8b39887a375a392a390a39873a2735273817321735371a051a341503140313270a940974087a375a390a3a0736371537143717031))).map Grid.toRows)
private def box27686_27_gram785_run0 : Option (Grid 12) := box27686_27_gram785_run0Rows.map Grid.ofRows
private theorem box27686_27_gram785_run0_eq : (box27686_27_gram783_right.bind (run row27686Orientation.signs 32 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a94097409140b7a8b39861a5a675b26592a390a38793ba839873b5739173a653769263529670a94097406320b398b79492a390a3b78398738273527360a27692605287a1503192a0a9409740b3a8b39887a375a392a390a39873a2735273817321735371a051a341503140313270a940974087a375a390a3a0736371537143717031)) = box27686_27_gram785_run0 := by decide +kernel

private def box27686_27_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram785_run0.bind (run row27686Orientation.signs 32 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a94097409140b7a8b39861a5a675b26592a390a38793ba839873b5739173a653769263529670a94097406320b398b79492a390a3b78398738273527360a276926052))).map Grid.toRows)
private def box27686_27_gram785_run32 : Option (Grid 12) := box27686_27_gram785_run32Rows.map Grid.ofRows
private theorem box27686_27_gram785_run32_eq : (box27686_27_gram785_run0.bind (run row27686Orientation.signs 32 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a94097409140b7a8b39861a5a675b26592a390a38793ba839873b5739173a653769263529670a94097406320b398b79492a390a3b78398738273527360a276926052)) = box27686_27_gram785_run32 := by decide +kernel

private def box27686_27_gram785_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram785_run32.bind (run row27686Orientation.signs 32 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a940))).map Grid.toRows)
private def box27686_27_gram785_run64 : Option (Grid 12) := box27686_27_gram785_run64Rows.map Grid.ofRows
private theorem box27686_27_gram785_run64_eq : (box27686_27_gram785_run32.bind (run row27686Orientation.signs 32 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a940)) = box27686_27_gram785_run64 := by decide +kernel

private def box27686_27_gram785_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram785_run64.bind (run row27686Orientation.signs 12 0x763276919761326163a9a9b896b898b661a5ba939673a653))).map Grid.toRows)
private def box27686_27_gram785_run96 : Option (Grid 12) := box27686_27_gram785_run96Rows.map Grid.ofRows
private theorem box27686_27_gram785_run96_eq : (box27686_27_gram785_run64.bind (run row27686Orientation.signs 12 0x763276919761326163a9a9b896b898b661a5ba939673a653)) = box27686_27_gram785_run96 := by decide +kernel

private theorem box27686_27_gram785_run : box27686_27_gram783_right.bind (run row27686Orientation.signs 108 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a94097409140b7a8b39861a5a675b26592a390a38793ba839873b5739173a653769263529670a94097406320b398b79492a390a3b78398738273527360a27692605287a1503192a0a9409740b3a8b39887a375a392a390a39873a2735273817321735371a051a341503140313270a940974087a375a390a3a0736371537143717031) = box27686_27_gram785_run96 :=
  run_from_eq row27686Orientation.signs 32 76 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a94097409140b7a8b39861a5a675b26592a390a38793ba839873b5739173a653769263529670a94097406320b398b79492a390a3b78398738273527360a27692605287a1503192a0a9409740b3a8b39887a375a392a390a39873a2735273817321735371a051a341503140313270a940974087a375a390a3a0736371537143717031 box27686_27_gram785_run0_eq (run_from_eq row27686Orientation.signs 32 44 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a94097409140b7a8b39861a5a675b26592a390a38793ba839873b5739173a653769263529670a94097406320b398b79492a390a3b78398738273527360a276926052 box27686_27_gram785_run32_eq (run_from_eq row27686Orientation.signs 32 12 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a940 box27686_27_gram785_run64_eq (box27686_27_gram785_run96_eq)))

def box27686_27_gram785 : Tree 12 := .close 108 0x763276919761326163a9a9b896b898b661a5ba939673a653ba927632a6218621632186b963b996b861a5b37596a3b7929671a6218621632192a0a940974086b961a5b26592a390a3b57352738173b79296715371a621a94097409140b7a8b39861a5a675b26592a390a38793ba839873b5739173a653769263529670a94097406320b398b79492a390a3b78398738273527360a27692605287a1503192a0a9409740b3a8b39887a375a392a390a39873a2735273817321735371a051a341503140313270a940974087a375a390a3a0736371537143717031
private theorem box27686_27_gram785_checked : box27686_27_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram783_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram785_run (by decide +kernel)

def box27686_27_gram783 : Tree 12 := .split 13 0xa94090a3a0515031a94075a3a07350735371a341a98375a1a471 3 7 (2865599171173) box27686_27_gram784 box27686_27_gram785
private theorem box27686_27_gram783_checked : box27686_27_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram775_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram783_run box27686_27_gram783_left_eq box27686_27_gram783_right_eq box27686_27_gram784_checked box27686_27_gram785_checked

def box27686_27_gram775 : Tree 12 := .split 16 0x98408493847198108073403184a787a3914387a1a471a3716371437197317031 1 10 (151925859858502) box27686_27_gram776 box27686_27_gram783
private theorem box27686_27_gram775_checked : box27686_27_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram767_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram775_run box27686_27_gram775_left_eq box27686_27_gram775_right_eq box27686_27_gram776_checked box27686_27_gram783_checked

def box27686_27_gram767 : Tree 12 := .split 4 0x9230914343713270 1 7 (-107299416468304) box27686_27_gram768 box27686_27_gram775
theorem box27686_27_gram767_checked : box27686_27_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram766_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram767_run box27686_27_gram767_left_eq box27686_27_gram767_right_eq box27686_27_gram768_checked box27686_27_gram775_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
