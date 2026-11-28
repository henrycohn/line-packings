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
private def box27686_27_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram766_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_27_gram786_run0 : Option (Grid 12) := box27686_27_gram786_run0Rows.map Grid.ofRows
private theorem box27686_27_gram786_run0_eq : (box27686_27_gram766_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_27_gram786_run0 := by decide +kernel

private theorem box27686_27_gram786_run : box27686_27_gram766_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_27_gram786_run0 :=
  box27686_27_gram786_run0_eq

private def box27686_27_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram786_run0 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram786_left : Option (Grid 12) := box27686_27_gram786_leftRows.map Grid.ofRows
private theorem box27686_27_gram786_left_eq : splitChild? row27686Orientation.signs box27686_27_gram786_run0 0 0 1 7 (-107299416468304) false = box27686_27_gram786_left := by decide +kernel

private def box27686_27_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram786_run0 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram786_right : Option (Grid 12) := box27686_27_gram786_rightRows.map Grid.ofRows
private theorem box27686_27_gram786_right_eq : splitChild? row27686Orientation.signs box27686_27_gram786_run0 0 0 1 7 (-107299416468304) true = box27686_27_gram786_right := by decide +kernel

private def box27686_27_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram786_left.bind (run row27686Orientation.signs 16 0x984097408493907380738471974084a787a3a34140315073a471437197417031))).map Grid.toRows)
private def box27686_27_gram787_run0 : Option (Grid 12) := box27686_27_gram787_run0Rows.map Grid.ofRows
private theorem box27686_27_gram787_run0_eq : (box27686_27_gram786_left.bind (run row27686Orientation.signs 16 0x984097408493907380738471974084a787a3a34140315073a471437197417031)) = box27686_27_gram787_run0 := by decide +kernel

private theorem box27686_27_gram787_run : box27686_27_gram786_left.bind (run row27686Orientation.signs 16 0x984097408493907380738471974084a787a3a34140315073a471437197417031) = box27686_27_gram787_run0 :=
  box27686_27_gram787_run0_eq

private def box27686_27_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram787_run0 0 0 1 10 (151925859858502) false).map Grid.toRows)
private def box27686_27_gram787_left : Option (Grid 12) := box27686_27_gram787_leftRows.map Grid.ofRows
private theorem box27686_27_gram787_left_eq : splitChild? row27686Orientation.signs box27686_27_gram787_run0 0 0 1 10 (151925859858502) false = box27686_27_gram787_left := by decide +kernel

private def box27686_27_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram787_run0 0 0 1 10 (151925859858502) true).map Grid.toRows)
private def box27686_27_gram787_right : Option (Grid 12) := box27686_27_gram787_rightRows.map Grid.ofRows
private theorem box27686_27_gram787_right_eq : splitChild? row27686Orientation.signs box27686_27_gram787_run0 0 0 1 10 (151925859858502) true = box27686_27_gram787_right := by decide +kernel

private def box27686_27_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram787_left.bind (run row27686Orientation.signs 3 0x75a1a471a051))).map Grid.toRows)
private def box27686_27_gram788_run0 : Option (Grid 12) := box27686_27_gram788_run0Rows.map Grid.ofRows
private theorem box27686_27_gram788_run0_eq : (box27686_27_gram787_left.bind (run row27686Orientation.signs 3 0x75a1a471a051)) = box27686_27_gram788_run0 := by decide +kernel

private theorem box27686_27_gram788_run : box27686_27_gram787_left.bind (run row27686Orientation.signs 3 0x75a1a471a051) = box27686_27_gram788_run0 :=
  box27686_27_gram788_run0_eq

private def box27686_27_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram788_run0 0 0 3 7 (14642421266281) false).map Grid.toRows)
private def box27686_27_gram788_left : Option (Grid 12) := box27686_27_gram788_leftRows.map Grid.ofRows
private theorem box27686_27_gram788_left_eq : splitChild? row27686Orientation.signs box27686_27_gram788_run0 0 0 3 7 (14642421266281) false = box27686_27_gram788_left := by decide +kernel

private def box27686_27_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram788_run0 0 0 3 7 (14642421266281) true).map Grid.toRows)
private def box27686_27_gram788_right : Option (Grid 12) := box27686_27_gram788_rightRows.map Grid.ofRows
private theorem box27686_27_gram788_right_eq : splitChild? row27686Orientation.signs box27686_27_gram788_run0 0 0 3 7 (14642421266281) true = box27686_27_gram788_right := by decide +kernel

private def box27686_27_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram788_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a88793b7839873ba81a940b3a9b198b19381739073a9409740b39887a38793a983987352739173a0739073a34140313270974087a3879343717031))).map Grid.toRows)
private def box27686_27_gram789_run0 : Option (Grid 12) := box27686_27_gram789_run0Rows.map Grid.ofRows
private theorem box27686_27_gram789_run0_eq : (box27686_27_gram788_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a88793b7839873ba81a940b3a9b198b19381739073a9409740b39887a38793a983987352739173a0739073a34140313270974087a3879343717031)) = box27686_27_gram789_run0 := by decide +kernel

private def box27686_27_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram789_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273))).map Grid.toRows)
private def box27686_27_gram789_run32 : Option (Grid 12) := box27686_27_gram789_run32Rows.map Grid.ofRows
private theorem box27686_27_gram789_run32_eq : (box27686_27_gram789_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273)) = box27686_27_gram789_run32 := by decide +kernel

private theorem box27686_27_gram789_run : box27686_27_gram788_left.bind (run row27686Orientation.signs 36 0x52b6b265b573b273b3a9a9b8b7a88793b7839873ba81a940b3a9b198b19381739073a9409740b39887a38793a983987352739173a0739073a34140313270974087a3879343717031) = box27686_27_gram789_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b573b273b3a9a9b8b7a88793b7839873ba81a940b3a9b198b19381739073a9409740b39887a38793a983987352739173a0739073a34140313270974087a3879343717031 box27686_27_gram789_run0_eq (box27686_27_gram789_run32_eq)

def box27686_27_gram789 : Tree 12 := .close 36 0x52b6b265b573b273b3a9a9b8b7a88793b7839873ba81a940b3a9b198b19381739073a9409740b39887a38793a983987352739173a0739073a34140313270974087a3879343717031
private theorem box27686_27_gram789_checked : box27686_27_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram788_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram789_run (by decide +kernel)

private def box27686_27_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram788_right.bind (run row27686Orientation.signs 31 0x52b6b265b2a3ba73b573b3a9b7a88793ba83b783a9409740b3a9b3988793a9839873a2735273a073a34140313270a94087a38793a0739073537143717031))).map Grid.toRows)
private def box27686_27_gram790_run0 : Option (Grid 12) := box27686_27_gram790_run0Rows.map Grid.ofRows
private theorem box27686_27_gram790_run0_eq : (box27686_27_gram788_right.bind (run row27686Orientation.signs 31 0x52b6b265b2a3ba73b573b3a9b7a88793ba83b783a9409740b3a9b3988793a9839873a2735273a073a34140313270a94087a38793a0739073537143717031)) = box27686_27_gram790_run0 := by decide +kernel

private theorem box27686_27_gram790_run : box27686_27_gram788_right.bind (run row27686Orientation.signs 31 0x52b6b265b2a3ba73b573b3a9b7a88793ba83b783a9409740b3a9b3988793a9839873a2735273a073a34140313270a94087a38793a0739073537143717031) = box27686_27_gram790_run0 :=
  box27686_27_gram790_run0_eq

def box27686_27_gram790 : Tree 12 := .close 31 0x52b6b265b2a3ba73b573b3a9b7a88793ba83b783a9409740b3a9b3988793a9839873a2735273a073a34140313270a94087a38793a0739073537143717031
private theorem box27686_27_gram790_checked : box27686_27_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram788_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram790_run (by decide +kernel)

def box27686_27_gram788 : Tree 12 := .split 3 0x75a1a471a051 3 7 (14642421266281) box27686_27_gram789 box27686_27_gram790
private theorem box27686_27_gram788_checked : box27686_27_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram787_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram788_run box27686_27_gram788_left_eq box27686_27_gram788_right_eq box27686_27_gram789_checked box27686_27_gram790_checked

private def box27686_27_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram787_right.bind (run row27686Orientation.signs 3 0x87a3a341a471))).map Grid.toRows)
private def box27686_27_gram791_run0 : Option (Grid 12) := box27686_27_gram791_run0Rows.map Grid.ofRows
private theorem box27686_27_gram791_run0_eq : (box27686_27_gram787_right.bind (run row27686Orientation.signs 3 0x87a3a341a471)) = box27686_27_gram791_run0 := by decide +kernel

private theorem box27686_27_gram791_run : box27686_27_gram787_right.bind (run row27686Orientation.signs 3 0x87a3a341a471) = box27686_27_gram791_run0 :=
  box27686_27_gram791_run0_eq

private def box27686_27_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram791_run0 0 0 3 7 (14642421266281) false).map Grid.toRows)
private def box27686_27_gram791_left : Option (Grid 12) := box27686_27_gram791_leftRows.map Grid.ofRows
private theorem box27686_27_gram791_left_eq : splitChild? row27686Orientation.signs box27686_27_gram791_run0 0 0 3 7 (14642421266281) false = box27686_27_gram791_left := by decide +kernel

private def box27686_27_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram791_run0 0 0 3 7 (14642421266281) true).map Grid.toRows)
private def box27686_27_gram791_right : Option (Grid 12) := box27686_27_gram791_rightRows.map Grid.ofRows
private theorem box27686_27_gram791_right_eq : splitChild? row27686Orientation.signs box27686_27_gram791_run0 0 0 3 7 (14642421266281) true = box27686_27_gram791_right := by decide +kernel

private def box27686_27_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram791_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b3988793ba81a940b198b1939873527391738173a0739073327097409140b39887a375a3879398737031))).map Grid.toRows)
private def box27686_27_gram792_run0 : Option (Grid 12) := box27686_27_gram792_run0Rows.map Grid.ofRows
private theorem box27686_27_gram792_run0_eq : (box27686_27_gram791_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b3988793ba81a940b198b1939873527391738173a0739073327097409140b39887a375a3879398737031)) = box27686_27_gram792_run0 := by decide +kernel

private theorem box27686_27_gram792_run : box27686_27_gram791_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b3988793ba81a940b198b1939873527391738173a0739073327097409140b39887a375a3879398737031) = box27686_27_gram792_run0 :=
  box27686_27_gram792_run0_eq

def box27686_27_gram792 : Tree 12 := .close 29 0x52b6b265b573b273b781b3a9a9b8b7a8b3988793ba81a940b198b1939873527391738173a0739073327097409140b39887a375a3879398737031
private theorem box27686_27_gram792_checked : box27686_27_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram791_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram792_run (by decide +kernel)

private def box27686_27_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram791_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8ba81a940b398b19875a38793b19381939873917397409140b3989873a0739073a3414031327043717031))).map Grid.toRows)
private def box27686_27_gram793_run0 : Option (Grid 12) := box27686_27_gram793_run0Rows.map Grid.ofRows
private theorem box27686_27_gram793_run0_eq : (box27686_27_gram791_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8ba81a940b398b19875a38793b19381939873917397409140b3989873a0739073a3414031327043717031)) = box27686_27_gram793_run0 := by decide +kernel

private theorem box27686_27_gram793_run : box27686_27_gram791_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8ba81a940b398b19875a38793b19381939873917397409140b3989873a0739073a3414031327043717031) = box27686_27_gram793_run0 :=
  box27686_27_gram793_run0_eq

def box27686_27_gram793 : Tree 12 := .close 31 0x52b6b265b573b2735273b7815371b3a9a9b8b7a8ba81a940b398b19875a38793b19381939873917397409140b3989873a0739073a3414031327043717031
private theorem box27686_27_gram793_checked : box27686_27_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram791_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram793_run (by decide +kernel)

def box27686_27_gram791 : Tree 12 := .split 3 0x87a3a341a471 3 7 (14642421266281) box27686_27_gram792 box27686_27_gram793
private theorem box27686_27_gram791_checked : box27686_27_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram787_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram791_run box27686_27_gram791_left_eq box27686_27_gram791_right_eq box27686_27_gram792_checked box27686_27_gram793_checked

def box27686_27_gram787 : Tree 12 := .split 16 0x984097408493907380738471974084a787a3a34140315073a471437197417031 1 10 (151925859858502) box27686_27_gram788 box27686_27_gram791
private theorem box27686_27_gram787_checked : box27686_27_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram786_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram787_run box27686_27_gram787_left_eq box27686_27_gram787_right_eq box27686_27_gram788_checked box27686_27_gram791_checked

private def box27686_27_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram786_right.bind (run row27686Orientation.signs 16 0x984084938471981084a787a38073a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_27_gram794_run0 : Option (Grid 12) := box27686_27_gram794_run0Rows.map Grid.ofRows
private theorem box27686_27_gram794_run0_eq : (box27686_27_gram786_right.bind (run row27686Orientation.signs 16 0x984084938471981084a787a38073a3419731403187a39143a471a37143717031)) = box27686_27_gram794_run0 := by decide +kernel

private theorem box27686_27_gram794_run : box27686_27_gram786_right.bind (run row27686Orientation.signs 16 0x984084938471981084a787a38073a3419731403187a39143a471a37143717031) = box27686_27_gram794_run0 :=
  box27686_27_gram794_run0_eq

private def box27686_27_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram794_run0 0 0 1 10 (151925859858502) false).map Grid.toRows)
private def box27686_27_gram794_left : Option (Grid 12) := box27686_27_gram794_leftRows.map Grid.ofRows
private theorem box27686_27_gram794_left_eq : splitChild? row27686Orientation.signs box27686_27_gram794_run0 0 0 1 10 (151925859858502) false = box27686_27_gram794_left := by decide +kernel

private def box27686_27_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram794_run0 0 0 1 10 (151925859858502) true).map Grid.toRows)
private def box27686_27_gram794_right : Option (Grid 12) := box27686_27_gram794_rightRows.map Grid.ofRows
private theorem box27686_27_gram794_right_eq : splitChild? row27686Orientation.signs box27686_27_gram794_run0 0 0 1 10 (151925859858502) true = box27686_27_gram794_right := by decide +kernel

private def box27686_27_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram794_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_27_gram795_run0 : Option (Grid 12) := box27686_27_gram795_run0Rows.map Grid.ofRows
private theorem box27686_27_gram795_run0_eq : (box27686_27_gram794_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_27_gram795_run0 := by decide +kernel

private theorem box27686_27_gram795_run : box27686_27_gram794_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_27_gram795_run0 :=
  box27686_27_gram795_run0_eq

private def box27686_27_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram795_run0 0 0 3 7 (14642421266281) false).map Grid.toRows)
private def box27686_27_gram795_left : Option (Grid 12) := box27686_27_gram795_leftRows.map Grid.ofRows
private theorem box27686_27_gram795_left_eq : splitChild? row27686Orientation.signs box27686_27_gram795_run0 0 0 3 7 (14642421266281) false = box27686_27_gram795_left := by decide +kernel

private def box27686_27_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram795_run0 0 0 3 7 (14642421266281) true).map Grid.toRows)
private def box27686_27_gram795_right : Option (Grid 12) := box27686_27_gram795_rightRows.map Grid.ofRows
private theorem box27686_27_gram795_right_eq : splitChild? row27686Orientation.signs box27686_27_gram795_run0 0 0 3 7 (14642421266281) true = box27686_27_gram795_right := by decide +kernel

private def box27686_27_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram795_left.bind (run row27686Orientation.signs 15 0xb783a940b3989873974087a38793a0739073a34140313270974043717031))).map Grid.toRows)
private def box27686_27_gram796_run0 : Option (Grid 12) := box27686_27_gram796_run0Rows.map Grid.ofRows
private theorem box27686_27_gram796_run0_eq : (box27686_27_gram795_left.bind (run row27686Orientation.signs 15 0xb783a940b3989873974087a38793a0739073a34140313270974043717031)) = box27686_27_gram796_run0 := by decide +kernel

private theorem box27686_27_gram796_run : box27686_27_gram795_left.bind (run row27686Orientation.signs 15 0xb783a940b3989873974087a38793a0739073a34140313270974043717031) = box27686_27_gram796_run0 :=
  box27686_27_gram796_run0_eq

private def box27686_27_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram796_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram796_left : Option (Grid 12) := box27686_27_gram796_leftRows.map Grid.ofRows
private theorem box27686_27_gram796_left_eq : splitChild? row27686Orientation.signs box27686_27_gram796_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram796_left := by decide +kernel

private def box27686_27_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram796_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram796_right : Option (Grid 12) := box27686_27_gram796_rightRows.map Grid.ofRows
private theorem box27686_27_gram796_right_eq : splitChild? row27686Orientation.signs box27686_27_gram796_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram796_right := by decide +kernel

private def box27686_27_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram796_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573b792ba32b3a9b398b26592a3a9839873b573a27352735371a3413270a9409740b79497a390a3a98375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram797_run0 : Option (Grid 12) := box27686_27_gram797_run0Rows.map Grid.ofRows
private theorem box27686_27_gram797_run0_eq : (box27686_27_gram796_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573b792ba32b3a9b398b26592a3a9839873b573a27352735371a3413270a9409740b79497a390a3a98375a1a471a37143717031)) = box27686_27_gram797_run0 := by decide +kernel

private theorem box27686_27_gram797_run : box27686_27_gram796_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573b792ba32b3a9b398b26592a3a9839873b573a27352735371a3413270a9409740b79497a390a3a98375a1a471a37143717031) = box27686_27_gram797_run0 :=
  box27686_27_gram797_run0_eq

def box27686_27_gram797 : Tree 12 := .close 28 0x52b6b2a3b573b792ba32b3a9b398b26592a3a9839873b573a27352735371a3413270a9409740b79497a390a3a98375a1a471a37143717031
private theorem box27686_27_gram797_checked : box27686_27_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram796_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram797_run (by decide +kernel)

private def box27686_27_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram796_right.bind (run row27686Orientation.signs 32 0xb753b562b732b532b261b7a8b2a8b398b198529661a5b193819398739673957382739173a653ba9276926352632192a032a09670a9409740b398b265b18487a392a390a38793a9839873b573a27352732173a0737692637260525371a3415031403192a03270a9409740b79497a392a390a38493a983a273527375a1a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram798_run0 : Option (Grid 12) := box27686_27_gram798_run0Rows.map Grid.ofRows
private theorem box27686_27_gram798_run0_eq : (box27686_27_gram796_right.bind (run row27686Orientation.signs 32 0xb753b562b732b532b261b7a8b2a8b398b198529661a5b193819398739673957382739173a653ba9276926352632192a032a09670a9409740b398b265b18487a392a390a38793a9839873b573a27352732173a0737692637260525371a3415031403192a03270a9409740b79497a392a390a38493a983a273527375a1a471a371537143717031)) = box27686_27_gram798_run0 := by decide +kernel

private def box27686_27_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram798_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b532b261b7a8b2a8b398b198529661a5b193819398739673957382739173a653ba9276926352632192a032a09670a9409740b398b265b18487a392a390a38793))).map Grid.toRows)
private def box27686_27_gram798_run32 : Option (Grid 12) := box27686_27_gram798_run32Rows.map Grid.ofRows
private theorem box27686_27_gram798_run32_eq : (box27686_27_gram798_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b532b261b7a8b2a8b398b198529661a5b193819398739673957382739173a653ba9276926352632192a032a09670a9409740b398b265b18487a392a390a38793)) = box27686_27_gram798_run32 := by decide +kernel

private def box27686_27_gram798_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram798_run32.bind (run row27686Orientation.signs 3 0xb753b562b732))).map Grid.toRows)
private def box27686_27_gram798_run64 : Option (Grid 12) := box27686_27_gram798_run64Rows.map Grid.ofRows
private theorem box27686_27_gram798_run64_eq : (box27686_27_gram798_run32.bind (run row27686Orientation.signs 3 0xb753b562b732)) = box27686_27_gram798_run64 := by decide +kernel

private theorem box27686_27_gram798_run : box27686_27_gram796_right.bind (run row27686Orientation.signs 67 0xb753b562b732b532b261b7a8b2a8b398b198529661a5b193819398739673957382739173a653ba9276926352632192a032a09670a9409740b398b265b18487a392a390a38793a9839873b573a27352732173a0737692637260525371a3415031403192a03270a9409740b79497a392a390a38493a983a273527375a1a471a371537143717031) = box27686_27_gram798_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb753b562b732b532b261b7a8b2a8b398b198529661a5b193819398739673957382739173a653ba9276926352632192a032a09670a9409740b398b265b18487a392a390a38793a9839873b573a27352732173a0737692637260525371a3415031403192a03270a9409740b79497a392a390a38493a983a273527375a1a471a371537143717031 box27686_27_gram798_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb753b562b732b532b261b7a8b2a8b398b198529661a5b193819398739673957382739173a653ba9276926352632192a032a09670a9409740b398b265b18487a392a390a38793 box27686_27_gram798_run32_eq (box27686_27_gram798_run64_eq))

def box27686_27_gram798 : Tree 12 := .close 67 0xb753b562b732b532b261b7a8b2a8b398b198529661a5b193819398739673957382739173a653ba9276926352632192a032a09670a9409740b398b265b18487a392a390a38793a9839873b573a27352732173a0737692637260525371a3415031403192a03270a9409740b79497a392a390a38493a983a273527375a1a471a371537143717031
private theorem box27686_27_gram798_checked : box27686_27_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram796_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram798_run (by decide +kernel)

def box27686_27_gram796 : Tree 12 := .split 15 0xb783a940b3989873974087a38793a0739073a34140313270974043717031 1 7 (-101651607059011) box27686_27_gram797 box27686_27_gram798
private theorem box27686_27_gram796_checked : box27686_27_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram795_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram796_run box27686_27_gram796_left_eq box27686_27_gram796_right_eq box27686_27_gram797_checked box27686_27_gram798_checked

private def box27686_27_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram795_right.bind (run row27686Orientation.signs 14 0xb783b39887939873a940974087a3a0739073a3414031974043717031))).map Grid.toRows)
private def box27686_27_gram799_run0 : Option (Grid 12) := box27686_27_gram799_run0Rows.map Grid.ofRows
private theorem box27686_27_gram799_run0_eq : (box27686_27_gram795_right.bind (run row27686Orientation.signs 14 0xb783b39887939873a940974087a3a0739073a3414031974043717031)) = box27686_27_gram799_run0 := by decide +kernel

private theorem box27686_27_gram799_run : box27686_27_gram795_right.bind (run row27686Orientation.signs 14 0xb783b39887939873a940974087a3a0739073a3414031974043717031) = box27686_27_gram799_run0 :=
  box27686_27_gram799_run0_eq

private def box27686_27_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram799_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram799_left : Option (Grid 12) := box27686_27_gram799_leftRows.map Grid.ofRows
private theorem box27686_27_gram799_left_eq : splitChild? row27686Orientation.signs box27686_27_gram799_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram799_left := by decide +kernel

private def box27686_27_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram799_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram799_right : Option (Grid 12) := box27686_27_gram799_rightRows.map Grid.ofRows
private theorem box27686_27_gram799_right_eq : splitChild? row27686Orientation.signs box27686_27_gram799_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram799_right := by decide +kernel

private def box27686_27_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram799_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3b793b573a2732173a6536352ba81b781b3a9b19887938193a9839873527363725371a3413270a9409740b18487a390a38493b193a983a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram800_run0 : Option (Grid 12) := box27686_27_gram800_run0Rows.map Grid.ofRows
private theorem box27686_27_gram800_run0_eq : (box27686_27_gram799_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3b793b573a2732173a6536352ba81b781b3a9b19887938193a9839873527363725371a3413270a9409740b18487a390a38493b193a983a073914375a1a471a37143717031)) = box27686_27_gram800_run0 := by decide +kernel

private def box27686_27_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram800_run0.bind (run row27686Orientation.signs 7 0x21b661a5b175b7a3b2a3b793b573))).map Grid.toRows)
private def box27686_27_gram800_run32 : Option (Grid 12) := box27686_27_gram800_run32Rows.map Grid.ofRows
private theorem box27686_27_gram800_run32_eq : (box27686_27_gram800_run0.bind (run row27686Orientation.signs 7 0x21b661a5b175b7a3b2a3b793b573)) = box27686_27_gram800_run32 := by decide +kernel

private theorem box27686_27_gram800_run : box27686_27_gram799_left.bind (run row27686Orientation.signs 39 0x21b661a5b175b7a3b2a3b793b573a2732173a6536352ba81b781b3a9b19887938193a9839873527363725371a3413270a9409740b18487a390a38493b193a983a073914375a1a471a37143717031) = box27686_27_gram800_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x21b661a5b175b7a3b2a3b793b573a2732173a6536352ba81b781b3a9b19887938193a9839873527363725371a3413270a9409740b18487a390a38493b193a983a073914375a1a471a37143717031 box27686_27_gram800_run0_eq (box27686_27_gram800_run32_eq)

def box27686_27_gram800 : Tree 12 := .close 39 0x21b661a5b175b7a3b2a3b793b573a2732173a6536352ba81b781b3a9b19887938193a9839873527363725371a3413270a9409740b18487a390a38493b193a983a073914375a1a471a37143717031
private theorem box27686_27_gram800_checked : box27686_27_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram799_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram800_run (by decide +kernel)

private def box27686_27_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram799_right.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b532b261b3a9b2a8b398b19861a5b184b193819398738273527391732173a653ba92635292a032a0a9409740b398b26587a392a390a38793a9839873b573a2735273a07363725371a341403132709740b79497a38493a98375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram801_run0 : Option (Grid 12) := box27686_27_gram801_run0Rows.map Grid.ofRows
private theorem box27686_27_gram801_run0_eq : (box27686_27_gram799_right.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b532b261b3a9b2a8b398b19861a5b184b193819398738273527391732173a653ba92635292a032a0a9409740b398b26587a392a390a38793a9839873b573a2735273a07363725371a341403132709740b79497a38493a98375a1a471a37143717031)) = box27686_27_gram801_run0 := by decide +kernel

private def box27686_27_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram801_run0.bind (run row27686Orientation.signs 21 0xb253b3a2b562ba32b532b261b3a9b2a8b398b19861a5b184b193819398738273527391732173a653ba92))).map Grid.toRows)
private def box27686_27_gram801_run32 : Option (Grid 12) := box27686_27_gram801_run32Rows.map Grid.ofRows
private theorem box27686_27_gram801_run32_eq : (box27686_27_gram801_run0.bind (run row27686Orientation.signs 21 0xb253b3a2b562ba32b532b261b3a9b2a8b398b19861a5b184b193819398738273527391732173a653ba92)) = box27686_27_gram801_run32 := by decide +kernel

private theorem box27686_27_gram801_run : box27686_27_gram799_right.bind (run row27686Orientation.signs 53 0xb253b3a2b562ba32b532b261b3a9b2a8b398b19861a5b184b193819398738273527391732173a653ba92635292a032a0a9409740b398b26587a392a390a38793a9839873b573a2735273a07363725371a341403132709740b79497a38493a98375a1a471a37143717031) = box27686_27_gram801_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb253b3a2b562ba32b532b261b3a9b2a8b398b19861a5b184b193819398738273527391732173a653ba92635292a032a0a9409740b398b26587a392a390a38793a9839873b573a2735273a07363725371a341403132709740b79497a38493a98375a1a471a37143717031 box27686_27_gram801_run0_eq (box27686_27_gram801_run32_eq)

def box27686_27_gram801 : Tree 12 := .close 53 0xb253b3a2b562ba32b532b261b3a9b2a8b398b19861a5b184b193819398738273527391732173a653ba92635292a032a0a9409740b398b26587a392a390a38793a9839873b573a2735273a07363725371a341403132709740b79497a38493a98375a1a471a37143717031
private theorem box27686_27_gram801_checked : box27686_27_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram799_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram801_run (by decide +kernel)

def box27686_27_gram799 : Tree 12 := .split 14 0xb783b39887939873a940974087a3a0739073a3414031974043717031 1 7 (-101651607059011) box27686_27_gram800 box27686_27_gram801
private theorem box27686_27_gram799_checked : box27686_27_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram795_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram799_run box27686_27_gram799_left_eq box27686_27_gram799_right_eq box27686_27_gram800_checked box27686_27_gram801_checked

def box27686_27_gram795 : Tree 12 := .split 2 0x75a1a471 3 7 (14642421266281) box27686_27_gram796 box27686_27_gram799
private theorem box27686_27_gram795_checked : box27686_27_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram794_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram795_run box27686_27_gram795_left_eq box27686_27_gram795_right_eq box27686_27_gram796_checked box27686_27_gram799_checked

private def box27686_27_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram794_right.bind (run row27686Orientation.signs 4 0xa34175a182a1a471))).map Grid.toRows)
private def box27686_27_gram802_run0 : Option (Grid 12) := box27686_27_gram802_run0Rows.map Grid.ofRows
private theorem box27686_27_gram802_run0_eq : (box27686_27_gram794_right.bind (run row27686Orientation.signs 4 0xa34175a182a1a471)) = box27686_27_gram802_run0 := by decide +kernel

private theorem box27686_27_gram802_run : box27686_27_gram794_right.bind (run row27686Orientation.signs 4 0xa34175a182a1a471) = box27686_27_gram802_run0 :=
  box27686_27_gram802_run0_eq

private def box27686_27_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram802_run0 0 0 3 7 (14642421266281) false).map Grid.toRows)
private def box27686_27_gram802_left : Option (Grid 12) := box27686_27_gram802_leftRows.map Grid.ofRows
private theorem box27686_27_gram802_left_eq : splitChild? row27686Orientation.signs box27686_27_gram802_run0 0 0 3 7 (14642421266281) false = box27686_27_gram802_left := by decide +kernel

private def box27686_27_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram802_run0 0 0 3 7 (14642421266281) true).map Grid.toRows)
private def box27686_27_gram802_right : Option (Grid 12) := box27686_27_gram802_rightRows.map Grid.ofRows
private theorem box27686_27_gram802_right_eq : splitChild? row27686Orientation.signs box27686_27_gram802_run0 0 0 3 7 (14642421266281) true = box27686_27_gram802_right := by decide +kernel

private def box27686_27_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram802_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a5b573ba92b7929140b7a8b398b2659873b5738173ba92b792ba8192a0a9409740b7a8b26592a390a38793b193b5735273ba815371a940b7a8b398b193ba83b783987382739173817397409140b3a8b39887a375a390a387939873a273a34140313270a940974087a32173a0735371437170313270))).map Grid.toRows)
private def box27686_27_gram803_run0 : Option (Grid 12) := box27686_27_gram803_run0Rows.map Grid.ofRows
private theorem box27686_27_gram803_run0_eq : (box27686_27_gram802_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a5b573ba92b7929140b7a8b398b2659873b5738173ba92b792ba8192a0a9409740b7a8b26592a390a38793b193b5735273ba815371a940b7a8b398b193ba83b783987382739173817397409140b3a8b39887a375a390a387939873a273a34140313270a940974087a32173a0735371437170313270)) = box27686_27_gram803_run0 := by decide +kernel

private def box27686_27_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram803_run0.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a5b573ba92b7929140b7a8b398b2659873b5738173ba92b792ba8192a0a9409740b7a8b26592a390a38793b193b5735273ba815371))).map Grid.toRows)
private def box27686_27_gram803_run32 : Option (Grid 12) := box27686_27_gram803_run32Rows.map Grid.ofRows
private theorem box27686_27_gram803_run32_eq : (box27686_27_gram803_run0.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a5b573ba92b7929140b7a8b398b2659873b5738173ba92b792ba8192a0a9409740b7a8b26592a390a38793b193b5735273ba815371)) = box27686_27_gram803_run32 := by decide +kernel

private def box27686_27_gram803_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram803_run32.bind (run row27686Orientation.signs 4 0xa15252b6b573b732))).map Grid.toRows)
private def box27686_27_gram803_run64 : Option (Grid 12) := box27686_27_gram803_run64Rows.map Grid.ofRows
private theorem box27686_27_gram803_run64_eq : (box27686_27_gram803_run32.bind (run row27686Orientation.signs 4 0xa15252b6b573b732)) = box27686_27_gram803_run64 := by decide +kernel

private theorem box27686_27_gram803_run : box27686_27_gram802_left.bind (run row27686Orientation.signs 68 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a5b573ba92b7929140b7a8b398b2659873b5738173ba92b792ba8192a0a9409740b7a8b26592a390a38793b193b5735273ba815371a940b7a8b398b193ba83b783987382739173817397409140b3a8b39887a375a390a387939873a273a34140313270a940974087a32173a0735371437170313270) = box27686_27_gram803_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a5b573ba92b7929140b7a8b398b2659873b5738173ba92b792ba8192a0a9409740b7a8b26592a390a38793b193b5735273ba815371a940b7a8b398b193ba83b783987382739173817397409140b3a8b39887a375a390a387939873a273a34140313270a940974087a32173a0735371437170313270 box27686_27_gram803_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a5b573ba92b7929140b7a8b398b2659873b5738173ba92b792ba8192a0a9409740b7a8b26592a390a38793b193b5735273ba815371 box27686_27_gram803_run32_eq (box27686_27_gram803_run64_eq))

def box27686_27_gram803 : Tree 12 := .close 68 0xa15252b6b573b732b7a8b2a8b265ba81b198b1a5b573ba92b7929140b7a8b398b2659873b5738173ba92b792ba8192a0a9409740b7a8b26592a390a38793b193b5735273ba815371a940b7a8b398b193ba83b783987382739173817397409140b3a8b39887a375a390a387939873a273a34140313270a940974087a32173a0735371437170313270
private theorem box27686_27_gram803_checked : box27686_27_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram802_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram803_run (by decide +kernel)

private def box27686_27_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram802_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265b573b792ba81b7a8b198b1a5b2658193b5739173ba92b792b7a8b265b573ba92b792b398b26592a39873b57392a0a94097409140b7a890a3ba83b783a940b39887939873a273827352739740b3a887a375a390a3a073a341403132a03270a9402173a0735371437170313270))).map Grid.toRows)
private def box27686_27_gram804_run0 : Option (Grid 12) := box27686_27_gram804_run0Rows.map Grid.ofRows
private theorem box27686_27_gram804_run0_eq : (box27686_27_gram802_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265b573b792ba81b7a8b198b1a5b2658193b5739173ba92b792b7a8b265b573ba92b792b398b26592a39873b57392a0a94097409140b7a890a3ba83b783a940b39887939873a273827352739740b3a887a375a390a3a073a341403132a03270a9402173a0735371437170313270)) = box27686_27_gram804_run0 := by decide +kernel

private def box27686_27_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram804_run0.bind (run row27686Orientation.signs 29 0xa15252b6b573b732b7a8b2a8b265b573b792ba81b7a8b198b1a5b2658193b5739173ba92b792b7a8b265b573ba92b792b398b26592a39873b573))).map Grid.toRows)
private def box27686_27_gram804_run32 : Option (Grid 12) := box27686_27_gram804_run32Rows.map Grid.ofRows
private theorem box27686_27_gram804_run32_eq : (box27686_27_gram804_run0.bind (run row27686Orientation.signs 29 0xa15252b6b573b732b7a8b2a8b265b573b792ba81b7a8b198b1a5b2658193b5739173ba92b792b7a8b265b573ba92b792b398b26592a39873b573)) = box27686_27_gram804_run32 := by decide +kernel

private theorem box27686_27_gram804_run : box27686_27_gram802_right.bind (run row27686Orientation.signs 61 0xa15252b6b573b732b7a8b2a8b265b573b792ba81b7a8b198b1a5b2658193b5739173ba92b792b7a8b265b573ba92b792b398b26592a39873b57392a0a94097409140b7a890a3ba83b783a940b39887939873a273827352739740b3a887a375a390a3a073a341403132a03270a9402173a0735371437170313270) = box27686_27_gram804_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa15252b6b573b732b7a8b2a8b265b573b792ba81b7a8b198b1a5b2658193b5739173ba92b792b7a8b265b573ba92b792b398b26592a39873b57392a0a94097409140b7a890a3ba83b783a940b39887939873a273827352739740b3a887a375a390a3a073a341403132a03270a9402173a0735371437170313270 box27686_27_gram804_run0_eq (box27686_27_gram804_run32_eq)

def box27686_27_gram804 : Tree 12 := .close 61 0xa15252b6b573b732b7a8b2a8b265b573b792ba81b7a8b198b1a5b2658193b5739173ba92b792b7a8b265b573ba92b792b398b26592a39873b57392a0a94097409140b7a890a3ba83b783a940b39887939873a273827352739740b3a887a375a390a3a073a341403132a03270a9402173a0735371437170313270
private theorem box27686_27_gram804_checked : box27686_27_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram802_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram804_run (by decide +kernel)

def box27686_27_gram802 : Tree 12 := .split 4 0xa34175a182a1a471 3 7 (14642421266281) box27686_27_gram803 box27686_27_gram804
private theorem box27686_27_gram802_checked : box27686_27_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram794_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram802_run box27686_27_gram802_left_eq box27686_27_gram802_right_eq box27686_27_gram803_checked box27686_27_gram804_checked

def box27686_27_gram794 : Tree 12 := .split 16 0x984084938471981084a787a38073a3419731403187a39143a471a37143717031 1 10 (151925859858502) box27686_27_gram795 box27686_27_gram802
private theorem box27686_27_gram794_checked : box27686_27_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram786_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram794_run box27686_27_gram794_left_eq box27686_27_gram794_right_eq box27686_27_gram795_checked box27686_27_gram802_checked

def box27686_27_gram786 : Tree 12 := .split 2 0x92303270 1 7 (-107299416468304) box27686_27_gram787 box27686_27_gram794
theorem box27686_27_gram786_checked : box27686_27_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram766_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram786_run box27686_27_gram786_left_eq box27686_27_gram786_right_eq box27686_27_gram787_checked box27686_27_gram794_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
