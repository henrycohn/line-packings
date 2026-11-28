module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram804_right.bind (run row27686Orientation.signs 4 0x9230914343713270))).map Grid.toRows)
private def box27686_28_gram824_run0 : Option (Grid 12) := box27686_28_gram824_run0Rows.map Grid.ofRows
private theorem box27686_28_gram824_run0_eq : (box27686_28_gram804_right.bind (run row27686Orientation.signs 4 0x9230914343713270)) = box27686_28_gram824_run0 := by decide +kernel

private theorem box27686_28_gram824_run : box27686_28_gram804_right.bind (run row27686Orientation.signs 4 0x9230914343713270) = box27686_28_gram824_run0 :=
  box27686_28_gram824_run0_eq

private def box27686_28_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram824_run0 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram824_left : Option (Grid 12) := box27686_28_gram824_leftRows.map Grid.ofRows
private theorem box27686_28_gram824_left_eq : splitChild? row27686Orientation.signs box27686_28_gram824_run0 0 0 1 7 (-107688636678230) false = box27686_28_gram824_left := by decide +kernel

private def box27686_28_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram824_run0 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram824_right : Option (Grid 12) := box27686_28_gram824_rightRows.map Grid.ofRows
private theorem box27686_28_gram824_right_eq : splitChild? row27686Orientation.signs box27686_28_gram824_run0 0 0 1 7 (-107688636678230) true = box27686_28_gram824_right := by decide +kernel

private def box27686_28_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram824_left.bind (run row27686Orientation.signs 17 0x8793984097408493907380738471974084a787a3a34140315073a471437197417031))).map Grid.toRows)
private def box27686_28_gram825_run0 : Option (Grid 12) := box27686_28_gram825_run0Rows.map Grid.ofRows
private theorem box27686_28_gram825_run0_eq : (box27686_28_gram824_left.bind (run row27686Orientation.signs 17 0x8793984097408493907380738471974084a787a3a34140315073a471437197417031)) = box27686_28_gram825_run0 := by decide +kernel

private theorem box27686_28_gram825_run : box27686_28_gram824_left.bind (run row27686Orientation.signs 17 0x8793984097408493907380738471974084a787a3a34140315073a471437197417031) = box27686_28_gram825_run0 :=
  box27686_28_gram825_run0_eq

private def box27686_28_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram825_run0 0 0 1 10 (151987267514819) false).map Grid.toRows)
private def box27686_28_gram825_left : Option (Grid 12) := box27686_28_gram825_leftRows.map Grid.ofRows
private theorem box27686_28_gram825_left_eq : splitChild? row27686Orientation.signs box27686_28_gram825_run0 0 0 1 10 (151987267514819) false = box27686_28_gram825_left := by decide +kernel

private def box27686_28_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram825_run0 0 0 1 10 (151987267514819) true).map Grid.toRows)
private def box27686_28_gram825_right : Option (Grid 12) := box27686_28_gram825_rightRows.map Grid.ofRows
private theorem box27686_28_gram825_right_eq : splitChild? row27686Orientation.signs box27686_28_gram825_run0 0 0 1 10 (151987267514819) true = box27686_28_gram825_right := by decide +kernel

private def box27686_28_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram825_left.bind (run row27686Orientation.signs 4 0x75a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram826_run0 : Option (Grid 12) := box27686_28_gram826_run0Rows.map Grid.ofRows
private theorem box27686_28_gram826_run0_eq : (box27686_28_gram825_left.bind (run row27686Orientation.signs 4 0x75a1a471a051a341)) = box27686_28_gram826_run0 := by decide +kernel

private theorem box27686_28_gram826_run : box27686_28_gram825_left.bind (run row27686Orientation.signs 4 0x75a1a471a051a341) = box27686_28_gram826_run0 :=
  box27686_28_gram826_run0_eq

private def box27686_28_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram826_run0 0 0 3 7 (15074752960754) false).map Grid.toRows)
private def box27686_28_gram826_left : Option (Grid 12) := box27686_28_gram826_leftRows.map Grid.ofRows
private theorem box27686_28_gram826_left_eq : splitChild? row27686Orientation.signs box27686_28_gram826_run0 0 0 3 7 (15074752960754) false = box27686_28_gram826_left := by decide +kernel

private def box27686_28_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram826_run0 0 0 3 7 (15074752960754) true).map Grid.toRows)
private def box27686_28_gram826_right : Option (Grid 12) := box27686_28_gram826_rightRows.map Grid.ofRows
private theorem box27686_28_gram826_right_eq : splitChild? row27686Orientation.signs box27686_28_gram826_run0 0 0 3 7 (15074752960754) true = box27686_28_gram826_right := by decide +kernel

private def box27686_28_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram826_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba81b781b3a9b7a8b198b193ba83987391738173a940b39887a38793a98398735273a0739073a34140313270974087a3907343717031))).map Grid.toRows)
private def box27686_28_gram827_run0 : Option (Grid 12) := box27686_28_gram827_run0Rows.map Grid.ofRows
private theorem box27686_28_gram827_run0_eq : (box27686_28_gram826_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba81b781b3a9b7a8b198b193ba83987391738173a940b39887a38793a98398735273a0739073a34140313270974087a3907343717031)) = box27686_28_gram827_run0 := by decide +kernel

private def box27686_28_gram827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram827_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b732))).map Grid.toRows)
private def box27686_28_gram827_run32 : Option (Grid 12) := box27686_28_gram827_run32Rows.map Grid.ofRows
private theorem box27686_28_gram827_run32_eq : (box27686_28_gram827_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b732)) = box27686_28_gram827_run32 := by decide +kernel

private theorem box27686_28_gram827_run : box27686_28_gram826_left.bind (run row27686Orientation.signs 37 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba81b781b3a9b7a8b198b193ba83987391738173a940b39887a38793a98398735273a0739073a34140313270974087a3907343717031) = box27686_28_gram827_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba81b781b3a9b7a8b198b193ba83987391738173a940b39887a38793a98398735273a0739073a34140313270974087a3907343717031 box27686_28_gram827_run0_eq (box27686_28_gram827_run32_eq)

def box27686_28_gram827 : Tree 12 := .close 37 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba81b781b3a9b7a8b198b193ba83987391738173a940b39887a38793a98398735273a0739073a34140313270974087a3907343717031
private theorem box27686_28_gram827_checked : box27686_28_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram826_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram827_run (by decide +kernel)

private def box27686_28_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram826_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573b732b3a9b7a8b2658793ba83b783b573a2735273a9409740b3a9b398b79497a387a3a983b7839873a0739073a34140313270a9409740b39887939873a0739073537143717031))).map Grid.toRows)
private def box27686_28_gram828_run0 : Option (Grid 12) := box27686_28_gram828_run0Rows.map Grid.ofRows
private theorem box27686_28_gram828_run0_eq : (box27686_28_gram826_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573b732b3a9b7a8b2658793ba83b783b573a2735273a9409740b3a9b398b79497a387a3a983b7839873a0739073a34140313270a9409740b39887939873a0739073537143717031)) = box27686_28_gram828_run0 := by decide +kernel

private def box27686_28_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram828_run0.bind (run row27686Orientation.signs 8 0x52b6b265b2a3ba73b573b732b3a9b7a8))).map Grid.toRows)
private def box27686_28_gram828_run32 : Option (Grid 12) := box27686_28_gram828_run32Rows.map Grid.ofRows
private theorem box27686_28_gram828_run32_eq : (box27686_28_gram828_run0.bind (run row27686Orientation.signs 8 0x52b6b265b2a3ba73b573b732b3a9b7a8)) = box27686_28_gram828_run32 := by decide +kernel

private theorem box27686_28_gram828_run : box27686_28_gram826_right.bind (run row27686Orientation.signs 40 0x52b6b265b2a3ba73b573b732b3a9b7a8b2658793ba83b783b573a2735273a9409740b3a9b398b79497a387a3a983b7839873a0739073a34140313270a9409740b39887939873a0739073537143717031) = box27686_28_gram828_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b265b2a3ba73b573b732b3a9b7a8b2658793ba83b783b573a2735273a9409740b3a9b398b79497a387a3a983b7839873a0739073a34140313270a9409740b39887939873a0739073537143717031 box27686_28_gram828_run0_eq (box27686_28_gram828_run32_eq)

def box27686_28_gram828 : Tree 12 := .close 40 0x52b6b265b2a3ba73b573b732b3a9b7a8b2658793ba83b783b573a2735273a9409740b3a9b398b79497a387a3a983b7839873a0739073a34140313270a9409740b39887939873a0739073537143717031
private theorem box27686_28_gram828_checked : box27686_28_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram826_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram828_run (by decide +kernel)

def box27686_28_gram826 : Tree 12 := .split 4 0x75a1a471a051a341 3 7 (15074752960754) box27686_28_gram827 box27686_28_gram828
private theorem box27686_28_gram826_checked : box27686_28_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram825_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram826_run box27686_28_gram826_left_eq box27686_28_gram826_right_eq box27686_28_gram827_checked box27686_28_gram828_checked

private def box27686_28_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram825_right.bind (run row27686Orientation.signs 3 0x87a3a341a471))).map Grid.toRows)
private def box27686_28_gram829_run0 : Option (Grid 12) := box27686_28_gram829_run0Rows.map Grid.ofRows
private theorem box27686_28_gram829_run0_eq : (box27686_28_gram825_right.bind (run row27686Orientation.signs 3 0x87a3a341a471)) = box27686_28_gram829_run0 := by decide +kernel

private theorem box27686_28_gram829_run : box27686_28_gram825_right.bind (run row27686Orientation.signs 3 0x87a3a341a471) = box27686_28_gram829_run0 :=
  box27686_28_gram829_run0_eq

private def box27686_28_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram829_run0 0 0 3 7 (15074752960754) false).map Grid.toRows)
private def box27686_28_gram829_left : Option (Grid 12) := box27686_28_gram829_leftRows.map Grid.ofRows
private theorem box27686_28_gram829_left_eq : splitChild? row27686Orientation.signs box27686_28_gram829_run0 0 0 3 7 (15074752960754) false = box27686_28_gram829_left := by decide +kernel

private def box27686_28_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram829_run0 0 0 3 7 (15074752960754) true).map Grid.toRows)
private def box27686_28_gram829_right : Option (Grid 12) := box27686_28_gram829_rightRows.map Grid.ofRows
private theorem box27686_28_gram829_right_eq : splitChild? row27686Orientation.signs box27686_28_gram829_run0 0 0 3 7 (15074752960754) true = box27686_28_gram829_right := by decide +kernel

private def box27686_28_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram829_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b1988793b193ba839873527391738173a073a3414031327097409140b39887a375a387939873907343717031))).map Grid.toRows)
private def box27686_28_gram830_run0 : Option (Grid 12) := box27686_28_gram830_run0Rows.map Grid.ofRows
private theorem box27686_28_gram830_run0_eq : (box27686_28_gram829_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b1988793b193ba839873527391738173a073a3414031327097409140b39887a375a387939873907343717031)) = box27686_28_gram830_run0 := by decide +kernel

private def box27686_28_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram830_run0.bind (run row27686Orientation.signs 4 0x52b6b573b273b732))).map Grid.toRows)
private def box27686_28_gram830_run32 : Option (Grid 12) := box27686_28_gram830_run32Rows.map Grid.ofRows
private theorem box27686_28_gram830_run32_eq : (box27686_28_gram830_run0.bind (run row27686Orientation.signs 4 0x52b6b573b273b732)) = box27686_28_gram830_run32 := by decide +kernel

private theorem box27686_28_gram830_run : box27686_28_gram829_left.bind (run row27686Orientation.signs 36 0x52b6b573b273b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b1988793b193ba839873527391738173a073a3414031327097409140b39887a375a387939873907343717031) = box27686_28_gram830_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b573b273b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b1988793b193ba839873527391738173a073a3414031327097409140b39887a375a387939873907343717031 box27686_28_gram830_run0_eq (box27686_28_gram830_run32_eq)

def box27686_28_gram830 : Tree 12 := .close 36 0x52b6b573b273b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b1988793b193ba839873527391738173a073a3414031327097409140b39887a375a387939873907343717031
private theorem box27686_28_gram830_checked : box27686_28_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram829_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram830_run (by decide +kernel)

private def box27686_28_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram829_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b3a9a9b8b7a8b37575a3ba81b7815371a940b7a8b398b19875a38793b1938193ba8398739173907397409140b39887a39873a0739073a3414031327043717031))).map Grid.toRows)
private def box27686_28_gram831_run0 : Option (Grid 12) := box27686_28_gram831_run0Rows.map Grid.ofRows
private theorem box27686_28_gram831_run0_eq : (box27686_28_gram829_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b3a9a9b8b7a8b37575a3ba81b7815371a940b7a8b398b19875a38793b1938193ba8398739173907397409140b39887a39873a0739073a3414031327043717031)) = box27686_28_gram831_run0 := by decide +kernel

private def box27686_28_gram831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram831_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b2735273))).map Grid.toRows)
private def box27686_28_gram831_run32 : Option (Grid 12) := box27686_28_gram831_run32Rows.map Grid.ofRows
private theorem box27686_28_gram831_run32_eq : (box27686_28_gram831_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b2735273)) = box27686_28_gram831_run32 := by decide +kernel

private theorem box27686_28_gram831_run : box27686_28_gram829_right.bind (run row27686Orientation.signs 37 0x52b6b265b573b2735273b3a9a9b8b7a8b37575a3ba81b7815371a940b7a8b398b19875a38793b1938193ba8398739173907397409140b39887a39873a0739073a3414031327043717031) = box27686_28_gram831_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b2735273b3a9a9b8b7a8b37575a3ba81b7815371a940b7a8b398b19875a38793b1938193ba8398739173907397409140b39887a39873a0739073a3414031327043717031 box27686_28_gram831_run0_eq (box27686_28_gram831_run32_eq)

def box27686_28_gram831 : Tree 12 := .close 37 0x52b6b265b573b2735273b3a9a9b8b7a8b37575a3ba81b7815371a940b7a8b398b19875a38793b1938193ba8398739173907397409140b39887a39873a0739073a3414031327043717031
private theorem box27686_28_gram831_checked : box27686_28_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram829_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram831_run (by decide +kernel)

def box27686_28_gram829 : Tree 12 := .split 3 0x87a3a341a471 3 7 (15074752960754) box27686_28_gram830 box27686_28_gram831
private theorem box27686_28_gram829_checked : box27686_28_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram825_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram829_run box27686_28_gram829_left_eq box27686_28_gram829_right_eq box27686_28_gram830_checked box27686_28_gram831_checked

def box27686_28_gram825 : Tree 12 := .split 17 0x8793984097408493907380738471974084a787a3a34140315073a471437197417031 1 10 (151987267514819) box27686_28_gram826 box27686_28_gram829
private theorem box27686_28_gram825_checked : box27686_28_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram824_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram825_run box27686_28_gram825_left_eq box27686_28_gram825_right_eq box27686_28_gram826_checked box27686_28_gram829_checked

private def box27686_28_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram824_right.bind (run row27686Orientation.signs 16 0x984084938471981084a787a38073a341403187a39143a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram832_run0 : Option (Grid 12) := box27686_28_gram832_run0Rows.map Grid.ofRows
private theorem box27686_28_gram832_run0_eq : (box27686_28_gram824_right.bind (run row27686Orientation.signs 16 0x984084938471981084a787a38073a341403187a39143a471a371437197417031)) = box27686_28_gram832_run0 := by decide +kernel

private theorem box27686_28_gram832_run : box27686_28_gram824_right.bind (run row27686Orientation.signs 16 0x984084938471981084a787a38073a341403187a39143a471a371437197417031) = box27686_28_gram832_run0 :=
  box27686_28_gram832_run0_eq

private def box27686_28_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram832_run0 0 0 1 10 (151987267514819) false).map Grid.toRows)
private def box27686_28_gram832_left : Option (Grid 12) := box27686_28_gram832_leftRows.map Grid.ofRows
private theorem box27686_28_gram832_left_eq : splitChild? row27686Orientation.signs box27686_28_gram832_run0 0 0 1 10 (151987267514819) false = box27686_28_gram832_left := by decide +kernel

private def box27686_28_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram832_run0 0 0 1 10 (151987267514819) true).map Grid.toRows)
private def box27686_28_gram832_right : Option (Grid 12) := box27686_28_gram832_rightRows.map Grid.ofRows
private theorem box27686_28_gram832_right_eq : splitChild? row27686Orientation.signs box27686_28_gram832_run0 0 0 1 10 (151987267514819) true = box27686_28_gram832_right := by decide +kernel

private def box27686_28_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram832_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_28_gram833_run0 : Option (Grid 12) := box27686_28_gram833_run0Rows.map Grid.ofRows
private theorem box27686_28_gram833_run0_eq : (box27686_28_gram832_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_28_gram833_run0 := by decide +kernel

private theorem box27686_28_gram833_run : box27686_28_gram832_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_28_gram833_run0 :=
  box27686_28_gram833_run0_eq

private def box27686_28_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram833_run0 0 0 3 7 (15074752960754) false).map Grid.toRows)
private def box27686_28_gram833_left : Option (Grid 12) := box27686_28_gram833_leftRows.map Grid.ofRows
private theorem box27686_28_gram833_left_eq : splitChild? row27686Orientation.signs box27686_28_gram833_run0 0 0 3 7 (15074752960754) false = box27686_28_gram833_left := by decide +kernel

private def box27686_28_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram833_run0 0 0 3 7 (15074752960754) true).map Grid.toRows)
private def box27686_28_gram833_right : Option (Grid 12) := box27686_28_gram833_rightRows.map Grid.ofRows
private theorem box27686_28_gram833_right_eq : splitChild? row27686Orientation.signs box27686_28_gram833_run0 0 0 3 7 (15074752960754) true = box27686_28_gram833_right := by decide +kernel

private def box27686_28_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram833_left.bind (run row27686Orientation.signs 6 0xa940a073a341403143717031))).map Grid.toRows)
private def box27686_28_gram834_run0 : Option (Grid 12) := box27686_28_gram834_run0Rows.map Grid.ofRows
private theorem box27686_28_gram834_run0_eq : (box27686_28_gram833_left.bind (run row27686Orientation.signs 6 0xa940a073a341403143717031)) = box27686_28_gram834_run0 := by decide +kernel

private theorem box27686_28_gram834_run : box27686_28_gram833_left.bind (run row27686Orientation.signs 6 0xa940a073a341403143717031) = box27686_28_gram834_run0 :=
  box27686_28_gram834_run0_eq

private def box27686_28_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram834_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram834_left : Option (Grid 12) := box27686_28_gram834_leftRows.map Grid.ofRows
private theorem box27686_28_gram834_left_eq : splitChild? row27686Orientation.signs box27686_28_gram834_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram834_left := by decide +kernel

private def box27686_28_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram834_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram834_right : Option (Grid 12) := box27686_28_gram834_rightRows.map Grid.ofRows
private theorem box27686_28_gram834_right_eq : splitChild? row27686Orientation.signs box27686_28_gram834_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram834_right := by decide +kernel

private def box27686_28_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram834_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273b79292a032a0a9409740b3a9b398b79497a392a390a3a9839873a2735371a34140313270a940974087a390a3a983a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram835_run0 : Option (Grid 12) := box27686_28_gram835_run0Rows.map Grid.ofRows
private theorem box27686_28_gram835_run0_eq : (box27686_28_gram834_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273b79292a032a0a9409740b3a9b398b79497a392a390a3a9839873a2735371a34140313270a940974087a390a3a983a07375a1a471a37143717031)) = box27686_28_gram835_run0 := by decide +kernel

private def box27686_28_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram835_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_28_gram835_run32 : Option (Grid 12) := box27686_28_gram835_run32Rows.map Grid.ofRows
private theorem box27686_28_gram835_run32_eq : (box27686_28_gram835_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_28_gram835_run32 := by decide +kernel

private theorem box27686_28_gram835_run : box27686_28_gram834_left.bind (run row27686Orientation.signs 33 0x52b6b2a3b5735273b79292a032a0a9409740b3a9b398b79497a392a390a3a9839873a2735371a34140313270a940974087a390a3a983a07375a1a471a37143717031) = box27686_28_gram835_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3b5735273b79292a032a0a9409740b3a9b398b79497a392a390a3a9839873a2735371a34140313270a940974087a390a3a983a07375a1a471a37143717031 box27686_28_gram835_run0_eq (box27686_28_gram835_run32_eq)

def box27686_28_gram835 : Tree 12 := .close 33 0x52b6b2a3b5735273b79292a032a0a9409740b3a9b398b79497a392a390a3a9839873a2735371a34140313270a940974087a390a3a983a07375a1a471a37143717031
private theorem box27686_28_gram835_checked : box27686_28_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram834_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram835_run (by decide +kernel)

private def box27686_28_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram834_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b3a2ba32b732b781b261b398b19861a5b265b794b1848493b19381939873b5739173a653b792635297409140b398b79487a392a390a3a9839873a27352732173a07363725371a34140313270a940974087a3904375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram836_run0 : Option (Grid 12) := box27686_28_gram836_run0Rows.map Grid.ofRows
private theorem box27686_28_gram836_run0_eq : (box27686_28_gram834_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b3a2ba32b732b781b261b398b19861a5b265b794b1848493b19381939873b5739173a653b792635297409140b398b79487a392a390a3a9839873a27352732173a07363725371a34140313270a940974087a3904375a1a471a37143717031)) = box27686_28_gram836_run0 := by decide +kernel

private def box27686_28_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram836_run0.bind (run row27686Orientation.signs 18 0x52b6b2a3b573b3a2ba32b732b781b261b398b19861a5b265b794b1848493b19381939873))).map Grid.toRows)
private def box27686_28_gram836_run32 : Option (Grid 12) := box27686_28_gram836_run32Rows.map Grid.ofRows
private theorem box27686_28_gram836_run32_eq : (box27686_28_gram836_run0.bind (run row27686Orientation.signs 18 0x52b6b2a3b573b3a2ba32b732b781b261b398b19861a5b265b794b1848493b19381939873)) = box27686_28_gram836_run32 := by decide +kernel

private theorem box27686_28_gram836_run : box27686_28_gram834_right.bind (run row27686Orientation.signs 50 0x52b6b2a3b573b3a2ba32b732b781b261b398b19861a5b265b794b1848493b19381939873b5739173a653b792635297409140b398b79487a392a390a3a9839873a27352732173a07363725371a34140313270a940974087a3904375a1a471a37143717031) = box27686_28_gram836_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b2a3b573b3a2ba32b732b781b261b398b19861a5b265b794b1848493b19381939873b5739173a653b792635297409140b398b79487a392a390a3a9839873a27352732173a07363725371a34140313270a940974087a3904375a1a471a37143717031 box27686_28_gram836_run0_eq (box27686_28_gram836_run32_eq)

def box27686_28_gram836 : Tree 12 := .close 50 0x52b6b2a3b573b3a2ba32b732b781b261b398b19861a5b265b794b1848493b19381939873b5739173a653b792635297409140b398b79487a392a390a3a9839873a27352732173a07363725371a34140313270a940974087a3904375a1a471a37143717031
private theorem box27686_28_gram836_checked : box27686_28_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram834_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram836_run (by decide +kernel)

def box27686_28_gram834 : Tree 12 := .split 6 0xa940a073a341403143717031 1 7 (-102052188505407) box27686_28_gram835 box27686_28_gram836
private theorem box27686_28_gram834_checked : box27686_28_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram833_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram834_run box27686_28_gram834_left_eq box27686_28_gram834_right_eq box27686_28_gram835_checked box27686_28_gram836_checked

private def box27686_28_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram833_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_28_gram837_run0 : Option (Grid 12) := box27686_28_gram837_run0Rows.map Grid.ofRows
private theorem box27686_28_gram837_run0_eq : (box27686_28_gram833_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_28_gram837_run0 := by decide +kernel

private theorem box27686_28_gram837_run : box27686_28_gram833_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_28_gram837_run0 :=
  box27686_28_gram837_run0_eq

private def box27686_28_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram837_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram837_left : Option (Grid 12) := box27686_28_gram837_leftRows.map Grid.ofRows
private theorem box27686_28_gram837_left_eq : splitChild? row27686Orientation.signs box27686_28_gram837_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram837_left := by decide +kernel

private def box27686_28_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram837_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram837_right : Option (Grid 12) := box27686_28_gram837_rightRows.map Grid.ofRows
private theorem box27686_28_gram837_right_eq : splitChild? row27686Orientation.signs box27686_28_gram837_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram837_right := by decide +kernel

private def box27686_28_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram837_left.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b5735273b7929740b3a9b398b79497a392a3a9839873a273a34140313270a9409740a073904375a1a47143717031))).map Grid.toRows)
private def box27686_28_gram838_run0 : Option (Grid 12) := box27686_28_gram838_run0Rows.map Grid.ofRows
private theorem box27686_28_gram838_run0_eq : (box27686_28_gram837_left.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b5735273b7929740b3a9b398b79497a392a3a9839873a273a34140313270a9409740a073904375a1a47143717031)) = box27686_28_gram838_run0 := by decide +kernel

private theorem box27686_28_gram838_run : box27686_28_gram837_left.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b5735273b7929740b3a9b398b79497a392a3a9839873a273a34140313270a9409740a073904375a1a47143717031) = box27686_28_gram838_run0 :=
  box27686_28_gram838_run0_eq

def box27686_28_gram838 : Tree 12 := .close 26 0x52b6b2a3ba83b5735273b7929740b3a9b398b79497a392a3a9839873a273a34140313270a9409740a073904375a1a47143717031
private theorem box27686_28_gram838_checked : box27686_28_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram837_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram838_run (by decide +kernel)

private def box27686_28_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram837_right.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b19381939873b573a653b7926352a9409740b398b79492a390a3a9839873a2735273217363725371a341403192a03270a940974087a38493a0739143904375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram839_run0 : Option (Grid 12) := box27686_28_gram839_run0Rows.map Grid.ofRows
private theorem box27686_28_gram839_run0_eq : (box27686_28_gram837_right.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b19381939873b573a653b7926352a9409740b398b79492a390a3a9839873a2735273217363725371a341403192a03270a940974087a38493a0739143904375a1a471a37143717031)) = box27686_28_gram839_run0 := by decide +kernel

private def box27686_28_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram839_run0.bind (run row27686Orientation.signs 19 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b19381939873b573))).map Grid.toRows)
private def box27686_28_gram839_run32 : Option (Grid 12) := box27686_28_gram839_run32Rows.map Grid.ofRows
private theorem box27686_28_gram839_run32_eq : (box27686_28_gram839_run0.bind (run row27686Orientation.signs 19 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b19381939873b573)) = box27686_28_gram839_run32 := by decide +kernel

private theorem box27686_28_gram839_run : box27686_28_gram837_right.bind (run row27686Orientation.signs 51 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b19381939873b573a653b7926352a9409740b398b79492a390a3a9839873a2735273217363725371a341403192a03270a940974087a38493a0739143904375a1a471a37143717031) = box27686_28_gram839_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b19381939873b573a653b7926352a9409740b398b79492a390a3a9839873a2735273217363725371a341403192a03270a940974087a38493a0739143904375a1a471a37143717031 box27686_28_gram839_run0_eq (box27686_28_gram839_run32_eq)

def box27686_28_gram839 : Tree 12 := .close 51 0x21b661a5b175b7a3b2a3ba32b732b261a621b3a9b398b19861a5b265b184b19381939873b573a653b7926352a9409740b398b79492a390a3a9839873a2735273217363725371a341403192a03270a940974087a38493a0739143904375a1a471a37143717031
private theorem box27686_28_gram839_checked : box27686_28_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram837_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram839_run (by decide +kernel)

def box27686_28_gram837 : Tree 12 := .split 2 0x40314371 1 7 (-102052188505407) box27686_28_gram838 box27686_28_gram839
private theorem box27686_28_gram837_checked : box27686_28_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram833_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram837_run box27686_28_gram837_left_eq box27686_28_gram837_right_eq box27686_28_gram838_checked box27686_28_gram839_checked

def box27686_28_gram833 : Tree 12 := .split 1 0xa471 3 7 (15074752960754) box27686_28_gram834 box27686_28_gram837
private theorem box27686_28_gram833_checked : box27686_28_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram832_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram833_run box27686_28_gram833_left_eq box27686_28_gram833_right_eq box27686_28_gram834_checked box27686_28_gram837_checked

private def box27686_28_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram832_right.bind (run row27686Orientation.signs 9 0xa94090a3a341a940a07375a182a1a471a341))).map Grid.toRows)
private def box27686_28_gram840_run0 : Option (Grid 12) := box27686_28_gram840_run0Rows.map Grid.ofRows
private theorem box27686_28_gram840_run0_eq : (box27686_28_gram832_right.bind (run row27686Orientation.signs 9 0xa94090a3a341a940a07375a182a1a471a341)) = box27686_28_gram840_run0 := by decide +kernel

private theorem box27686_28_gram840_run : box27686_28_gram832_right.bind (run row27686Orientation.signs 9 0xa94090a3a341a940a07375a182a1a471a341) = box27686_28_gram840_run0 :=
  box27686_28_gram840_run0_eq

private def box27686_28_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram840_run0 0 0 3 7 (15074752960754) false).map Grid.toRows)
private def box27686_28_gram840_left : Option (Grid 12) := box27686_28_gram840_leftRows.map Grid.ofRows
private theorem box27686_28_gram840_left_eq : splitChild? row27686Orientation.signs box27686_28_gram840_run0 0 0 3 7 (15074752960754) false = box27686_28_gram840_left := by decide +kernel

private def box27686_28_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram840_run0 0 0 3 7 (15074752960754) true).map Grid.toRows)
private def box27686_28_gram840_right : Option (Grid 12) := box27686_28_gram840_rightRows.map Grid.ofRows
private theorem box27686_28_gram840_right_eq : splitChild? row27686Orientation.signs box27686_28_gram840_run0 0 0 3 7 (15074752960754) true = box27686_28_gram840_right := by decide +kernel

private def box27686_28_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram840_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b792b562b2a852b6b26597a392a3b5735273b792ba81537192a0a9b8b7a8b2a8b198b26575a392a3b57352738173ba81b7815371a940b7a8b398b1988793b193ba839873a273827391738173217397409140b3a8b39890a387939873a34140313270a940974087a375a390a3a07343717031))).map Grid.toRows)
private def box27686_28_gram841_run0 : Option (Grid 12) := box27686_28_gram841_run0Rows.map Grid.ofRows
private theorem box27686_28_gram841_run0_eq : (box27686_28_gram840_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b792b562b2a852b6b26597a392a3b5735273b792ba81537192a0a9b8b7a8b2a8b198b26575a392a3b57352738173ba81b7815371a940b7a8b398b1988793b193ba839873a273827391738173217397409140b3a8b39890a387939873a34140313270a940974087a375a390a3a07343717031)) = box27686_28_gram841_run0 := by decide +kernel

private def box27686_28_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram841_run0.bind (run row27686Orientation.signs 28 0xa15252b6b573b792b562b2a852b6b26597a392a3b5735273b792ba81537192a0a9b8b7a8b2a8b198b26575a392a3b57352738173ba81b781))).map Grid.toRows)
private def box27686_28_gram841_run32 : Option (Grid 12) := box27686_28_gram841_run32Rows.map Grid.ofRows
private theorem box27686_28_gram841_run32_eq : (box27686_28_gram841_run0.bind (run row27686Orientation.signs 28 0xa15252b6b573b792b562b2a852b6b26597a392a3b5735273b792ba81537192a0a9b8b7a8b2a8b198b26575a392a3b57352738173ba81b781)) = box27686_28_gram841_run32 := by decide +kernel

private theorem box27686_28_gram841_run : box27686_28_gram840_left.bind (run row27686Orientation.signs 60 0xa15252b6b573b792b562b2a852b6b26597a392a3b5735273b792ba81537192a0a9b8b7a8b2a8b198b26575a392a3b57352738173ba81b7815371a940b7a8b398b1988793b193ba839873a273827391738173217397409140b3a8b39890a387939873a34140313270a940974087a375a390a3a07343717031) = box27686_28_gram841_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xa15252b6b573b792b562b2a852b6b26597a392a3b5735273b792ba81537192a0a9b8b7a8b2a8b198b26575a392a3b57352738173ba81b7815371a940b7a8b398b1988793b193ba839873a273827391738173217397409140b3a8b39890a387939873a34140313270a940974087a375a390a3a07343717031 box27686_28_gram841_run0_eq (box27686_28_gram841_run32_eq)

def box27686_28_gram841 : Tree 12 := .close 60 0xa15252b6b573b792b562b2a852b6b26597a392a3b5735273b792ba81537192a0a9b8b7a8b2a8b198b26575a392a3b57352738173ba81b7815371a940b7a8b398b1988793b193ba839873a273827391738173217397409140b3a8b39890a387939873a34140313270a940974087a375a390a3a07343717031
private theorem box27686_28_gram841_checked : box27686_28_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram840_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram841_run (by decide +kernel)

private def box27686_28_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram840_right.bind (run row27686Orientation.signs 32 0x81b686b561a5b175b193b5738573b562b352b7327532a6218621b2a852b661a5a675b265b573a653b792b5626352ba818571b398b19852b6b26597a392a381939873b5739173b79292a0a94097409140a9b8b7a8b2a8b26592a390a3b573ba81b781a940b7a8b398b1988793b1938193ba83987397409140b39890a39873a27382735273917332a0a9409740b3a887a375a32173a073a3414031327063725371437170313270))).map Grid.toRows)
private def box27686_28_gram842_run0 : Option (Grid 12) := box27686_28_gram842_run0Rows.map Grid.ofRows
private theorem box27686_28_gram842_run0_eq : (box27686_28_gram840_right.bind (run row27686Orientation.signs 32 0x81b686b561a5b175b193b5738573b562b352b7327532a6218621b2a852b661a5a675b265b573a653b792b5626352ba818571b398b19852b6b26597a392a381939873b5739173b79292a0a94097409140a9b8b7a8b2a8b26592a390a3b573ba81b781a940b7a8b398b1988793b1938193ba83987397409140b39890a39873a27382735273917332a0a9409740b3a887a375a32173a073a3414031327063725371437170313270)) = box27686_28_gram842_run0 := by decide +kernel

private def box27686_28_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram842_run0.bind (run row27686Orientation.signs 32 0x81b686b561a5b175b193b5738573b562b352b7327532a6218621b2a852b661a5a675b265b573a653b792b5626352ba818571b398b19852b6b26597a392a381939873b5739173b79292a0a94097409140a9b8b7a8b2a8b26592a390a3b573ba81b781a940b7a8))).map Grid.toRows)
private def box27686_28_gram842_run32 : Option (Grid 12) := box27686_28_gram842_run32Rows.map Grid.ofRows
private theorem box27686_28_gram842_run32_eq : (box27686_28_gram842_run0.bind (run row27686Orientation.signs 32 0x81b686b561a5b175b193b5738573b562b352b7327532a6218621b2a852b661a5a675b265b573a653b792b5626352ba818571b398b19852b6b26597a392a381939873b5739173b79292a0a94097409140a9b8b7a8b2a8b26592a390a3b573ba81b781a940b7a8)) = box27686_28_gram842_run32 := by decide +kernel

private def box27686_28_gram842_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram842_run32.bind (run row27686Orientation.signs 19 0x81b686b561a5b175b193b5738573b562b352b7327532a6218621b2a852b661a5a675b265b573))).map Grid.toRows)
private def box27686_28_gram842_run64 : Option (Grid 12) := box27686_28_gram842_run64Rows.map Grid.ofRows
private theorem box27686_28_gram842_run64_eq : (box27686_28_gram842_run32.bind (run row27686Orientation.signs 19 0x81b686b561a5b175b193b5738573b562b352b7327532a6218621b2a852b661a5a675b265b573)) = box27686_28_gram842_run64 := by decide +kernel

private theorem box27686_28_gram842_run : box27686_28_gram840_right.bind (run row27686Orientation.signs 83 0x81b686b561a5b175b193b5738573b562b352b7327532a6218621b2a852b661a5a675b265b573a653b792b5626352ba818571b398b19852b6b26597a392a381939873b5739173b79292a0a94097409140a9b8b7a8b2a8b26592a390a3b573ba81b781a940b7a8b398b1988793b1938193ba83987397409140b39890a39873a27382735273917332a0a9409740b3a887a375a32173a073a3414031327063725371437170313270) = box27686_28_gram842_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x81b686b561a5b175b193b5738573b562b352b7327532a6218621b2a852b661a5a675b265b573a653b792b5626352ba818571b398b19852b6b26597a392a381939873b5739173b79292a0a94097409140a9b8b7a8b2a8b26592a390a3b573ba81b781a940b7a8b398b1988793b1938193ba83987397409140b39890a39873a27382735273917332a0a9409740b3a887a375a32173a073a3414031327063725371437170313270 box27686_28_gram842_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x81b686b561a5b175b193b5738573b562b352b7327532a6218621b2a852b661a5a675b265b573a653b792b5626352ba818571b398b19852b6b26597a392a381939873b5739173b79292a0a94097409140a9b8b7a8b2a8b26592a390a3b573ba81b781a940b7a8 box27686_28_gram842_run32_eq (box27686_28_gram842_run64_eq))

def box27686_28_gram842 : Tree 12 := .close 83 0x81b686b561a5b175b193b5738573b562b352b7327532a6218621b2a852b661a5a675b265b573a653b792b5626352ba818571b398b19852b6b26597a392a381939873b5739173b79292a0a94097409140a9b8b7a8b2a8b26592a390a3b573ba81b781a940b7a8b398b1988793b1938193ba83987397409140b39890a39873a27382735273917332a0a9409740b3a887a375a32173a073a3414031327063725371437170313270
private theorem box27686_28_gram842_checked : box27686_28_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram840_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram842_run (by decide +kernel)

def box27686_28_gram840 : Tree 12 := .split 9 0xa94090a3a341a940a07375a182a1a471a341 3 7 (15074752960754) box27686_28_gram841 box27686_28_gram842
private theorem box27686_28_gram840_checked : box27686_28_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram832_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram840_run box27686_28_gram840_left_eq box27686_28_gram840_right_eq box27686_28_gram841_checked box27686_28_gram842_checked

def box27686_28_gram832 : Tree 12 := .split 16 0x984084938471981084a787a38073a341403187a39143a471a371437197417031 1 10 (151987267514819) box27686_28_gram833 box27686_28_gram840
private theorem box27686_28_gram832_checked : box27686_28_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram824_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram832_run box27686_28_gram832_left_eq box27686_28_gram832_right_eq box27686_28_gram833_checked box27686_28_gram840_checked

def box27686_28_gram824 : Tree 12 := .split 4 0x9230914343713270 1 7 (-107688636678230) box27686_28_gram825 box27686_28_gram832
theorem box27686_28_gram824_checked : box27686_28_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram804_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram824_run box27686_28_gram824_left_eq box27686_28_gram824_right_eq box27686_28_gram825_checked box27686_28_gram832_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
