module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram167_run : box27686_17_gram137_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram137_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram137_right

private def box27686_17_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram137_right 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram167_left : Option (Grid 12) := box27686_17_gram167_leftRows.map Grid.ofRows
private theorem box27686_17_gram167_left_eq : splitChild? row27686Orientation.signs box27686_17_gram137_right 0 0 1 7 (-137985745758452) false = box27686_17_gram167_left := by decide +kernel

private def box27686_17_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram137_right 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram167_right : Option (Grid 12) := box27686_17_gram167_rightRows.map Grid.ofRows
private theorem box27686_17_gram167_right_eq : splitChild? row27686Orientation.signs box27686_17_gram137_right 0 0 1 7 (-137985745758452) true = box27686_17_gram167_right := by decide +kernel

private def box27686_17_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram167_left.bind (run row27686Orientation.signs 9 0x9740907397404375a9745073974175317031))).map Grid.toRows)
private def box27686_17_gram168_run0 : Option (Grid 12) := box27686_17_gram168_run0Rows.map Grid.ofRows
private theorem box27686_17_gram168_run0_eq : (box27686_17_gram167_left.bind (run row27686Orientation.signs 9 0x9740907397404375a9745073974175317031)) = box27686_17_gram168_run0 := by decide +kernel

private theorem box27686_17_gram168_run : box27686_17_gram167_left.bind (run row27686Orientation.signs 9 0x9740907397404375a9745073974175317031) = box27686_17_gram168_run0 :=
  box27686_17_gram168_run0_eq

private def box27686_17_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram168_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram168_left : Option (Grid 12) := box27686_17_gram168_leftRows.map Grid.ofRows
private theorem box27686_17_gram168_left_eq : splitChild? row27686Orientation.signs box27686_17_gram168_run0 0 0 1 10 (137985745758451) false = box27686_17_gram168_left := by decide +kernel

private def box27686_17_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram168_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram168_right : Option (Grid 12) := box27686_17_gram168_rightRows.map Grid.ofRows
private theorem box27686_17_gram168_right_eq : splitChild? row27686Orientation.signs box27686_17_gram168_run0 0 0 1 10 (137985745758451) true = box27686_17_gram168_right := by decide +kernel

private def box27686_17_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram168_left.bind (run row27686Orientation.signs 2 0xa471a051))).map Grid.toRows)
private def box27686_17_gram169_run0 : Option (Grid 12) := box27686_17_gram169_run0Rows.map Grid.ofRows
private theorem box27686_17_gram169_run0_eq : (box27686_17_gram168_left.bind (run row27686Orientation.signs 2 0xa471a051)) = box27686_17_gram169_run0 := by decide +kernel

private theorem box27686_17_gram169_run : box27686_17_gram168_left.bind (run row27686Orientation.signs 2 0xa471a051) = box27686_17_gram169_run0 :=
  box27686_17_gram169_run0_eq

private def box27686_17_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram169_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram169_left : Option (Grid 12) := box27686_17_gram169_leftRows.map Grid.ofRows
private theorem box27686_17_gram169_left_eq : splitChild? row27686Orientation.signs box27686_17_gram169_run0 0 0 3 7 (4418503317507) false = box27686_17_gram169_left := by decide +kernel

private def box27686_17_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram169_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram169_right : Option (Grid 12) := box27686_17_gram169_rightRows.map Grid.ofRows
private theorem box27686_17_gram169_right_eq : splitChild? row27686Orientation.signs box27686_17_gram169_run0 0 0 3 7 (4418503317507) true = box27686_17_gram169_right := by decide +kernel

private def box27686_17_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram169_left.bind (run row27686Orientation.signs 15 0x879380739870879398708073a940974087a39073a3414031974043717031))).map Grid.toRows)
private def box27686_17_gram170_run0 : Option (Grid 12) := box27686_17_gram170_run0Rows.map Grid.ofRows
private theorem box27686_17_gram170_run0_eq : (box27686_17_gram169_left.bind (run row27686Orientation.signs 15 0x879380739870879398708073a940974087a39073a3414031974043717031)) = box27686_17_gram170_run0 := by decide +kernel

private theorem box27686_17_gram170_run : box27686_17_gram169_left.bind (run row27686Orientation.signs 15 0x879380739870879398708073a940974087a39073a3414031974043717031) = box27686_17_gram170_run0 :=
  box27686_17_gram170_run0_eq

private def box27686_17_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram170_run0 0 0 1 7 (-149506922515528) false).map Grid.toRows)
private def box27686_17_gram170_left : Option (Grid 12) := box27686_17_gram170_leftRows.map Grid.ofRows
private theorem box27686_17_gram170_left_eq : splitChild? row27686Orientation.signs box27686_17_gram170_run0 0 0 1 7 (-149506922515528) false = box27686_17_gram170_left := by decide +kernel

private def box27686_17_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram170_run0 0 0 1 7 (-149506922515528) true).map Grid.toRows)
private def box27686_17_gram170_right : Option (Grid 12) := box27686_17_gram170_rightRows.map Grid.ofRows
private theorem box27686_17_gram170_right_eq : splitChild? row27686Orientation.signs box27686_17_gram170_run0 0 0 1 7 (-149506922515528) true = box27686_17_gram170_right := by decide +kernel

private def box27686_17_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram170_left.bind (run row27686Orientation.signs 12 0xa983a341a4909870a940a983a0739073a471a37143717031))).map Grid.toRows)
private def box27686_17_gram171_run0 : Option (Grid 12) := box27686_17_gram171_run0Rows.map Grid.ofRows
private theorem box27686_17_gram171_run0_eq : (box27686_17_gram170_left.bind (run row27686Orientation.signs 12 0xa983a341a4909870a940a983a0739073a471a37143717031)) = box27686_17_gram171_run0 := by decide +kernel

private theorem box27686_17_gram171_run : box27686_17_gram170_left.bind (run row27686Orientation.signs 12 0xa983a341a4909870a940a983a0739073a471a37143717031) = box27686_17_gram171_run0 :=
  box27686_17_gram171_run0_eq

def box27686_17_gram171 : Tree 12 := .close 12 0xa983a341a4909870a940a983a0739073a471a37143717031
private theorem box27686_17_gram171_checked : box27686_17_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram170_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram171_run (by decide +kernel)

private def box27686_17_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram170_right.bind (run row27686Orientation.signs 17 0xa9839873a341a4909870a940a09787a380a3a983a0739073a471a371437170319870))).map Grid.toRows)
private def box27686_17_gram172_run0 : Option (Grid 12) := box27686_17_gram172_run0Rows.map Grid.ofRows
private theorem box27686_17_gram172_run0_eq : (box27686_17_gram170_right.bind (run row27686Orientation.signs 17 0xa9839873a341a4909870a940a09787a380a3a983a0739073a471a371437170319870)) = box27686_17_gram172_run0 := by decide +kernel

private theorem box27686_17_gram172_run : box27686_17_gram170_right.bind (run row27686Orientation.signs 17 0xa9839873a341a4909870a940a09787a380a3a983a0739073a471a371437170319870) = box27686_17_gram172_run0 :=
  box27686_17_gram172_run0_eq

def box27686_17_gram172 : Tree 12 := .close 17 0xa9839873a341a4909870a940a09787a380a3a983a0739073a471a371437170319870
private theorem box27686_17_gram172_checked : box27686_17_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram170_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram172_run (by decide +kernel)

def box27686_17_gram170 : Tree 12 := .split 15 0x879380739870879398708073a940974087a39073a3414031974043717031 1 7 (-149506922515528) box27686_17_gram171 box27686_17_gram172
private theorem box27686_17_gram170_checked : box27686_17_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram169_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram170_run box27686_17_gram170_left_eq box27686_17_gram170_right_eq box27686_17_gram171_checked box27686_17_gram172_checked

private def box27686_17_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram169_right.bind (run row27686Orientation.signs 14 0x73a887939870974090738073974087a39073a3414031a37043717031))).map Grid.toRows)
private def box27686_17_gram173_run0 : Option (Grid 12) := box27686_17_gram173_run0Rows.map Grid.ofRows
private theorem box27686_17_gram173_run0_eq : (box27686_17_gram169_right.bind (run row27686Orientation.signs 14 0x73a887939870974090738073974087a39073a3414031a37043717031)) = box27686_17_gram173_run0 := by decide +kernel

private theorem box27686_17_gram173_run : box27686_17_gram169_right.bind (run row27686Orientation.signs 14 0x73a887939870974090738073974087a39073a3414031a37043717031) = box27686_17_gram173_run0 :=
  box27686_17_gram173_run0_eq

def box27686_17_gram173 : Tree 12 := .close 14 0x73a887939870974090738073974087a39073a3414031a37043717031
private theorem box27686_17_gram173_checked : box27686_17_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram169_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram173_run (by decide +kernel)

def box27686_17_gram169 : Tree 12 := .split 2 0xa471a051 3 7 (4418503317507) box27686_17_gram170 box27686_17_gram173
private theorem box27686_17_gram169_checked : box27686_17_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram168_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram169_run box27686_17_gram169_left_eq box27686_17_gram169_right_eq box27686_17_gram170_checked box27686_17_gram173_checked

private def box27686_17_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram168_right.bind (run row27686Orientation.signs 7 0x87a380a3a341a04175a1a471a051))).map Grid.toRows)
private def box27686_17_gram174_run0 : Option (Grid 12) := box27686_17_gram174_run0Rows.map Grid.ofRows
private theorem box27686_17_gram174_run0_eq : (box27686_17_gram168_right.bind (run row27686Orientation.signs 7 0x87a380a3a341a04175a1a471a051)) = box27686_17_gram174_run0 := by decide +kernel

private theorem box27686_17_gram174_run : box27686_17_gram168_right.bind (run row27686Orientation.signs 7 0x87a380a3a341a04175a1a471a051) = box27686_17_gram174_run0 :=
  box27686_17_gram174_run0_eq

private def box27686_17_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram174_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram174_left : Option (Grid 12) := box27686_17_gram174_leftRows.map Grid.ofRows
private theorem box27686_17_gram174_left_eq : splitChild? row27686Orientation.signs box27686_17_gram174_run0 0 0 3 7 (4418503317507) false = box27686_17_gram174_left := by decide +kernel

private def box27686_17_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram174_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram174_right : Option (Grid 12) := box27686_17_gram174_rightRows.map Grid.ofRows
private theorem box27686_17_gram174_right_eq : splitChild? row27686Orientation.signs box27686_17_gram174_run0 0 0 3 7 (4418503317507) true = box27686_17_gram174_right := by decide +kernel

private def box27686_17_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram174_left.bind (run row27686Orientation.signs 8 0x879398708073974087a3879370319870))).map Grid.toRows)
private def box27686_17_gram175_run0 : Option (Grid 12) := box27686_17_gram175_run0Rows.map Grid.ofRows
private theorem box27686_17_gram175_run0_eq : (box27686_17_gram174_left.bind (run row27686Orientation.signs 8 0x879398708073974087a3879370319870)) = box27686_17_gram175_run0 := by decide +kernel

private theorem box27686_17_gram175_run : box27686_17_gram174_left.bind (run row27686Orientation.signs 8 0x879398708073974087a3879370319870) = box27686_17_gram175_run0 :=
  box27686_17_gram175_run0_eq

private def box27686_17_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram175_run0 0 0 1 7 (-149506922515528) false).map Grid.toRows)
private def box27686_17_gram175_left : Option (Grid 12) := box27686_17_gram175_leftRows.map Grid.ofRows
private theorem box27686_17_gram175_left_eq : splitChild? row27686Orientation.signs box27686_17_gram175_run0 0 0 1 7 (-149506922515528) false = box27686_17_gram175_left := by decide +kernel

private def box27686_17_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram175_run0 0 0 1 7 (-149506922515528) true).map Grid.toRows)
private def box27686_17_gram175_right : Option (Grid 12) := box27686_17_gram175_rightRows.map Grid.ofRows
private theorem box27686_17_gram175_right_eq : splitChild? row27686Orientation.signs box27686_17_gram175_run0 0 0 1 7 (-149506922515528) true = box27686_17_gram175_right := by decide +kernel

private def box27686_17_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram175_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_17_gram176_run0 : Option (Grid 12) := box27686_17_gram176_run0Rows.map Grid.ofRows
private theorem box27686_17_gram176_run0_eq : (box27686_17_gram175_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_17_gram176_run0 := by decide +kernel

private theorem box27686_17_gram176_run : box27686_17_gram175_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_17_gram176_run0 :=
  box27686_17_gram176_run0_eq

def box27686_17_gram176 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_17_gram176_checked : box27686_17_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram176_run (by decide +kernel)

private def box27686_17_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram175_right.bind (run row27686Orientation.signs 19 0x40a9a9b8a073ba81a940b198b1938193987391739740b3989873403187a3a471a37143717031))).map Grid.toRows)
private def box27686_17_gram177_run0 : Option (Grid 12) := box27686_17_gram177_run0Rows.map Grid.ofRows
private theorem box27686_17_gram177_run0_eq : (box27686_17_gram175_right.bind (run row27686Orientation.signs 19 0x40a9a9b8a073ba81a940b198b1938193987391739740b3989873403187a3a471a37143717031)) = box27686_17_gram177_run0 := by decide +kernel

private theorem box27686_17_gram177_run : box27686_17_gram175_right.bind (run row27686Orientation.signs 19 0x40a9a9b8a073ba81a940b198b1938193987391739740b3989873403187a3a471a37143717031) = box27686_17_gram177_run0 :=
  box27686_17_gram177_run0_eq

def box27686_17_gram177 : Tree 12 := .close 19 0x40a9a9b8a073ba81a940b198b1938193987391739740b3989873403187a3a471a37143717031
private theorem box27686_17_gram177_checked : box27686_17_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram175_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram177_run (by decide +kernel)

def box27686_17_gram175 : Tree 12 := .split 8 0x879398708073974087a3879370319870 1 7 (-149506922515528) box27686_17_gram176 box27686_17_gram177
private theorem box27686_17_gram175_checked : box27686_17_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram174_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram175_run box27686_17_gram175_left_eq box27686_17_gram175_right_eq box27686_17_gram176_checked box27686_17_gram177_checked

private def box27686_17_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram174_right.bind (run row27686Orientation.signs 32 0xa38787a5a37575a3879398738573a3417531a490a940974073a885a787a38793a983a073a351403198709740a37587a387939073807353714371753170319870))).map Grid.toRows)
private def box27686_17_gram178_run0 : Option (Grid 12) := box27686_17_gram178_run0Rows.map Grid.ofRows
private theorem box27686_17_gram178_run0_eq : (box27686_17_gram174_right.bind (run row27686Orientation.signs 32 0xa38787a5a37575a3879398738573a3417531a490a940974073a885a787a38793a983a073a351403198709740a37587a387939073807353714371753170319870)) = box27686_17_gram178_run0 := by decide +kernel

private theorem box27686_17_gram178_run : box27686_17_gram174_right.bind (run row27686Orientation.signs 32 0xa38787a5a37575a3879398738573a3417531a490a940974073a885a787a38793a983a073a351403198709740a37587a387939073807353714371753170319870) = box27686_17_gram178_run0 :=
  box27686_17_gram178_run0_eq

def box27686_17_gram178 : Tree 12 := .close 32 0xa38787a5a37575a3879398738573a3417531a490a940974073a885a787a38793a983a073a351403198709740a37587a387939073807353714371753170319870
private theorem box27686_17_gram178_checked : box27686_17_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram174_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram178_run (by decide +kernel)

def box27686_17_gram174 : Tree 12 := .split 7 0x87a380a3a341a04175a1a471a051 3 7 (4418503317507) box27686_17_gram175 box27686_17_gram178
private theorem box27686_17_gram174_checked : box27686_17_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram168_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram174_run box27686_17_gram174_left_eq box27686_17_gram174_right_eq box27686_17_gram175_checked box27686_17_gram178_checked

def box27686_17_gram168 : Tree 12 := .split 9 0x9740907397404375a9745073974175317031 1 10 (137985745758451) box27686_17_gram169 box27686_17_gram174
private theorem box27686_17_gram168_checked : box27686_17_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram167_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram168_run box27686_17_gram168_left_eq box27686_17_gram168_right_eq box27686_17_gram169_checked box27686_17_gram174_checked

private def box27686_17_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram167_right.bind (run row27686Orientation.signs 4 0xa941954197417031))).map Grid.toRows)
private def box27686_17_gram179_run0 : Option (Grid 12) := box27686_17_gram179_run0Rows.map Grid.ofRows
private theorem box27686_17_gram179_run0_eq : (box27686_17_gram167_right.bind (run row27686Orientation.signs 4 0xa941954197417031)) = box27686_17_gram179_run0 := by decide +kernel

private theorem box27686_17_gram179_run : box27686_17_gram167_right.bind (run row27686Orientation.signs 4 0xa941954197417031) = box27686_17_gram179_run0 :=
  box27686_17_gram179_run0_eq

private def box27686_17_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram179_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram179_left : Option (Grid 12) := box27686_17_gram179_leftRows.map Grid.ofRows
private theorem box27686_17_gram179_left_eq : splitChild? row27686Orientation.signs box27686_17_gram179_run0 0 0 1 10 (137985745758451) false = box27686_17_gram179_left := by decide +kernel

private def box27686_17_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram179_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram179_right : Option (Grid 12) := box27686_17_gram179_rightRows.map Grid.ofRows
private theorem box27686_17_gram179_right_eq : splitChild? row27686Orientation.signs box27686_17_gram179_run0 0 0 1 10 (137985745758451) true = box27686_17_gram179_right := by decide +kernel

private def box27686_17_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram179_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_17_gram180_run0 : Option (Grid 12) := box27686_17_gram180_run0Rows.map Grid.ofRows
private theorem box27686_17_gram180_run0_eq : (box27686_17_gram179_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_17_gram180_run0 := by decide +kernel

private theorem box27686_17_gram180_run : box27686_17_gram179_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_17_gram180_run0 :=
  box27686_17_gram180_run0_eq

private def box27686_17_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram180_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram180_left : Option (Grid 12) := box27686_17_gram180_leftRows.map Grid.ofRows
private theorem box27686_17_gram180_left_eq : splitChild? row27686Orientation.signs box27686_17_gram180_run0 0 0 3 7 (4418503317507) false = box27686_17_gram180_left := by decide +kernel

private def box27686_17_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram180_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram180_right : Option (Grid 12) := box27686_17_gram180_rightRows.map Grid.ofRows
private theorem box27686_17_gram180_right_eq : splitChild? row27686Orientation.signs box27686_17_gram180_run0 0 0 3 7 (4418503317507) true = box27686_17_gram180_right := by decide +kernel

private def box27686_17_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram180_left.bind (run row27686Orientation.signs 11 0x8091917397409073974087a3a3414031a37143717031))).map Grid.toRows)
private def box27686_17_gram181_run0 : Option (Grid 12) := box27686_17_gram181_run0Rows.map Grid.ofRows
private theorem box27686_17_gram181_run0_eq : (box27686_17_gram180_left.bind (run row27686Orientation.signs 11 0x8091917397409073974087a3a3414031a37143717031)) = box27686_17_gram181_run0 := by decide +kernel

private theorem box27686_17_gram181_run : box27686_17_gram180_left.bind (run row27686Orientation.signs 11 0x8091917397409073974087a3a3414031a37143717031) = box27686_17_gram181_run0 :=
  box27686_17_gram181_run0_eq

private def box27686_17_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram181_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram181_left : Option (Grid 12) := box27686_17_gram181_leftRows.map Grid.ofRows
private theorem box27686_17_gram181_left_eq : splitChild? row27686Orientation.signs box27686_17_gram181_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram181_left := by decide +kernel

private def box27686_17_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram181_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram181_right : Option (Grid 12) := box27686_17_gram181_rightRows.map Grid.ofRows
private theorem box27686_17_gram181_right_eq : splitChild? row27686Orientation.signs box27686_17_gram181_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram181_right := by decide +kernel

private def box27686_17_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram181_left.bind (run row27686Orientation.signs 18 0xa09790a4a09497a3a983a04140319870a940974087a3a07390738073a471a37143717031))).map Grid.toRows)
private def box27686_17_gram182_run0 : Option (Grid 12) := box27686_17_gram182_run0Rows.map Grid.ofRows
private theorem box27686_17_gram182_run0_eq : (box27686_17_gram181_left.bind (run row27686Orientation.signs 18 0xa09790a4a09497a3a983a04140319870a940974087a3a07390738073a471a37143717031)) = box27686_17_gram182_run0 := by decide +kernel

private theorem box27686_17_gram182_run : box27686_17_gram181_left.bind (run row27686Orientation.signs 18 0xa09790a4a09497a3a983a04140319870a940974087a3a07390738073a471a37143717031) = box27686_17_gram182_run0 :=
  box27686_17_gram182_run0_eq

def box27686_17_gram182 : Tree 12 := .close 18 0xa09790a4a09497a3a983a04140319870a940974087a3a07390738073a471a37143717031
private theorem box27686_17_gram182_checked : box27686_17_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram181_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram182_run (by decide +kernel)

private def box27686_17_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram181_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_17_gram183_run0 : Option (Grid 12) := box27686_17_gram183_run0Rows.map Grid.ofRows
private theorem box27686_17_gram183_run0_eq : (box27686_17_gram181_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_17_gram183_run0 := by decide +kernel

private theorem box27686_17_gram183_run : box27686_17_gram181_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_17_gram183_run0 :=
  box27686_17_gram183_run0_eq

def box27686_17_gram183 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_17_gram183_checked : box27686_17_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram181_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram183_run (by decide +kernel)

def box27686_17_gram181 : Tree 12 := .split 11 0x8091917397409073974087a3a3414031a37143717031 1 7 (-126464569001376) box27686_17_gram182 box27686_17_gram183
private theorem box27686_17_gram181_checked : box27686_17_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram180_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram181_run box27686_17_gram181_left_eq box27686_17_gram181_right_eq box27686_17_gram182_checked box27686_17_gram183_checked

private def box27686_17_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram180_right.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031))).map Grid.toRows)
private def box27686_17_gram184_run0 : Option (Grid 12) := box27686_17_gram184_run0Rows.map Grid.ofRows
private theorem box27686_17_gram184_run0_eq : (box27686_17_gram180_right.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031)) = box27686_17_gram184_run0 := by decide +kernel

private theorem box27686_17_gram184_run : box27686_17_gram180_right.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031) = box27686_17_gram184_run0 :=
  box27686_17_gram184_run0_eq

private def box27686_17_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram184_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram184_left : Option (Grid 12) := box27686_17_gram184_leftRows.map Grid.ofRows
private theorem box27686_17_gram184_left_eq : splitChild? row27686Orientation.signs box27686_17_gram184_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram184_left := by decide +kernel

private def box27686_17_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram184_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram184_right : Option (Grid 12) := box27686_17_gram184_rightRows.map Grid.ofRows
private theorem box27686_17_gram184_right_eq : splitChild? row27686Orientation.signs box27686_17_gram184_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram184_right := by decide +kernel

private def box27686_17_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram184_left.bind (run row27686Orientation.signs 14 0xa094a983a0739073a3419870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_17_gram185_run0 : Option (Grid 12) := box27686_17_gram185_run0Rows.map Grid.ofRows
private theorem box27686_17_gram185_run0_eq : (box27686_17_gram184_left.bind (run row27686Orientation.signs 14 0xa094a983a0739073a3419870974087a390738073a471a37143717031)) = box27686_17_gram185_run0 := by decide +kernel

private theorem box27686_17_gram185_run : box27686_17_gram184_left.bind (run row27686Orientation.signs 14 0xa094a983a0739073a3419870974087a390738073a471a37143717031) = box27686_17_gram185_run0 :=
  box27686_17_gram185_run0_eq

def box27686_17_gram185 : Tree 12 := .close 14 0xa094a983a0739073a3419870974087a390738073a471a37143717031
private theorem box27686_17_gram185_checked : box27686_17_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram184_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram185_run (by decide +kernel)

private def box27686_17_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram184_right.bind (run row27686Orientation.signs 18 0xa094a0848493a9839873a07380739871a3414031974087a390739143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram186_run0 : Option (Grid 12) := box27686_17_gram186_run0Rows.map Grid.ofRows
private theorem box27686_17_gram186_run0_eq : (box27686_17_gram184_right.bind (run row27686Orientation.signs 18 0xa094a0848493a9839873a07380739871a3414031974087a390739143a471a37143717031)) = box27686_17_gram186_run0 := by decide +kernel

private theorem box27686_17_gram186_run : box27686_17_gram184_right.bind (run row27686Orientation.signs 18 0xa094a0848493a9839873a07380739871a3414031974087a390739143a471a37143717031) = box27686_17_gram186_run0 :=
  box27686_17_gram186_run0_eq

def box27686_17_gram186 : Tree 12 := .close 18 0xa094a0848493a9839873a07380739871a3414031974087a390739143a471a37143717031
private theorem box27686_17_gram186_checked : box27686_17_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram184_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram186_run (by decide +kernel)

def box27686_17_gram184 : Tree 12 := .split 7 0x9173974087a3a341403143717031 1 7 (-126464569001376) box27686_17_gram185 box27686_17_gram186
private theorem box27686_17_gram184_checked : box27686_17_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram184_run box27686_17_gram184_left_eq box27686_17_gram184_right_eq box27686_17_gram185_checked box27686_17_gram186_checked

def box27686_17_gram180 : Tree 12 := .split 1 0xa471 3 7 (4418503317507) box27686_17_gram181 box27686_17_gram184
private theorem box27686_17_gram180_checked : box27686_17_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram179_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram180_run box27686_17_gram180_left_eq box27686_17_gram180_right_eq box27686_17_gram181_checked box27686_17_gram184_checked

private def box27686_17_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram179_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_17_gram187_run0 : Option (Grid 12) := box27686_17_gram187_run0Rows.map Grid.ofRows
private theorem box27686_17_gram187_run0_eq : (box27686_17_gram179_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_17_gram187_run0 := by decide +kernel

private theorem box27686_17_gram187_run : box27686_17_gram179_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_17_gram187_run0 :=
  box27686_17_gram187_run0_eq

private def box27686_17_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram187_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram187_left : Option (Grid 12) := box27686_17_gram187_leftRows.map Grid.ofRows
private theorem box27686_17_gram187_left_eq : splitChild? row27686Orientation.signs box27686_17_gram187_run0 0 0 3 7 (4418503317507) false = box27686_17_gram187_left := by decide +kernel

private def box27686_17_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram187_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram187_right : Option (Grid 12) := box27686_17_gram187_rightRows.map Grid.ofRows
private theorem box27686_17_gram187_right_eq : splitChild? row27686Orientation.signs box27686_17_gram187_run0 0 0 3 7 (4418503317507) true = box27686_17_gram187_right := by decide +kernel

private def box27686_17_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram187_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031914343717031))).map Grid.toRows)
private def box27686_17_gram188_run0 : Option (Grid 12) := box27686_17_gram188_run0Rows.map Grid.ofRows
private theorem box27686_17_gram188_run0_eq : (box27686_17_gram187_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031914343717031)) = box27686_17_gram188_run0 := by decide +kernel

private theorem box27686_17_gram188_run : box27686_17_gram187_left.bind (run row27686Orientation.signs 7 0x974087a3a3414031914343717031) = box27686_17_gram188_run0 :=
  box27686_17_gram188_run0_eq

private def box27686_17_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram188_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram188_left : Option (Grid 12) := box27686_17_gram188_leftRows.map Grid.ofRows
private theorem box27686_17_gram188_left_eq : splitChild? row27686Orientation.signs box27686_17_gram188_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram188_left := by decide +kernel

private def box27686_17_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram188_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram188_right : Option (Grid 12) := box27686_17_gram188_rightRows.map Grid.ofRows
private theorem box27686_17_gram188_right_eq : splitChild? row27686Orientation.signs box27686_17_gram188_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram188_right := by decide +kernel

private def box27686_17_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram188_left.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273a273b3a9a9b8b7a8ba81b781b198b1938173a940b398879398739173a0519740981052739173217390738073503140313270974087a3a471a371537143717031))).map Grid.toRows)
private def box27686_17_gram189_run0 : Option (Grid 12) := box27686_17_gram189_run0Rows.map Grid.ofRows
private theorem box27686_17_gram189_run0_eq : (box27686_17_gram188_left.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273a273b3a9a9b8b7a8ba81b781b198b1938173a940b398879398739173a0519740981052739173217390738073503140313270974087a3a471a371537143717031)) = box27686_17_gram189_run0 := by decide +kernel

private def box27686_17_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram189_run0.bind (run row27686Orientation.signs 5 0xa15252b6b265b573b273))).map Grid.toRows)
private def box27686_17_gram189_run32 : Option (Grid 12) := box27686_17_gram189_run32Rows.map Grid.ofRows
private theorem box27686_17_gram189_run32_eq : (box27686_17_gram189_run0.bind (run row27686Orientation.signs 5 0xa15252b6b265b573b273)) = box27686_17_gram189_run32 := by decide +kernel

private theorem box27686_17_gram189_run : box27686_17_gram188_left.bind (run row27686Orientation.signs 37 0xa15252b6b265b573b273a273b3a9a9b8b7a8ba81b781b198b1938173a940b398879398739173a0519740981052739173217390738073503140313270974087a3a471a371537143717031) = box27686_17_gram189_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa15252b6b265b573b273a273b3a9a9b8b7a8ba81b781b198b1938173a940b398879398739173a0519740981052739173217390738073503140313270974087a3a471a371537143717031 box27686_17_gram189_run0_eq (box27686_17_gram189_run32_eq)

def box27686_17_gram189 : Tree 12 := .close 37 0xa15252b6b265b573b273a273b3a9a9b8b7a8ba81b781b198b1938173a940b398879398739173a0519740981052739173217390738073503140313270974087a3a471a371537143717031
private theorem box27686_17_gram189_checked : box27686_17_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram188_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram189_run (by decide +kernel)

private def box27686_17_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram188_right.bind (run row27686Orientation.signs 26 0xb783b39887939873917390735031a94098409740907380738091847153714031327084a787938493914375a19871a47143717031))).map Grid.toRows)
private def box27686_17_gram190_run0 : Option (Grid 12) := box27686_17_gram190_run0Rows.map Grid.ofRows
private theorem box27686_17_gram190_run0_eq : (box27686_17_gram188_right.bind (run row27686Orientation.signs 26 0xb783b39887939873917390735031a94098409740907380738091847153714031327084a787938493914375a19871a47143717031)) = box27686_17_gram190_run0 := by decide +kernel

private theorem box27686_17_gram190_run : box27686_17_gram188_right.bind (run row27686Orientation.signs 26 0xb783b39887939873917390735031a94098409740907380738091847153714031327084a787938493914375a19871a47143717031) = box27686_17_gram190_run0 :=
  box27686_17_gram190_run0_eq

private def box27686_17_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram190_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram190_left : Option (Grid 12) := box27686_17_gram190_leftRows.map Grid.ofRows
private theorem box27686_17_gram190_left_eq : splitChild? row27686Orientation.signs box27686_17_gram190_run0 0 0 1 10 (149506922515527) false = box27686_17_gram190_left := by decide +kernel

private def box27686_17_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram190_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram190_right : Option (Grid 12) := box27686_17_gram190_rightRows.map Grid.ofRows
private theorem box27686_17_gram190_right_eq : splitChild? row27686Orientation.signs box27686_17_gram190_run0 0 0 1 10 (149506922515527) true = box27686_17_gram190_right := by decide +kernel

private def box27686_17_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram190_left.bind (run row27686Orientation.signs 28 0x735252b6b265b2a3ba73b573a273a341a490b3a9b398b79497a3a9839873527390735371a341a041a94097a387a3a98375a1a471a371a051))).map Grid.toRows)
private def box27686_17_gram191_run0 : Option (Grid 12) := box27686_17_gram191_run0Rows.map Grid.ofRows
private theorem box27686_17_gram191_run0_eq : (box27686_17_gram190_left.bind (run row27686Orientation.signs 28 0x735252b6b265b2a3ba73b573a273a341a490b3a9b398b79497a3a9839873527390735371a341a041a94097a387a3a98375a1a471a371a051)) = box27686_17_gram191_run0 := by decide +kernel

private theorem box27686_17_gram191_run : box27686_17_gram190_left.bind (run row27686Orientation.signs 28 0x735252b6b265b2a3ba73b573a273a341a490b3a9b398b79497a3a9839873527390735371a341a041a94097a387a3a98375a1a471a371a051) = box27686_17_gram191_run0 :=
  box27686_17_gram191_run0_eq

def box27686_17_gram191 : Tree 12 := .close 28 0x735252b6b265b2a3ba73b573a273a341a490b3a9b398b79497a3a9839873527390735371a341a041a94097a387a3a98375a1a471a371a051
private theorem box27686_17_gram191_checked : box27686_17_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram190_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram191_run (by decide +kernel)

private def box27686_17_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram190_right.bind (run row27686Orientation.signs 24 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b198b1938173a051b7a8b398987387a35273507375a1a471a371))).map Grid.toRows)
private def box27686_17_gram192_run0 : Option (Grid 12) := box27686_17_gram192_run0Rows.map Grid.ofRows
private theorem box27686_17_gram192_run0_eq : (box27686_17_gram190_right.bind (run row27686Orientation.signs 24 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b198b1938173a051b7a8b398987387a35273507375a1a471a371)) = box27686_17_gram192_run0 := by decide +kernel

private theorem box27686_17_gram192_run : box27686_17_gram190_right.bind (run row27686Orientation.signs 24 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b198b1938173a051b7a8b398987387a35273507375a1a471a371) = box27686_17_gram192_run0 :=
  box27686_17_gram192_run0_eq

def box27686_17_gram192 : Tree 12 := .close 24 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b198b1938173a051b7a8b398987387a35273507375a1a471a371
private theorem box27686_17_gram192_checked : box27686_17_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram192_run (by decide +kernel)

def box27686_17_gram190 : Tree 12 := .split 26 0xb783b39887939873917390735031a94098409740907380738091847153714031327084a787938493914375a19871a47143717031 1 10 (149506922515527) box27686_17_gram191 box27686_17_gram192
private theorem box27686_17_gram190_checked : box27686_17_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram188_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram190_run box27686_17_gram190_left_eq box27686_17_gram190_right_eq box27686_17_gram191_checked box27686_17_gram192_checked

def box27686_17_gram188 : Tree 12 := .split 7 0x974087a3a3414031914343717031 1 7 (-126464569001376) box27686_17_gram189 box27686_17_gram190
private theorem box27686_17_gram188_checked : box27686_17_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram187_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram188_run box27686_17_gram188_left_eq box27686_17_gram188_right_eq box27686_17_gram189_checked box27686_17_gram190_checked

private def box27686_17_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram187_right.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031))).map Grid.toRows)
private def box27686_17_gram193_run0 : Option (Grid 12) := box27686_17_gram193_run0Rows.map Grid.ofRows
private theorem box27686_17_gram193_run0_eq : (box27686_17_gram187_right.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031)) = box27686_17_gram193_run0 := by decide +kernel

private theorem box27686_17_gram193_run : box27686_17_gram187_right.bind (run row27686Orientation.signs 7 0x9173974087a3a341403143717031) = box27686_17_gram193_run0 :=
  box27686_17_gram193_run0_eq

private def box27686_17_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram193_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram193_left : Option (Grid 12) := box27686_17_gram193_leftRows.map Grid.ofRows
private theorem box27686_17_gram193_left_eq : splitChild? row27686Orientation.signs box27686_17_gram193_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram193_left := by decide +kernel

private def box27686_17_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram193_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram193_right : Option (Grid 12) := box27686_17_gram193_rightRows.map Grid.ofRows
private theorem box27686_17_gram193_right_eq : splitChild? row27686Orientation.signs box27686_17_gram193_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram193_right := by decide +kernel

private def box27686_17_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram193_left.bind (run row27686Orientation.signs 32 0x97b5b79575b375a3b783b573b753a34197a0a490b3a9a9b895b8b7a885a4b5738573ba81b781a940b7a8b1988793b193819391739073b398849398739573974085a787a38793a07390735471a3414031987097409073807375a1a471437175317031))).map Grid.toRows)
private def box27686_17_gram194_run0 : Option (Grid 12) := box27686_17_gram194_run0Rows.map Grid.ofRows
private theorem box27686_17_gram194_run0_eq : (box27686_17_gram193_left.bind (run row27686Orientation.signs 32 0x97b5b79575b375a3b783b573b753a34197a0a490b3a9a9b895b8b7a885a4b5738573ba81b781a940b7a8b1988793b193819391739073b398849398739573974085a787a38793a07390735471a3414031987097409073807375a1a471437175317031)) = box27686_17_gram194_run0 := by decide +kernel

private def box27686_17_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram194_run0.bind (run row27686Orientation.signs 17 0x97b5b79575b375a3b783b573b753a34197a0a490b3a9a9b895b8b7a885a4b5738573))).map Grid.toRows)
private def box27686_17_gram194_run32 : Option (Grid 12) := box27686_17_gram194_run32Rows.map Grid.ofRows
private theorem box27686_17_gram194_run32_eq : (box27686_17_gram194_run0.bind (run row27686Orientation.signs 17 0x97b5b79575b375a3b783b573b753a34197a0a490b3a9a9b895b8b7a885a4b5738573)) = box27686_17_gram194_run32 := by decide +kernel

private theorem box27686_17_gram194_run : box27686_17_gram193_left.bind (run row27686Orientation.signs 49 0x97b5b79575b375a3b783b573b753a34197a0a490b3a9a9b895b8b7a885a4b5738573ba81b781a940b7a8b1988793b193819391739073b398849398739573974085a787a38793a07390735471a3414031987097409073807375a1a471437175317031) = box27686_17_gram194_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x97b5b79575b375a3b783b573b753a34197a0a490b3a9a9b895b8b7a885a4b5738573ba81b781a940b7a8b1988793b193819391739073b398849398739573974085a787a38793a07390735471a3414031987097409073807375a1a471437175317031 box27686_17_gram194_run0_eq (box27686_17_gram194_run32_eq)

def box27686_17_gram194 : Tree 12 := .close 49 0x97b5b79575b375a3b783b573b753a34197a0a490b3a9a9b895b8b7a885a4b5738573ba81b781a940b7a8b1988793b193819391739073b398849398739573974085a787a38793a07390735471a3414031987097409073807375a1a471437175317031
private theorem box27686_17_gram194_checked : box27686_17_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram194_run (by decide +kernel)

private def box27686_17_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram193_right.bind (run row27686Orientation.signs 16 0x8793917397409073984097408471403184a78793849380739871a47143717031))).map Grid.toRows)
private def box27686_17_gram195_run0 : Option (Grid 12) := box27686_17_gram195_run0Rows.map Grid.ofRows
private theorem box27686_17_gram195_run0_eq : (box27686_17_gram193_right.bind (run row27686Orientation.signs 16 0x8793917397409073984097408471403184a78793849380739871a47143717031)) = box27686_17_gram195_run0 := by decide +kernel

private theorem box27686_17_gram195_run : box27686_17_gram193_right.bind (run row27686Orientation.signs 16 0x8793917397409073984097408471403184a78793849380739871a47143717031) = box27686_17_gram195_run0 :=
  box27686_17_gram195_run0_eq

private def box27686_17_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram195_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram195_left : Option (Grid 12) := box27686_17_gram195_leftRows.map Grid.ofRows
private theorem box27686_17_gram195_left_eq : splitChild? row27686Orientation.signs box27686_17_gram195_run0 0 0 1 10 (149506922515527) false = box27686_17_gram195_left := by decide +kernel

private def box27686_17_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram195_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram195_right : Option (Grid 12) := box27686_17_gram195_rightRows.map Grid.ofRows
private theorem box27686_17_gram195_right_eq : splitChild? row27686Orientation.signs box27686_17_gram195_run0 0 0 1 10 (149506922515527) true = box27686_17_gram195_right := by decide +kernel

private def box27686_17_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram195_left.bind (run row27686Orientation.signs 5 0xa094a983a073a341a471))).map Grid.toRows)
private def box27686_17_gram196_run0 : Option (Grid 12) := box27686_17_gram196_run0Rows.map Grid.ofRows
private theorem box27686_17_gram196_run0_eq : (box27686_17_gram195_left.bind (run row27686Orientation.signs 5 0xa094a983a073a341a471)) = box27686_17_gram196_run0 := by decide +kernel

private theorem box27686_17_gram196_run : box27686_17_gram195_left.bind (run row27686Orientation.signs 5 0xa094a983a073a341a471) = box27686_17_gram196_run0 :=
  box27686_17_gram196_run0_eq

def box27686_17_gram196 : Tree 12 := .close 5 0xa094a983a073a341a471
private theorem box27686_17_gram196_checked : box27686_17_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram195_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram196_run (by decide +kernel)

private def box27686_17_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram195_right.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba8398738173b39887a39873a341a04187a375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram197_run0 : Option (Grid 12) := box27686_17_gram197_run0Rows.map Grid.ofRows
private theorem box27686_17_gram197_run0_eq : (box27686_17_gram195_right.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba8398738173b39887a39873a341a04187a375a1a471a051a341)) = box27686_17_gram197_run0 := by decide +kernel

private theorem box27686_17_gram197_run : box27686_17_gram195_right.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba8398738173b39887a39873a341a04187a375a1a471a051a341) = box27686_17_gram197_run0 :=
  box27686_17_gram197_run0_eq

def box27686_17_gram197 : Tree 12 := .close 26 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b198b193ba8398738173b39887a39873a341a04187a375a1a471a051a341
private theorem box27686_17_gram197_checked : box27686_17_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram195_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram197_run (by decide +kernel)

def box27686_17_gram195 : Tree 12 := .split 16 0x8793917397409073984097408471403184a78793849380739871a47143717031 1 10 (149506922515527) box27686_17_gram196 box27686_17_gram197
private theorem box27686_17_gram195_checked : box27686_17_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram193_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram195_run box27686_17_gram195_left_eq box27686_17_gram195_right_eq box27686_17_gram196_checked box27686_17_gram197_checked

def box27686_17_gram193 : Tree 12 := .split 7 0x9173974087a3a341403143717031 1 7 (-126464569001376) box27686_17_gram194 box27686_17_gram195
private theorem box27686_17_gram193_checked : box27686_17_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram187_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram193_run box27686_17_gram193_left_eq box27686_17_gram193_right_eq box27686_17_gram194_checked box27686_17_gram195_checked

def box27686_17_gram187 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (4418503317507) box27686_17_gram188 box27686_17_gram193
private theorem box27686_17_gram187_checked : box27686_17_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram179_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram187_run box27686_17_gram187_left_eq box27686_17_gram187_right_eq box27686_17_gram188_checked box27686_17_gram193_checked

def box27686_17_gram179 : Tree 12 := .split 4 0xa941954197417031 1 10 (137985745758451) box27686_17_gram180 box27686_17_gram187
private theorem box27686_17_gram179_checked : box27686_17_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram167_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram179_run box27686_17_gram179_left_eq box27686_17_gram179_right_eq box27686_17_gram180_checked box27686_17_gram187_checked

def box27686_17_gram167 : Tree 12 := .split 0 0x0 1 7 (-137985745758452) box27686_17_gram168 box27686_17_gram179
theorem box27686_17_gram167_checked : box27686_17_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram137_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram167_run box27686_17_gram167_left_eq box27686_17_gram167_right_eq box27686_17_gram168_checked box27686_17_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
