module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram114_right.bind (run row27686Orientation.signs 2 0x75a3a351))).map Grid.toRows)
private def box27686_10_gram168_run0 : Option (Grid 12) := box27686_10_gram168_run0Rows.map Grid.ofRows
private theorem box27686_10_gram168_run0_eq : (box27686_10_gram114_right.bind (run row27686Orientation.signs 2 0x75a3a351)) = box27686_10_gram168_run0 := by decide +kernel

private theorem box27686_10_gram168_run : box27686_10_gram114_right.bind (run row27686Orientation.signs 2 0x75a3a351) = box27686_10_gram168_run0 :=
  box27686_10_gram168_run0_eq

private def box27686_10_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram168_run0 0 0 1 7 (-159110724029404) false).map Grid.toRows)
private def box27686_10_gram168_left : Option (Grid 12) := box27686_10_gram168_leftRows.map Grid.ofRows
private theorem box27686_10_gram168_left_eq : splitChild? row27686Orientation.signs box27686_10_gram168_run0 0 0 1 7 (-159110724029404) false = box27686_10_gram168_left := by decide +kernel

private def box27686_10_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram168_run0 0 0 1 7 (-159110724029404) true).map Grid.toRows)
private def box27686_10_gram168_right : Option (Grid 12) := box27686_10_gram168_rightRows.map Grid.ofRows
private theorem box27686_10_gram168_right_eq : splitChild? row27686Orientation.signs box27686_10_gram168_run0 0 0 1 7 (-159110724029404) true = box27686_10_gram168_right := by decide +kernel

private def box27686_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram168_left.bind (run row27686Orientation.signs 16 0x98709740879390737031987097407130957487a380a3a0735471735170417531))).map Grid.toRows)
private def box27686_10_gram169_run0 : Option (Grid 12) := box27686_10_gram169_run0Rows.map Grid.ofRows
private theorem box27686_10_gram169_run0_eq : (box27686_10_gram168_left.bind (run row27686Orientation.signs 16 0x98709740879390737031987097407130957487a380a3a0735471735170417531)) = box27686_10_gram169_run0 := by decide +kernel

private theorem box27686_10_gram169_run : box27686_10_gram168_left.bind (run row27686Orientation.signs 16 0x98709740879390737031987097407130957487a380a3a0735471735170417531) = box27686_10_gram169_run0 :=
  box27686_10_gram169_run0_eq

private def box27686_10_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram169_run0 0 0 1 10 (182465252328023) false).map Grid.toRows)
private def box27686_10_gram169_left : Option (Grid 12) := box27686_10_gram169_leftRows.map Grid.ofRows
private theorem box27686_10_gram169_left_eq : splitChild? row27686Orientation.signs box27686_10_gram169_run0 0 0 1 10 (182465252328023) false = box27686_10_gram169_left := by decide +kernel

private def box27686_10_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram169_run0 0 0 1 10 (182465252328023) true).map Grid.toRows)
private def box27686_10_gram169_right : Option (Grid 12) := box27686_10_gram169_rightRows.map Grid.ofRows
private theorem box27686_10_gram169_right_eq : splitChild? row27686Orientation.signs box27686_10_gram169_run0 0 0 1 10 (182465252328023) true = box27686_10_gram169_right := by decide +kernel

private def box27686_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram169_left.bind (run row27686Orientation.signs 4 0x75a3a341a471a451))).map Grid.toRows)
private def box27686_10_gram170_run0 : Option (Grid 12) := box27686_10_gram170_run0Rows.map Grid.ofRows
private theorem box27686_10_gram170_run0_eq : (box27686_10_gram169_left.bind (run row27686Orientation.signs 4 0x75a3a341a471a451)) = box27686_10_gram170_run0 := by decide +kernel

private theorem box27686_10_gram170_run : box27686_10_gram169_left.bind (run row27686Orientation.signs 4 0x75a3a341a471a451) = box27686_10_gram170_run0 :=
  box27686_10_gram170_run0_eq

private def box27686_10_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram170_run0 0 0 1 7 (-177177319854192) false).map Grid.toRows)
private def box27686_10_gram170_left : Option (Grid 12) := box27686_10_gram170_leftRows.map Grid.ofRows
private theorem box27686_10_gram170_left_eq : splitChild? row27686Orientation.signs box27686_10_gram170_run0 0 0 1 7 (-177177319854192) false = box27686_10_gram170_left := by decide +kernel

private def box27686_10_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram170_run0 0 0 1 7 (-177177319854192) true).map Grid.toRows)
private def box27686_10_gram170_right : Option (Grid 12) := box27686_10_gram170_rightRows.map Grid.ofRows
private theorem box27686_10_gram170_right_eq : splitChild? row27686Orientation.signs box27686_10_gram170_run0 0 0 1 7 (-177177319854192) true = box27686_10_gram170_right := by decide +kernel

private def box27686_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram170_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_10_gram171_run0 : Option (Grid 12) := box27686_10_gram171_run0Rows.map Grid.ofRows
private theorem box27686_10_gram171_run0_eq : (box27686_10_gram170_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_10_gram171_run0 := by decide +kernel

private theorem box27686_10_gram171_run : box27686_10_gram170_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_10_gram171_run0 :=
  box27686_10_gram171_run0_eq

def box27686_10_gram171 : Tree 12 := .close 1 0x3071
private theorem box27686_10_gram171_checked : box27686_10_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram170_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram171_run (by decide +kernel)

private def box27686_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram170_right.bind (run row27686Orientation.signs 25 0x87535371753185b995b873a885a7a37575a38793987395738573a351974087a38793537173514031437575a3a35153717031))).map Grid.toRows)
private def box27686_10_gram172_run0 : Option (Grid 12) := box27686_10_gram172_run0Rows.map Grid.ofRows
private theorem box27686_10_gram172_run0_eq : (box27686_10_gram170_right.bind (run row27686Orientation.signs 25 0x87535371753185b995b873a885a7a37575a38793987395738573a351974087a38793537173514031437575a3a35153717031)) = box27686_10_gram172_run0 := by decide +kernel

private theorem box27686_10_gram172_run : box27686_10_gram170_right.bind (run row27686Orientation.signs 25 0x87535371753185b995b873a885a7a37575a38793987395738573a351974087a38793537173514031437575a3a35153717031) = box27686_10_gram172_run0 :=
  box27686_10_gram172_run0_eq

def box27686_10_gram172 : Tree 12 := .close 25 0x87535371753185b995b873a885a7a37575a38793987395738573a351974087a38793537173514031437575a3a35153717031
private theorem box27686_10_gram172_checked : box27686_10_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram170_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram172_run (by decide +kernel)

def box27686_10_gram170 : Tree 12 := .split 4 0x75a3a341a471a451 1 7 (-177177319854192) box27686_10_gram171 box27686_10_gram172
private theorem box27686_10_gram170_checked : box27686_10_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram169_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram170_run box27686_10_gram170_left_eq box27686_10_gram170_right_eq box27686_10_gram171_checked box27686_10_gram172_checked

private def box27686_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram169_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_10_gram173_run0 : Option (Grid 12) := box27686_10_gram173_run0Rows.map Grid.ofRows
private theorem box27686_10_gram173_run0_eq : (box27686_10_gram169_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_10_gram173_run0 := by decide +kernel

private theorem box27686_10_gram173_run : box27686_10_gram169_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_10_gram173_run0 :=
  box27686_10_gram173_run0_eq

def box27686_10_gram173 : Tree 12 := .close 1 0xa031
private theorem box27686_10_gram173_checked : box27686_10_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram169_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram173_run (by decide +kernel)

def box27686_10_gram169 : Tree 12 := .split 16 0x98709740879390737031987097407130957487a380a3a0735471735170417531 1 10 (182465252328023) box27686_10_gram170 box27686_10_gram173
private theorem box27686_10_gram169_checked : box27686_10_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram168_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram169_run box27686_10_gram169_left_eq box27686_10_gram169_right_eq box27686_10_gram170_checked box27686_10_gram173_checked

private def box27686_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram168_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_10_gram174_run0 : Option (Grid 12) := box27686_10_gram174_run0Rows.map Grid.ofRows
private theorem box27686_10_gram174_run0_eq : (box27686_10_gram168_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_10_gram174_run0 := by decide +kernel

private theorem box27686_10_gram174_run : box27686_10_gram168_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_10_gram174_run0 :=
  box27686_10_gram174_run0_eq

private def box27686_10_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram174_run0 0 0 3 7 (-10570404125121) false).map Grid.toRows)
private def box27686_10_gram174_left : Option (Grid 12) := box27686_10_gram174_leftRows.map Grid.ofRows
private theorem box27686_10_gram174_left_eq : splitChild? row27686Orientation.signs box27686_10_gram174_run0 0 0 3 7 (-10570404125121) false = box27686_10_gram174_left := by decide +kernel

private def box27686_10_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram174_run0 0 0 3 7 (-10570404125121) true).map Grid.toRows)
private def box27686_10_gram174_right : Option (Grid 12) := box27686_10_gram174_rightRows.map Grid.ofRows
private theorem box27686_10_gram174_right_eq : splitChild? row27686Orientation.signs box27686_10_gram174_run0 0 0 3 7 (-10570404125121) true = box27686_10_gram174_right := by decide +kernel

private def box27686_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram174_left.bind (run row27686Orientation.signs 3 0x75a391434371))).map Grid.toRows)
private def box27686_10_gram175_run0 : Option (Grid 12) := box27686_10_gram175_run0Rows.map Grid.ofRows
private theorem box27686_10_gram175_run0_eq : (box27686_10_gram174_left.bind (run row27686Orientation.signs 3 0x75a391434371)) = box27686_10_gram175_run0 := by decide +kernel

private theorem box27686_10_gram175_run : box27686_10_gram174_left.bind (run row27686Orientation.signs 3 0x75a391434371) = box27686_10_gram175_run0 :=
  box27686_10_gram175_run0_eq

private def box27686_10_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram175_run0 0 0 1 10 (182465252328023) false).map Grid.toRows)
private def box27686_10_gram175_left : Option (Grid 12) := box27686_10_gram175_leftRows.map Grid.ofRows
private theorem box27686_10_gram175_left_eq : splitChild? row27686Orientation.signs box27686_10_gram175_run0 0 0 1 10 (182465252328023) false = box27686_10_gram175_left := by decide +kernel

private def box27686_10_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram175_run0 0 0 1 10 (182465252328023) true).map Grid.toRows)
private def box27686_10_gram175_right : Option (Grid 12) := box27686_10_gram175_rightRows.map Grid.ofRows
private theorem box27686_10_gram175_right_eq : splitChild? row27686Orientation.signs box27686_10_gram175_run0 0 0 1 10 (182465252328023) true = box27686_10_gram175_right := by decide +kernel

private def box27686_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram175_left.bind (run row27686Orientation.signs 5 0x87a380a3a451a931a031))).map Grid.toRows)
private def box27686_10_gram176_run0 : Option (Grid 12) := box27686_10_gram176_run0Rows.map Grid.ofRows
private theorem box27686_10_gram176_run0_eq : (box27686_10_gram175_left.bind (run row27686Orientation.signs 5 0x87a380a3a451a931a031)) = box27686_10_gram176_run0 := by decide +kernel

private theorem box27686_10_gram176_run : box27686_10_gram175_left.bind (run row27686Orientation.signs 5 0x87a380a3a451a931a031) = box27686_10_gram176_run0 :=
  box27686_10_gram176_run0_eq

private def box27686_10_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram176_run0 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram176_left : Option (Grid 12) := box27686_10_gram176_leftRows.map Grid.ofRows
private theorem box27686_10_gram176_left_eq : splitChild? row27686Orientation.signs box27686_10_gram176_run0 0 0 1 7 (-135756195730785) false = box27686_10_gram176_left := by decide +kernel

private def box27686_10_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram176_run0 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram176_right : Option (Grid 12) := box27686_10_gram176_rightRows.map Grid.ofRows
private theorem box27686_10_gram176_right_eq : splitChild? row27686Orientation.signs box27686_10_gram176_run0 0 0 1 7 (-135756195730785) true = box27686_10_gram176_right := by decide +kernel

private def box27686_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram176_left.bind (run row27686Orientation.signs 19 0xb39898739840974084a787a380a387938493a341a04140319870a9409740a471437197417031))).map Grid.toRows)
private def box27686_10_gram177_run0 : Option (Grid 12) := box27686_10_gram177_run0Rows.map Grid.ofRows
private theorem box27686_10_gram177_run0_eq : (box27686_10_gram176_left.bind (run row27686Orientation.signs 19 0xb39898739840974084a787a380a387938493a341a04140319870a9409740a471437197417031)) = box27686_10_gram177_run0 := by decide +kernel

private theorem box27686_10_gram177_run : box27686_10_gram176_left.bind (run row27686Orientation.signs 19 0xb39898739840974084a787a380a387938493a341a04140319870a9409740a471437197417031) = box27686_10_gram177_run0 :=
  box27686_10_gram177_run0_eq

private def box27686_10_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram177_run0 0 0 3 7 (-22592081055775) false).map Grid.toRows)
private def box27686_10_gram177_left : Option (Grid 12) := box27686_10_gram177_leftRows.map Grid.ofRows
private theorem box27686_10_gram177_left_eq : splitChild? row27686Orientation.signs box27686_10_gram177_run0 0 0 3 7 (-22592081055775) false = box27686_10_gram177_left := by decide +kernel

private def box27686_10_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram177_run0 0 0 3 7 (-22592081055775) true).map Grid.toRows)
private def box27686_10_gram177_right : Option (Grid 12) := box27686_10_gram177_rightRows.map Grid.ofRows
private theorem box27686_10_gram177_right_eq : splitChild? row27686Orientation.signs box27686_10_gram177_run0 0 0 3 7 (-22592081055775) true = box27686_10_gram177_right := by decide +kernel

private def box27686_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram177_left.bind (run row27686Orientation.signs 8 0x73a9a9b8ba81b198b193a97398739173))).map Grid.toRows)
private def box27686_10_gram178_run0 : Option (Grid 12) := box27686_10_gram178_run0Rows.map Grid.ofRows
private theorem box27686_10_gram178_run0_eq : (box27686_10_gram177_left.bind (run row27686Orientation.signs 8 0x73a9a9b8ba81b198b193a97398739173)) = box27686_10_gram178_run0 := by decide +kernel

private theorem box27686_10_gram178_run : box27686_10_gram177_left.bind (run row27686Orientation.signs 8 0x73a9a9b8ba81b198b193a97398739173) = box27686_10_gram178_run0 :=
  box27686_10_gram178_run0_eq

def box27686_10_gram178 : Tree 12 := .close 8 0x73a9a9b8ba81b198b193a97398739173
private theorem box27686_10_gram178_checked : box27686_10_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram178_run (by decide +kernel)

private def box27686_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram177_right.bind (run row27686Orientation.signs 10 0x73a9a9b8ba819740b198b193a973987391737031))).map Grid.toRows)
private def box27686_10_gram179_run0 : Option (Grid 12) := box27686_10_gram179_run0Rows.map Grid.ofRows
private theorem box27686_10_gram179_run0_eq : (box27686_10_gram177_right.bind (run row27686Orientation.signs 10 0x73a9a9b8ba819740b198b193a973987391737031)) = box27686_10_gram179_run0 := by decide +kernel

private theorem box27686_10_gram179_run : box27686_10_gram177_right.bind (run row27686Orientation.signs 10 0x73a9a9b8ba819740b198b193a973987391737031) = box27686_10_gram179_run0 :=
  box27686_10_gram179_run0_eq

def box27686_10_gram179 : Tree 12 := .close 10 0x73a9a9b8ba819740b198b193a973987391737031
private theorem box27686_10_gram179_checked : box27686_10_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram177_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram179_run (by decide +kernel)

def box27686_10_gram177 : Tree 12 := .split 19 0xb39898739840974084a787a380a387938493a341a04140319870a9409740a471437197417031 3 7 (-22592081055775) box27686_10_gram178 box27686_10_gram179
private theorem box27686_10_gram177_checked : box27686_10_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram176_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram177_run box27686_10_gram177_left_eq box27686_10_gram177_right_eq box27686_10_gram178_checked box27686_10_gram179_checked

private def box27686_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram176_right.bind (run row27686Orientation.signs 23 0x984084938471974084a787a380a387939871a051a341a04150414031a9409740914375a154a1a471437197417031))).map Grid.toRows)
private def box27686_10_gram180_run0 : Option (Grid 12) := box27686_10_gram180_run0Rows.map Grid.ofRows
private theorem box27686_10_gram180_run0_eq : (box27686_10_gram176_right.bind (run row27686Orientation.signs 23 0x984084938471974084a787a380a387939871a051a341a04150414031a9409740914375a154a1a471437197417031)) = box27686_10_gram180_run0 := by decide +kernel

private theorem box27686_10_gram180_run : box27686_10_gram176_right.bind (run row27686Orientation.signs 23 0x984084938471974084a787a380a387939871a051a341a04150414031a9409740914375a154a1a471437197417031) = box27686_10_gram180_run0 :=
  box27686_10_gram180_run0_eq

private def box27686_10_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram180_run0 0 0 3 7 (-22592081055775) false).map Grid.toRows)
private def box27686_10_gram180_left : Option (Grid 12) := box27686_10_gram180_leftRows.map Grid.ofRows
private theorem box27686_10_gram180_left_eq : splitChild? row27686Orientation.signs box27686_10_gram180_run0 0 0 3 7 (-22592081055775) false = box27686_10_gram180_left := by decide +kernel

private def box27686_10_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram180_run0 0 0 3 7 (-22592081055775) true).map Grid.toRows)
private def box27686_10_gram180_right : Option (Grid 12) := box27686_10_gram180_rightRows.map Grid.ofRows
private theorem box27686_10_gram180_right_eq : splitChild? row27686Orientation.signs box27686_10_gram180_run0 0 0 3 7 (-22592081055775) true = box27686_10_gram180_right := by decide +kernel

private def box27686_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram180_left.bind (run row27686Orientation.signs 25 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b781b398b198b7948793b193978398739740b39887a398739173a3717031))).map Grid.toRows)
private def box27686_10_gram181_run0 : Option (Grid 12) := box27686_10_gram181_run0Rows.map Grid.ofRows
private theorem box27686_10_gram181_run0_eq : (box27686_10_gram180_left.bind (run row27686Orientation.signs 25 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b781b398b198b7948793b193978398739740b39887a398739173a3717031)) = box27686_10_gram181_run0 := by decide +kernel

private theorem box27686_10_gram181_run : box27686_10_gram180_left.bind (run row27686Orientation.signs 25 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b781b398b198b7948793b193978398739740b39887a398739173a3717031) = box27686_10_gram181_run0 :=
  box27686_10_gram181_run0_eq

def box27686_10_gram181 : Tree 12 := .close 25 0xb793b753b3a9a9b8b7a8b375b783a973b573ba81b781b398b198b7948793b193978398739740b39887a398739173a3717031
private theorem box27686_10_gram181_checked : box27686_10_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram181_run (by decide +kernel)

private def box27686_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram180_right.bind (run row27686Orientation.signs 32 0xb091b0819041b0318031914081b9b397b197b097b1a5917497a390a3b793b783b083b573b781a341a4909140b3a9a9b8b7a8b198b3758793b783a9739873b573817390738091ba81b7819740b398b198b7948793b193978398739173817390739740b39887a387939783987390737031))).map Grid.toRows)
private def box27686_10_gram182_run0 : Option (Grid 12) := box27686_10_gram182_run0Rows.map Grid.ofRows
private theorem box27686_10_gram182_run0_eq : (box27686_10_gram180_right.bind (run row27686Orientation.signs 32 0xb091b0819041b0318031914081b9b397b197b097b1a5917497a390a3b793b783b083b573b781a341a4909140b3a9a9b8b7a8b198b3758793b783a9739873b573817390738091ba81b7819740b398b198b7948793b193978398739173817390739740b39887a387939783987390737031)) = box27686_10_gram182_run0 := by decide +kernel

private def box27686_10_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram182_run0.bind (run row27686Orientation.signs 24 0xb091b0819041b0318031914081b9b397b197b097b1a5917497a390a3b793b783b083b573b781a341a4909140b3a9a9b8))).map Grid.toRows)
private def box27686_10_gram182_run32 : Option (Grid 12) := box27686_10_gram182_run32Rows.map Grid.ofRows
private theorem box27686_10_gram182_run32_eq : (box27686_10_gram182_run0.bind (run row27686Orientation.signs 24 0xb091b0819041b0318031914081b9b397b197b097b1a5917497a390a3b793b783b083b573b781a341a4909140b3a9a9b8)) = box27686_10_gram182_run32 := by decide +kernel

private theorem box27686_10_gram182_run : box27686_10_gram180_right.bind (run row27686Orientation.signs 56 0xb091b0819041b0318031914081b9b397b197b097b1a5917497a390a3b793b783b083b573b781a341a4909140b3a9a9b8b7a8b198b3758793b783a9739873b573817390738091ba81b7819740b398b198b7948793b193978398739173817390739740b39887a387939783987390737031) = box27686_10_gram182_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb091b0819041b0318031914081b9b397b197b097b1a5917497a390a3b793b783b083b573b781a341a4909140b3a9a9b8b7a8b198b3758793b783a9739873b573817390738091ba81b7819740b398b198b7948793b193978398739173817390739740b39887a387939783987390737031 box27686_10_gram182_run0_eq (box27686_10_gram182_run32_eq)

def box27686_10_gram182 : Tree 12 := .close 56 0xb091b0819041b0318031914081b9b397b197b097b1a5917497a390a3b793b783b083b573b781a341a4909140b3a9a9b8b7a8b198b3758793b783a9739873b573817390738091ba81b7819740b398b198b7948793b193978398739173817390739740b39887a387939783987390737031
private theorem box27686_10_gram182_checked : box27686_10_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram180_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram182_run (by decide +kernel)

def box27686_10_gram180 : Tree 12 := .split 23 0x984084938471974084a787a380a387939871a051a341a04150414031a9409740914375a154a1a471437197417031 3 7 (-22592081055775) box27686_10_gram181 box27686_10_gram182
private theorem box27686_10_gram180_checked : box27686_10_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram176_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram180_run box27686_10_gram180_left_eq box27686_10_gram180_right_eq box27686_10_gram181_checked box27686_10_gram182_checked

def box27686_10_gram176 : Tree 12 := .split 5 0x87a380a3a451a931a031 1 7 (-135756195730785) box27686_10_gram177 box27686_10_gram180
private theorem box27686_10_gram176_checked : box27686_10_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram175_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram176_run box27686_10_gram176_left_eq box27686_10_gram176_right_eq box27686_10_gram177_checked box27686_10_gram180_checked

private def box27686_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram175_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_10_gram183_run0 : Option (Grid 12) := box27686_10_gram183_run0Rows.map Grid.ofRows
private theorem box27686_10_gram183_run0_eq : (box27686_10_gram175_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_10_gram183_run0 := by decide +kernel

private theorem box27686_10_gram183_run : box27686_10_gram175_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_10_gram183_run0 :=
  box27686_10_gram183_run0_eq

def box27686_10_gram183 : Tree 12 := .close 1 0xa031
private theorem box27686_10_gram183_checked : box27686_10_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram175_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram183_run (by decide +kernel)

def box27686_10_gram175 : Tree 12 := .split 3 0x75a391434371 1 10 (182465252328023) box27686_10_gram176 box27686_10_gram183
private theorem box27686_10_gram175_checked : box27686_10_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram174_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram175_run box27686_10_gram175_left_eq box27686_10_gram175_right_eq box27686_10_gram176_checked box27686_10_gram183_checked

private def box27686_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram174_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_10_gram184_run0 : Option (Grid 12) := box27686_10_gram184_run0Rows.map Grid.ofRows
private theorem box27686_10_gram184_run0_eq : (box27686_10_gram174_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_10_gram184_run0 := by decide +kernel

private theorem box27686_10_gram184_run : box27686_10_gram174_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_10_gram184_run0 :=
  box27686_10_gram184_run0_eq

private def box27686_10_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram184_run0 0 0 1 10 (182465252328023) false).map Grid.toRows)
private def box27686_10_gram184_left : Option (Grid 12) := box27686_10_gram184_leftRows.map Grid.ofRows
private theorem box27686_10_gram184_left_eq : splitChild? row27686Orientation.signs box27686_10_gram184_run0 0 0 1 10 (182465252328023) false = box27686_10_gram184_left := by decide +kernel

private def box27686_10_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram184_run0 0 0 1 10 (182465252328023) true).map Grid.toRows)
private def box27686_10_gram184_right : Option (Grid 12) := box27686_10_gram184_rightRows.map Grid.ofRows
private theorem box27686_10_gram184_right_eq : splitChild? row27686Orientation.signs box27686_10_gram184_run0 0 0 1 10 (182465252328023) true = box27686_10_gram184_right := by decide +kernel

private def box27686_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram184_left.bind (run row27686Orientation.signs 7 0xa05187a375a35073a341a451a931))).map Grid.toRows)
private def box27686_10_gram185_run0 : Option (Grid 12) := box27686_10_gram185_run0Rows.map Grid.ofRows
private theorem box27686_10_gram185_run0_eq : (box27686_10_gram184_left.bind (run row27686Orientation.signs 7 0xa05187a375a35073a341a451a931)) = box27686_10_gram185_run0 := by decide +kernel

private theorem box27686_10_gram185_run : box27686_10_gram184_left.bind (run row27686Orientation.signs 7 0xa05187a375a35073a341a451a931) = box27686_10_gram185_run0 :=
  box27686_10_gram185_run0_eq

private def box27686_10_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram185_run0 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram185_left : Option (Grid 12) := box27686_10_gram185_leftRows.map Grid.ofRows
private theorem box27686_10_gram185_left_eq : splitChild? row27686Orientation.signs box27686_10_gram185_run0 0 0 1 7 (-135756195730785) false = box27686_10_gram185_left := by decide +kernel

private def box27686_10_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram185_run0 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram185_right : Option (Grid 12) := box27686_10_gram185_rightRows.map Grid.ofRows
private theorem box27686_10_gram185_right_eq : splitChild? row27686Orientation.signs box27686_10_gram185_run0 0 0 1 7 (-135756195730785) true = box27686_10_gram185_right := by decide +kernel

private def box27686_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram185_left.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b3754375705487a38793b1939873b5739573857391739073547153717351403195b885a7b375437587a375a3b783b5738573a351a0515031b7a8b3988793b783987354715371a9409740705487a375a38793a3515031537140319840974084a7437575a3879384939073a3514031987097408073a471547153714371974175317031))).map Grid.toRows)
private def box27686_10_gram186_run0 : Option (Grid 12) := box27686_10_gram186_run0Rows.map Grid.ofRows
private theorem box27686_10_gram186_run0_eq : (box27686_10_gram185_left.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b3754375705487a38793b1939873b5739573857391739073547153717351403195b885a7b375437587a375a3b783b5738573a351a0515031b7a8b3988793b783987354715371a9409740705487a375a38793a3515031537140319840974084a7437575a3879384939073a3514031987097408073a471547153714371974175317031)) = box27686_10_gram186_run0 := by decide +kernel

private def box27686_10_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram186_run0.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b3754375705487a38793b1939873b5739573857391739073547153717351403195b885a7b375437587a375a3b783b5738573a351a0515031b7a8b3988793b7839873))).map Grid.toRows)
private def box27686_10_gram186_run32 : Option (Grid 12) := box27686_10_gram186_run32Rows.map Grid.ofRows
private theorem box27686_10_gram186_run32_eq : (box27686_10_gram186_run0.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b3754375705487a38793b1939873b5739573857391739073547153717351403195b885a7b375437587a375a3b783b5738573a351a0515031b7a8b3988793b7839873)) = box27686_10_gram186_run32 := by decide +kernel

private def box27686_10_gram186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram186_run32.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b375))).map Grid.toRows)
private def box27686_10_gram186_run64 : Option (Grid 12) := box27686_10_gram186_run64Rows.map Grid.ofRows
private theorem box27686_10_gram186_run64_eq : (box27686_10_gram186_run32.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b375)) = box27686_10_gram186_run64 := by decide +kernel

private def box27686_10_gram186_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram186_run64.bind (run row27686Orientation.signs 13 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b375))).map Grid.toRows)
private def box27686_10_gram186_run96 : Option (Grid 12) := box27686_10_gram186_run96Rows.map Grid.ofRows
private theorem box27686_10_gram186_run96_eq : (box27686_10_gram186_run64.bind (run row27686Orientation.signs 13 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b375)) = box27686_10_gram186_run96 := by decide +kernel

private theorem box27686_10_gram186_run : box27686_10_gram185_left.bind (run row27686Orientation.signs 109 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b3754375705487a38793b1939873b5739573857391739073547153717351403195b885a7b375437587a375a3b783b5738573a351a0515031b7a8b3988793b783987354715371a9409740705487a375a38793a3515031537140319840974084a7437575a3879384939073a3514031987097408073a471547153714371974175317031) = box27686_10_gram186_run96 :=
  run_from_eq row27686Orientation.signs 32 77 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b3754375705487a38793b1939873b5739573857391739073547153717351403195b885a7b375437587a375a3b783b5738573a351a0515031b7a8b3988793b783987354715371a9409740705487a375a38793a3515031537140319840974084a7437575a3879384939073a3514031987097408073a471547153714371974175317031 box27686_10_gram186_run0_eq (run_from_eq row27686Orientation.signs 32 45 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b3754375705487a38793b1939873b5739573857391739073547153717351403195b885a7b375437587a375a3b783b5738573a351a0515031b7a8b3988793b7839873 box27686_10_gram186_run32_eq (run_from_eq row27686Orientation.signs 32 13 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b375 box27686_10_gram186_run64_eq (box27686_10_gram186_run96_eq)))

def box27686_10_gram186 : Tree 12 := .close 109 0xb175b574b17475b375a3b793b493b753a351b3a9a9b8b7a8b37543759873b573ba81b78153717351a9409740b7a8b19891a587a375a38793b193987395739073ba81a351a051703150314031a940974095b8b39885a791a5b3754375705487a38793b1939873b5739573857391739073547153717351403195b885a7b375437587a375a3b783b5738573a351a0515031b7a8b3988793b783987354715371a9409740705487a375a38793a3515031537140319840974084a7437575a3879384939073a3514031987097408073a471547153714371974175317031
private theorem box27686_10_gram186_checked : box27686_10_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram185_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram186_run (by decide +kernel)

private def box27686_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram185_right.bind (run row27686Orientation.signs 12 0x849398a3a94097409741a341a04140319143a47143717031))).map Grid.toRows)
private def box27686_10_gram187_run0 : Option (Grid 12) := box27686_10_gram187_run0Rows.map Grid.ofRows
private theorem box27686_10_gram187_run0_eq : (box27686_10_gram185_right.bind (run row27686Orientation.signs 12 0x849398a3a94097409741a341a04140319143a47143717031)) = box27686_10_gram187_run0 := by decide +kernel

private theorem box27686_10_gram187_run : box27686_10_gram185_right.bind (run row27686Orientation.signs 12 0x849398a3a94097409741a341a04140319143a47143717031) = box27686_10_gram187_run0 :=
  box27686_10_gram187_run0_eq

private def box27686_10_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram187_run0 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram187_left : Option (Grid 12) := box27686_10_gram187_leftRows.map Grid.ofRows
private theorem box27686_10_gram187_left_eq : splitChild? row27686Orientation.signs box27686_10_gram187_run0 0 0 3 7 (1451272805532) false = box27686_10_gram187_left := by decide +kernel

private def box27686_10_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram187_run0 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram187_right : Option (Grid 12) := box27686_10_gram187_rightRows.map Grid.ofRows
private theorem box27686_10_gram187_right_eq : splitChild? row27686Orientation.signs box27686_10_gram187_run0 0 0 3 7 (1451272805532) true = box27686_10_gram187_right := by decide +kernel

private def box27686_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram187_left.bind (run row27686Orientation.signs 25 0xba81b7a8b193b783b3988793987398409740914084a787a3879384939173907380739871a3414031974087a3914343717031))).map Grid.toRows)
private def box27686_10_gram188_run0 : Option (Grid 12) := box27686_10_gram188_run0Rows.map Grid.ofRows
private theorem box27686_10_gram188_run0_eq : (box27686_10_gram187_left.bind (run row27686Orientation.signs 25 0xba81b7a8b193b783b3988793987398409740914084a787a3879384939173907380739871a3414031974087a3914343717031)) = box27686_10_gram188_run0 := by decide +kernel

private theorem box27686_10_gram188_run : box27686_10_gram187_left.bind (run row27686Orientation.signs 25 0xba81b7a8b193b783b3988793987398409740914084a787a3879384939173907380739871a3414031974087a3914343717031) = box27686_10_gram188_run0 :=
  box27686_10_gram188_run0_eq

private def box27686_10_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram188_run0 0 0 1 7 (-124078931581475) false).map Grid.toRows)
private def box27686_10_gram188_left : Option (Grid 12) := box27686_10_gram188_leftRows.map Grid.ofRows
private theorem box27686_10_gram188_left_eq : splitChild? row27686Orientation.signs box27686_10_gram188_run0 0 0 1 7 (-124078931581475) false = box27686_10_gram188_left := by decide +kernel

private def box27686_10_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram188_run0 0 0 1 7 (-124078931581475) true).map Grid.toRows)
private def box27686_10_gram188_right : Option (Grid 12) := box27686_10_gram188_rightRows.map Grid.ofRows
private theorem box27686_10_gram188_right_eq : splitChild? row27686Orientation.signs box27686_10_gram188_run0 0 0 1 7 (-124078931581475) true = box27686_10_gram188_right := by decide +kernel

private def box27686_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram188_left.bind (run row27686Orientation.signs 28 0x73b5b795b785b7837583b573875385b995b8b3989873b5739573857385715371974095b8b7a887a375a3b573857375a18571a37175317031))).map Grid.toRows)
private def box27686_10_gram189_run0 : Option (Grid 12) := box27686_10_gram189_run0Rows.map Grid.ofRows
private theorem box27686_10_gram189_run0_eq : (box27686_10_gram188_left.bind (run row27686Orientation.signs 28 0x73b5b795b785b7837583b573875385b995b8b3989873b5739573857385715371974095b8b7a887a375a3b573857375a18571a37175317031)) = box27686_10_gram189_run0 := by decide +kernel

private theorem box27686_10_gram189_run : box27686_10_gram188_left.bind (run row27686Orientation.signs 28 0x73b5b795b785b7837583b573875385b995b8b3989873b5739573857385715371974095b8b7a887a375a3b573857375a18571a37175317031) = box27686_10_gram189_run0 :=
  box27686_10_gram189_run0_eq

def box27686_10_gram189 : Tree 12 := .close 28 0x73b5b795b785b7837583b573875385b995b8b3989873b5739573857385715371974095b8b7a887a375a3b573857375a18571a37175317031
private theorem box27686_10_gram189_checked : box27686_10_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram188_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram189_run (by decide +kernel)

private def box27686_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram188_right.bind (run row27686Orientation.signs 27 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3a973b573a27382735273ba8132709740b7a8b19887a375a3b19391738173a3717031))).map Grid.toRows)
private def box27686_10_gram190_run0 : Option (Grid 12) := box27686_10_gram190_run0Rows.map Grid.ofRows
private theorem box27686_10_gram190_run0_eq : (box27686_10_gram188_right.bind (run row27686Orientation.signs 27 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3a973b573a27382735273ba8132709740b7a8b19887a375a3b19391738173a3717031)) = box27686_10_gram190_run0 := by decide +kernel

private theorem box27686_10_gram190_run : box27686_10_gram188_right.bind (run row27686Orientation.signs 27 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3a973b573a27382735273ba8132709740b7a8b19887a375a3b19391738173a3717031) = box27686_10_gram190_run0 :=
  box27686_10_gram190_run0_eq

def box27686_10_gram190 : Tree 12 := .close 27 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3a973b573a27382735273ba8132709740b7a8b19887a375a3b19391738173a3717031
private theorem box27686_10_gram190_checked : box27686_10_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram188_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram190_run (by decide +kernel)

def box27686_10_gram188 : Tree 12 := .split 25 0xba81b7a8b193b783b3988793987398409740914084a787a3879384939173907380739871a3414031974087a3914343717031 1 7 (-124078931581475) box27686_10_gram189 box27686_10_gram190
private theorem box27686_10_gram188_checked : box27686_10_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram187_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram188_run box27686_10_gram188_left_eq box27686_10_gram188_right_eq box27686_10_gram189_checked box27686_10_gram190_checked

private def box27686_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram187_right.bind (run row27686Orientation.signs 12 0x984084a78793849380739840974084a787a3879380737031))).map Grid.toRows)
private def box27686_10_gram191_run0 : Option (Grid 12) := box27686_10_gram191_run0Rows.map Grid.ofRows
private theorem box27686_10_gram191_run0_eq : (box27686_10_gram187_right.bind (run row27686Orientation.signs 12 0x984084a78793849380739840974084a787a3879380737031)) = box27686_10_gram191_run0 := by decide +kernel

private theorem box27686_10_gram191_run : box27686_10_gram187_right.bind (run row27686Orientation.signs 12 0x984084a78793849380739840974084a787a3879380737031) = box27686_10_gram191_run0 :=
  box27686_10_gram191_run0_eq

private def box27686_10_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram191_run0 0 0 1 7 (-124078931581475) false).map Grid.toRows)
private def box27686_10_gram191_left : Option (Grid 12) := box27686_10_gram191_leftRows.map Grid.ofRows
private theorem box27686_10_gram191_left_eq : splitChild? row27686Orientation.signs box27686_10_gram191_run0 0 0 1 7 (-124078931581475) false = box27686_10_gram191_left := by decide +kernel

private def box27686_10_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram191_run0 0 0 1 7 (-124078931581475) true).map Grid.toRows)
private def box27686_10_gram191_right : Option (Grid 12) := box27686_10_gram191_rightRows.map Grid.ofRows
private theorem box27686_10_gram191_right_eq : splitChild? row27686Orientation.signs box27686_10_gram191_run0 0 0 1 7 (-124078931581475) true = box27686_10_gram191_right := by decide +kernel

private def box27686_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram191_left.bind (run row27686Orientation.signs 30 0x85b995b89873b573957385735371974095b8b39885a787a375a387939873b5738573a35140319740b7a8b39875a38793b78398735371437175317031))).map Grid.toRows)
private def box27686_10_gram192_run0 : Option (Grid 12) := box27686_10_gram192_run0Rows.map Grid.ofRows
private theorem box27686_10_gram192_run0_eq : (box27686_10_gram191_left.bind (run row27686Orientation.signs 30 0x85b995b89873b573957385735371974095b8b39885a787a375a387939873b5738573a35140319740b7a8b39875a38793b78398735371437175317031)) = box27686_10_gram192_run0 := by decide +kernel

private theorem box27686_10_gram192_run : box27686_10_gram191_left.bind (run row27686Orientation.signs 30 0x85b995b89873b573957385735371974095b8b39885a787a375a387939873b5738573a35140319740b7a8b39875a38793b78398735371437175317031) = box27686_10_gram192_run0 :=
  box27686_10_gram192_run0_eq

def box27686_10_gram192 : Tree 12 := .close 30 0x85b995b89873b573957385735371974095b8b39885a787a375a387939873b5738573a35140319740b7a8b39875a38793b78398735371437175317031
private theorem box27686_10_gram192_checked : box27686_10_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram191_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram192_run (by decide +kernel)

private def box27686_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram191_right.bind (run row27686Orientation.signs 26 0x52b6b2a3b573ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974087a375a3a37143717031))).map Grid.toRows)
private def box27686_10_gram193_run0 : Option (Grid 12) := box27686_10_gram193_run0Rows.map Grid.ofRows
private theorem box27686_10_gram193_run0_eq : (box27686_10_gram191_right.bind (run row27686Orientation.signs 26 0x52b6b2a3b573ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974087a375a3a37143717031)) = box27686_10_gram193_run0 := by decide +kernel

private theorem box27686_10_gram193_run : box27686_10_gram191_right.bind (run row27686Orientation.signs 26 0x52b6b2a3b573ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974087a375a3a37143717031) = box27686_10_gram193_run0 :=
  box27686_10_gram193_run0_eq

def box27686_10_gram193 : Tree 12 := .close 26 0x52b6b2a3b573ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974087a375a3a37143717031
private theorem box27686_10_gram193_checked : box27686_10_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram191_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram193_run (by decide +kernel)

def box27686_10_gram191 : Tree 12 := .split 12 0x984084a78793849380739840974084a787a3879380737031 1 7 (-124078931581475) box27686_10_gram192 box27686_10_gram193
private theorem box27686_10_gram191_checked : box27686_10_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram187_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram191_run box27686_10_gram191_left_eq box27686_10_gram191_right_eq box27686_10_gram192_checked box27686_10_gram193_checked

def box27686_10_gram187 : Tree 12 := .split 12 0x849398a3a94097409741a341a04140319143a47143717031 3 7 (1451272805532) box27686_10_gram188 box27686_10_gram191
private theorem box27686_10_gram187_checked : box27686_10_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram185_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram187_run box27686_10_gram187_left_eq box27686_10_gram187_right_eq box27686_10_gram188_checked box27686_10_gram191_checked

def box27686_10_gram185 : Tree 12 := .split 7 0xa05187a375a35073a341a451a931 1 7 (-135756195730785) box27686_10_gram186 box27686_10_gram187
private theorem box27686_10_gram185_checked : box27686_10_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram185_run box27686_10_gram185_left_eq box27686_10_gram185_right_eq box27686_10_gram186_checked box27686_10_gram187_checked

private def box27686_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram184_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_10_gram194_run0 : Option (Grid 12) := box27686_10_gram194_run0Rows.map Grid.ofRows
private theorem box27686_10_gram194_run0_eq : (box27686_10_gram184_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_10_gram194_run0 := by decide +kernel

private theorem box27686_10_gram194_run : box27686_10_gram184_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_10_gram194_run0 :=
  box27686_10_gram194_run0_eq

def box27686_10_gram194 : Tree 12 := .close 1 0xa031
private theorem box27686_10_gram194_checked : box27686_10_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram184_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram194_run (by decide +kernel)

def box27686_10_gram184 : Tree 12 := .split 1 0x7031 1 10 (182465252328023) box27686_10_gram185 box27686_10_gram194
private theorem box27686_10_gram184_checked : box27686_10_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram174_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram184_run box27686_10_gram184_left_eq box27686_10_gram184_right_eq box27686_10_gram185_checked box27686_10_gram194_checked

def box27686_10_gram174 : Tree 12 := .split 2 0x43755471 3 7 (-10570404125121) box27686_10_gram175 box27686_10_gram184
private theorem box27686_10_gram174_checked : box27686_10_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram168_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram174_run box27686_10_gram174_left_eq box27686_10_gram174_right_eq box27686_10_gram175_checked box27686_10_gram184_checked

def box27686_10_gram168 : Tree 12 := .split 2 0x75a3a351 1 7 (-159110724029404) box27686_10_gram169 box27686_10_gram174
theorem box27686_10_gram168_checked : box27686_10_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram168_run box27686_10_gram168_left_eq box27686_10_gram168_right_eq box27686_10_gram169_checked box27686_10_gram174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
