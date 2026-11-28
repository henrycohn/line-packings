module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram100_run : box27686_0_gram82_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram82_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram82_right

private def box27686_0_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram82_right 0 0 1 10 (156381920337462) false).map Grid.toRows)
private def box27686_0_gram100_left : Option (Grid 12) := box27686_0_gram100_leftRows.map Grid.ofRows
private theorem box27686_0_gram100_left_eq : splitChild? row27686Orientation.signs box27686_0_gram82_right 0 0 1 10 (156381920337462) false = box27686_0_gram100_left := by decide +kernel

private def box27686_0_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram82_right 0 0 1 10 (156381920337462) true).map Grid.toRows)
private def box27686_0_gram100_right : Option (Grid 12) := box27686_0_gram100_rightRows.map Grid.ofRows
private theorem box27686_0_gram100_right_eq : splitChild? row27686Orientation.signs box27686_0_gram82_right 0 0 1 10 (156381920337462) true = box27686_0_gram100_right := by decide +kernel

private def box27686_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram100_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_0_gram101_run0 : Option (Grid 12) := box27686_0_gram101_run0Rows.map Grid.ofRows
private theorem box27686_0_gram101_run0_eq : (box27686_0_gram100_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_0_gram101_run0 := by decide +kernel

private theorem box27686_0_gram101_run : box27686_0_gram100_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_0_gram101_run0 :=
  box27686_0_gram101_run0_eq

private def box27686_0_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram101_run0 0 0 3 7 (-14848526844376) false).map Grid.toRows)
private def box27686_0_gram101_left : Option (Grid 12) := box27686_0_gram101_leftRows.map Grid.ofRows
private theorem box27686_0_gram101_left_eq : splitChild? row27686Orientation.signs box27686_0_gram101_run0 0 0 3 7 (-14848526844376) false = box27686_0_gram101_left := by decide +kernel

private def box27686_0_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram101_run0 0 0 3 7 (-14848526844376) true).map Grid.toRows)
private def box27686_0_gram101_right : Option (Grid 12) := box27686_0_gram101_rightRows.map Grid.ofRows
private theorem box27686_0_gram101_right_eq : splitChild? row27686Orientation.signs box27686_0_gram101_run0 0 0 3 7 (-14848526844376) true = box27686_0_gram101_right := by decide +kernel

private def box27686_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram101_left.bind (run row27686Orientation.signs 4 0x9741954143714375))).map Grid.toRows)
private def box27686_0_gram102_run0 : Option (Grid 12) := box27686_0_gram102_run0Rows.map Grid.ofRows
private theorem box27686_0_gram102_run0_eq : (box27686_0_gram101_left.bind (run row27686Orientation.signs 4 0x9741954143714375)) = box27686_0_gram102_run0 := by decide +kernel

private theorem box27686_0_gram102_run : box27686_0_gram101_left.bind (run row27686Orientation.signs 4 0x9741954143714375) = box27686_0_gram102_run0 :=
  box27686_0_gram102_run0_eq

private def box27686_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram102_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram102_left : Option (Grid 12) := box27686_0_gram102_leftRows.map Grid.ofRows
private theorem box27686_0_gram102_left_eq : splitChild? row27686Orientation.signs box27686_0_gram102_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram102_left := by decide +kernel

private def box27686_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram102_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram102_right : Option (Grid 12) := box27686_0_gram102_rightRows.map Grid.ofRows
private theorem box27686_0_gram102_right_eq : splitChild? row27686Orientation.signs box27686_0_gram102_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram102_right := by decide +kernel

private def box27686_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram102_left.bind (run row27686Orientation.signs 13 0x8793809198319173974091409073403197404371754173417031))).map Grid.toRows)
private def box27686_0_gram103_run0 : Option (Grid 12) := box27686_0_gram103_run0Rows.map Grid.ofRows
private theorem box27686_0_gram103_run0_eq : (box27686_0_gram102_left.bind (run row27686Orientation.signs 13 0x8793809198319173974091409073403197404371754173417031)) = box27686_0_gram103_run0 := by decide +kernel

private theorem box27686_0_gram103_run : box27686_0_gram102_left.bind (run row27686Orientation.signs 13 0x8793809198319173974091409073403197404371754173417031) = box27686_0_gram103_run0 :=
  box27686_0_gram103_run0_eq

private def box27686_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram103_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram103_left : Option (Grid 12) := box27686_0_gram103_leftRows.map Grid.ofRows
private theorem box27686_0_gram103_left_eq : splitChild? row27686Orientation.signs box27686_0_gram103_run0 0 0 1 10 (132586579960203) false = box27686_0_gram103_left := by decide +kernel

private def box27686_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram103_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram103_right : Option (Grid 12) := box27686_0_gram103_rightRows.map Grid.ofRows
private theorem box27686_0_gram103_right_eq : splitChild? row27686Orientation.signs box27686_0_gram103_run0 0 0 1 10 (132586579960203) true = box27686_0_gram103_right := by decide +kernel

private def box27686_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram103_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_0_gram104_run0 : Option (Grid 12) := box27686_0_gram104_run0Rows.map Grid.ofRows
private theorem box27686_0_gram104_run0_eq : (box27686_0_gram103_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_0_gram104_run0 := by decide +kernel

private theorem box27686_0_gram104_run : box27686_0_gram103_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_0_gram104_run0 :=
  box27686_0_gram104_run0_eq

def box27686_0_gram104 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_0_gram104_checked : box27686_0_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram103_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram104_run (by decide +kernel)

private def box27686_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram103_right.bind (run row27686Orientation.signs 14 0x984084938471984084a787a380a38493a341a04175a154a1a471a451))).map Grid.toRows)
private def box27686_0_gram105_run0 : Option (Grid 12) := box27686_0_gram105_run0Rows.map Grid.ofRows
private theorem box27686_0_gram105_run0_eq : (box27686_0_gram103_right.bind (run row27686Orientation.signs 14 0x984084938471984084a787a380a38493a341a04175a154a1a471a451)) = box27686_0_gram105_run0 := by decide +kernel

private theorem box27686_0_gram105_run : box27686_0_gram103_right.bind (run row27686Orientation.signs 14 0x984084938471984084a787a380a38493a341a04175a154a1a471a451) = box27686_0_gram105_run0 :=
  box27686_0_gram105_run0_eq

private def box27686_0_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram105_run0 0 0 3 7 (-26763487442106) false).map Grid.toRows)
private def box27686_0_gram105_left : Option (Grid 12) := box27686_0_gram105_leftRows.map Grid.ofRows
private theorem box27686_0_gram105_left_eq : splitChild? row27686Orientation.signs box27686_0_gram105_run0 0 0 3 7 (-26763487442106) false = box27686_0_gram105_left := by decide +kernel

private def box27686_0_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram105_run0 0 0 3 7 (-26763487442106) true).map Grid.toRows)
private def box27686_0_gram105_right : Option (Grid 12) := box27686_0_gram105_rightRows.map Grid.ofRows
private theorem box27686_0_gram105_right_eq : splitChild? row27686Orientation.signs box27686_0_gram105_run0 0 0 3 7 (-26763487442106) true = box27686_0_gram105_right := by decide +kernel

private def box27686_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram105_left.bind (run row27686Orientation.signs 30 0x9873985385b995b885a487a38493987395738573984073a885a7a38787a38793849380918471403198709740a38787a3879391739073a37143717031))).map Grid.toRows)
private def box27686_0_gram106_run0 : Option (Grid 12) := box27686_0_gram106_run0Rows.map Grid.ofRows
private theorem box27686_0_gram106_run0_eq : (box27686_0_gram105_left.bind (run row27686Orientation.signs 30 0x9873985385b995b885a487a38493987395738573984073a885a7a38787a38793849380918471403198709740a38787a3879391739073a37143717031)) = box27686_0_gram106_run0 := by decide +kernel

private theorem box27686_0_gram106_run : box27686_0_gram105_left.bind (run row27686Orientation.signs 30 0x9873985385b995b885a487a38493987395738573984073a885a7a38787a38793849380918471403198709740a38787a3879391739073a37143717031) = box27686_0_gram106_run0 :=
  box27686_0_gram106_run0_eq

def box27686_0_gram106 : Tree 12 := .close 30 0x9873985385b995b885a487a38493987395738573984073a885a7a38787a38793849380918471403198709740a38787a3879391739073a37143717031
private theorem box27686_0_gram106_checked : box27686_0_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram105_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram106_run (by decide +kernel)

private def box27686_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram105_right.bind (run row27686Orientation.signs 18 0x85b995b885a48493987395738573987087a385a7a38787a387939740a38787a387937031))).map Grid.toRows)
private def box27686_0_gram107_run0 : Option (Grid 12) := box27686_0_gram107_run0Rows.map Grid.ofRows
private theorem box27686_0_gram107_run0_eq : (box27686_0_gram105_right.bind (run row27686Orientation.signs 18 0x85b995b885a48493987395738573987087a385a7a38787a387939740a38787a387937031)) = box27686_0_gram107_run0 := by decide +kernel

private theorem box27686_0_gram107_run : box27686_0_gram105_right.bind (run row27686Orientation.signs 18 0x85b995b885a48493987395738573987087a385a7a38787a387939740a38787a387937031) = box27686_0_gram107_run0 :=
  box27686_0_gram107_run0_eq

def box27686_0_gram107 : Tree 12 := .close 18 0x85b995b885a48493987395738573987087a385a7a38787a387939740a38787a387937031
private theorem box27686_0_gram107_checked : box27686_0_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram105_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram107_run (by decide +kernel)

def box27686_0_gram105 : Tree 12 := .split 14 0x984084938471984084a787a380a38493a341a04175a154a1a471a451 3 7 (-26763487442106) box27686_0_gram106 box27686_0_gram107
private theorem box27686_0_gram105_checked : box27686_0_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram103_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram105_run box27686_0_gram105_left_eq box27686_0_gram105_right_eq box27686_0_gram106_checked box27686_0_gram107_checked

def box27686_0_gram103 : Tree 12 := .split 13 0x8793809198319173974091409073403197404371754173417031 1 10 (132586579960203) box27686_0_gram104 box27686_0_gram105
private theorem box27686_0_gram103_checked : box27686_0_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram102_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram103_run box27686_0_gram103_left_eq box27686_0_gram103_right_eq box27686_0_gram104_checked box27686_0_gram105_checked

private def box27686_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram102_right.bind (run row27686Orientation.signs 8 0x87939831917397407031403143717341))).map Grid.toRows)
private def box27686_0_gram108_run0 : Option (Grid 12) := box27686_0_gram108_run0Rows.map Grid.ofRows
private theorem box27686_0_gram108_run0_eq : (box27686_0_gram102_right.bind (run row27686Orientation.signs 8 0x87939831917397407031403143717341)) = box27686_0_gram108_run0 := by decide +kernel

private theorem box27686_0_gram108_run : box27686_0_gram102_right.bind (run row27686Orientation.signs 8 0x87939831917397407031403143717341) = box27686_0_gram108_run0 :=
  box27686_0_gram108_run0_eq

private def box27686_0_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram108_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram108_left : Option (Grid 12) := box27686_0_gram108_leftRows.map Grid.ofRows
private theorem box27686_0_gram108_left_eq : splitChild? row27686Orientation.signs box27686_0_gram108_run0 0 0 1 10 (132586579960203) false = box27686_0_gram108_left := by decide +kernel

private def box27686_0_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram108_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram108_right : Option (Grid 12) := box27686_0_gram108_rightRows.map Grid.ofRows
private theorem box27686_0_gram108_right_eq : splitChild? row27686Orientation.signs box27686_0_gram108_run0 0 0 1 10 (132586579960203) true = box27686_0_gram108_right := by decide +kernel

private def box27686_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram108_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_0_gram109_run0 : Option (Grid 12) := box27686_0_gram109_run0Rows.map Grid.ofRows
private theorem box27686_0_gram109_run0_eq : (box27686_0_gram108_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_0_gram109_run0 := by decide +kernel

private theorem box27686_0_gram109_run : box27686_0_gram108_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_0_gram109_run0 :=
  box27686_0_gram109_run0_eq

def box27686_0_gram109 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_0_gram109_checked : box27686_0_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram108_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram109_run (by decide +kernel)

private def box27686_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram108_right.bind (run row27686Orientation.signs 8 0x9840849380a3a04184a787a3a471a371))).map Grid.toRows)
private def box27686_0_gram110_run0 : Option (Grid 12) := box27686_0_gram110_run0Rows.map Grid.ofRows
private theorem box27686_0_gram110_run0_eq : (box27686_0_gram108_right.bind (run row27686Orientation.signs 8 0x9840849380a3a04184a787a3a471a371)) = box27686_0_gram110_run0 := by decide +kernel

private theorem box27686_0_gram110_run : box27686_0_gram108_right.bind (run row27686Orientation.signs 8 0x9840849380a3a04184a787a3a471a371) = box27686_0_gram110_run0 :=
  box27686_0_gram110_run0_eq

private def box27686_0_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram110_run0 0 0 1 7 (-120688909771575) false).map Grid.toRows)
private def box27686_0_gram110_left : Option (Grid 12) := box27686_0_gram110_leftRows.map Grid.ofRows
private theorem box27686_0_gram110_left_eq : splitChild? row27686Orientation.signs box27686_0_gram110_run0 0 0 1 7 (-120688909771575) false = box27686_0_gram110_left := by decide +kernel

private def box27686_0_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram110_run0 0 0 1 7 (-120688909771575) true).map Grid.toRows)
private def box27686_0_gram110_right : Option (Grid 12) := box27686_0_gram110_rightRows.map Grid.ofRows
private theorem box27686_0_gram110_right_eq : splitChild? row27686Orientation.signs box27686_0_gram110_run0 0 0 1 7 (-120688909771575) true = box27686_0_gram110_right := by decide +kernel

private def box27686_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram110_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341))).map Grid.toRows)
private def box27686_0_gram111_run0 : Option (Grid 12) := box27686_0_gram111_run0Rows.map Grid.ofRows
private theorem box27686_0_gram111_run0_eq : (box27686_0_gram110_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341)) = box27686_0_gram111_run0 := by decide +kernel

private theorem box27686_0_gram111_run : box27686_0_gram110_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341) = box27686_0_gram111_run0 :=
  box27686_0_gram111_run0_eq

def box27686_0_gram111 : Tree 12 := .close 4 0x73a88793a3717341
private theorem box27686_0_gram111_checked : box27686_0_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram111_run (by decide +kernel)

private def box27686_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram110_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341))).map Grid.toRows)
private def box27686_0_gram112_run0 : Option (Grid 12) := box27686_0_gram112_run0Rows.map Grid.ofRows
private theorem box27686_0_gram112_run0_eq : (box27686_0_gram110_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341)) = box27686_0_gram112_run0 := by decide +kernel

private theorem box27686_0_gram112_run : box27686_0_gram110_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341) = box27686_0_gram112_run0 :=
  box27686_0_gram112_run0_eq

def box27686_0_gram112 : Tree 12 := .close 4 0x73a88793a3717341
private theorem box27686_0_gram112_checked : box27686_0_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram112_run (by decide +kernel)

def box27686_0_gram110 : Tree 12 := .split 8 0x9840849380a3a04184a787a3a471a371 1 7 (-120688909771575) box27686_0_gram111 box27686_0_gram112
private theorem box27686_0_gram110_checked : box27686_0_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram108_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram110_run box27686_0_gram110_left_eq box27686_0_gram110_right_eq box27686_0_gram111_checked box27686_0_gram112_checked

def box27686_0_gram108 : Tree 12 := .split 8 0x87939831917397407031403143717341 1 10 (132586579960203) box27686_0_gram109 box27686_0_gram110
private theorem box27686_0_gram108_checked : box27686_0_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram102_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram108_run box27686_0_gram108_left_eq box27686_0_gram108_right_eq box27686_0_gram109_checked box27686_0_gram110_checked

def box27686_0_gram102 : Tree 12 := .split 4 0x9741954143714375 1 7 (-132586579960204) box27686_0_gram103 box27686_0_gram108
private theorem box27686_0_gram102_checked : box27686_0_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram101_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram102_run box27686_0_gram102_left_eq box27686_0_gram102_right_eq box27686_0_gram103_checked box27686_0_gram108_checked

private theorem box27686_0_gram113_run : box27686_0_gram101_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram101_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram101_right

private def box27686_0_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram101_right 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram113_left : Option (Grid 12) := box27686_0_gram113_leftRows.map Grid.ofRows
private theorem box27686_0_gram113_left_eq : splitChild? row27686Orientation.signs box27686_0_gram101_right 0 0 1 7 (-132586579960204) false = box27686_0_gram113_left := by decide +kernel

private def box27686_0_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram101_right 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram113_right : Option (Grid 12) := box27686_0_gram113_rightRows.map Grid.ofRows
private theorem box27686_0_gram113_right_eq : splitChild? row27686Orientation.signs box27686_0_gram101_right 0 0 1 7 (-132586579960204) true = box27686_0_gram113_right := by decide +kernel

private def box27686_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram113_left.bind (run row27686Orientation.signs 11 0x98319173907340319740a974507375a1437197417031))).map Grid.toRows)
private def box27686_0_gram114_run0 : Option (Grid 12) := box27686_0_gram114_run0Rows.map Grid.ofRows
private theorem box27686_0_gram114_run0_eq : (box27686_0_gram113_left.bind (run row27686Orientation.signs 11 0x98319173907340319740a974507375a1437197417031)) = box27686_0_gram114_run0 := by decide +kernel

private theorem box27686_0_gram114_run : box27686_0_gram113_left.bind (run row27686Orientation.signs 11 0x98319173907340319740a974507375a1437197417031) = box27686_0_gram114_run0 :=
  box27686_0_gram114_run0_eq

private def box27686_0_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram114_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram114_left : Option (Grid 12) := box27686_0_gram114_leftRows.map Grid.ofRows
private theorem box27686_0_gram114_left_eq : splitChild? row27686Orientation.signs box27686_0_gram114_run0 0 0 1 10 (132586579960203) false = box27686_0_gram114_left := by decide +kernel

private def box27686_0_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram114_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram114_right : Option (Grid 12) := box27686_0_gram114_rightRows.map Grid.ofRows
private theorem box27686_0_gram114_right_eq : splitChild? row27686Orientation.signs box27686_0_gram114_run0 0 0 1 10 (132586579960203) true = box27686_0_gram114_right := by decide +kernel

private def box27686_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram114_left.bind (run row27686Orientation.signs 15 0xa983a341a490987087a380a3a983a341a490a940a983a341a041a471a051))).map Grid.toRows)
private def box27686_0_gram115_run0 : Option (Grid 12) := box27686_0_gram115_run0Rows.map Grid.ofRows
private theorem box27686_0_gram115_run0_eq : (box27686_0_gram114_left.bind (run row27686Orientation.signs 15 0xa983a341a490987087a380a3a983a341a490a940a983a341a041a471a051)) = box27686_0_gram115_run0 := by decide +kernel

private theorem box27686_0_gram115_run : box27686_0_gram114_left.bind (run row27686Orientation.signs 15 0xa983a341a490987087a380a3a983a341a490a940a983a341a041a471a051) = box27686_0_gram115_run0 :=
  box27686_0_gram115_run0_eq

def box27686_0_gram115 : Tree 12 := .close 15 0xa983a341a490987087a380a3a983a341a490a940a983a341a041a471a051
private theorem box27686_0_gram115_checked : box27686_0_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram114_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram115_run (by decide +kernel)

private def box27686_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram114_right.bind (run row27686Orientation.signs 25 0x84a787938493984084a787938493984084a7879398408493984084a787938493987087a380a3a341a04175a1a471a451a051))).map Grid.toRows)
private def box27686_0_gram116_run0 : Option (Grid 12) := box27686_0_gram116_run0Rows.map Grid.ofRows
private theorem box27686_0_gram116_run0_eq : (box27686_0_gram114_right.bind (run row27686Orientation.signs 25 0x84a787938493984084a787938493984084a7879398408493984084a787938493987087a380a3a341a04175a1a471a451a051)) = box27686_0_gram116_run0 := by decide +kernel

private theorem box27686_0_gram116_run : box27686_0_gram114_right.bind (run row27686Orientation.signs 25 0x84a787938493984084a787938493984084a7879398408493984084a787938493987087a380a3a341a04175a1a471a451a051) = box27686_0_gram116_run0 :=
  box27686_0_gram116_run0_eq

private def box27686_0_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram116_run0 0 0 3 7 (-2691797514579) false).map Grid.toRows)
private def box27686_0_gram116_left : Option (Grid 12) := box27686_0_gram116_leftRows.map Grid.ofRows
private theorem box27686_0_gram116_left_eq : splitChild? row27686Orientation.signs box27686_0_gram116_run0 0 0 3 7 (-2691797514579) false = box27686_0_gram116_left := by decide +kernel

private def box27686_0_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram116_run0 0 0 3 7 (-2691797514579) true).map Grid.toRows)
private def box27686_0_gram116_right : Option (Grid 12) := box27686_0_gram116_rightRows.map Grid.ofRows
private theorem box27686_0_gram116_right_eq : splitChild? row27686Orientation.signs box27686_0_gram116_run0 0 0 3 7 (-2691797514579) true = box27686_0_gram116_right := by decide +kernel

private def box27686_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram116_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490a38787a38793a9839873a0739840a38787a3879380739870a38787a38793984080a7a38787938493807384719840974080a787a387938493907380738471a34140319840974084a780a787a387938493437170319840))).map Grid.toRows)
private def box27686_0_gram117_run0 : Option (Grid 12) := box27686_0_gram117_run0Rows.map Grid.ofRows
private theorem box27686_0_gram117_run0_eq : (box27686_0_gram116_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490a38787a38793a9839873a0739840a38787a3879380739870a38787a38793984080a7a38787938493807384719840974080a787a387938493907380738471a34140319840974084a780a787a387938493437170319840)) = box27686_0_gram117_run0 := by decide +kernel

private def box27686_0_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram117_run0.bind (run row27686Orientation.signs 16 0xa094a983a073a341a490a38787a38793a9839873a0739840a38787a387938073))).map Grid.toRows)
private def box27686_0_gram117_run32 : Option (Grid 12) := box27686_0_gram117_run32Rows.map Grid.ofRows
private theorem box27686_0_gram117_run32_eq : (box27686_0_gram117_run0.bind (run row27686Orientation.signs 16 0xa094a983a073a341a490a38787a38793a9839873a0739840a38787a387938073)) = box27686_0_gram117_run32 := by decide +kernel

private theorem box27686_0_gram117_run : box27686_0_gram116_left.bind (run row27686Orientation.signs 48 0xa094a983a073a341a490a38787a38793a9839873a0739840a38787a3879380739870a38787a38793984080a7a38787938493807384719840974080a787a387938493907380738471a34140319840974084a780a787a387938493437170319840) = box27686_0_gram117_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa094a983a073a341a490a38787a38793a9839873a0739840a38787a3879380739870a38787a38793984080a7a38787938493807384719840974080a787a387938493907380738471a34140319840974084a780a787a387938493437170319840 box27686_0_gram117_run0_eq (box27686_0_gram117_run32_eq)

def box27686_0_gram117 : Tree 12 := .close 48 0xa094a983a073a341a490a38787a38793a9839873a0739840a38787a3879380739870a38787a38793984080a7a38787938493807384719840974080a787a387938493907380738471a34140319840974084a780a787a387938493437170319840
private theorem box27686_0_gram117_checked : box27686_0_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram116_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram117_run (by decide +kernel)

private def box27686_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram116_right.bind (run row27686Orientation.signs 32 0x53a885a7a387a37587a375a387939873857353717531a37073a8a38787a38793987080a7a38787a3879390738073a3519870a370974080a787a3879390738073537170319840))).map Grid.toRows)
private def box27686_0_gram118_run0 : Option (Grid 12) := box27686_0_gram118_run0Rows.map Grid.ofRows
private theorem box27686_0_gram118_run0_eq : (box27686_0_gram116_right.bind (run row27686Orientation.signs 32 0x53a885a7a387a37587a375a387939873857353717531a37073a8a38787a38793987080a7a38787a3879390738073a3519870a370974080a787a3879390738073537170319840)) = box27686_0_gram118_run0 := by decide +kernel

private def box27686_0_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram118_run0.bind (run row27686Orientation.signs 3 0x53a885a7a387))).map Grid.toRows)
private def box27686_0_gram118_run32 : Option (Grid 12) := box27686_0_gram118_run32Rows.map Grid.ofRows
private theorem box27686_0_gram118_run32_eq : (box27686_0_gram118_run0.bind (run row27686Orientation.signs 3 0x53a885a7a387)) = box27686_0_gram118_run32 := by decide +kernel

private theorem box27686_0_gram118_run : box27686_0_gram116_right.bind (run row27686Orientation.signs 35 0x53a885a7a387a37587a375a387939873857353717531a37073a8a38787a38793987080a7a38787a3879390738073a3519870a370974080a787a3879390738073537170319840) = box27686_0_gram118_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x53a885a7a387a37587a375a387939873857353717531a37073a8a38787a38793987080a7a38787a3879390738073a3519870a370974080a787a3879390738073537170319840 box27686_0_gram118_run0_eq (box27686_0_gram118_run32_eq)

def box27686_0_gram118 : Tree 12 := .close 35 0x53a885a7a387a37587a375a387939873857353717531a37073a8a38787a38793987080a7a38787a3879390738073a3519870a370974080a787a3879390738073537170319840
private theorem box27686_0_gram118_checked : box27686_0_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram118_run (by decide +kernel)

def box27686_0_gram116 : Tree 12 := .split 25 0x84a787938493984084a787938493984084a7879398408493984084a787938493987087a380a3a341a04175a1a471a451a051 3 7 (-2691797514579) box27686_0_gram117 box27686_0_gram118
private theorem box27686_0_gram116_checked : box27686_0_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram116_run box27686_0_gram116_left_eq box27686_0_gram116_right_eq box27686_0_gram117_checked box27686_0_gram118_checked

def box27686_0_gram114 : Tree 12 := .split 11 0x98319173907340319740a974507375a1437197417031 1 10 (132586579960203) box27686_0_gram115 box27686_0_gram116
private theorem box27686_0_gram114_checked : box27686_0_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram114_run box27686_0_gram114_left_eq box27686_0_gram114_right_eq box27686_0_gram115_checked box27686_0_gram116_checked

private def box27686_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram113_right.bind (run row27686Orientation.signs 10 0x9831974091409173a94140319740437197417031))).map Grid.toRows)
private def box27686_0_gram119_run0 : Option (Grid 12) := box27686_0_gram119_run0Rows.map Grid.ofRows
private theorem box27686_0_gram119_run0_eq : (box27686_0_gram113_right.bind (run row27686Orientation.signs 10 0x9831974091409173a94140319740437197417031)) = box27686_0_gram119_run0 := by decide +kernel

private theorem box27686_0_gram119_run : box27686_0_gram113_right.bind (run row27686Orientation.signs 10 0x9831974091409173a94140319740437197417031) = box27686_0_gram119_run0 :=
  box27686_0_gram119_run0_eq

private def box27686_0_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram119_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram119_left : Option (Grid 12) := box27686_0_gram119_leftRows.map Grid.ofRows
private theorem box27686_0_gram119_left_eq : splitChild? row27686Orientation.signs box27686_0_gram119_run0 0 0 1 10 (132586579960203) false = box27686_0_gram119_left := by decide +kernel

private def box27686_0_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram119_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram119_right : Option (Grid 12) := box27686_0_gram119_rightRows.map Grid.ofRows
private theorem box27686_0_gram119_right_eq : splitChild? row27686Orientation.signs box27686_0_gram119_run0 0 0 1 10 (132586579960203) true = box27686_0_gram119_right := by decide +kernel

private def box27686_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram119_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984084a787a380a38793a983a341a490984084a780a387938493a9839871a341a490a94087a3a983a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_0_gram120_run0 : Option (Grid 12) := box27686_0_gram120_run0Rows.map Grid.ofRows
private theorem box27686_0_gram120_run0_eq : (box27686_0_gram119_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984084a787a380a38793a983a341a490984084a780a387938493a9839871a341a490a94087a3a983a051a341a041504154a1a471)) = box27686_0_gram120_run0 := by decide +kernel

private theorem box27686_0_gram120_run : box27686_0_gram119_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984084a787a380a38793a983a341a490984084a780a387938493a9839871a341a490a94087a3a983a051a341a041504154a1a471) = box27686_0_gram120_run0 :=
  box27686_0_gram120_run0_eq

def box27686_0_gram120 : Tree 12 := .close 32 0xa09790a4a094a983a341a490984084a787a380a38793a983a341a490984084a780a387938493a9839871a341a490a94087a3a983a051a341a041504154a1a471
private theorem box27686_0_gram120_checked : box27686_0_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram119_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram120_run (by decide +kernel)

private def box27686_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram119_right.bind (run row27686Orientation.signs 23 0x84a787938493984084a787938493984084a78793984084a787938493987187a380a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_0_gram121_run0 : Option (Grid 12) := box27686_0_gram121_run0Rows.map Grid.ofRows
private theorem box27686_0_gram121_run0_eq : (box27686_0_gram119_right.bind (run row27686Orientation.signs 23 0x84a787938493984084a787938493984084a78793984084a787938493987187a380a3a051a341a041507375a1a471)) = box27686_0_gram121_run0 := by decide +kernel

private theorem box27686_0_gram121_run : box27686_0_gram119_right.bind (run row27686Orientation.signs 23 0x84a787938493984084a787938493984084a78793984084a787938493987187a380a3a051a341a041507375a1a471) = box27686_0_gram121_run0 :=
  box27686_0_gram121_run0_eq

private def box27686_0_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram121_run0 0 0 3 7 (-2691797514579) false).map Grid.toRows)
private def box27686_0_gram121_left : Option (Grid 12) := box27686_0_gram121_leftRows.map Grid.ofRows
private theorem box27686_0_gram121_left_eq : splitChild? row27686Orientation.signs box27686_0_gram121_run0 0 0 3 7 (-2691797514579) false = box27686_0_gram121_left := by decide +kernel

private def box27686_0_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram121_run0 0 0 3 7 (-2691797514579) true).map Grid.toRows)
private def box27686_0_gram121_right : Option (Grid 12) := box27686_0_gram121_rightRows.map Grid.ofRows
private theorem box27686_0_gram121_right_eq : splitChild? row27686Orientation.signs box27686_0_gram121_run0 0 0 3 7 (-2691797514579) true = box27686_0_gram121_right := by decide +kernel

private def box27686_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram121_left.bind (run row27686Orientation.signs 22 0x8793984084a7879380919840974084a7879384939173907380739840974084a787a38793a371437170319840))).map Grid.toRows)
private def box27686_0_gram122_run0 : Option (Grid 12) := box27686_0_gram122_run0Rows.map Grid.ofRows
private theorem box27686_0_gram122_run0_eq : (box27686_0_gram121_left.bind (run row27686Orientation.signs 22 0x8793984084a7879380919840974084a7879384939173907380739840974084a787a38793a371437170319840)) = box27686_0_gram122_run0 := by decide +kernel

private theorem box27686_0_gram122_run : box27686_0_gram121_left.bind (run row27686Orientation.signs 22 0x8793984084a7879380919840974084a7879384939173907380739840974084a787a38793a371437170319840) = box27686_0_gram122_run0 :=
  box27686_0_gram122_run0_eq

private def box27686_0_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram122_run0 0 0 1 7 (-120688909771575) false).map Grid.toRows)
private def box27686_0_gram122_left : Option (Grid 12) := box27686_0_gram122_leftRows.map Grid.ofRows
private theorem box27686_0_gram122_left_eq : splitChild? row27686Orientation.signs box27686_0_gram122_run0 0 0 1 7 (-120688909771575) false = box27686_0_gram122_left := by decide +kernel

private def box27686_0_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram122_run0 0 0 1 7 (-120688909771575) true).map Grid.toRows)
private def box27686_0_gram122_right : Option (Grid 12) := box27686_0_gram122_rightRows.map Grid.ofRows
private theorem box27686_0_gram122_right_eq : splitChild? row27686Orientation.signs box27686_0_gram122_run0 0 0 1 7 (-120688909771575) true = box27686_0_gram122_right := by decide +kernel

private def box27686_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram122_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_0_gram123_run0 : Option (Grid 12) := box27686_0_gram123_run0Rows.map Grid.ofRows
private theorem box27686_0_gram123_run0_eq : (box27686_0_gram122_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_0_gram123_run0 := by decide +kernel

private theorem box27686_0_gram123_run : box27686_0_gram122_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_0_gram123_run0 :=
  box27686_0_gram123_run0_eq

def box27686_0_gram123 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_0_gram123_checked : box27686_0_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram122_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram123_run (by decide +kernel)

private def box27686_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram122_right.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_0_gram124_run0 : Option (Grid 12) := box27686_0_gram124_run0Rows.map Grid.ofRows
private theorem box27686_0_gram124_run0_eq : (box27686_0_gram122_right.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_0_gram124_run0 := by decide +kernel

private theorem box27686_0_gram124_run : box27686_0_gram122_right.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_0_gram124_run0 :=
  box27686_0_gram124_run0_eq

def box27686_0_gram124 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_0_gram124_checked : box27686_0_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram122_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram124_run (by decide +kernel)

def box27686_0_gram122 : Tree 12 := .split 22 0x8793984084a7879380919840974084a7879384939173907380739840974084a787a38793a371437170319840 1 7 (-120688909771575) box27686_0_gram123 box27686_0_gram124
private theorem box27686_0_gram122_checked : box27686_0_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram121_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram122_run box27686_0_gram122_left_eq box27686_0_gram122_right_eq box27686_0_gram123_checked box27686_0_gram124_checked

private def box27686_0_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram121_right.bind (run row27686Orientation.signs 20 0x8793984084a7879384939073807380919840974084a787a387938493917390738073a37170319840))).map Grid.toRows)
private def box27686_0_gram125_run0 : Option (Grid 12) := box27686_0_gram125_run0Rows.map Grid.ofRows
private theorem box27686_0_gram125_run0_eq : (box27686_0_gram121_right.bind (run row27686Orientation.signs 20 0x8793984084a7879384939073807380919840974084a787a387938493917390738073a37170319840)) = box27686_0_gram125_run0 := by decide +kernel

private theorem box27686_0_gram125_run : box27686_0_gram121_right.bind (run row27686Orientation.signs 20 0x8793984084a7879384939073807380919840974084a787a387938493917390738073a37170319840) = box27686_0_gram125_run0 :=
  box27686_0_gram125_run0_eq

private def box27686_0_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram125_run0 0 0 1 7 (-120688909771575) false).map Grid.toRows)
private def box27686_0_gram125_left : Option (Grid 12) := box27686_0_gram125_leftRows.map Grid.ofRows
private theorem box27686_0_gram125_left_eq : splitChild? row27686Orientation.signs box27686_0_gram125_run0 0 0 1 7 (-120688909771575) false = box27686_0_gram125_left := by decide +kernel

private def box27686_0_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram125_run0 0 0 1 7 (-120688909771575) true).map Grid.toRows)
private def box27686_0_gram125_right : Option (Grid 12) := box27686_0_gram125_rightRows.map Grid.ofRows
private theorem box27686_0_gram125_right_eq : splitChild? row27686Orientation.signs box27686_0_gram125_run0 0 0 1 7 (-120688909771575) true = box27686_0_gram125_right := by decide +kernel

private def box27686_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram125_left.bind (run row27686Orientation.signs 12 0xa41040a8a0948493a983a07390738073a471a37143717031))).map Grid.toRows)
private def box27686_0_gram126_run0 : Option (Grid 12) := box27686_0_gram126_run0Rows.map Grid.ofRows
private theorem box27686_0_gram126_run0_eq : (box27686_0_gram125_left.bind (run row27686Orientation.signs 12 0xa41040a8a0948493a983a07390738073a471a37143717031)) = box27686_0_gram126_run0 := by decide +kernel

private theorem box27686_0_gram126_run : box27686_0_gram125_left.bind (run row27686Orientation.signs 12 0xa41040a8a0948493a983a07390738073a471a37143717031) = box27686_0_gram126_run0 :=
  box27686_0_gram126_run0_eq

def box27686_0_gram126 : Tree 12 := .close 12 0xa41040a8a0948493a983a07390738073a471a37143717031
private theorem box27686_0_gram126_checked : box27686_0_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram125_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram126_run (by decide +kernel)

private def box27686_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram125_right.bind (run row27686Orientation.signs 13 0xa094a0848493a9838073a37173a884a787a3a471a37143717031))).map Grid.toRows)
private def box27686_0_gram127_run0 : Option (Grid 12) := box27686_0_gram127_run0Rows.map Grid.ofRows
private theorem box27686_0_gram127_run0_eq : (box27686_0_gram125_right.bind (run row27686Orientation.signs 13 0xa094a0848493a9838073a37173a884a787a3a471a37143717031)) = box27686_0_gram127_run0 := by decide +kernel

private theorem box27686_0_gram127_run : box27686_0_gram125_right.bind (run row27686Orientation.signs 13 0xa094a0848493a9838073a37173a884a787a3a471a37143717031) = box27686_0_gram127_run0 :=
  box27686_0_gram127_run0_eq

def box27686_0_gram127 : Tree 12 := .close 13 0xa094a0848493a9838073a37173a884a787a3a471a37143717031
private theorem box27686_0_gram127_checked : box27686_0_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram125_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram127_run (by decide +kernel)

def box27686_0_gram125 : Tree 12 := .split 20 0x8793984084a7879384939073807380919840974084a787a387938493917390738073a37170319840 1 7 (-120688909771575) box27686_0_gram126 box27686_0_gram127
private theorem box27686_0_gram125_checked : box27686_0_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram125_run box27686_0_gram125_left_eq box27686_0_gram125_right_eq box27686_0_gram126_checked box27686_0_gram127_checked

def box27686_0_gram121 : Tree 12 := .split 23 0x84a787938493984084a787938493984084a78793984084a787938493987187a380a3a051a341a041507375a1a471 3 7 (-2691797514579) box27686_0_gram122 box27686_0_gram125
private theorem box27686_0_gram121_checked : box27686_0_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram119_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram121_run box27686_0_gram121_left_eq box27686_0_gram121_right_eq box27686_0_gram122_checked box27686_0_gram125_checked

def box27686_0_gram119 : Tree 12 := .split 10 0x9831974091409173a94140319740437197417031 1 10 (132586579960203) box27686_0_gram120 box27686_0_gram121
private theorem box27686_0_gram119_checked : box27686_0_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram119_run box27686_0_gram119_left_eq box27686_0_gram119_right_eq box27686_0_gram120_checked box27686_0_gram121_checked

def box27686_0_gram113 : Tree 12 := .split 0 0x0 1 7 (-132586579960204) box27686_0_gram114 box27686_0_gram119
private theorem box27686_0_gram113_checked : box27686_0_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram101_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram113_run box27686_0_gram113_left_eq box27686_0_gram113_right_eq box27686_0_gram114_checked box27686_0_gram119_checked

def box27686_0_gram101 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (-14848526844376) box27686_0_gram102 box27686_0_gram113
private theorem box27686_0_gram101_checked : box27686_0_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram100_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram101_run box27686_0_gram101_left_eq box27686_0_gram101_right_eq box27686_0_gram102_checked box27686_0_gram113_checked

private def box27686_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram100_right.bind (run row27686Orientation.signs 6 0x437575a154a1a471a451a351))).map Grid.toRows)
private def box27686_0_gram128_run0 : Option (Grid 12) := box27686_0_gram128_run0Rows.map Grid.ofRows
private theorem box27686_0_gram128_run0_eq : (box27686_0_gram100_right.bind (run row27686Orientation.signs 6 0x437575a154a1a471a451a351)) = box27686_0_gram128_run0 := by decide +kernel

private theorem box27686_0_gram128_run : box27686_0_gram100_right.bind (run row27686Orientation.signs 6 0x437575a154a1a471a451a351) = box27686_0_gram128_run0 :=
  box27686_0_gram128_run0_eq

private def box27686_0_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram128_run0 0 0 3 7 (-14848526844376) false).map Grid.toRows)
private def box27686_0_gram128_left : Option (Grid 12) := box27686_0_gram128_leftRows.map Grid.ofRows
private theorem box27686_0_gram128_left_eq : splitChild? row27686Orientation.signs box27686_0_gram128_run0 0 0 3 7 (-14848526844376) false = box27686_0_gram128_left := by decide +kernel

private def box27686_0_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram128_run0 0 0 3 7 (-14848526844376) true).map Grid.toRows)
private def box27686_0_gram128_right : Option (Grid 12) := box27686_0_gram128_rightRows.map Grid.ofRows
private theorem box27686_0_gram128_right_eq : splitChild? row27686Orientation.signs box27686_0_gram128_run0 0 0 3 7 (-14848526844376) true = box27686_0_gram128_right := by decide +kernel

private def box27686_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram128_left.bind (run row27686Orientation.signs 7 0x97409741a93187a3914343717031))).map Grid.toRows)
private def box27686_0_gram129_run0 : Option (Grid 12) := box27686_0_gram129_run0Rows.map Grid.ofRows
private theorem box27686_0_gram129_run0_eq : (box27686_0_gram128_left.bind (run row27686Orientation.signs 7 0x97409741a93187a3914343717031)) = box27686_0_gram129_run0 := by decide +kernel

private theorem box27686_0_gram129_run : box27686_0_gram128_left.bind (run row27686Orientation.signs 7 0x97409741a93187a3914343717031) = box27686_0_gram129_run0 :=
  box27686_0_gram129_run0_eq

private def box27686_0_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram129_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram129_left : Option (Grid 12) := box27686_0_gram129_leftRows.map Grid.ofRows
private theorem box27686_0_gram129_left_eq : splitChild? row27686Orientation.signs box27686_0_gram129_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram129_left := by decide +kernel

private def box27686_0_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram129_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram129_right : Option (Grid 12) := box27686_0_gram129_rightRows.map Grid.ofRows
private theorem box27686_0_gram129_right_eq : splitChild? row27686Orientation.signs box27686_0_gram129_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram129_right := by decide +kernel

private def box27686_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram129_left.bind (run row27686Orientation.signs 14 0x804184a7879384939871a0414031a9409740a073a471437173417031))).map Grid.toRows)
private def box27686_0_gram130_run0 : Option (Grid 12) := box27686_0_gram130_run0Rows.map Grid.ofRows
private theorem box27686_0_gram130_run0_eq : (box27686_0_gram129_left.bind (run row27686Orientation.signs 14 0x804184a7879384939871a0414031a9409740a073a471437173417031)) = box27686_0_gram130_run0 := by decide +kernel

private theorem box27686_0_gram130_run : box27686_0_gram129_left.bind (run row27686Orientation.signs 14 0x804184a7879384939871a0414031a9409740a073a471437173417031) = box27686_0_gram130_run0 :=
  box27686_0_gram130_run0_eq

private def box27686_0_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram130_run0 0 0 1 10 (180177260714721) false).map Grid.toRows)
private def box27686_0_gram130_left : Option (Grid 12) := box27686_0_gram130_leftRows.map Grid.ofRows
private theorem box27686_0_gram130_left_eq : splitChild? row27686Orientation.signs box27686_0_gram130_run0 0 0 1 10 (180177260714721) false = box27686_0_gram130_left := by decide +kernel

private def box27686_0_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram130_run0 0 0 1 10 (180177260714721) true).map Grid.toRows)
private def box27686_0_gram130_right : Option (Grid 12) := box27686_0_gram130_rightRows.map Grid.ofRows
private theorem box27686_0_gram130_right_eq : splitChild? row27686Orientation.signs box27686_0_gram130_run0 0 0 1 10 (180177260714721) true = box27686_0_gram130_right := by decide +kernel

private def box27686_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram130_left.bind (run row27686Orientation.signs 18 0x73a9a9b8ba81b198b19398739173a9409740b3989873984084a787a380a3a471a451a341))).map Grid.toRows)
private def box27686_0_gram131_run0 : Option (Grid 12) := box27686_0_gram131_run0Rows.map Grid.ofRows
private theorem box27686_0_gram131_run0_eq : (box27686_0_gram130_left.bind (run row27686Orientation.signs 18 0x73a9a9b8ba81b198b19398739173a9409740b3989873984084a787a380a3a471a451a341)) = box27686_0_gram131_run0 := by decide +kernel

private theorem box27686_0_gram131_run : box27686_0_gram130_left.bind (run row27686Orientation.signs 18 0x73a9a9b8ba81b198b19398739173a9409740b3989873984084a787a380a3a471a451a341) = box27686_0_gram131_run0 :=
  box27686_0_gram131_run0_eq

def box27686_0_gram131 : Tree 12 := .close 18 0x73a9a9b8ba81b198b19398739173a9409740b3989873984084a787a380a3a471a451a341
private theorem box27686_0_gram131_checked : box27686_0_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram131_run (by decide +kernel)

private def box27686_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram130_right.bind (run row27686Orientation.signs 32 0xb753b543b781b481b3a9b7a8b1a8b398b198b1949174735497a387a375a387938493a983a9739873ba8154715371a341984097409140b1949174705497a387a375a381a380a3a98354a1a451a351))).map Grid.toRows)
private def box27686_0_gram132_run0 : Option (Grid 12) := box27686_0_gram132_run0Rows.map Grid.ofRows
private theorem box27686_0_gram132_run0_eq : (box27686_0_gram130_right.bind (run row27686Orientation.signs 32 0xb753b543b781b481b3a9b7a8b1a8b398b198b1949174735497a387a375a387938493a983a9739873ba8154715371a341984097409140b1949174705497a387a375a381a380a3a98354a1a451a351)) = box27686_0_gram132_run0 := by decide +kernel

private def box27686_0_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram132_run0.bind (run row27686Orientation.signs 7 0xb753b543b781b481b3a9b7a8b1a8))).map Grid.toRows)
private def box27686_0_gram132_run32 : Option (Grid 12) := box27686_0_gram132_run32Rows.map Grid.ofRows
private theorem box27686_0_gram132_run32_eq : (box27686_0_gram132_run0.bind (run row27686Orientation.signs 7 0xb753b543b781b481b3a9b7a8b1a8)) = box27686_0_gram132_run32 := by decide +kernel

private theorem box27686_0_gram132_run : box27686_0_gram130_right.bind (run row27686Orientation.signs 39 0xb753b543b781b481b3a9b7a8b1a8b398b198b1949174735497a387a375a387938493a983a9739873ba8154715371a341984097409140b1949174705497a387a375a381a380a3a98354a1a451a351) = box27686_0_gram132_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb753b543b781b481b3a9b7a8b1a8b398b198b1949174735497a387a375a387938493a983a9739873ba8154715371a341984097409140b1949174705497a387a375a381a380a3a98354a1a451a351 box27686_0_gram132_run0_eq (box27686_0_gram132_run32_eq)

def box27686_0_gram132 : Tree 12 := .close 39 0xb753b543b781b481b3a9b7a8b1a8b398b198b1949174735497a387a375a387938493a983a9739873ba8154715371a341984097409140b1949174705497a387a375a381a380a3a98354a1a451a351
private theorem box27686_0_gram132_checked : box27686_0_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram130_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram132_run (by decide +kernel)

def box27686_0_gram130 : Tree 12 := .split 14 0x804184a7879384939871a0414031a9409740a073a471437173417031 1 10 (180177260714721) box27686_0_gram131 box27686_0_gram132
private theorem box27686_0_gram130_checked : box27686_0_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram130_run box27686_0_gram130_left_eq box27686_0_gram130_right_eq box27686_0_gram131_checked box27686_0_gram132_checked

private def box27686_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram129_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba81b1988793b193b398a9739873527391739840974080a38471a04140313270a94087a375a387938493a0739871a471a371437173417031))).map Grid.toRows)
private def box27686_0_gram133_run0 : Option (Grid 12) := box27686_0_gram133_run0Rows.map Grid.ofRows
private theorem box27686_0_gram133_run0_eq : (box27686_0_gram129_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba81b1988793b193b398a9739873527391739840974080a38471a04140313270a94087a375a387938493a0739871a471a371437173417031)) = box27686_0_gram133_run0 := by decide +kernel

private def box27686_0_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram133_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273))).map Grid.toRows)
private def box27686_0_gram133_run32 : Option (Grid 12) := box27686_0_gram133_run32Rows.map Grid.ofRows
private theorem box27686_0_gram133_run32_eq : (box27686_0_gram133_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273)) = box27686_0_gram133_run32 := by decide +kernel

private theorem box27686_0_gram133_run : box27686_0_gram129_right.bind (run row27686Orientation.signs 36 0x52b6b265b573b273b753b3a9a9b8b7a8ba81b1988793b193b398a9739873527391739840974080a38471a04140313270a94087a375a387938493a0739871a471a371437173417031) = box27686_0_gram133_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b573b273b753b3a9a9b8b7a8ba81b1988793b193b398a9739873527391739840974080a38471a04140313270a94087a375a387938493a0739871a471a371437173417031 box27686_0_gram133_run0_eq (box27686_0_gram133_run32_eq)

def box27686_0_gram133 : Tree 12 := .close 36 0x52b6b265b573b273b753b3a9a9b8b7a8ba81b1988793b193b398a9739873527391739840974080a38471a04140313270a94087a375a387938493a0739871a471a371437173417031
private theorem box27686_0_gram133_checked : box27686_0_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram129_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram133_run (by decide +kernel)

def box27686_0_gram129 : Tree 12 := .split 7 0x97409741a93187a3914343717031 1 7 (-132586579960204) box27686_0_gram130 box27686_0_gram133
private theorem box27686_0_gram129_checked : box27686_0_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram128_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram129_run box27686_0_gram129_left_eq box27686_0_gram129_right_eq box27686_0_gram130_checked box27686_0_gram133_checked

private def box27686_0_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram128_right.bind (run row27686Orientation.signs 9 0xa953954095415471a05187a375a350737031))).map Grid.toRows)
private def box27686_0_gram134_run0 : Option (Grid 12) := box27686_0_gram134_run0Rows.map Grid.ofRows
private theorem box27686_0_gram134_run0_eq : (box27686_0_gram128_right.bind (run row27686Orientation.signs 9 0xa953954095415471a05187a375a350737031)) = box27686_0_gram134_run0 := by decide +kernel

private theorem box27686_0_gram134_run : box27686_0_gram128_right.bind (run row27686Orientation.signs 9 0xa953954095415471a05187a375a350737031) = box27686_0_gram134_run0 :=
  box27686_0_gram134_run0_eq

private def box27686_0_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram134_run0 0 0 1 7 (-132586579960204) false).map Grid.toRows)
private def box27686_0_gram134_left : Option (Grid 12) := box27686_0_gram134_leftRows.map Grid.ofRows
private theorem box27686_0_gram134_left_eq : splitChild? row27686Orientation.signs box27686_0_gram134_run0 0 0 1 7 (-132586579960204) false = box27686_0_gram134_left := by decide +kernel

private def box27686_0_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram134_run0 0 0 1 7 (-132586579960204) true).map Grid.toRows)
private def box27686_0_gram134_right : Option (Grid 12) := box27686_0_gram134_rightRows.map Grid.ofRows
private theorem box27686_0_gram134_right_eq : splitChild? row27686Orientation.signs box27686_0_gram134_run0 0 0 1 7 (-132586579960204) true = box27686_0_gram134_right := by decide +kernel

private def box27686_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram134_left.bind (run row27686Orientation.signs 32 0x97b5b79575b397a3b793b783b5739573b753b3a9a9b895b8b7a885a7b3759873b573ba81b781b7a8b19887a375a3b193b375b783a973b573b7a8b3988793987385739173a351984097409073807384715371403184a7437587a375a387938493a3519870a94097408073a471547153714371974175317031))).map Grid.toRows)
private def box27686_0_gram135_run0 : Option (Grid 12) := box27686_0_gram135_run0Rows.map Grid.ofRows
private theorem box27686_0_gram135_run0_eq : (box27686_0_gram134_left.bind (run row27686Orientation.signs 32 0x97b5b79575b397a3b793b783b5739573b753b3a9a9b895b8b7a885a7b3759873b573ba81b781b7a8b19887a375a3b193b375b783a973b573b7a8b3988793987385739173a351984097409073807384715371403184a7437587a375a387938493a3519870a94097408073a471547153714371974175317031)) = box27686_0_gram135_run0 := by decide +kernel

private def box27686_0_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram135_run0.bind (run row27686Orientation.signs 28 0x97b5b79575b397a3b793b783b5739573b753b3a9a9b895b8b7a885a7b3759873b573ba81b781b7a8b19887a375a3b193b375b783a973b573))).map Grid.toRows)
private def box27686_0_gram135_run32 : Option (Grid 12) := box27686_0_gram135_run32Rows.map Grid.ofRows
private theorem box27686_0_gram135_run32_eq : (box27686_0_gram135_run0.bind (run row27686Orientation.signs 28 0x97b5b79575b397a3b793b783b5739573b753b3a9a9b895b8b7a885a7b3759873b573ba81b781b7a8b19887a375a3b193b375b783a973b573)) = box27686_0_gram135_run32 := by decide +kernel

private theorem box27686_0_gram135_run : box27686_0_gram134_left.bind (run row27686Orientation.signs 60 0x97b5b79575b397a3b793b783b5739573b753b3a9a9b895b8b7a885a7b3759873b573ba81b781b7a8b19887a375a3b193b375b783a973b573b7a8b3988793987385739173a351984097409073807384715371403184a7437587a375a387938493a3519870a94097408073a471547153714371974175317031) = box27686_0_gram135_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x97b5b79575b397a3b793b783b5739573b753b3a9a9b895b8b7a885a7b3759873b573ba81b781b7a8b19887a375a3b193b375b783a973b573b7a8b3988793987385739173a351984097409073807384715371403184a7437587a375a387938493a3519870a94097408073a471547153714371974175317031 box27686_0_gram135_run0_eq (box27686_0_gram135_run32_eq)

def box27686_0_gram135 : Tree 12 := .close 60 0x97b5b79575b397a3b793b783b5739573b753b3a9a9b895b8b7a885a7b3759873b573ba81b781b7a8b19887a375a3b193b375b783a973b573b7a8b3988793987385739173a351984097409073807384715371403184a7437587a375a387938493a3519870a94097408073a471547153714371974175317031
private theorem box27686_0_gram135_checked : box27686_0_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram134_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram135_run (by decide +kernel)

private def box27686_0_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram134_right.bind (run row27686Orientation.signs 10 0x879398714031a94097409143a471437197417031))).map Grid.toRows)
private def box27686_0_gram136_run0 : Option (Grid 12) := box27686_0_gram136_run0Rows.map Grid.ofRows
private theorem box27686_0_gram136_run0_eq : (box27686_0_gram134_right.bind (run row27686Orientation.signs 10 0x879398714031a94097409143a471437197417031)) = box27686_0_gram136_run0 := by decide +kernel

private theorem box27686_0_gram136_run : box27686_0_gram134_right.bind (run row27686Orientation.signs 10 0x879398714031a94097409143a471437197417031) = box27686_0_gram136_run0 :=
  box27686_0_gram136_run0_eq

private def box27686_0_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram136_run0 0 0 1 10 (180177260714721) false).map Grid.toRows)
private def box27686_0_gram136_left : Option (Grid 12) := box27686_0_gram136_leftRows.map Grid.ofRows
private theorem box27686_0_gram136_left_eq : splitChild? row27686Orientation.signs box27686_0_gram136_run0 0 0 1 10 (180177260714721) false = box27686_0_gram136_left := by decide +kernel

private def box27686_0_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram136_run0 0 0 1 10 (180177260714721) true).map Grid.toRows)
private def box27686_0_gram136_right : Option (Grid 12) := box27686_0_gram136_rightRows.map Grid.ofRows
private theorem box27686_0_gram136_right_eq : splitChild? row27686Orientation.signs box27686_0_gram136_run0 0 0 1 10 (180177260714721) true = box27686_0_gram136_right := by decide +kernel

private def box27686_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram136_left.bind (run row27686Orientation.signs 9 0x984080a384938471a341a04184a775a1a471))).map Grid.toRows)
private def box27686_0_gram137_run0 : Option (Grid 12) := box27686_0_gram137_run0Rows.map Grid.ofRows
private theorem box27686_0_gram137_run0_eq : (box27686_0_gram136_left.bind (run row27686Orientation.signs 9 0x984080a384938471a341a04184a775a1a471)) = box27686_0_gram137_run0 := by decide +kernel

private theorem box27686_0_gram137_run : box27686_0_gram136_left.bind (run row27686Orientation.signs 9 0x984080a384938471a341a04184a775a1a471) = box27686_0_gram137_run0 :=
  box27686_0_gram137_run0_eq

private def box27686_0_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram137_run0 0 0 3 7 (-2691797514579) false).map Grid.toRows)
private def box27686_0_gram137_left : Option (Grid 12) := box27686_0_gram137_leftRows.map Grid.ofRows
private theorem box27686_0_gram137_left_eq : splitChild? row27686Orientation.signs box27686_0_gram137_run0 0 0 3 7 (-2691797514579) false = box27686_0_gram137_left := by decide +kernel

private def box27686_0_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram137_run0 0 0 3 7 (-2691797514579) true).map Grid.toRows)
private def box27686_0_gram137_right : Option (Grid 12) := box27686_0_gram137_rightRows.map Grid.ofRows
private theorem box27686_0_gram137_right_eq : splitChild? row27686Orientation.signs box27686_0_gram137_run0 0 0 3 7 (-2691797514579) true = box27686_0_gram137_right := by decide +kernel

private def box27686_0_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram137_left.bind (run row27686Orientation.signs 28 0xb793b753b3a9a9b8b7a8b375b783a973ba81b198b375b193b783b5739173b7a8b39887a38793b7839873a341974087a375a3879343717031))).map Grid.toRows)
private def box27686_0_gram138_run0 : Option (Grid 12) := box27686_0_gram138_run0Rows.map Grid.ofRows
private theorem box27686_0_gram138_run0_eq : (box27686_0_gram137_left.bind (run row27686Orientation.signs 28 0xb793b753b3a9a9b8b7a8b375b783a973ba81b198b375b193b783b5739173b7a8b39887a38793b7839873a341974087a375a3879343717031)) = box27686_0_gram138_run0 := by decide +kernel

private theorem box27686_0_gram138_run : box27686_0_gram137_left.bind (run row27686Orientation.signs 28 0xb793b753b3a9a9b8b7a8b375b783a973ba81b198b375b193b783b5739173b7a8b39887a38793b7839873a341974087a375a3879343717031) = box27686_0_gram138_run0 :=
  box27686_0_gram138_run0_eq

def box27686_0_gram138 : Tree 12 := .close 28 0xb793b753b3a9a9b8b7a8b375b783a973ba81b198b375b193b783b5739173b7a8b39887a38793b7839873a341974087a375a3879343717031
private theorem box27686_0_gram138_checked : box27686_0_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram137_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram138_run (by decide +kernel)

private def box27686_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram137_right.bind (run row27686Orientation.signs 24 0xa152a25152b6b265b573b273a273b7a8ba81b198b193b375b783b7a8b398879398735273917321733270974087a37031))).map Grid.toRows)
private def box27686_0_gram139_run0 : Option (Grid 12) := box27686_0_gram139_run0Rows.map Grid.ofRows
private theorem box27686_0_gram139_run0_eq : (box27686_0_gram137_right.bind (run row27686Orientation.signs 24 0xa152a25152b6b265b573b273a273b7a8ba81b198b193b375b783b7a8b398879398735273917321733270974087a37031)) = box27686_0_gram139_run0 := by decide +kernel

private theorem box27686_0_gram139_run : box27686_0_gram137_right.bind (run row27686Orientation.signs 24 0xa152a25152b6b265b573b273a273b7a8ba81b198b193b375b783b7a8b398879398735273917321733270974087a37031) = box27686_0_gram139_run0 :=
  box27686_0_gram139_run0_eq

def box27686_0_gram139 : Tree 12 := .close 24 0xa152a25152b6b265b573b273a273b7a8ba81b198b193b375b783b7a8b398879398735273917321733270974087a37031
private theorem box27686_0_gram139_checked : box27686_0_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram137_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram139_run (by decide +kernel)

def box27686_0_gram137 : Tree 12 := .split 9 0x984080a384938471a341a04184a775a1a471 3 7 (-2691797514579) box27686_0_gram138 box27686_0_gram139
private theorem box27686_0_gram137_checked : box27686_0_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram136_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram137_run box27686_0_gram137_left_eq box27686_0_gram137_right_eq box27686_0_gram138_checked box27686_0_gram139_checked

private def box27686_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram136_right.bind (run row27686Orientation.signs 32 0x43b9b475b3754375b7a375a3b793b573ba81b7815471a351b7a8b398b198b375b193b7839873b573537187419740b375b794917497a387a375a381a390a38493ba83a983b7838471a35187414031b39843758493987387a154715371974098a397a387a375a381a390a3a983a973a351a051a031))).map Grid.toRows)
private def box27686_0_gram140_run0 : Option (Grid 12) := box27686_0_gram140_run0Rows.map Grid.ofRows
private theorem box27686_0_gram140_run0_eq : (box27686_0_gram136_right.bind (run row27686Orientation.signs 32 0x43b9b475b3754375b7a375a3b793b573ba81b7815471a351b7a8b398b198b375b193b7839873b573537187419740b375b794917497a387a375a381a390a38493ba83a983b7838471a35187414031b39843758493987387a154715371974098a397a387a375a381a390a3a983a973a351a051a031)) = box27686_0_gram140_run0 := by decide +kernel

private def box27686_0_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram140_run0.bind (run row27686Orientation.signs 26 0x43b9b475b3754375b7a375a3b793b573ba81b7815471a351b7a8b398b198b375b193b7839873b573537187419740b375b7949174))).map Grid.toRows)
private def box27686_0_gram140_run32 : Option (Grid 12) := box27686_0_gram140_run32Rows.map Grid.ofRows
private theorem box27686_0_gram140_run32_eq : (box27686_0_gram140_run0.bind (run row27686Orientation.signs 26 0x43b9b475b3754375b7a375a3b793b573ba81b7815471a351b7a8b398b198b375b193b7839873b573537187419740b375b7949174)) = box27686_0_gram140_run32 := by decide +kernel

private theorem box27686_0_gram140_run : box27686_0_gram136_right.bind (run row27686Orientation.signs 58 0x43b9b475b3754375b7a375a3b793b573ba81b7815471a351b7a8b398b198b375b193b7839873b573537187419740b375b794917497a387a375a381a390a38493ba83a983b7838471a35187414031b39843758493987387a154715371974098a397a387a375a381a390a3a983a973a351a051a031) = box27686_0_gram140_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x43b9b475b3754375b7a375a3b793b573ba81b7815471a351b7a8b398b198b375b193b7839873b573537187419740b375b794917497a387a375a381a390a38493ba83a983b7838471a35187414031b39843758493987387a154715371974098a397a387a375a381a390a3a983a973a351a051a031 box27686_0_gram140_run0_eq (box27686_0_gram140_run32_eq)

def box27686_0_gram140 : Tree 12 := .close 58 0x43b9b475b3754375b7a375a3b793b573ba81b7815471a351b7a8b398b198b375b193b7839873b573537187419740b375b794917497a387a375a381a390a38493ba83a983b7838471a35187414031b39843758493987387a154715371974098a397a387a375a381a390a3a983a973a351a051a031
private theorem box27686_0_gram140_checked : box27686_0_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram136_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram140_run (by decide +kernel)

def box27686_0_gram136 : Tree 12 := .split 10 0x879398714031a94097409143a471437197417031 1 10 (180177260714721) box27686_0_gram137 box27686_0_gram140
private theorem box27686_0_gram136_checked : box27686_0_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram136_run box27686_0_gram136_left_eq box27686_0_gram136_right_eq box27686_0_gram137_checked box27686_0_gram140_checked

def box27686_0_gram134 : Tree 12 := .split 9 0xa953954095415471a05187a375a350737031 1 7 (-132586579960204) box27686_0_gram135 box27686_0_gram136
private theorem box27686_0_gram134_checked : box27686_0_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram134_run box27686_0_gram134_left_eq box27686_0_gram134_right_eq box27686_0_gram135_checked box27686_0_gram136_checked

def box27686_0_gram128 : Tree 12 := .split 6 0x437575a154a1a471a451a351 3 7 (-14848526844376) box27686_0_gram129 box27686_0_gram134
private theorem box27686_0_gram128_checked : box27686_0_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram100_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram128_run box27686_0_gram128_left_eq box27686_0_gram128_right_eq box27686_0_gram129_checked box27686_0_gram134_checked

def box27686_0_gram100 : Tree 12 := .split 0 0x0 1 10 (156381920337462) box27686_0_gram101 box27686_0_gram128
theorem box27686_0_gram100_checked : box27686_0_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram82_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram100_run box27686_0_gram100_left_eq box27686_0_gram100_right_eq box27686_0_gram101_checked box27686_0_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
