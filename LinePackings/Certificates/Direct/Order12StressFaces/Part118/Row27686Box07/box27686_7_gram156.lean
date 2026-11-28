module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram110_right.bind (run row27686Orientation.signs 2 0x75a3a351))).map Grid.toRows)
private def box27686_7_gram156_run0 : Option (Grid 12) := box27686_7_gram156_run0Rows.map Grid.ofRows
private theorem box27686_7_gram156_run0_eq : (box27686_7_gram110_right.bind (run row27686Orientation.signs 2 0x75a3a351)) = box27686_7_gram156_run0 := by decide +kernel

private theorem box27686_7_gram156_run : box27686_7_gram110_right.bind (run row27686Orientation.signs 2 0x75a3a351) = box27686_7_gram156_run0 :=
  box27686_7_gram156_run0_eq

private def box27686_7_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram156_run0 0 0 1 7 (-158290810099674) false).map Grid.toRows)
private def box27686_7_gram156_left : Option (Grid 12) := box27686_7_gram156_leftRows.map Grid.ofRows
private theorem box27686_7_gram156_left_eq : splitChild? row27686Orientation.signs box27686_7_gram156_run0 0 0 1 7 (-158290810099674) false = box27686_7_gram156_left := by decide +kernel

private def box27686_7_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram156_run0 0 0 1 7 (-158290810099674) true).map Grid.toRows)
private def box27686_7_gram156_right : Option (Grid 12) := box27686_7_gram156_rightRows.map Grid.ofRows
private theorem box27686_7_gram156_right_eq : splitChild? row27686Orientation.signs box27686_7_gram156_run0 0 0 1 7 (-158290810099674) true = box27686_7_gram156_right := by decide +kernel

private def box27686_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram156_left.bind (run row27686Orientation.signs 13 0x7041403198709740437580a35471a05187a35073735170417531))).map Grid.toRows)
private def box27686_7_gram157_run0 : Option (Grid 12) := box27686_7_gram157_run0Rows.map Grid.ofRows
private theorem box27686_7_gram157_run0_eq : (box27686_7_gram156_left.bind (run row27686Orientation.signs 13 0x7041403198709740437580a35471a05187a35073735170417531)) = box27686_7_gram157_run0 := by decide +kernel

private theorem box27686_7_gram157_run : box27686_7_gram156_left.bind (run row27686Orientation.signs 13 0x7041403198709740437580a35471a05187a35073735170417531) = box27686_7_gram157_run0 :=
  box27686_7_gram157_run0_eq

private def box27686_7_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram157_run0 0 0 1 10 (181778218432959) false).map Grid.toRows)
private def box27686_7_gram157_left : Option (Grid 12) := box27686_7_gram157_leftRows.map Grid.ofRows
private theorem box27686_7_gram157_left_eq : splitChild? row27686Orientation.signs box27686_7_gram157_run0 0 0 1 10 (181778218432959) false = box27686_7_gram157_left := by decide +kernel

private def box27686_7_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram157_run0 0 0 1 10 (181778218432959) true).map Grid.toRows)
private def box27686_7_gram157_right : Option (Grid 12) := box27686_7_gram157_rightRows.map Grid.ofRows
private theorem box27686_7_gram157_right_eq : splitChild? row27686Orientation.signs box27686_7_gram157_run0 0 0 1 10 (181778218432959) true = box27686_7_gram157_right := by decide +kernel

private def box27686_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram157_left.bind (run row27686Orientation.signs 15 0x7351984084a780a787a375a380a3879384939073a341a041a470a451a051))).map Grid.toRows)
private def box27686_7_gram158_run0 : Option (Grid 12) := box27686_7_gram158_run0Rows.map Grid.ofRows
private theorem box27686_7_gram158_run0_eq : (box27686_7_gram157_left.bind (run row27686Orientation.signs 15 0x7351984084a780a787a375a380a3879384939073a341a041a470a451a051)) = box27686_7_gram158_run0 := by decide +kernel

private theorem box27686_7_gram158_run : box27686_7_gram157_left.bind (run row27686Orientation.signs 15 0x7351984084a780a787a375a380a3879384939073a341a041a470a451a051) = box27686_7_gram158_run0 :=
  box27686_7_gram158_run0_eq

private def box27686_7_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram158_run0 0 0 1 7 (-178498880938387) false).map Grid.toRows)
private def box27686_7_gram158_left : Option (Grid 12) := box27686_7_gram158_leftRows.map Grid.ofRows
private theorem box27686_7_gram158_left_eq : splitChild? row27686Orientation.signs box27686_7_gram158_run0 0 0 1 7 (-178498880938387) false = box27686_7_gram158_left := by decide +kernel

private def box27686_7_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram158_run0 0 0 1 7 (-178498880938387) true).map Grid.toRows)
private def box27686_7_gram158_right : Option (Grid 12) := box27686_7_gram158_rightRows.map Grid.ofRows
private theorem box27686_7_gram158_right_eq : splitChild? row27686Orientation.signs box27686_7_gram158_run0 0 0 1 7 (-178498880938387) true = box27686_7_gram158_right := by decide +kernel

private def box27686_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram158_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_7_gram159_run0 : Option (Grid 12) := box27686_7_gram159_run0Rows.map Grid.ofRows
private theorem box27686_7_gram159_run0_eq : (box27686_7_gram158_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_7_gram159_run0 := by decide +kernel

private theorem box27686_7_gram159_run : box27686_7_gram158_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_7_gram159_run0 :=
  box27686_7_gram159_run0_eq

def box27686_7_gram159 : Tree 12 := .close 1 0x3071
private theorem box27686_7_gram159_checked : box27686_7_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram158_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram159_run (by decide +kernel)

private def box27686_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram158_right.bind (run row27686Orientation.signs 32 0xa17575b3b7a3b793ba73b573b3a9b7a8b375ba83b783b573a9709740b3a9b7a8b39887a375a3a983b78398739073a3517031b39887a38793987353717351a940974087a375a3a9839073a351a041a47153717031))).map Grid.toRows)
private def box27686_7_gram160_run0 : Option (Grid 12) := box27686_7_gram160_run0Rows.map Grid.ofRows
private theorem box27686_7_gram160_run0_eq : (box27686_7_gram158_right.bind (run row27686Orientation.signs 32 0xa17575b3b7a3b793ba73b573b3a9b7a8b375ba83b783b573a9709740b3a9b7a8b39887a375a3a983b78398739073a3517031b39887a38793987353717351a940974087a375a3a9839073a351a041a47153717031)) = box27686_7_gram160_run0 := by decide +kernel

private def box27686_7_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram160_run0.bind (run row27686Orientation.signs 10 0xa17575b3b7a3b793ba73b573b3a9b7a8b375ba83))).map Grid.toRows)
private def box27686_7_gram160_run32 : Option (Grid 12) := box27686_7_gram160_run32Rows.map Grid.ofRows
private theorem box27686_7_gram160_run32_eq : (box27686_7_gram160_run0.bind (run row27686Orientation.signs 10 0xa17575b3b7a3b793ba73b573b3a9b7a8b375ba83)) = box27686_7_gram160_run32 := by decide +kernel

private theorem box27686_7_gram160_run : box27686_7_gram158_right.bind (run row27686Orientation.signs 42 0xa17575b3b7a3b793ba73b573b3a9b7a8b375ba83b783b573a9709740b3a9b7a8b39887a375a3a983b78398739073a3517031b39887a38793987353717351a940974087a375a3a9839073a351a041a47153717031) = box27686_7_gram160_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa17575b3b7a3b793ba73b573b3a9b7a8b375ba83b783b573a9709740b3a9b7a8b39887a375a3a983b78398739073a3517031b39887a38793987353717351a940974087a375a3a9839073a351a041a47153717031 box27686_7_gram160_run0_eq (box27686_7_gram160_run32_eq)

def box27686_7_gram160 : Tree 12 := .close 42 0xa17575b3b7a3b793ba73b573b3a9b7a8b375ba83b783b573a9709740b3a9b7a8b39887a375a3a983b78398739073a3517031b39887a38793987353717351a940974087a375a3a9839073a351a041a47153717031
private theorem box27686_7_gram160_checked : box27686_7_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram158_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram160_run (by decide +kernel)

def box27686_7_gram158 : Tree 12 := .split 15 0x7351984084a780a787a375a380a3879384939073a341a041a470a451a051 1 7 (-178498880938387) box27686_7_gram159 box27686_7_gram160
private theorem box27686_7_gram158_checked : box27686_7_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram157_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram158_run box27686_7_gram158_left_eq box27686_7_gram158_right_eq box27686_7_gram159_checked box27686_7_gram160_checked

private def box27686_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram157_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_7_gram161_run0 : Option (Grid 12) := box27686_7_gram161_run0Rows.map Grid.ofRows
private theorem box27686_7_gram161_run0_eq : (box27686_7_gram157_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_7_gram161_run0 := by decide +kernel

private theorem box27686_7_gram161_run : box27686_7_gram157_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_7_gram161_run0 :=
  box27686_7_gram161_run0_eq

def box27686_7_gram161 : Tree 12 := .close 1 0xa031
private theorem box27686_7_gram161_checked : box27686_7_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram161_run (by decide +kernel)

def box27686_7_gram157 : Tree 12 := .split 13 0x7041403198709740437580a35471a05187a35073735170417531 1 10 (181778218432959) box27686_7_gram158 box27686_7_gram161
private theorem box27686_7_gram157_checked : box27686_7_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram156_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram157_run box27686_7_gram157_left_eq box27686_7_gram157_right_eq box27686_7_gram158_checked box27686_7_gram161_checked

private def box27686_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram156_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_7_gram162_run0 : Option (Grid 12) := box27686_7_gram162_run0Rows.map Grid.ofRows
private theorem box27686_7_gram162_run0_eq : (box27686_7_gram156_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_7_gram162_run0 := by decide +kernel

private theorem box27686_7_gram162_run : box27686_7_gram156_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_7_gram162_run0 :=
  box27686_7_gram162_run0_eq

private def box27686_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram162_run0 0 0 3 7 (-11866337580396) false).map Grid.toRows)
private def box27686_7_gram162_left : Option (Grid 12) := box27686_7_gram162_leftRows.map Grid.ofRows
private theorem box27686_7_gram162_left_eq : splitChild? row27686Orientation.signs box27686_7_gram162_run0 0 0 3 7 (-11866337580396) false = box27686_7_gram162_left := by decide +kernel

private def box27686_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram162_run0 0 0 3 7 (-11866337580396) true).map Grid.toRows)
private def box27686_7_gram162_right : Option (Grid 12) := box27686_7_gram162_rightRows.map Grid.ofRows
private theorem box27686_7_gram162_right_eq : splitChild? row27686Orientation.signs box27686_7_gram162_run0 0 0 3 7 (-11866337580396) true = box27686_7_gram162_right := by decide +kernel

private theorem box27686_7_gram163_run : box27686_7_gram162_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram162_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram162_left

private def box27686_7_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram162_left 0 0 1 10 (181778218432959) false).map Grid.toRows)
private def box27686_7_gram163_left : Option (Grid 12) := box27686_7_gram163_leftRows.map Grid.ofRows
private theorem box27686_7_gram163_left_eq : splitChild? row27686Orientation.signs box27686_7_gram162_left 0 0 1 10 (181778218432959) false = box27686_7_gram163_left := by decide +kernel

private def box27686_7_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram162_left 0 0 1 10 (181778218432959) true).map Grid.toRows)
private def box27686_7_gram163_right : Option (Grid 12) := box27686_7_gram163_rightRows.map Grid.ofRows
private theorem box27686_7_gram163_right_eq : splitChild? row27686Orientation.signs box27686_7_gram162_left 0 0 1 10 (181778218432959) true = box27686_7_gram163_right := by decide +kernel

private def box27686_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram163_left.bind (run row27686Orientation.signs 8 0x87a380a3a051a0415041a471a451a931))).map Grid.toRows)
private def box27686_7_gram164_run0 : Option (Grid 12) := box27686_7_gram164_run0Rows.map Grid.ofRows
private theorem box27686_7_gram164_run0_eq : (box27686_7_gram163_left.bind (run row27686Orientation.signs 8 0x87a380a3a051a0415041a471a451a931)) = box27686_7_gram164_run0 := by decide +kernel

private theorem box27686_7_gram164_run : box27686_7_gram163_left.bind (run row27686Orientation.signs 8 0x87a380a3a051a0415041a471a451a931) = box27686_7_gram164_run0 :=
  box27686_7_gram164_run0_eq

private def box27686_7_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram164_run0 0 0 1 7 (-134803401766389) false).map Grid.toRows)
private def box27686_7_gram164_left : Option (Grid 12) := box27686_7_gram164_leftRows.map Grid.ofRows
private theorem box27686_7_gram164_left_eq : splitChild? row27686Orientation.signs box27686_7_gram164_run0 0 0 1 7 (-134803401766389) false = box27686_7_gram164_left := by decide +kernel

private def box27686_7_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram164_run0 0 0 1 7 (-134803401766389) true).map Grid.toRows)
private def box27686_7_gram164_right : Option (Grid 12) := box27686_7_gram164_rightRows.map Grid.ofRows
private theorem box27686_7_gram164_right_eq : splitChild? row27686Orientation.signs box27686_7_gram164_run0 0 0 1 7 (-134803401766389) true = box27686_7_gram164_right := by decide +kernel

private def box27686_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram164_left.bind (run row27686Orientation.signs 17 0xb3989873a9409840974084a780a387938493a041403198709740a471437197417031))).map Grid.toRows)
private def box27686_7_gram165_run0 : Option (Grid 12) := box27686_7_gram165_run0Rows.map Grid.ofRows
private theorem box27686_7_gram165_run0_eq : (box27686_7_gram164_left.bind (run row27686Orientation.signs 17 0xb3989873a9409840974084a780a387938493a041403198709740a471437197417031)) = box27686_7_gram165_run0 := by decide +kernel

private theorem box27686_7_gram165_run : box27686_7_gram164_left.bind (run row27686Orientation.signs 17 0xb3989873a9409840974084a780a387938493a041403198709740a471437197417031) = box27686_7_gram165_run0 :=
  box27686_7_gram165_run0_eq

private def box27686_7_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram165_run0 0 0 3 7 (-23929224488543) false).map Grid.toRows)
private def box27686_7_gram165_left : Option (Grid 12) := box27686_7_gram165_leftRows.map Grid.ofRows
private theorem box27686_7_gram165_left_eq : splitChild? row27686Orientation.signs box27686_7_gram165_run0 0 0 3 7 (-23929224488543) false = box27686_7_gram165_left := by decide +kernel

private def box27686_7_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram165_run0 0 0 3 7 (-23929224488543) true).map Grid.toRows)
private def box27686_7_gram165_right : Option (Grid 12) := box27686_7_gram165_rightRows.map Grid.ofRows
private theorem box27686_7_gram165_right_eq : splitChild? row27686Orientation.signs box27686_7_gram165_run0 0 0 3 7 (-23929224488543) true = box27686_7_gram165_right := by decide +kernel

private def box27686_7_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram165_left.bind (run row27686Orientation.signs 16 0xa9b8ba98a983a9739873ba819740b198a38787a38793b1939873917390737031))).map Grid.toRows)
private def box27686_7_gram166_run0 : Option (Grid 12) := box27686_7_gram166_run0Rows.map Grid.ofRows
private theorem box27686_7_gram166_run0_eq : (box27686_7_gram165_left.bind (run row27686Orientation.signs 16 0xa9b8ba98a983a9739873ba819740b198a38787a38793b1939873917390737031)) = box27686_7_gram166_run0 := by decide +kernel

private theorem box27686_7_gram166_run : box27686_7_gram165_left.bind (run row27686Orientation.signs 16 0xa9b8ba98a983a9739873ba819740b198a38787a38793b1939873917390737031) = box27686_7_gram166_run0 :=
  box27686_7_gram166_run0_eq

def box27686_7_gram166 : Tree 12 := .close 16 0xa9b8ba98a983a9739873ba819740b198a38787a38793b1939873917390737031
private theorem box27686_7_gram166_checked : box27686_7_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram165_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram166_run (by decide +kernel)

private def box27686_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram165_right.bind (run row27686Orientation.signs 9 0x73a9a9b89873ba81b19887a3b19398739173))).map Grid.toRows)
private def box27686_7_gram167_run0 : Option (Grid 12) := box27686_7_gram167_run0Rows.map Grid.ofRows
private theorem box27686_7_gram167_run0_eq : (box27686_7_gram165_right.bind (run row27686Orientation.signs 9 0x73a9a9b89873ba81b19887a3b19398739173)) = box27686_7_gram167_run0 := by decide +kernel

private theorem box27686_7_gram167_run : box27686_7_gram165_right.bind (run row27686Orientation.signs 9 0x73a9a9b89873ba81b19887a3b19398739173) = box27686_7_gram167_run0 :=
  box27686_7_gram167_run0_eq

def box27686_7_gram167 : Tree 12 := .close 9 0x73a9a9b89873ba81b19887a3b19398739173
private theorem box27686_7_gram167_checked : box27686_7_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram165_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram167_run (by decide +kernel)

def box27686_7_gram165 : Tree 12 := .split 17 0xb3989873a9409840974084a780a387938493a041403198709740a471437197417031 3 7 (-23929224488543) box27686_7_gram166 box27686_7_gram167
private theorem box27686_7_gram165_checked : box27686_7_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram165_run box27686_7_gram165_left_eq box27686_7_gram165_right_eq box27686_7_gram166_checked box27686_7_gram167_checked

private def box27686_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram164_right.bind (run row27686Orientation.signs 19 0x97409840847187a380a3879384939871a341a0414031a9409740914375a1a471437197417031))).map Grid.toRows)
private def box27686_7_gram168_run0 : Option (Grid 12) := box27686_7_gram168_run0Rows.map Grid.ofRows
private theorem box27686_7_gram168_run0_eq : (box27686_7_gram164_right.bind (run row27686Orientation.signs 19 0x97409840847187a380a3879384939871a341a0414031a9409740914375a1a471437197417031)) = box27686_7_gram168_run0 := by decide +kernel

private theorem box27686_7_gram168_run : box27686_7_gram164_right.bind (run row27686Orientation.signs 19 0x97409840847187a380a3879384939871a341a0414031a9409740914375a1a471437197417031) = box27686_7_gram168_run0 :=
  box27686_7_gram168_run0_eq

private def box27686_7_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram168_run0 0 0 3 7 (-23929224488543) false).map Grid.toRows)
private def box27686_7_gram168_left : Option (Grid 12) := box27686_7_gram168_leftRows.map Grid.ofRows
private theorem box27686_7_gram168_left_eq : splitChild? row27686Orientation.signs box27686_7_gram168_run0 0 0 3 7 (-23929224488543) false = box27686_7_gram168_left := by decide +kernel

private def box27686_7_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram168_run0 0 0 3 7 (-23929224488543) true).map Grid.toRows)
private def box27686_7_gram168_right : Option (Grid 12) := box27686_7_gram168_rightRows.map Grid.ofRows
private theorem box27686_7_gram168_right_eq : splitChild? row27686Orientation.signs box27686_7_gram168_run0 0 0 3 7 (-23929224488543) true = box27686_7_gram168_right := by decide +kernel

private def box27686_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram168_left.bind (run row27686Orientation.signs 24 0xb753b3a9a9b8b7a8b375b793b573ba81b198b375b794b193b7839783b39887a375a38793a973987397439143a3714371))).map Grid.toRows)
private def box27686_7_gram169_run0 : Option (Grid 12) := box27686_7_gram169_run0Rows.map Grid.ofRows
private theorem box27686_7_gram169_run0_eq : (box27686_7_gram168_left.bind (run row27686Orientation.signs 24 0xb753b3a9a9b8b7a8b375b793b573ba81b198b375b794b193b7839783b39887a375a38793a973987397439143a3714371)) = box27686_7_gram169_run0 := by decide +kernel

private theorem box27686_7_gram169_run : box27686_7_gram168_left.bind (run row27686Orientation.signs 24 0xb753b3a9a9b8b7a8b375b793b573ba81b198b375b794b193b7839783b39887a375a38793a973987397439143a3714371) = box27686_7_gram169_run0 :=
  box27686_7_gram169_run0_eq

def box27686_7_gram169 : Tree 12 := .close 24 0xb753b3a9a9b8b7a8b375b793b573ba81b198b375b794b193b7839783b39887a375a38793a973987397439143a3714371
private theorem box27686_7_gram169_checked : box27686_7_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram168_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram169_run (by decide +kernel)

private def box27686_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram168_right.bind (run row27686Orientation.signs 23 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781b1988793b193a9739873527391739740b7a8b398987370313270))).map Grid.toRows)
private def box27686_7_gram170_run0 : Option (Grid 12) := box27686_7_gram170_run0Rows.map Grid.ofRows
private theorem box27686_7_gram170_run0_eq : (box27686_7_gram168_right.bind (run row27686Orientation.signs 23 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781b1988793b193a9739873527391739740b7a8b398987370313270)) = box27686_7_gram170_run0 := by decide +kernel

private theorem box27686_7_gram170_run : box27686_7_gram168_right.bind (run row27686Orientation.signs 23 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781b1988793b193a9739873527391739740b7a8b398987370313270) = box27686_7_gram170_run0 :=
  box27686_7_gram170_run0_eq

def box27686_7_gram170 : Tree 12 := .close 23 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781b1988793b193a9739873527391739740b7a8b398987370313270
private theorem box27686_7_gram170_checked : box27686_7_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram168_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram170_run (by decide +kernel)

def box27686_7_gram168 : Tree 12 := .split 19 0x97409840847187a380a3879384939871a341a0414031a9409740914375a1a471437197417031 3 7 (-23929224488543) box27686_7_gram169 box27686_7_gram170
private theorem box27686_7_gram168_checked : box27686_7_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram168_run box27686_7_gram168_left_eq box27686_7_gram168_right_eq box27686_7_gram169_checked box27686_7_gram170_checked

def box27686_7_gram164 : Tree 12 := .split 8 0x87a380a3a051a0415041a471a451a931 1 7 (-134803401766389) box27686_7_gram165 box27686_7_gram168
private theorem box27686_7_gram164_checked : box27686_7_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram164_run box27686_7_gram164_left_eq box27686_7_gram164_right_eq box27686_7_gram165_checked box27686_7_gram168_checked

private def box27686_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram163_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_7_gram171_run0 : Option (Grid 12) := box27686_7_gram171_run0Rows.map Grid.ofRows
private theorem box27686_7_gram171_run0_eq : (box27686_7_gram163_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_7_gram171_run0 := by decide +kernel

private theorem box27686_7_gram171_run : box27686_7_gram163_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_7_gram171_run0 :=
  box27686_7_gram171_run0_eq

def box27686_7_gram171 : Tree 12 := .close 1 0xa031
private theorem box27686_7_gram171_checked : box27686_7_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram163_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram171_run (by decide +kernel)

def box27686_7_gram163 : Tree 12 := .split 0 0x0 1 10 (181778218432959) box27686_7_gram164 box27686_7_gram171
private theorem box27686_7_gram163_checked : box27686_7_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram162_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram163_run box27686_7_gram163_left_eq box27686_7_gram163_right_eq box27686_7_gram164_checked box27686_7_gram171_checked

private def box27686_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram162_right.bind (run row27686Orientation.signs 2 0x95417031))).map Grid.toRows)
private def box27686_7_gram172_run0 : Option (Grid 12) := box27686_7_gram172_run0Rows.map Grid.ofRows
private theorem box27686_7_gram172_run0_eq : (box27686_7_gram162_right.bind (run row27686Orientation.signs 2 0x95417031)) = box27686_7_gram172_run0 := by decide +kernel

private theorem box27686_7_gram172_run : box27686_7_gram162_right.bind (run row27686Orientation.signs 2 0x95417031) = box27686_7_gram172_run0 :=
  box27686_7_gram172_run0_eq

private def box27686_7_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram172_run0 0 0 1 10 (181778218432959) false).map Grid.toRows)
private def box27686_7_gram172_left : Option (Grid 12) := box27686_7_gram172_leftRows.map Grid.ofRows
private theorem box27686_7_gram172_left_eq : splitChild? row27686Orientation.signs box27686_7_gram172_run0 0 0 1 10 (181778218432959) false = box27686_7_gram172_left := by decide +kernel

private def box27686_7_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram172_run0 0 0 1 10 (181778218432959) true).map Grid.toRows)
private def box27686_7_gram172_right : Option (Grid 12) := box27686_7_gram172_rightRows.map Grid.ofRows
private theorem box27686_7_gram172_right_eq : splitChild? row27686Orientation.signs box27686_7_gram172_run0 0 0 1 10 (181778218432959) true = box27686_7_gram172_right := by decide +kernel

private def box27686_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram172_left.bind (run row27686Orientation.signs 6 0xa05187a375a35073a341a451))).map Grid.toRows)
private def box27686_7_gram173_run0 : Option (Grid 12) := box27686_7_gram173_run0Rows.map Grid.ofRows
private theorem box27686_7_gram173_run0_eq : (box27686_7_gram172_left.bind (run row27686Orientation.signs 6 0xa05187a375a35073a341a451)) = box27686_7_gram173_run0 := by decide +kernel

private theorem box27686_7_gram173_run : box27686_7_gram172_left.bind (run row27686Orientation.signs 6 0xa05187a375a35073a341a451) = box27686_7_gram173_run0 :=
  box27686_7_gram173_run0_eq

private def box27686_7_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram173_run0 0 0 1 7 (-134803401766389) false).map Grid.toRows)
private def box27686_7_gram173_left : Option (Grid 12) := box27686_7_gram173_leftRows.map Grid.ofRows
private theorem box27686_7_gram173_left_eq : splitChild? row27686Orientation.signs box27686_7_gram173_run0 0 0 1 7 (-134803401766389) false = box27686_7_gram173_left := by decide +kernel

private def box27686_7_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram173_run0 0 0 1 7 (-134803401766389) true).map Grid.toRows)
private def box27686_7_gram173_right : Option (Grid 12) := box27686_7_gram173_rightRows.map Grid.ofRows
private theorem box27686_7_gram173_right_eq : splitChild? row27686Orientation.signs box27686_7_gram173_run0 0 0 1 7 (-134803401766389) true = box27686_7_gram173_right := by decide +kernel

private def box27686_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram173_left.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b375437570548793b193b7839873b573957385739073507354715371a0414031a9409740b39891a5b3754375705487a375a38793b7839873b5739573a3519740b7a8b3988793b783987353714031a9409840974084a74375705487a375a387938493a97391739073a351a041403198709740437580735073a47154715371974175317031))).map Grid.toRows)
private def box27686_7_gram174_run0 : Option (Grid 12) := box27686_7_gram174_run0Rows.map Grid.ofRows
private theorem box27686_7_gram174_run0_eq : (box27686_7_gram173_left.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b375437570548793b193b7839873b573957385739073507354715371a0414031a9409740b39891a5b3754375705487a375a38793b7839873b5739573a3519740b7a8b3988793b783987353714031a9409840974084a74375705487a375a387938493a97391739073a351a041403198709740437580735073a47154715371974175317031)) = box27686_7_gram174_run0 := by decide +kernel

private def box27686_7_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram174_run0.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b375437570548793b193b7839873b573957385739073507354715371a0414031a9409740b39891a5b3754375705487a375a38793b7839873b5739573a3519740b7a8b398))).map Grid.toRows)
private def box27686_7_gram174_run32 : Option (Grid 12) := box27686_7_gram174_run32Rows.map Grid.ofRows
private theorem box27686_7_gram174_run32_eq : (box27686_7_gram174_run0.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b375437570548793b193b7839873b573957385739073507354715371a0414031a9409740b39891a5b3754375705487a375a38793b7839873b5739573a3519740b7a8b398)) = box27686_7_gram174_run32 := by decide +kernel

private def box27686_7_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram174_run32.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b3754375))).map Grid.toRows)
private def box27686_7_gram174_run64 : Option (Grid 12) := box27686_7_gram174_run64Rows.map Grid.ofRows
private theorem box27686_7_gram174_run64_eq : (box27686_7_gram174_run32.bind (run row27686Orientation.signs 32 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b3754375)) = box27686_7_gram174_run64 := by decide +kernel

private def box27686_7_gram174_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram174_run64.bind (run row27686Orientation.signs 19 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073))).map Grid.toRows)
private def box27686_7_gram174_run96 : Option (Grid 12) := box27686_7_gram174_run96Rows.map Grid.ofRows
private theorem box27686_7_gram174_run96_eq : (box27686_7_gram174_run64.bind (run row27686Orientation.signs 19 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073)) = box27686_7_gram174_run96 := by decide +kernel

private theorem box27686_7_gram174_run : box27686_7_gram173_left.bind (run row27686Orientation.signs 115 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b375437570548793b193b7839873b573957385739073507354715371a0414031a9409740b39891a5b3754375705487a375a38793b7839873b5739573a3519740b7a8b3988793b783987353714031a9409840974084a74375705487a375a387938493a97391739073a351a041403198709740437580735073a47154715371974175317031) = box27686_7_gram174_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b375437570548793b193b7839873b573957385739073507354715371a0414031a9409740b39891a5b3754375705487a375a38793b7839873b5739573a3519740b7a8b3988793b783987353714031a9409840974084a74375705487a375a387938493a97391739073a351a041403198709740437580735073a47154715371974175317031 box27686_7_gram174_run0_eq (run_from_eq row27686Orientation.signs 32 51 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b375437570548793b193b7839873b573957385739073507354715371a0414031a9409740b39891a5b3754375705487a375a38793b7839873b5739573a3519740b7a8b398 box27686_7_gram174_run32_eq (run_from_eq row27686Orientation.signs 32 19 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b3754375 box27686_7_gram174_run64_eq (box27686_7_gram174_run96_eq)))

def box27686_7_gram174 : Tree 12 := .close 115 0xb175b574b17475b375a3b793b493b753a341a4909740b3a9a9b8b7a8b3754375b18470549073ba81b78154715371a0414031a9409740b7a8b19891a54375705475a38793b193987395739073ba81a351a04150314031a940974095b8b39885a791a5b375437570548793b193b7839873b573957385739073507354715371a0414031a9409740b39891a5b3754375705487a375a38793b7839873b5739573a3519740b7a8b3988793b783987353714031a9409840974084a74375705487a375a387938493a97391739073a351a041403198709740437580735073a47154715371974175317031
private theorem box27686_7_gram174_checked : box27686_7_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram174_run (by decide +kernel)

private def box27686_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram173_right.bind (run row27686Orientation.signs 27 0x9840847184a787938493984084a787938091984084a787938493917398719740914087a380a3a341a04140319143a471437197417031))).map Grid.toRows)
private def box27686_7_gram175_run0 : Option (Grid 12) := box27686_7_gram175_run0Rows.map Grid.ofRows
private theorem box27686_7_gram175_run0_eq : (box27686_7_gram173_right.bind (run row27686Orientation.signs 27 0x9840847184a787938493984084a787938091984084a787938493917398719740914087a380a3a341a04140319143a471437197417031)) = box27686_7_gram175_run0 := by decide +kernel

private theorem box27686_7_gram175_run : box27686_7_gram173_right.bind (run row27686Orientation.signs 27 0x9840847184a787938493984084a787938091984084a787938493917398719740914087a380a3a341a04140319143a471437197417031) = box27686_7_gram175_run0 :=
  box27686_7_gram175_run0_eq

private def box27686_7_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram175_run0 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram175_left : Option (Grid 12) := box27686_7_gram175_leftRows.map Grid.ofRows
private theorem box27686_7_gram175_left_eq : splitChild? row27686Orientation.signs box27686_7_gram175_run0 0 0 3 7 (196549327751) false = box27686_7_gram175_left := by decide +kernel

private def box27686_7_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram175_run0 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram175_right : Option (Grid 12) := box27686_7_gram175_rightRows.map Grid.ofRows
private theorem box27686_7_gram175_right_eq : splitChild? row27686Orientation.signs box27686_7_gram175_run0 0 0 3 7 (196549327751) true = box27686_7_gram175_right := by decide +kernel

private def box27686_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram175_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b781b198b39752b6b26575a3b5738173b781a341a490a9b8b7a89073ba81b1988793b193b3989873527391739740914087a375a39073a34140313270974043717031))).map Grid.toRows)
private def box27686_7_gram176_run0 : Option (Grid 12) := box27686_7_gram176_run0Rows.map Grid.ofRows
private theorem box27686_7_gram176_run0_eq : (box27686_7_gram175_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b781b198b39752b6b26575a3b5738173b781a341a490a9b8b7a89073ba81b1988793b193b3989873527391739740914087a375a39073a34140313270974043717031)) = box27686_7_gram176_run0 := by decide +kernel

private def box27686_7_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram176_run0.bind (run row27686Orientation.signs 6 0xb265b573b2735273b753b781))).map Grid.toRows)
private def box27686_7_gram176_run32 : Option (Grid 12) := box27686_7_gram176_run32Rows.map Grid.ofRows
private theorem box27686_7_gram176_run32_eq : (box27686_7_gram176_run0.bind (run row27686Orientation.signs 6 0xb265b573b2735273b753b781)) = box27686_7_gram176_run32 := by decide +kernel

private theorem box27686_7_gram176_run : box27686_7_gram175_left.bind (run row27686Orientation.signs 38 0xb265b573b2735273b753b781b198b39752b6b26575a3b5738173b781a341a490a9b8b7a89073ba81b1988793b193b3989873527391739740914087a375a39073a34140313270974043717031) = box27686_7_gram176_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb265b573b2735273b753b781b198b39752b6b26575a3b5738173b781a341a490a9b8b7a89073ba81b1988793b193b3989873527391739740914087a375a39073a34140313270974043717031 box27686_7_gram176_run0_eq (box27686_7_gram176_run32_eq)

def box27686_7_gram176 : Tree 12 := .close 38 0xb265b573b2735273b753b781b198b39752b6b26575a3b5738173b781a341a490a9b8b7a89073ba81b1988793b193b3989873527391739740914087a375a39073a34140313270974043717031
private theorem box27686_7_gram176_checked : box27686_7_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram176_run (by decide +kernel)

private def box27686_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram175_right.bind (run row27686Orientation.signs 7 0xb39875a387939873974087a37031))).map Grid.toRows)
private def box27686_7_gram177_run0 : Option (Grid 12) := box27686_7_gram177_run0Rows.map Grid.ofRows
private theorem box27686_7_gram177_run0_eq : (box27686_7_gram175_right.bind (run row27686Orientation.signs 7 0xb39875a387939873974087a37031)) = box27686_7_gram177_run0 := by decide +kernel

private theorem box27686_7_gram177_run : box27686_7_gram175_right.bind (run row27686Orientation.signs 7 0xb39875a387939873974087a37031) = box27686_7_gram177_run0 :=
  box27686_7_gram177_run0_eq

private def box27686_7_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram177_run0 0 0 1 7 (-123059697599746) false).map Grid.toRows)
private def box27686_7_gram177_left : Option (Grid 12) := box27686_7_gram177_leftRows.map Grid.ofRows
private theorem box27686_7_gram177_left_eq : splitChild? row27686Orientation.signs box27686_7_gram177_run0 0 0 1 7 (-123059697599746) false = box27686_7_gram177_left := by decide +kernel

private def box27686_7_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram177_run0 0 0 1 7 (-123059697599746) true).map Grid.toRows)
private def box27686_7_gram177_right : Option (Grid 12) := box27686_7_gram177_rightRows.map Grid.ofRows
private theorem box27686_7_gram177_right_eq : splitChild? row27686Orientation.signs box27686_7_gram177_run0 0 0 1 7 (-123059697599746) true = box27686_7_gram177_right := by decide +kernel

private def box27686_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram177_left.bind (run row27686Orientation.signs 23 0x8573875385b995b885a787a375a387939873b57395738573a3519740b7a887a375a3b7839073a371537175317031))).map Grid.toRows)
private def box27686_7_gram178_run0 : Option (Grid 12) := box27686_7_gram178_run0Rows.map Grid.ofRows
private theorem box27686_7_gram178_run0_eq : (box27686_7_gram177_left.bind (run row27686Orientation.signs 23 0x8573875385b995b885a787a375a387939873b57395738573a3519740b7a887a375a3b7839073a371537175317031)) = box27686_7_gram178_run0 := by decide +kernel

private theorem box27686_7_gram178_run : box27686_7_gram177_left.bind (run row27686Orientation.signs 23 0x8573875385b995b885a787a375a387939873b57395738573a3519740b7a887a375a3b7839073a371537175317031) = box27686_7_gram178_run0 :=
  box27686_7_gram178_run0_eq

def box27686_7_gram178 : Tree 12 := .close 23 0x8573875385b995b885a787a375a387939873b57395738573a3519740b7a887a375a3b7839073a371537175317031
private theorem box27686_7_gram178_checked : box27686_7_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram178_run (by decide +kernel)

private def box27686_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram177_right.bind (run row27686Orientation.signs 21 0xa15252b6b2a3b573ba32b398b2659873b573a27352732173537132709740b7a887a375a3b783a3717031))).map Grid.toRows)
private def box27686_7_gram179_run0 : Option (Grid 12) := box27686_7_gram179_run0Rows.map Grid.ofRows
private theorem box27686_7_gram179_run0_eq : (box27686_7_gram177_right.bind (run row27686Orientation.signs 21 0xa15252b6b2a3b573ba32b398b2659873b573a27352732173537132709740b7a887a375a3b783a3717031)) = box27686_7_gram179_run0 := by decide +kernel

private theorem box27686_7_gram179_run : box27686_7_gram177_right.bind (run row27686Orientation.signs 21 0xa15252b6b2a3b573ba32b398b2659873b573a27352732173537132709740b7a887a375a3b783a3717031) = box27686_7_gram179_run0 :=
  box27686_7_gram179_run0_eq

def box27686_7_gram179 : Tree 12 := .close 21 0xa15252b6b2a3b573ba32b398b2659873b573a27352732173537132709740b7a887a375a3b783a3717031
private theorem box27686_7_gram179_checked : box27686_7_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram177_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram179_run (by decide +kernel)

def box27686_7_gram177 : Tree 12 := .split 7 0xb39875a387939873974087a37031 1 7 (-123059697599746) box27686_7_gram178 box27686_7_gram179
private theorem box27686_7_gram177_checked : box27686_7_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram175_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram177_run box27686_7_gram177_left_eq box27686_7_gram177_right_eq box27686_7_gram178_checked box27686_7_gram179_checked

def box27686_7_gram175 : Tree 12 := .split 27 0x9840847184a787938493984084a787938091984084a787938493917398719740914087a380a3a341a04140319143a471437197417031 3 7 (196549327751) box27686_7_gram176 box27686_7_gram177
private theorem box27686_7_gram175_checked : box27686_7_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram173_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram175_run box27686_7_gram175_left_eq box27686_7_gram175_right_eq box27686_7_gram176_checked box27686_7_gram177_checked

def box27686_7_gram173 : Tree 12 := .split 6 0xa05187a375a35073a341a451 1 7 (-134803401766389) box27686_7_gram174 box27686_7_gram175
private theorem box27686_7_gram173_checked : box27686_7_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram173_run box27686_7_gram173_left_eq box27686_7_gram173_right_eq box27686_7_gram174_checked box27686_7_gram175_checked

private def box27686_7_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram172_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_7_gram180_run0 : Option (Grid 12) := box27686_7_gram180_run0Rows.map Grid.ofRows
private theorem box27686_7_gram180_run0_eq : (box27686_7_gram172_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_7_gram180_run0 := by decide +kernel

private theorem box27686_7_gram180_run : box27686_7_gram172_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_7_gram180_run0 :=
  box27686_7_gram180_run0_eq

def box27686_7_gram180 : Tree 12 := .close 1 0xa031
private theorem box27686_7_gram180_checked : box27686_7_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram172_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram180_run (by decide +kernel)

def box27686_7_gram172 : Tree 12 := .split 2 0x95417031 1 10 (181778218432959) box27686_7_gram173 box27686_7_gram180
private theorem box27686_7_gram172_checked : box27686_7_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram162_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram172_run box27686_7_gram172_left_eq box27686_7_gram172_right_eq box27686_7_gram173_checked box27686_7_gram180_checked

def box27686_7_gram162 : Tree 12 := .split 2 0x43755471 3 7 (-11866337580396) box27686_7_gram163 box27686_7_gram172
private theorem box27686_7_gram162_checked : box27686_7_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram156_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram162_run box27686_7_gram162_left_eq box27686_7_gram162_right_eq box27686_7_gram163_checked box27686_7_gram172_checked

def box27686_7_gram156 : Tree 12 := .split 2 0x75a3a351 1 7 (-158290810099674) box27686_7_gram157 box27686_7_gram162
theorem box27686_7_gram156_checked : box27686_7_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram110_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram156_run box27686_7_gram156_left_eq box27686_7_gram156_right_eq box27686_7_gram157_checked box27686_7_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
