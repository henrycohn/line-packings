module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram108_right.bind (run row27686Orientation.signs 2 0x75a3a351))).map Grid.toRows)
private def box27686_9_gram156_run0 : Option (Grid 12) := box27686_9_gram156_run0Rows.map Grid.ofRows
private theorem box27686_9_gram156_run0_eq : (box27686_9_gram108_right.bind (run row27686Orientation.signs 2 0x75a3a351)) = box27686_9_gram156_run0 := by decide +kernel

private theorem box27686_9_gram156_run : box27686_9_gram108_right.bind (run row27686Orientation.signs 2 0x75a3a351) = box27686_9_gram156_run0 :=
  box27686_9_gram156_run0_eq

private def box27686_9_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram156_run0 0 0 1 7 (-158837298165004) false).map Grid.toRows)
private def box27686_9_gram156_left : Option (Grid 12) := box27686_9_gram156_leftRows.map Grid.ofRows
private theorem box27686_9_gram156_left_eq : splitChild? row27686Orientation.signs box27686_9_gram156_run0 0 0 1 7 (-158837298165004) false = box27686_9_gram156_left := by decide +kernel

private def box27686_9_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram156_run0 0 0 1 7 (-158837298165004) true).map Grid.toRows)
private def box27686_9_gram156_right : Option (Grid 12) := box27686_9_gram156_rightRows.map Grid.ofRows
private theorem box27686_9_gram156_right_eq : splitChild? row27686Orientation.signs box27686_9_gram156_run0 0 0 1 7 (-158837298165004) true = box27686_9_gram156_right := by decide +kernel

private def box27686_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram156_left.bind (run row27686Orientation.signs 7 0x9740957450735471735170417531))).map Grid.toRows)
private def box27686_9_gram157_run0 : Option (Grid 12) := box27686_9_gram157_run0Rows.map Grid.ofRows
private theorem box27686_9_gram157_run0_eq : (box27686_9_gram156_left.bind (run row27686Orientation.signs 7 0x9740957450735471735170417531)) = box27686_9_gram157_run0 := by decide +kernel

private theorem box27686_9_gram157_run : box27686_9_gram156_left.bind (run row27686Orientation.signs 7 0x9740957450735471735170417531) = box27686_9_gram157_run0 :=
  box27686_9_gram157_run0_eq

private def box27686_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram157_run0 0 0 1 10 (182236180419090) false).map Grid.toRows)
private def box27686_9_gram157_left : Option (Grid 12) := box27686_9_gram157_leftRows.map Grid.ofRows
private theorem box27686_9_gram157_left_eq : splitChild? row27686Orientation.signs box27686_9_gram157_run0 0 0 1 10 (182236180419090) false = box27686_9_gram157_left := by decide +kernel

private def box27686_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram157_run0 0 0 1 10 (182236180419090) true).map Grid.toRows)
private def box27686_9_gram157_right : Option (Grid 12) := box27686_9_gram157_rightRows.map Grid.ofRows
private theorem box27686_9_gram157_right_eq : splitChild? row27686Orientation.signs box27686_9_gram157_run0 0 0 1 10 (182236180419090) true = box27686_9_gram157_right := by decide +kernel

private def box27686_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram157_left.bind (run row27686Orientation.signs 24 0x75a37351a341a470984084a780a787a375a380a3879384939073a341a041704140319870a470437587a380a3a451a051))).map Grid.toRows)
private def box27686_9_gram158_run0 : Option (Grid 12) := box27686_9_gram158_run0Rows.map Grid.ofRows
private theorem box27686_9_gram158_run0_eq : (box27686_9_gram157_left.bind (run row27686Orientation.signs 24 0x75a37351a341a470984084a780a787a375a380a3879384939073a341a041704140319870a470437587a380a3a451a051)) = box27686_9_gram158_run0 := by decide +kernel

private theorem box27686_9_gram158_run : box27686_9_gram157_left.bind (run row27686Orientation.signs 24 0x75a37351a341a470984084a780a787a375a380a3879384939073a341a041704140319870a470437587a380a3a451a051) = box27686_9_gram158_run0 :=
  box27686_9_gram158_run0_eq

private def box27686_9_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram158_run0 0 0 1 7 (-177691138791731) false).map Grid.toRows)
private def box27686_9_gram158_left : Option (Grid 12) := box27686_9_gram158_leftRows.map Grid.ofRows
private theorem box27686_9_gram158_left_eq : splitChild? row27686Orientation.signs box27686_9_gram158_run0 0 0 1 7 (-177691138791731) false = box27686_9_gram158_left := by decide +kernel

private def box27686_9_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram158_run0 0 0 1 7 (-177691138791731) true).map Grid.toRows)
private def box27686_9_gram158_right : Option (Grid 12) := box27686_9_gram158_rightRows.map Grid.ofRows
private theorem box27686_9_gram158_right_eq : splitChild? row27686Orientation.signs box27686_9_gram158_run0 0 0 1 7 (-177691138791731) true = box27686_9_gram158_right := by decide +kernel

private def box27686_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram158_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_9_gram159_run0 : Option (Grid 12) := box27686_9_gram159_run0Rows.map Grid.ofRows
private theorem box27686_9_gram159_run0_eq : (box27686_9_gram158_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_9_gram159_run0 := by decide +kernel

private theorem box27686_9_gram159_run : box27686_9_gram158_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_9_gram159_run0 :=
  box27686_9_gram159_run0_eq

def box27686_9_gram159 : Tree 12 := .close 1 0x3071
private theorem box27686_9_gram159_checked : box27686_9_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram158_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram159_run (by decide +kernel)

private def box27686_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram158_right.bind (run row27686Orientation.signs 32 0xb783b75387535371735185b9b3a9a9b895b8b7a8b59885a7b37587a375a38793ba83b7839873b57395738573a351a9709740b3a9b7a8b39887a38793b78398739073537173514031a970437587a375a3a9839073a3519740547153717031))).map Grid.toRows)
private def box27686_9_gram160_run0 : Option (Grid 12) := box27686_9_gram160_run0Rows.map Grid.ofRows
private theorem box27686_9_gram160_run0_eq : (box27686_9_gram158_right.bind (run row27686Orientation.signs 32 0xb783b75387535371735185b9b3a9a9b895b8b7a8b59885a7b37587a375a38793ba83b7839873b57395738573a351a9709740b3a9b7a8b39887a38793b78398739073537173514031a970437587a375a3a9839073a3519740547153717031)) = box27686_9_gram160_run0 := by decide +kernel

private def box27686_9_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram160_run0.bind (run row27686Orientation.signs 15 0xb783b75387535371735185b9b3a9a9b895b8b7a8b59885a7b37587a375a3))).map Grid.toRows)
private def box27686_9_gram160_run32 : Option (Grid 12) := box27686_9_gram160_run32Rows.map Grid.ofRows
private theorem box27686_9_gram160_run32_eq : (box27686_9_gram160_run0.bind (run row27686Orientation.signs 15 0xb783b75387535371735185b9b3a9a9b895b8b7a8b59885a7b37587a375a3)) = box27686_9_gram160_run32 := by decide +kernel

private theorem box27686_9_gram160_run : box27686_9_gram158_right.bind (run row27686Orientation.signs 47 0xb783b75387535371735185b9b3a9a9b895b8b7a8b59885a7b37587a375a38793ba83b7839873b57395738573a351a9709740b3a9b7a8b39887a38793b78398739073537173514031a970437587a375a3a9839073a3519740547153717031) = box27686_9_gram160_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb783b75387535371735185b9b3a9a9b895b8b7a8b59885a7b37587a375a38793ba83b7839873b57395738573a351a9709740b3a9b7a8b39887a38793b78398739073537173514031a970437587a375a3a9839073a3519740547153717031 box27686_9_gram160_run0_eq (box27686_9_gram160_run32_eq)

def box27686_9_gram160 : Tree 12 := .close 47 0xb783b75387535371735185b9b3a9a9b895b8b7a8b59885a7b37587a375a38793ba83b7839873b57395738573a351a9709740b3a9b7a8b39887a38793b78398739073537173514031a970437587a375a3a9839073a3519740547153717031
private theorem box27686_9_gram160_checked : box27686_9_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram158_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram160_run (by decide +kernel)

def box27686_9_gram158 : Tree 12 := .split 24 0x75a37351a341a470984084a780a787a375a380a3879384939073a341a041704140319870a470437587a380a3a451a051 1 7 (-177691138791731) box27686_9_gram159 box27686_9_gram160
private theorem box27686_9_gram158_checked : box27686_9_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram157_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram158_run box27686_9_gram158_left_eq box27686_9_gram158_right_eq box27686_9_gram159_checked box27686_9_gram160_checked

private def box27686_9_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram157_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_9_gram161_run0 : Option (Grid 12) := box27686_9_gram161_run0Rows.map Grid.ofRows
private theorem box27686_9_gram161_run0_eq : (box27686_9_gram157_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_9_gram161_run0 := by decide +kernel

private theorem box27686_9_gram161_run : box27686_9_gram157_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_9_gram161_run0 :=
  box27686_9_gram161_run0_eq

def box27686_9_gram161 : Tree 12 := .close 1 0xa031
private theorem box27686_9_gram161_checked : box27686_9_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram161_run (by decide +kernel)

def box27686_9_gram157 : Tree 12 := .split 7 0x9740957450735471735170417531 1 10 (182236180419090) box27686_9_gram158 box27686_9_gram161
private theorem box27686_9_gram157_checked : box27686_9_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram156_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram157_run box27686_9_gram157_left_eq box27686_9_gram157_right_eq box27686_9_gram158_checked box27686_9_gram161_checked

private def box27686_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram156_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_9_gram162_run0 : Option (Grid 12) := box27686_9_gram162_run0Rows.map Grid.ofRows
private theorem box27686_9_gram162_run0_eq : (box27686_9_gram156_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_9_gram162_run0 := by decide +kernel

private theorem box27686_9_gram162_run : box27686_9_gram156_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_9_gram162_run0 :=
  box27686_9_gram162_run0_eq

private def box27686_9_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram162_run0 0 0 3 7 (-11003575320874) false).map Grid.toRows)
private def box27686_9_gram162_left : Option (Grid 12) := box27686_9_gram162_leftRows.map Grid.ofRows
private theorem box27686_9_gram162_left_eq : splitChild? row27686Orientation.signs box27686_9_gram162_run0 0 0 3 7 (-11003575320874) false = box27686_9_gram162_left := by decide +kernel

private def box27686_9_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram162_run0 0 0 3 7 (-11003575320874) true).map Grid.toRows)
private def box27686_9_gram162_right : Option (Grid 12) := box27686_9_gram162_rightRows.map Grid.ofRows
private theorem box27686_9_gram162_right_eq : splitChild? row27686Orientation.signs box27686_9_gram162_run0 0 0 3 7 (-11003575320874) true = box27686_9_gram162_right := by decide +kernel

private theorem box27686_9_gram163_run : box27686_9_gram162_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram162_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram162_left

private def box27686_9_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram162_left 0 0 1 10 (182236180419090) false).map Grid.toRows)
private def box27686_9_gram163_left : Option (Grid 12) := box27686_9_gram163_leftRows.map Grid.ofRows
private theorem box27686_9_gram163_left_eq : splitChild? row27686Orientation.signs box27686_9_gram162_left 0 0 1 10 (182236180419090) false = box27686_9_gram163_left := by decide +kernel

private def box27686_9_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram162_left 0 0 1 10 (182236180419090) true).map Grid.toRows)
private def box27686_9_gram163_right : Option (Grid 12) := box27686_9_gram163_rightRows.map Grid.ofRows
private theorem box27686_9_gram163_right_eq : splitChild? row27686Orientation.signs box27686_9_gram162_left 0 0 1 10 (182236180419090) true = box27686_9_gram163_right := by decide +kernel

private def box27686_9_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram163_left.bind (run row27686Orientation.signs 7 0x87a380a3a0515041a031a451a931))).map Grid.toRows)
private def box27686_9_gram164_run0 : Option (Grid 12) := box27686_9_gram164_run0Rows.map Grid.ofRows
private theorem box27686_9_gram164_run0_eq : (box27686_9_gram163_left.bind (run row27686Orientation.signs 7 0x87a380a3a0515041a031a451a931)) = box27686_9_gram164_run0 := by decide +kernel

private theorem box27686_9_gram164_run : box27686_9_gram163_left.bind (run row27686Orientation.signs 7 0x87a380a3a0515041a031a451a931) = box27686_9_gram164_run0 :=
  box27686_9_gram164_run0_eq

private def box27686_9_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram164_run0 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram164_left : Option (Grid 12) := box27686_9_gram164_leftRows.map Grid.ofRows
private theorem box27686_9_gram164_left_eq : splitChild? row27686Orientation.signs box27686_9_gram164_run0 0 0 1 7 (-135438415910918) false = box27686_9_gram164_left := by decide +kernel

private def box27686_9_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram164_run0 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram164_right : Option (Grid 12) := box27686_9_gram164_rightRows.map Grid.ofRows
private theorem box27686_9_gram164_right_eq : splitChild? row27686Orientation.signs box27686_9_gram164_run0 0 0 1 7 (-135438415910918) true = box27686_9_gram164_right := by decide +kernel

private def box27686_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram164_left.bind (run row27686Orientation.signs 17 0xb39898739840974084a780a387938493a04140319870a9409740a471437197417031))).map Grid.toRows)
private def box27686_9_gram165_run0 : Option (Grid 12) := box27686_9_gram165_run0Rows.map Grid.ofRows
private theorem box27686_9_gram165_run0_eq : (box27686_9_gram164_left.bind (run row27686Orientation.signs 17 0xb39898739840974084a780a387938493a04140319870a9409740a471437197417031)) = box27686_9_gram165_run0 := by decide +kernel

private theorem box27686_9_gram165_run : box27686_9_gram164_left.bind (run row27686Orientation.signs 17 0xb39898739840974084a780a387938493a04140319870a9409740a471437197417031) = box27686_9_gram165_run0 :=
  box27686_9_gram165_run0_eq

private def box27686_9_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram165_run0 0 0 3 7 (-23039055209433) false).map Grid.toRows)
private def box27686_9_gram165_left : Option (Grid 12) := box27686_9_gram165_leftRows.map Grid.ofRows
private theorem box27686_9_gram165_left_eq : splitChild? row27686Orientation.signs box27686_9_gram165_run0 0 0 3 7 (-23039055209433) false = box27686_9_gram165_left := by decide +kernel

private def box27686_9_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram165_run0 0 0 3 7 (-23039055209433) true).map Grid.toRows)
private def box27686_9_gram165_right : Option (Grid 12) := box27686_9_gram165_rightRows.map Grid.ofRows
private theorem box27686_9_gram165_right_eq : splitChild? row27686Orientation.signs box27686_9_gram165_run0 0 0 3 7 (-23039055209433) true = box27686_9_gram165_right := by decide +kernel

private def box27686_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram165_left.bind (run row27686Orientation.signs 8 0x73a9a9b8ba81b198b193a97398739173))).map Grid.toRows)
private def box27686_9_gram166_run0 : Option (Grid 12) := box27686_9_gram166_run0Rows.map Grid.ofRows
private theorem box27686_9_gram166_run0_eq : (box27686_9_gram165_left.bind (run row27686Orientation.signs 8 0x73a9a9b8ba81b198b193a97398739173)) = box27686_9_gram166_run0 := by decide +kernel

private theorem box27686_9_gram166_run : box27686_9_gram165_left.bind (run row27686Orientation.signs 8 0x73a9a9b8ba81b198b193a97398739173) = box27686_9_gram166_run0 :=
  box27686_9_gram166_run0_eq

def box27686_9_gram166 : Tree 12 := .close 8 0x73a9a9b8ba81b198b193a97398739173
private theorem box27686_9_gram166_checked : box27686_9_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram165_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram166_run (by decide +kernel)

private def box27686_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram165_right.bind (run row27686Orientation.signs 10 0x73a9a9b89873ba819740b198b193987391737031))).map Grid.toRows)
private def box27686_9_gram167_run0 : Option (Grid 12) := box27686_9_gram167_run0Rows.map Grid.ofRows
private theorem box27686_9_gram167_run0_eq : (box27686_9_gram165_right.bind (run row27686Orientation.signs 10 0x73a9a9b89873ba819740b198b193987391737031)) = box27686_9_gram167_run0 := by decide +kernel

private theorem box27686_9_gram167_run : box27686_9_gram165_right.bind (run row27686Orientation.signs 10 0x73a9a9b89873ba819740b198b193987391737031) = box27686_9_gram167_run0 :=
  box27686_9_gram167_run0_eq

def box27686_9_gram167 : Tree 12 := .close 10 0x73a9a9b89873ba819740b198b193987391737031
private theorem box27686_9_gram167_checked : box27686_9_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram165_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram167_run (by decide +kernel)

def box27686_9_gram165 : Tree 12 := .split 17 0xb39898739840974084a780a387938493a04140319870a9409740a471437197417031 3 7 (-23039055209433) box27686_9_gram166 box27686_9_gram167
private theorem box27686_9_gram165_checked : box27686_9_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram165_run box27686_9_gram165_left_eq box27686_9_gram165_right_eq box27686_9_gram166_checked box27686_9_gram167_checked

private def box27686_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram164_right.bind (run row27686Orientation.signs 19 0x98408493847184a787a380a387939871a341a0414031a9409740914375a1a471437197417031))).map Grid.toRows)
private def box27686_9_gram168_run0 : Option (Grid 12) := box27686_9_gram168_run0Rows.map Grid.ofRows
private theorem box27686_9_gram168_run0_eq : (box27686_9_gram164_right.bind (run row27686Orientation.signs 19 0x98408493847184a787a380a387939871a341a0414031a9409740914375a1a471437197417031)) = box27686_9_gram168_run0 := by decide +kernel

private theorem box27686_9_gram168_run : box27686_9_gram164_right.bind (run row27686Orientation.signs 19 0x98408493847184a787a380a387939871a341a0414031a9409740914375a1a471437197417031) = box27686_9_gram168_run0 :=
  box27686_9_gram168_run0_eq

private def box27686_9_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram168_run0 0 0 3 7 (-23039055209433) false).map Grid.toRows)
private def box27686_9_gram168_left : Option (Grid 12) := box27686_9_gram168_leftRows.map Grid.ofRows
private theorem box27686_9_gram168_left_eq : splitChild? row27686Orientation.signs box27686_9_gram168_run0 0 0 3 7 (-23039055209433) false = box27686_9_gram168_left := by decide +kernel

private def box27686_9_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram168_run0 0 0 3 7 (-23039055209433) true).map Grid.toRows)
private def box27686_9_gram168_right : Option (Grid 12) := box27686_9_gram168_rightRows.map Grid.ofRows
private theorem box27686_9_gram168_right_eq : splitChild? row27686Orientation.signs box27686_9_gram168_run0 0 0 3 7 (-23039055209433) true = box27686_9_gram168_right := by decide +kernel

private def box27686_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram168_left.bind (run row27686Orientation.signs 24 0xb793b753b3a9a9b8b7a8b375a973b573ba81b781b198b7948793b193978398739740b39887a375a398739173a3717031))).map Grid.toRows)
private def box27686_9_gram169_run0 : Option (Grid 12) := box27686_9_gram169_run0Rows.map Grid.ofRows
private theorem box27686_9_gram169_run0_eq : (box27686_9_gram168_left.bind (run row27686Orientation.signs 24 0xb793b753b3a9a9b8b7a8b375a973b573ba81b781b198b7948793b193978398739740b39887a375a398739173a3717031)) = box27686_9_gram169_run0 := by decide +kernel

private theorem box27686_9_gram169_run : box27686_9_gram168_left.bind (run row27686Orientation.signs 24 0xb793b753b3a9a9b8b7a8b375a973b573ba81b781b198b7948793b193978398739740b39887a375a398739173a3717031) = box27686_9_gram169_run0 :=
  box27686_9_gram169_run0_eq

def box27686_9_gram169 : Tree 12 := .close 24 0xb793b753b3a9a9b8b7a8b375a973b573ba81b781b198b7948793b193978398739740b39887a375a398739173a3717031
private theorem box27686_9_gram169_checked : box27686_9_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram168_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram169_run (by decide +kernel)

private def box27686_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram168_right.bind (run row27686Orientation.signs 22 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a97398735273917332709740b39887a398737031))).map Grid.toRows)
private def box27686_9_gram170_run0 : Option (Grid 12) := box27686_9_gram170_run0Rows.map Grid.ofRows
private theorem box27686_9_gram170_run0_eq : (box27686_9_gram168_right.bind (run row27686Orientation.signs 22 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a97398735273917332709740b39887a398737031)) = box27686_9_gram170_run0 := by decide +kernel

private theorem box27686_9_gram170_run : box27686_9_gram168_right.bind (run row27686Orientation.signs 22 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a97398735273917332709740b39887a398737031) = box27686_9_gram170_run0 :=
  box27686_9_gram170_run0_eq

def box27686_9_gram170 : Tree 12 := .close 22 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a97398735273917332709740b39887a398737031
private theorem box27686_9_gram170_checked : box27686_9_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram168_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram170_run (by decide +kernel)

def box27686_9_gram168 : Tree 12 := .split 19 0x98408493847184a787a380a387939871a341a0414031a9409740914375a1a471437197417031 3 7 (-23039055209433) box27686_9_gram169 box27686_9_gram170
private theorem box27686_9_gram168_checked : box27686_9_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram168_run box27686_9_gram168_left_eq box27686_9_gram168_right_eq box27686_9_gram169_checked box27686_9_gram170_checked

def box27686_9_gram164 : Tree 12 := .split 7 0x87a380a3a0515041a031a451a931 1 7 (-135438415910918) box27686_9_gram165 box27686_9_gram168
private theorem box27686_9_gram164_checked : box27686_9_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram164_run box27686_9_gram164_left_eq box27686_9_gram164_right_eq box27686_9_gram165_checked box27686_9_gram168_checked

private def box27686_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram163_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_9_gram171_run0 : Option (Grid 12) := box27686_9_gram171_run0Rows.map Grid.ofRows
private theorem box27686_9_gram171_run0_eq : (box27686_9_gram163_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_9_gram171_run0 := by decide +kernel

private theorem box27686_9_gram171_run : box27686_9_gram163_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_9_gram171_run0 :=
  box27686_9_gram171_run0_eq

def box27686_9_gram171 : Tree 12 := .close 1 0xa031
private theorem box27686_9_gram171_checked : box27686_9_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram163_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram171_run (by decide +kernel)

def box27686_9_gram163 : Tree 12 := .split 0 0x0 1 10 (182236180419090) box27686_9_gram164 box27686_9_gram171
private theorem box27686_9_gram163_checked : box27686_9_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram162_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram163_run box27686_9_gram163_left_eq box27686_9_gram163_right_eq box27686_9_gram164_checked box27686_9_gram171_checked

private def box27686_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram162_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_9_gram172_run0 : Option (Grid 12) := box27686_9_gram172_run0Rows.map Grid.ofRows
private theorem box27686_9_gram172_run0_eq : (box27686_9_gram162_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_9_gram172_run0 := by decide +kernel

private theorem box27686_9_gram172_run : box27686_9_gram162_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_9_gram172_run0 :=
  box27686_9_gram172_run0_eq

private def box27686_9_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram172_run0 0 0 1 10 (182236180419090) false).map Grid.toRows)
private def box27686_9_gram172_left : Option (Grid 12) := box27686_9_gram172_leftRows.map Grid.ofRows
private theorem box27686_9_gram172_left_eq : splitChild? row27686Orientation.signs box27686_9_gram172_run0 0 0 1 10 (182236180419090) false = box27686_9_gram172_left := by decide +kernel

private def box27686_9_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram172_run0 0 0 1 10 (182236180419090) true).map Grid.toRows)
private def box27686_9_gram172_right : Option (Grid 12) := box27686_9_gram172_rightRows.map Grid.ofRows
private theorem box27686_9_gram172_right_eq : splitChild? row27686Orientation.signs box27686_9_gram172_run0 0 0 1 10 (182236180419090) true = box27686_9_gram172_right := by decide +kernel

private def box27686_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram172_left.bind (run row27686Orientation.signs 6 0xa051507387a375a3a451a931))).map Grid.toRows)
private def box27686_9_gram173_run0 : Option (Grid 12) := box27686_9_gram173_run0Rows.map Grid.ofRows
private theorem box27686_9_gram173_run0_eq : (box27686_9_gram172_left.bind (run row27686Orientation.signs 6 0xa051507387a375a3a451a931)) = box27686_9_gram173_run0 := by decide +kernel

private theorem box27686_9_gram173_run : box27686_9_gram172_left.bind (run row27686Orientation.signs 6 0xa051507387a375a3a451a931) = box27686_9_gram173_run0 :=
  box27686_9_gram173_run0_eq

private def box27686_9_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram173_run0 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram173_left : Option (Grid 12) := box27686_9_gram173_leftRows.map Grid.ofRows
private theorem box27686_9_gram173_left_eq : splitChild? row27686Orientation.signs box27686_9_gram173_run0 0 0 1 7 (-135438415910918) false = box27686_9_gram173_left := by decide +kernel

private def box27686_9_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram173_run0 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram173_right : Option (Grid 12) := box27686_9_gram173_rightRows.map Grid.ofRows
private theorem box27686_9_gram173_right_eq : splitChild? row27686Orientation.signs box27686_9_gram173_run0 0 0 1 7 (-135438415910918) true = box27686_9_gram173_right := by decide +kernel

private def box27686_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram173_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7533210b3a9a9b8b7a82173ba81b781b198b19391a5b37575a3b78398739573a3519740321095b8b39885a79873b57385735371b7a8b398705487a375a38793b7839873a351a9409740b398705487939873217390735073547153714031984084a7437587a375a380a387938493a351a0419870974091738073a471547153713271974175317031))).map Grid.toRows)
private def box27686_9_gram174_run0 : Option (Grid 12) := box27686_9_gram174_run0Rows.map Grid.ofRows
private theorem box27686_9_gram174_run0_eq : (box27686_9_gram173_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7533210b3a9a9b8b7a82173ba81b781b198b19391a5b37575a3b78398739573a3519740321095b8b39885a79873b57385735371b7a8b398705487a375a38793b7839873a351a9409740b398705487939873217390735073547153714031984084a7437587a375a380a387938493a351a0419870974091738073a471547153713271974175317031)) = box27686_9_gram174_run0 := by decide +kernel

private def box27686_9_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram174_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7533210b3a9a9b8b7a82173ba81b781b198b19391a5b37575a3b78398739573a3519740321095b8b39885a79873b57385735371b7a8b398705487a375a38793b7839873a351a940))).map Grid.toRows)
private def box27686_9_gram174_run32 : Option (Grid 12) := box27686_9_gram174_run32Rows.map Grid.ofRows
private theorem box27686_9_gram174_run32_eq : (box27686_9_gram174_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7533210b3a9a9b8b7a82173ba81b781b198b19391a5b37575a3b78398739573a3519740321095b8b39885a79873b57385735371b7a8b398705487a375a38793b7839873a351a940)) = box27686_9_gram174_run32 := by decide +kernel

private def box27686_9_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram174_run32.bind (run row27686Orientation.signs 9 0x52b6b265b573b2735273b7533210b3a9a9b8))).map Grid.toRows)
private def box27686_9_gram174_run64 : Option (Grid 12) := box27686_9_gram174_run64Rows.map Grid.ofRows
private theorem box27686_9_gram174_run64_eq : (box27686_9_gram174_run32.bind (run row27686Orientation.signs 9 0x52b6b265b573b2735273b7533210b3a9a9b8)) = box27686_9_gram174_run64 := by decide +kernel

private theorem box27686_9_gram174_run : box27686_9_gram173_left.bind (run row27686Orientation.signs 73 0x52b6b265b573b2735273b7533210b3a9a9b8b7a82173ba81b781b198b19391a5b37575a3b78398739573a3519740321095b8b39885a79873b57385735371b7a8b398705487a375a38793b7839873a351a9409740b398705487939873217390735073547153714031984084a7437587a375a380a387938493a351a0419870974091738073a471547153713271974175317031) = box27686_9_gram174_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x52b6b265b573b2735273b7533210b3a9a9b8b7a82173ba81b781b198b19391a5b37575a3b78398739573a3519740321095b8b39885a79873b57385735371b7a8b398705487a375a38793b7839873a351a9409740b398705487939873217390735073547153714031984084a7437587a375a380a387938493a351a0419870974091738073a471547153713271974175317031 box27686_9_gram174_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x52b6b265b573b2735273b7533210b3a9a9b8b7a82173ba81b781b198b19391a5b37575a3b78398739573a3519740321095b8b39885a79873b57385735371b7a8b398705487a375a38793b7839873a351a940 box27686_9_gram174_run32_eq (box27686_9_gram174_run64_eq))

def box27686_9_gram174 : Tree 12 := .close 73 0x52b6b265b573b2735273b7533210b3a9a9b8b7a82173ba81b781b198b19391a5b37575a3b78398739573a3519740321095b8b39885a79873b57385735371b7a8b398705487a375a38793b7839873a351a9409740b398705487939873217390735073547153714031984084a7437587a375a380a387938493a351a0419870974091738073a471547153713271974175317031
private theorem box27686_9_gram174_checked : box27686_9_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram174_run (by decide +kernel)

private def box27686_9_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram173_right.bind (run row27686Orientation.signs 32 0x847184a78793984084a787938493984084a787938493984084a7879384938073984084a78793849398a3a940974087a380a39741a341a041403175a1a47143717031))).map Grid.toRows)
private def box27686_9_gram175_run0 : Option (Grid 12) := box27686_9_gram175_run0Rows.map Grid.ofRows
private theorem box27686_9_gram175_run0_eq : (box27686_9_gram173_right.bind (run row27686Orientation.signs 32 0x847184a78793984084a787938493984084a787938493984084a7879384938073984084a78793849398a3a940974087a380a39741a341a041403175a1a47143717031)) = box27686_9_gram175_run0 := by decide +kernel

private def box27686_9_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram175_run0.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_9_gram175_run32 : Option (Grid 12) := box27686_9_gram175_run32Rows.map Grid.ofRows
private theorem box27686_9_gram175_run32_eq : (box27686_9_gram175_run0.bind (run row27686Orientation.signs 1 0x8471)) = box27686_9_gram175_run32 := by decide +kernel

private theorem box27686_9_gram175_run : box27686_9_gram173_right.bind (run row27686Orientation.signs 33 0x847184a78793984084a787938493984084a787938493984084a7879384938073984084a78793849398a3a940974087a380a39741a341a041403175a1a47143717031) = box27686_9_gram175_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x847184a78793984084a787938493984084a787938493984084a7879384938073984084a78793849398a3a940974087a380a39741a341a041403175a1a47143717031 box27686_9_gram175_run0_eq (box27686_9_gram175_run32_eq)

private def box27686_9_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram175_run32 0 0 3 7 (1031904567684) false).map Grid.toRows)
private def box27686_9_gram175_left : Option (Grid 12) := box27686_9_gram175_leftRows.map Grid.ofRows
private theorem box27686_9_gram175_left_eq : splitChild? row27686Orientation.signs box27686_9_gram175_run32 0 0 3 7 (1031904567684) false = box27686_9_gram175_left := by decide +kernel

private def box27686_9_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram175_run32 0 0 3 7 (1031904567684) true).map Grid.toRows)
private def box27686_9_gram175_right : Option (Grid 12) := box27686_9_gram175_rightRows.map Grid.ofRows
private theorem box27686_9_gram175_right_eq : splitChild? row27686Orientation.signs box27686_9_gram175_run32 0 0 3 7 (1031904567684) true = box27686_9_gram175_right := by decide +kernel

private def box27686_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram175_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7815371b7a8b198b39752b6917497a387a375a3b573a341a490a9b8b7a8ba81b781b1988793b19398739173817390739740b375b783b57390739740b398b7948793b783978398739073974087a38793a341a0414031327098409073807343717031))).map Grid.toRows)
private def box27686_9_gram176_run0 : Option (Grid 12) := box27686_9_gram176_run0Rows.map Grid.ofRows
private theorem box27686_9_gram176_run0_eq : (box27686_9_gram175_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7815371b7a8b198b39752b6917497a387a375a3b573a341a490a9b8b7a8ba81b781b1988793b19398739173817390739740b375b783b57390739740b398b7948793b783978398739073974087a38793a341a0414031327098409073807343717031)) = box27686_9_gram176_run0 := by decide +kernel

private def box27686_9_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram176_run0.bind (run row27686Orientation.signs 22 0x52b6b265b573b2735273b7815371b7a8b198b39752b6917497a387a375a3b573a341a490a9b8b7a8ba81b781))).map Grid.toRows)
private def box27686_9_gram176_run32 : Option (Grid 12) := box27686_9_gram176_run32Rows.map Grid.ofRows
private theorem box27686_9_gram176_run32_eq : (box27686_9_gram176_run0.bind (run row27686Orientation.signs 22 0x52b6b265b573b2735273b7815371b7a8b198b39752b6917497a387a375a3b573a341a490a9b8b7a8ba81b781)) = box27686_9_gram176_run32 := by decide +kernel

private theorem box27686_9_gram176_run : box27686_9_gram175_left.bind (run row27686Orientation.signs 54 0x52b6b265b573b2735273b7815371b7a8b198b39752b6917497a387a375a3b573a341a490a9b8b7a8ba81b781b1988793b19398739173817390739740b375b783b57390739740b398b7948793b783978398739073974087a38793a341a0414031327098409073807343717031) = box27686_9_gram176_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x52b6b265b573b2735273b7815371b7a8b198b39752b6917497a387a375a3b573a341a490a9b8b7a8ba81b781b1988793b19398739173817390739740b375b783b57390739740b398b7948793b783978398739073974087a38793a341a0414031327098409073807343717031 box27686_9_gram176_run0_eq (box27686_9_gram176_run32_eq)

def box27686_9_gram176 : Tree 12 := .close 54 0x52b6b265b573b2735273b7815371b7a8b198b39752b6917497a387a375a3b573a341a490a9b8b7a8ba81b781b1988793b19398739173817390739740b375b783b57390739740b398b7948793b783978398739073974087a38793a341a0414031327098409073807343717031
private theorem box27686_9_gram176_checked : box27686_9_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram176_run (by decide +kernel)

private def box27686_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram175_right.bind (run row27686Orientation.signs 5 0x87a38793974070319840))).map Grid.toRows)
private def box27686_9_gram177_run0 : Option (Grid 12) := box27686_9_gram177_run0Rows.map Grid.ofRows
private theorem box27686_9_gram177_run0_eq : (box27686_9_gram175_right.bind (run row27686Orientation.signs 5 0x87a38793974070319840)) = box27686_9_gram177_run0 := by decide +kernel

private theorem box27686_9_gram177_run : box27686_9_gram175_right.bind (run row27686Orientation.signs 5 0x87a38793974070319840) = box27686_9_gram177_run0 :=
  box27686_9_gram177_run0_eq

private def box27686_9_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram177_run0 0 0 1 7 (-123738974783875) false).map Grid.toRows)
private def box27686_9_gram177_left : Option (Grid 12) := box27686_9_gram177_leftRows.map Grid.ofRows
private theorem box27686_9_gram177_left_eq : splitChild? row27686Orientation.signs box27686_9_gram177_run0 0 0 1 7 (-123738974783875) false = box27686_9_gram177_left := by decide +kernel

private def box27686_9_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram177_run0 0 0 1 7 (-123738974783875) true).map Grid.toRows)
private def box27686_9_gram177_right : Option (Grid 12) := box27686_9_gram177_rightRows.map Grid.ofRows
private theorem box27686_9_gram177_right_eq : splitChild? row27686Orientation.signs box27686_9_gram177_run0 0 0 1 7 (-123738974783875) true = box27686_9_gram177_right := by decide +kernel

private def box27686_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram177_left.bind (run row27686Orientation.signs 27 0x85b995b8b57395738573974095b8b39885a787a375a387939873b57385739073a35140319740b7a8b398b78398735371437175317031))).map Grid.toRows)
private def box27686_9_gram178_run0 : Option (Grid 12) := box27686_9_gram178_run0Rows.map Grid.ofRows
private theorem box27686_9_gram178_run0_eq : (box27686_9_gram177_left.bind (run row27686Orientation.signs 27 0x85b995b8b57395738573974095b8b39885a787a375a387939873b57385739073a35140319740b7a8b398b78398735371437175317031)) = box27686_9_gram178_run0 := by decide +kernel

private theorem box27686_9_gram178_run : box27686_9_gram177_left.bind (run row27686Orientation.signs 27 0x85b995b8b57395738573974095b8b39885a787a375a387939873b57385739073a35140319740b7a8b398b78398735371437175317031) = box27686_9_gram178_run0 :=
  box27686_9_gram178_run0_eq

def box27686_9_gram178 : Tree 12 := .close 27 0x85b995b8b57395738573974095b8b39885a787a375a387939873b57385739073a35140319740b7a8b398b78398735371437175317031
private theorem box27686_9_gram178_checked : box27686_9_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram178_run (by decide +kernel)

private def box27686_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram177_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b5735273b7a8b398ba83b78398739740b39887939873a27340313270974087a375a3a37143717031))).map Grid.toRows)
private def box27686_9_gram179_run0 : Option (Grid 12) := box27686_9_gram179_run0Rows.map Grid.ofRows
private theorem box27686_9_gram179_run0_eq : (box27686_9_gram177_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b5735273b7a8b398ba83b78398739740b39887939873a27340313270974087a375a3a37143717031)) = box27686_9_gram179_run0 := by decide +kernel

private theorem box27686_9_gram179_run : box27686_9_gram177_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b5735273b7a8b398ba83b78398739740b39887939873a27340313270974087a375a3a37143717031) = box27686_9_gram179_run0 :=
  box27686_9_gram179_run0_eq

def box27686_9_gram179 : Tree 12 := .close 22 0x52b6b2a3b5735273b7a8b398ba83b78398739740b39887939873a27340313270974087a375a3a37143717031
private theorem box27686_9_gram179_checked : box27686_9_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram177_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram179_run (by decide +kernel)

def box27686_9_gram177 : Tree 12 := .split 5 0x87a38793974070319840 1 7 (-123738974783875) box27686_9_gram178 box27686_9_gram179
private theorem box27686_9_gram177_checked : box27686_9_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram175_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram177_run box27686_9_gram177_left_eq box27686_9_gram177_right_eq box27686_9_gram178_checked box27686_9_gram179_checked

def box27686_9_gram175 : Tree 12 := .split 33 0x847184a78793984084a787938493984084a787938493984084a7879384938073984084a78793849398a3a940974087a380a39741a341a041403175a1a47143717031 3 7 (1031904567684) box27686_9_gram176 box27686_9_gram177
private theorem box27686_9_gram175_checked : box27686_9_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram173_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram175_run box27686_9_gram175_left_eq box27686_9_gram175_right_eq box27686_9_gram176_checked box27686_9_gram177_checked

def box27686_9_gram173 : Tree 12 := .split 6 0xa051507387a375a3a451a931 1 7 (-135438415910918) box27686_9_gram174 box27686_9_gram175
private theorem box27686_9_gram173_checked : box27686_9_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram173_run box27686_9_gram173_left_eq box27686_9_gram173_right_eq box27686_9_gram174_checked box27686_9_gram175_checked

private def box27686_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram172_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_9_gram180_run0 : Option (Grid 12) := box27686_9_gram180_run0Rows.map Grid.ofRows
private theorem box27686_9_gram180_run0_eq : (box27686_9_gram172_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_9_gram180_run0 := by decide +kernel

private theorem box27686_9_gram180_run : box27686_9_gram172_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_9_gram180_run0 :=
  box27686_9_gram180_run0_eq

def box27686_9_gram180 : Tree 12 := .close 1 0xa031
private theorem box27686_9_gram180_checked : box27686_9_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram172_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram180_run (by decide +kernel)

def box27686_9_gram172 : Tree 12 := .split 1 0x7031 1 10 (182236180419090) box27686_9_gram173 box27686_9_gram180
private theorem box27686_9_gram172_checked : box27686_9_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram162_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram172_run box27686_9_gram172_left_eq box27686_9_gram172_right_eq box27686_9_gram173_checked box27686_9_gram180_checked

def box27686_9_gram162 : Tree 12 := .split 2 0x43755471 3 7 (-11003575320874) box27686_9_gram163 box27686_9_gram172
private theorem box27686_9_gram162_checked : box27686_9_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram156_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram162_run box27686_9_gram162_left_eq box27686_9_gram162_right_eq box27686_9_gram163_checked box27686_9_gram172_checked

def box27686_9_gram156 : Tree 12 := .split 2 0x75a3a351 1 7 (-158837298165004) box27686_9_gram157 box27686_9_gram162
theorem box27686_9_gram156_checked : box27686_9_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram108_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram156_run box27686_9_gram156_left_eq box27686_9_gram156_right_eq box27686_9_gram157_checked box27686_9_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
