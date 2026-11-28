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
private def box27686_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram110_right.bind (run row27686Orientation.signs 2 0x75a3a351))).map Grid.toRows)
private def box27686_8_gram158_run0 : Option (Grid 12) := box27686_8_gram158_run0Rows.map Grid.ofRows
private theorem box27686_8_gram158_run0_eq : (box27686_8_gram110_right.bind (run row27686Orientation.signs 2 0x75a3a351)) = box27686_8_gram158_run0 := by decide +kernel

private theorem box27686_8_gram158_run : box27686_8_gram110_right.bind (run row27686Orientation.signs 2 0x75a3a351) = box27686_8_gram158_run0 :=
  box27686_8_gram158_run0_eq

private def box27686_8_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram158_run0 0 0 1 7 (-158563993521761) false).map Grid.toRows)
private def box27686_8_gram158_left : Option (Grid 12) := box27686_8_gram158_leftRows.map Grid.ofRows
private theorem box27686_8_gram158_left_eq : splitChild? row27686Orientation.signs box27686_8_gram158_run0 0 0 1 7 (-158563993521761) false = box27686_8_gram158_left := by decide +kernel

private def box27686_8_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram158_run0 0 0 1 7 (-158563993521761) true).map Grid.toRows)
private def box27686_8_gram158_right : Option (Grid 12) := box27686_8_gram158_rightRows.map Grid.ofRows
private theorem box27686_8_gram158_right_eq : splitChild? row27686Orientation.signs box27686_8_gram158_run0 0 0 1 7 (-158563993521761) true = box27686_8_gram158_right := by decide +kernel

private def box27686_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram158_left.bind (run row27686Orientation.signs 5 0x97405073735170417531))).map Grid.toRows)
private def box27686_8_gram159_run0 : Option (Grid 12) := box27686_8_gram159_run0Rows.map Grid.ofRows
private theorem box27686_8_gram159_run0_eq : (box27686_8_gram158_left.bind (run row27686Orientation.signs 5 0x97405073735170417531)) = box27686_8_gram159_run0 := by decide +kernel

private theorem box27686_8_gram159_run : box27686_8_gram158_left.bind (run row27686Orientation.signs 5 0x97405073735170417531) = box27686_8_gram159_run0 :=
  box27686_8_gram159_run0_eq

private def box27686_8_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram159_run0 0 0 1 10 (182007169120735) false).map Grid.toRows)
private def box27686_8_gram159_left : Option (Grid 12) := box27686_8_gram159_leftRows.map Grid.ofRows
private theorem box27686_8_gram159_left_eq : splitChild? row27686Orientation.signs box27686_8_gram159_run0 0 0 1 10 (182007169120735) false = box27686_8_gram159_left := by decide +kernel

private def box27686_8_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram159_run0 0 0 1 10 (182007169120735) true).map Grid.toRows)
private def box27686_8_gram159_right : Option (Grid 12) := box27686_8_gram159_rightRows.map Grid.ofRows
private theorem box27686_8_gram159_right_eq : splitChild? row27686Orientation.signs box27686_8_gram159_run0 0 0 1 10 (182007169120735) true = box27686_8_gram159_right := by decide +kernel

private def box27686_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram159_left.bind (run row27686Orientation.signs 21 0x984084a780a787a375a380a387938493a341a041704140319870a470437587a380a354a1a471a451a051))).map Grid.toRows)
private def box27686_8_gram160_run0 : Option (Grid 12) := box27686_8_gram160_run0Rows.map Grid.ofRows
private theorem box27686_8_gram160_run0_eq : (box27686_8_gram159_left.bind (run row27686Orientation.signs 21 0x984084a780a787a375a380a387938493a341a041704140319870a470437587a380a354a1a471a451a051)) = box27686_8_gram160_run0 := by decide +kernel

private theorem box27686_8_gram160_run : box27686_8_gram159_left.bind (run row27686Orientation.signs 21 0x984084a780a787a375a380a387938493a341a041704140319870a470437587a380a354a1a471a451a051) = box27686_8_gram160_run0 :=
  box27686_8_gram160_run0_eq

private def box27686_8_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram160_run0 0 0 1 7 (-178097781434317) false).map Grid.toRows)
private def box27686_8_gram160_left : Option (Grid 12) := box27686_8_gram160_leftRows.map Grid.ofRows
private theorem box27686_8_gram160_left_eq : splitChild? row27686Orientation.signs box27686_8_gram160_run0 0 0 1 7 (-178097781434317) false = box27686_8_gram160_left := by decide +kernel

private def box27686_8_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram160_run0 0 0 1 7 (-178097781434317) true).map Grid.toRows)
private def box27686_8_gram160_right : Option (Grid 12) := box27686_8_gram160_rightRows.map Grid.ofRows
private theorem box27686_8_gram160_right_eq : splitChild? row27686Orientation.signs box27686_8_gram160_run0 0 0 1 7 (-178097781434317) true = box27686_8_gram160_right := by decide +kernel

private def box27686_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram160_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_8_gram161_run0 : Option (Grid 12) := box27686_8_gram161_run0Rows.map Grid.ofRows
private theorem box27686_8_gram161_run0_eq : (box27686_8_gram160_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_8_gram161_run0 := by decide +kernel

private theorem box27686_8_gram161_run : box27686_8_gram160_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_8_gram161_run0 :=
  box27686_8_gram161_run0_eq

def box27686_8_gram161 : Tree 12 := .close 1 0x3071
private theorem box27686_8_gram161_checked : box27686_8_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram160_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram161_run (by decide +kernel)

private def box27686_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram160_right.bind (run row27686Orientation.signs 32 0xb793b7535371b3a9a9b8b7a8b37587a38793ba83b7839873b5737351a9709740b3a9b7a8b39887a375a3a983b78398739073a35170314031a97087a387939073537173519740437575a3a9839073a35153717031))).map Grid.toRows)
private def box27686_8_gram162_run0 : Option (Grid 12) := box27686_8_gram162_run0Rows.map Grid.ofRows
private theorem box27686_8_gram162_run0_eq : (box27686_8_gram160_right.bind (run row27686Orientation.signs 32 0xb793b7535371b3a9a9b8b7a8b37587a38793ba83b7839873b5737351a9709740b3a9b7a8b39887a375a3a983b78398739073a35170314031a97087a387939073537173519740437575a3a9839073a35153717031)) = box27686_8_gram162_run0 := by decide +kernel

private def box27686_8_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram162_run0.bind (run row27686Orientation.signs 10 0xb793b7535371b3a9a9b8b7a8b37587a38793ba83))).map Grid.toRows)
private def box27686_8_gram162_run32 : Option (Grid 12) := box27686_8_gram162_run32Rows.map Grid.ofRows
private theorem box27686_8_gram162_run32_eq : (box27686_8_gram162_run0.bind (run row27686Orientation.signs 10 0xb793b7535371b3a9a9b8b7a8b37587a38793ba83)) = box27686_8_gram162_run32 := by decide +kernel

private theorem box27686_8_gram162_run : box27686_8_gram160_right.bind (run row27686Orientation.signs 42 0xb793b7535371b3a9a9b8b7a8b37587a38793ba83b7839873b5737351a9709740b3a9b7a8b39887a375a3a983b78398739073a35170314031a97087a387939073537173519740437575a3a9839073a35153717031) = box27686_8_gram162_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb793b7535371b3a9a9b8b7a8b37587a38793ba83b7839873b5737351a9709740b3a9b7a8b39887a375a3a983b78398739073a35170314031a97087a387939073537173519740437575a3a9839073a35153717031 box27686_8_gram162_run0_eq (box27686_8_gram162_run32_eq)

def box27686_8_gram162 : Tree 12 := .close 42 0xb793b7535371b3a9a9b8b7a8b37587a38793ba83b7839873b5737351a9709740b3a9b7a8b39887a375a3a983b78398739073a35170314031a97087a387939073537173519740437575a3a9839073a35153717031
private theorem box27686_8_gram162_checked : box27686_8_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram160_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram162_run (by decide +kernel)

def box27686_8_gram160 : Tree 12 := .split 21 0x984084a780a787a375a380a387938493a341a041704140319870a470437587a380a354a1a471a451a051 1 7 (-178097781434317) box27686_8_gram161 box27686_8_gram162
private theorem box27686_8_gram160_checked : box27686_8_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram159_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram160_run box27686_8_gram160_left_eq box27686_8_gram160_right_eq box27686_8_gram161_checked box27686_8_gram162_checked

private def box27686_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram159_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_8_gram163_run0 : Option (Grid 12) := box27686_8_gram163_run0Rows.map Grid.ofRows
private theorem box27686_8_gram163_run0_eq : (box27686_8_gram159_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_8_gram163_run0 := by decide +kernel

private theorem box27686_8_gram163_run : box27686_8_gram159_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_8_gram163_run0 :=
  box27686_8_gram163_run0_eq

def box27686_8_gram163 : Tree 12 := .close 1 0xa031
private theorem box27686_8_gram163_checked : box27686_8_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram159_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram163_run (by decide +kernel)

def box27686_8_gram159 : Tree 12 := .split 5 0x97405073735170417531 1 10 (182007169120735) box27686_8_gram160 box27686_8_gram163
private theorem box27686_8_gram159_checked : box27686_8_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram158_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram159_run box27686_8_gram159_left_eq box27686_8_gram159_right_eq box27686_8_gram160_checked box27686_8_gram163_checked

private def box27686_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram158_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_8_gram164_run0 : Option (Grid 12) := box27686_8_gram164_run0Rows.map Grid.ofRows
private theorem box27686_8_gram164_run0_eq : (box27686_8_gram158_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_8_gram164_run0 := by decide +kernel

private theorem box27686_8_gram164_run : box27686_8_gram158_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_8_gram164_run0 :=
  box27686_8_gram164_run0_eq

private def box27686_8_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram164_run0 0 0 3 7 (-11435552781389) false).map Grid.toRows)
private def box27686_8_gram164_left : Option (Grid 12) := box27686_8_gram164_leftRows.map Grid.ofRows
private theorem box27686_8_gram164_left_eq : splitChild? row27686Orientation.signs box27686_8_gram164_run0 0 0 3 7 (-11435552781389) false = box27686_8_gram164_left := by decide +kernel

private def box27686_8_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram164_run0 0 0 3 7 (-11435552781389) true).map Grid.toRows)
private def box27686_8_gram164_right : Option (Grid 12) := box27686_8_gram164_rightRows.map Grid.ofRows
private theorem box27686_8_gram164_right_eq : splitChild? row27686Orientation.signs box27686_8_gram164_run0 0 0 3 7 (-11435552781389) true = box27686_8_gram164_right := by decide +kernel

private theorem box27686_8_gram165_run : box27686_8_gram164_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram164_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram164_left

private def box27686_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram164_left 0 0 1 10 (182007169120735) false).map Grid.toRows)
private def box27686_8_gram165_left : Option (Grid 12) := box27686_8_gram165_leftRows.map Grid.ofRows
private theorem box27686_8_gram165_left_eq : splitChild? row27686Orientation.signs box27686_8_gram164_left 0 0 1 10 (182007169120735) false = box27686_8_gram165_left := by decide +kernel

private def box27686_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram164_left 0 0 1 10 (182007169120735) true).map Grid.toRows)
private def box27686_8_gram165_right : Option (Grid 12) := box27686_8_gram165_rightRows.map Grid.ofRows
private theorem box27686_8_gram165_right_eq : splitChild? row27686Orientation.signs box27686_8_gram164_left 0 0 1 10 (182007169120735) true = box27686_8_gram165_right := by decide +kernel

private def box27686_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram165_left.bind (run row27686Orientation.signs 8 0x87a380a3a051a0415041a471a451a931))).map Grid.toRows)
private def box27686_8_gram166_run0 : Option (Grid 12) := box27686_8_gram166_run0Rows.map Grid.ofRows
private theorem box27686_8_gram166_run0_eq : (box27686_8_gram165_left.bind (run row27686Orientation.signs 8 0x87a380a3a051a0415041a471a451a931)) = box27686_8_gram166_run0 := by decide +kernel

private theorem box27686_8_gram166_run : box27686_8_gram165_left.bind (run row27686Orientation.signs 8 0x87a380a3a051a0415041a471a451a931) = box27686_8_gram166_run0 :=
  box27686_8_gram166_run0_eq

private def box27686_8_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram166_run0 0 0 1 7 (-135120817922786) false).map Grid.toRows)
private def box27686_8_gram166_left : Option (Grid 12) := box27686_8_gram166_leftRows.map Grid.ofRows
private theorem box27686_8_gram166_left_eq : splitChild? row27686Orientation.signs box27686_8_gram166_run0 0 0 1 7 (-135120817922786) false = box27686_8_gram166_left := by decide +kernel

private def box27686_8_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram166_run0 0 0 1 7 (-135120817922786) true).map Grid.toRows)
private def box27686_8_gram166_right : Option (Grid 12) := box27686_8_gram166_rightRows.map Grid.ofRows
private theorem box27686_8_gram166_right_eq : splitChild? row27686Orientation.signs box27686_8_gram166_run0 0 0 1 7 (-135120817922786) true = box27686_8_gram166_right := by decide +kernel

private def box27686_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram166_left.bind (run row27686Orientation.signs 18 0xb39898739840974084a780a387938493a341a04140319870a9409740a471437197417031))).map Grid.toRows)
private def box27686_8_gram167_run0 : Option (Grid 12) := box27686_8_gram167_run0Rows.map Grid.ofRows
private theorem box27686_8_gram167_run0_eq : (box27686_8_gram166_left.bind (run row27686Orientation.signs 18 0xb39898739840974084a780a387938493a341a04140319870a9409740a471437197417031)) = box27686_8_gram167_run0 := by decide +kernel

private theorem box27686_8_gram167_run : box27686_8_gram166_left.bind (run row27686Orientation.signs 18 0xb39898739840974084a780a387938493a341a04140319870a9409740a471437197417031) = box27686_8_gram167_run0 :=
  box27686_8_gram167_run0_eq

private def box27686_8_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram167_run0 0 0 3 7 (-23484769309228) false).map Grid.toRows)
private def box27686_8_gram167_left : Option (Grid 12) := box27686_8_gram167_leftRows.map Grid.ofRows
private theorem box27686_8_gram167_left_eq : splitChild? row27686Orientation.signs box27686_8_gram167_run0 0 0 3 7 (-23484769309228) false = box27686_8_gram167_left := by decide +kernel

private def box27686_8_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram167_run0 0 0 3 7 (-23484769309228) true).map Grid.toRows)
private def box27686_8_gram167_right : Option (Grid 12) := box27686_8_gram167_rightRows.map Grid.ofRows
private theorem box27686_8_gram167_right_eq : splitChild? row27686Orientation.signs box27686_8_gram167_run0 0 0 3 7 (-23484769309228) true = box27686_8_gram167_right := by decide +kernel

private def box27686_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram167_left.bind (run row27686Orientation.signs 16 0xa9b8ba98a983a9739873ba819740b198a38787a38793b1939873917390737031))).map Grid.toRows)
private def box27686_8_gram168_run0 : Option (Grid 12) := box27686_8_gram168_run0Rows.map Grid.ofRows
private theorem box27686_8_gram168_run0_eq : (box27686_8_gram167_left.bind (run row27686Orientation.signs 16 0xa9b8ba98a983a9739873ba819740b198a38787a38793b1939873917390737031)) = box27686_8_gram168_run0 := by decide +kernel

private theorem box27686_8_gram168_run : box27686_8_gram167_left.bind (run row27686Orientation.signs 16 0xa9b8ba98a983a9739873ba819740b198a38787a38793b1939873917390737031) = box27686_8_gram168_run0 :=
  box27686_8_gram168_run0_eq

def box27686_8_gram168 : Tree 12 := .close 16 0xa9b8ba98a983a9739873ba819740b198a38787a38793b1939873917390737031
private theorem box27686_8_gram168_checked : box27686_8_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram167_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram168_run (by decide +kernel)

private def box27686_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram167_right.bind (run row27686Orientation.signs 9 0x73a9a9b8ba819740b198b193987391737031))).map Grid.toRows)
private def box27686_8_gram169_run0 : Option (Grid 12) := box27686_8_gram169_run0Rows.map Grid.ofRows
private theorem box27686_8_gram169_run0_eq : (box27686_8_gram167_right.bind (run row27686Orientation.signs 9 0x73a9a9b8ba819740b198b193987391737031)) = box27686_8_gram169_run0 := by decide +kernel

private theorem box27686_8_gram169_run : box27686_8_gram167_right.bind (run row27686Orientation.signs 9 0x73a9a9b8ba819740b198b193987391737031) = box27686_8_gram169_run0 :=
  box27686_8_gram169_run0_eq

def box27686_8_gram169 : Tree 12 := .close 9 0x73a9a9b8ba819740b198b193987391737031
private theorem box27686_8_gram169_checked : box27686_8_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram167_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram169_run (by decide +kernel)

def box27686_8_gram167 : Tree 12 := .split 18 0xb39898739840974084a780a387938493a341a04140319870a9409740a471437197417031 3 7 (-23484769309228) box27686_8_gram168 box27686_8_gram169
private theorem box27686_8_gram167_checked : box27686_8_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram166_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram167_run box27686_8_gram167_left_eq box27686_8_gram167_right_eq box27686_8_gram168_checked box27686_8_gram169_checked

private def box27686_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram166_right.bind (run row27686Orientation.signs 18 0x9840847187a380a3879384939871a341a0414031a9409740914375a1a471437197417031))).map Grid.toRows)
private def box27686_8_gram170_run0 : Option (Grid 12) := box27686_8_gram170_run0Rows.map Grid.ofRows
private theorem box27686_8_gram170_run0_eq : (box27686_8_gram166_right.bind (run row27686Orientation.signs 18 0x9840847187a380a3879384939871a341a0414031a9409740914375a1a471437197417031)) = box27686_8_gram170_run0 := by decide +kernel

private theorem box27686_8_gram170_run : box27686_8_gram166_right.bind (run row27686Orientation.signs 18 0x9840847187a380a3879384939871a341a0414031a9409740914375a1a471437197417031) = box27686_8_gram170_run0 :=
  box27686_8_gram170_run0_eq

private def box27686_8_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram170_run0 0 0 3 7 (-23484769309228) false).map Grid.toRows)
private def box27686_8_gram170_left : Option (Grid 12) := box27686_8_gram170_leftRows.map Grid.ofRows
private theorem box27686_8_gram170_left_eq : splitChild? row27686Orientation.signs box27686_8_gram170_run0 0 0 3 7 (-23484769309228) false = box27686_8_gram170_left := by decide +kernel

private def box27686_8_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram170_run0 0 0 3 7 (-23484769309228) true).map Grid.toRows)
private def box27686_8_gram170_right : Option (Grid 12) := box27686_8_gram170_rightRows.map Grid.ofRows
private theorem box27686_8_gram170_right_eq : splitChild? row27686Orientation.signs box27686_8_gram170_run0 0 0 3 7 (-23484769309228) true = box27686_8_gram170_right := by decide +kernel

private def box27686_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram170_left.bind (run row27686Orientation.signs 23 0xb793b753b3a9a9b8b7a8b375a973b573ba81b781b198b7948793b193978398739740b39887a398739173a3717031))).map Grid.toRows)
private def box27686_8_gram171_run0 : Option (Grid 12) := box27686_8_gram171_run0Rows.map Grid.ofRows
private theorem box27686_8_gram171_run0_eq : (box27686_8_gram170_left.bind (run row27686Orientation.signs 23 0xb793b753b3a9a9b8b7a8b375a973b573ba81b781b198b7948793b193978398739740b39887a398739173a3717031)) = box27686_8_gram171_run0 := by decide +kernel

private theorem box27686_8_gram171_run : box27686_8_gram170_left.bind (run row27686Orientation.signs 23 0xb793b753b3a9a9b8b7a8b375a973b573ba81b781b198b7948793b193978398739740b39887a398739173a3717031) = box27686_8_gram171_run0 :=
  box27686_8_gram171_run0_eq

def box27686_8_gram171 : Tree 12 := .close 23 0xb793b753b3a9a9b8b7a8b375a973b573ba81b781b198b7948793b193978398739740b39887a398739173a3717031
private theorem box27686_8_gram171_checked : box27686_8_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram170_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram171_run (by decide +kernel)

private def box27686_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram170_right.bind (run row27686Orientation.signs 21 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a97398735273917332709740b39898737031))).map Grid.toRows)
private def box27686_8_gram172_run0 : Option (Grid 12) := box27686_8_gram172_run0Rows.map Grid.ofRows
private theorem box27686_8_gram172_run0_eq : (box27686_8_gram170_right.bind (run row27686Orientation.signs 21 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a97398735273917332709740b39898737031)) = box27686_8_gram172_run0 := by decide +kernel

private theorem box27686_8_gram172_run : box27686_8_gram170_right.bind (run row27686Orientation.signs 21 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a97398735273917332709740b39898737031) = box27686_8_gram172_run0 :=
  box27686_8_gram172_run0_eq

def box27686_8_gram172 : Tree 12 := .close 21 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a97398735273917332709740b39898737031
private theorem box27686_8_gram172_checked : box27686_8_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram170_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram172_run (by decide +kernel)

def box27686_8_gram170 : Tree 12 := .split 18 0x9840847187a380a3879384939871a341a0414031a9409740914375a1a471437197417031 3 7 (-23484769309228) box27686_8_gram171 box27686_8_gram172
private theorem box27686_8_gram170_checked : box27686_8_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram166_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram170_run box27686_8_gram170_left_eq box27686_8_gram170_right_eq box27686_8_gram171_checked box27686_8_gram172_checked

def box27686_8_gram166 : Tree 12 := .split 8 0x87a380a3a051a0415041a471a451a931 1 7 (-135120817922786) box27686_8_gram167 box27686_8_gram170
private theorem box27686_8_gram166_checked : box27686_8_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram165_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram166_run box27686_8_gram166_left_eq box27686_8_gram166_right_eq box27686_8_gram167_checked box27686_8_gram170_checked

private def box27686_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram165_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_8_gram173_run0 : Option (Grid 12) := box27686_8_gram173_run0Rows.map Grid.ofRows
private theorem box27686_8_gram173_run0_eq : (box27686_8_gram165_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_8_gram173_run0 := by decide +kernel

private theorem box27686_8_gram173_run : box27686_8_gram165_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_8_gram173_run0 :=
  box27686_8_gram173_run0_eq

def box27686_8_gram173 : Tree 12 := .close 1 0xa031
private theorem box27686_8_gram173_checked : box27686_8_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram165_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram173_run (by decide +kernel)

def box27686_8_gram165 : Tree 12 := .split 0 0x0 1 10 (182007169120735) box27686_8_gram166 box27686_8_gram173
private theorem box27686_8_gram165_checked : box27686_8_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram165_run box27686_8_gram165_left_eq box27686_8_gram165_right_eq box27686_8_gram166_checked box27686_8_gram173_checked

private def box27686_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram164_right.bind (run row27686Orientation.signs 1 0x9541))).map Grid.toRows)
private def box27686_8_gram174_run0 : Option (Grid 12) := box27686_8_gram174_run0Rows.map Grid.ofRows
private theorem box27686_8_gram174_run0_eq : (box27686_8_gram164_right.bind (run row27686Orientation.signs 1 0x9541)) = box27686_8_gram174_run0 := by decide +kernel

private theorem box27686_8_gram174_run : box27686_8_gram164_right.bind (run row27686Orientation.signs 1 0x9541) = box27686_8_gram174_run0 :=
  box27686_8_gram174_run0_eq

private def box27686_8_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram174_run0 0 0 1 10 (182007169120735) false).map Grid.toRows)
private def box27686_8_gram174_left : Option (Grid 12) := box27686_8_gram174_leftRows.map Grid.ofRows
private theorem box27686_8_gram174_left_eq : splitChild? row27686Orientation.signs box27686_8_gram174_run0 0 0 1 10 (182007169120735) false = box27686_8_gram174_left := by decide +kernel

private def box27686_8_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram174_run0 0 0 1 10 (182007169120735) true).map Grid.toRows)
private def box27686_8_gram174_right : Option (Grid 12) := box27686_8_gram174_rightRows.map Grid.ofRows
private theorem box27686_8_gram174_right_eq : splitChild? row27686Orientation.signs box27686_8_gram174_run0 0 0 1 10 (182007169120735) true = box27686_8_gram174_right := by decide +kernel

private def box27686_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram174_left.bind (run row27686Orientation.signs 6 0x87a375a3a341a451a051a931))).map Grid.toRows)
private def box27686_8_gram175_run0 : Option (Grid 12) := box27686_8_gram175_run0Rows.map Grid.ofRows
private theorem box27686_8_gram175_run0_eq : (box27686_8_gram174_left.bind (run row27686Orientation.signs 6 0x87a375a3a341a451a051a931)) = box27686_8_gram175_run0 := by decide +kernel

private theorem box27686_8_gram175_run : box27686_8_gram174_left.bind (run row27686Orientation.signs 6 0x87a375a3a341a451a051a931) = box27686_8_gram175_run0 :=
  box27686_8_gram175_run0_eq

private def box27686_8_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram175_run0 0 0 1 7 (-135120817922786) false).map Grid.toRows)
private def box27686_8_gram175_left : Option (Grid 12) := box27686_8_gram175_leftRows.map Grid.ofRows
private theorem box27686_8_gram175_left_eq : splitChild? row27686Orientation.signs box27686_8_gram175_run0 0 0 1 7 (-135120817922786) false = box27686_8_gram175_left := by decide +kernel

private def box27686_8_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram175_run0 0 0 1 7 (-135120817922786) true).map Grid.toRows)
private def box27686_8_gram175_right : Option (Grid 12) := box27686_8_gram175_rightRows.map Grid.ofRows
private theorem box27686_8_gram175_right_eq : splitChild? row27686Orientation.signs box27686_8_gram175_run0 0 0 1 7 (-135120817922786) true = box27686_8_gram175_right := by decide +kernel

private def box27686_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram175_left.bind (run row27686Orientation.signs 32 0xb175b574b17475b3b793b493b7539740b3a9a9b8b7a8b3754375b184705475a3ba81b781a351a940b7a8b19891a587938493b19398739573ba81547153714031a940974095b8b3754375705487a375a3b193b783b57385739073a351a05150314031b39885a791a5b375b7839873b57395735371b7a8b3984375705487a375a38793b7839873a3519740547153714031984084a74375705487a375a387938493a97391739073a3519870a9409740a07380735073a47154715371974175317031))).map Grid.toRows)
private def box27686_8_gram176_run0 : Option (Grid 12) := box27686_8_gram176_run0Rows.map Grid.ofRows
private theorem box27686_8_gram176_run0_eq : (box27686_8_gram175_left.bind (run row27686Orientation.signs 32 0xb175b574b17475b3b793b493b7539740b3a9a9b8b7a8b3754375b184705475a3ba81b781a351a940b7a8b19891a587938493b19398739573ba81547153714031a940974095b8b3754375705487a375a3b193b783b57385739073a351a05150314031b39885a791a5b375b7839873b57395735371b7a8b3984375705487a375a38793b7839873a3519740547153714031984084a74375705487a375a387938493a97391739073a3519870a9409740a07380735073a47154715371974175317031)) = box27686_8_gram176_run0 := by decide +kernel

private def box27686_8_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram176_run0.bind (run row27686Orientation.signs 32 0xb175b574b17475b3b793b493b7539740b3a9a9b8b7a8b3754375b184705475a3ba81b781a351a940b7a8b19891a587938493b19398739573ba81547153714031a940974095b8b3754375705487a375a3b193b783b57385739073a351a05150314031b39885a791a5b375b7839873b57395735371b7a8b3984375705487a375a3))).map Grid.toRows)
private def box27686_8_gram176_run32 : Option (Grid 12) := box27686_8_gram176_run32Rows.map Grid.ofRows
private theorem box27686_8_gram176_run32_eq : (box27686_8_gram176_run0.bind (run row27686Orientation.signs 32 0xb175b574b17475b3b793b493b7539740b3a9a9b8b7a8b3754375b184705475a3ba81b781a351a940b7a8b19891a587938493b19398739573ba81547153714031a940974095b8b3754375705487a375a3b193b783b57385739073a351a05150314031b39885a791a5b375b7839873b57395735371b7a8b3984375705487a375a3)) = box27686_8_gram176_run32 := by decide +kernel

private def box27686_8_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram176_run32.bind (run row27686Orientation.signs 32 0xb175b574b17475b3b793b493b7539740b3a9a9b8b7a8b3754375b184705475a3ba81b781a351a940b7a8b19891a587938493b19398739573ba81547153714031))).map Grid.toRows)
private def box27686_8_gram176_run64 : Option (Grid 12) := box27686_8_gram176_run64Rows.map Grid.ofRows
private theorem box27686_8_gram176_run64_eq : (box27686_8_gram176_run32.bind (run row27686Orientation.signs 32 0xb175b574b17475b3b793b493b7539740b3a9a9b8b7a8b3754375b184705475a3ba81b781a351a940b7a8b19891a587938493b19398739573ba81547153714031)) = box27686_8_gram176_run64 := by decide +kernel

private theorem box27686_8_gram176_run : box27686_8_gram175_left.bind (run row27686Orientation.signs 96 0xb175b574b17475b3b793b493b7539740b3a9a9b8b7a8b3754375b184705475a3ba81b781a351a940b7a8b19891a587938493b19398739573ba81547153714031a940974095b8b3754375705487a375a3b193b783b57385739073a351a05150314031b39885a791a5b375b7839873b57395735371b7a8b3984375705487a375a38793b7839873a3519740547153714031984084a74375705487a375a387938493a97391739073a3519870a9409740a07380735073a47154715371974175317031) = box27686_8_gram176_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0xb175b574b17475b3b793b493b7539740b3a9a9b8b7a8b3754375b184705475a3ba81b781a351a940b7a8b19891a587938493b19398739573ba81547153714031a940974095b8b3754375705487a375a3b193b783b57385739073a351a05150314031b39885a791a5b375b7839873b57395735371b7a8b3984375705487a375a38793b7839873a3519740547153714031984084a74375705487a375a387938493a97391739073a3519870a9409740a07380735073a47154715371974175317031 box27686_8_gram176_run0_eq (run_from_eq row27686Orientation.signs 32 32 0xb175b574b17475b3b793b493b7539740b3a9a9b8b7a8b3754375b184705475a3ba81b781a351a940b7a8b19891a587938493b19398739573ba81547153714031a940974095b8b3754375705487a375a3b193b783b57385739073a351a05150314031b39885a791a5b375b7839873b57395735371b7a8b3984375705487a375a3 box27686_8_gram176_run32_eq (box27686_8_gram176_run64_eq))

def box27686_8_gram176 : Tree 12 := .close 96 0xb175b574b17475b3b793b493b7539740b3a9a9b8b7a8b3754375b184705475a3ba81b781a351a940b7a8b19891a587938493b19398739573ba81547153714031a940974095b8b3754375705487a375a3b193b783b57385739073a351a05150314031b39885a791a5b375b7839873b57395735371b7a8b3984375705487a375a38793b7839873a3519740547153714031984084a74375705487a375a387938493a97391739073a3519870a9409740a07380735073a47154715371974175317031
private theorem box27686_8_gram176_checked : box27686_8_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram176_run (by decide +kernel)

private def box27686_8_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram175_right.bind (run row27686Orientation.signs 29 0x9840847184a78793984084a787938493984084a787938493984084a78793849398719173a9409740914080a3a041403175a1a471437197417031))).map Grid.toRows)
private def box27686_8_gram177_run0 : Option (Grid 12) := box27686_8_gram177_run0Rows.map Grid.ofRows
private theorem box27686_8_gram177_run0_eq : (box27686_8_gram175_right.bind (run row27686Orientation.signs 29 0x9840847184a78793984084a787938493984084a787938493984084a78793849398719173a9409740914080a3a041403175a1a471437197417031)) = box27686_8_gram177_run0 := by decide +kernel

private theorem box27686_8_gram177_run : box27686_8_gram175_right.bind (run row27686Orientation.signs 29 0x9840847184a78793984084a787938493984084a787938493984084a78793849398719173a9409740914080a3a041403175a1a471437197417031) = box27686_8_gram177_run0 :=
  box27686_8_gram177_run0_eq

private def box27686_8_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram177_run0 0 0 3 7 (613663746450) false).map Grid.toRows)
private def box27686_8_gram177_left : Option (Grid 12) := box27686_8_gram177_leftRows.map Grid.ofRows
private theorem box27686_8_gram177_left_eq : splitChild? row27686Orientation.signs box27686_8_gram177_run0 0 0 3 7 (613663746450) false = box27686_8_gram177_left := by decide +kernel

private def box27686_8_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram177_run0 0 0 3 7 (613663746450) true).map Grid.toRows)
private def box27686_8_gram177_right : Option (Grid 12) := box27686_8_gram177_rightRows.map Grid.ofRows
private theorem box27686_8_gram177_right_eq : splitChild? row27686Orientation.signs box27686_8_gram177_run0 0 0 3 7 (613663746450) true = box27686_8_gram177_right := by decide +kernel

private def box27686_8_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram177_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b781b198b39752b6b375b265917497a38793b573a9b8b7a8b39852b69873b573ba81b7819740b7a8b1988793b193917381739073ba819740b398b375b7948793b193b78397839873b57352739173817390739740b398b79487a38793b783978398739073a341403132709840974087a3849343717031))).map Grid.toRows)
private def box27686_8_gram178_run0 : Option (Grid 12) := box27686_8_gram178_run0Rows.map Grid.ofRows
private theorem box27686_8_gram178_run0_eq : (box27686_8_gram177_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b781b198b39752b6b375b265917497a38793b573a9b8b7a8b39852b69873b573ba81b7819740b7a8b1988793b193917381739073ba819740b398b375b7948793b193b78397839873b57352739173817390739740b398b79487a38793b783978398739073a341403132709840974087a3849343717031)) = box27686_8_gram178_run0 := by decide +kernel

private def box27686_8_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram178_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b781b198b39752b6b375b265917497a38793b573a9b8b7a8b39852b69873b573ba81b7819740b7a8b1988793b193917381739073ba81))).map Grid.toRows)
private def box27686_8_gram178_run32 : Option (Grid 12) := box27686_8_gram178_run32Rows.map Grid.ofRows
private theorem box27686_8_gram178_run32_eq : (box27686_8_gram178_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b781b198b39752b6b375b265917497a38793b573a9b8b7a8b39852b69873b573ba81b7819740b7a8b1988793b193917381739073ba81)) = box27686_8_gram178_run32 := by decide +kernel

private theorem box27686_8_gram178_run : box27686_8_gram177_left.bind (run row27686Orientation.signs 64 0xb265b573b273b753b732b781b198b39752b6b375b265917497a38793b573a9b8b7a8b39852b69873b573ba81b7819740b7a8b1988793b193917381739073ba819740b398b375b7948793b193b78397839873b57352739173817390739740b398b79487a38793b783978398739073a341403132709840974087a3849343717031) = box27686_8_gram178_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb265b573b273b753b732b781b198b39752b6b375b265917497a38793b573a9b8b7a8b39852b69873b573ba81b7819740b7a8b1988793b193917381739073ba819740b398b375b7948793b193b78397839873b57352739173817390739740b398b79487a38793b783978398739073a341403132709840974087a3849343717031 box27686_8_gram178_run0_eq (box27686_8_gram178_run32_eq)

def box27686_8_gram178 : Tree 12 := .close 64 0xb265b573b273b753b732b781b198b39752b6b375b265917497a38793b573a9b8b7a8b39852b69873b573ba81b7819740b7a8b1988793b193917381739073ba819740b398b375b7948793b193b78397839873b57352739173817390739740b398b79487a38793b783978398739073a341403132709840974087a3849343717031
private theorem box27686_8_gram178_checked : box27686_8_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram178_run (by decide +kernel)

private def box27686_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram177_right.bind (run row27686Orientation.signs 15 0xb39887a387939873a3519740879390735371974087a375a3a35153717031))).map Grid.toRows)
private def box27686_8_gram179_run0 : Option (Grid 12) := box27686_8_gram179_run0Rows.map Grid.ofRows
private theorem box27686_8_gram179_run0_eq : (box27686_8_gram177_right.bind (run row27686Orientation.signs 15 0xb39887a387939873a3519740879390735371974087a375a3a35153717031)) = box27686_8_gram179_run0 := by decide +kernel

private theorem box27686_8_gram179_run : box27686_8_gram177_right.bind (run row27686Orientation.signs 15 0xb39887a387939873a3519740879390735371974087a375a3a35153717031) = box27686_8_gram179_run0 :=
  box27686_8_gram179_run0_eq

private def box27686_8_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram179_run0 0 0 1 7 (-123399230123299) false).map Grid.toRows)
private def box27686_8_gram179_left : Option (Grid 12) := box27686_8_gram179_leftRows.map Grid.ofRows
private theorem box27686_8_gram179_left_eq : splitChild? row27686Orientation.signs box27686_8_gram179_run0 0 0 1 7 (-123399230123299) false = box27686_8_gram179_left := by decide +kernel

private def box27686_8_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram179_run0 0 0 1 7 (-123399230123299) true).map Grid.toRows)
private def box27686_8_gram179_right : Option (Grid 12) := box27686_8_gram179_rightRows.map Grid.ofRows
private theorem box27686_8_gram179_right_eq : splitChild? row27686Orientation.signs box27686_8_gram179_run0 0 0 1 7 (-123399230123299) true = box27686_8_gram179_right := by decide +kernel

private def box27686_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram179_left.bind (run row27686Orientation.signs 24 0x758385b995b885a787a375a387939873b57395738573a3519740b7a8b39887a375a3b78398739073a371537175317031))).map Grid.toRows)
private def box27686_8_gram180_run0 : Option (Grid 12) := box27686_8_gram180_run0Rows.map Grid.ofRows
private theorem box27686_8_gram180_run0_eq : (box27686_8_gram179_left.bind (run row27686Orientation.signs 24 0x758385b995b885a787a375a387939873b57395738573a3519740b7a8b39887a375a3b78398739073a371537175317031)) = box27686_8_gram180_run0 := by decide +kernel

private theorem box27686_8_gram180_run : box27686_8_gram179_left.bind (run row27686Orientation.signs 24 0x758385b995b885a787a375a387939873b57395738573a3519740b7a8b39887a375a3b78398739073a371537175317031) = box27686_8_gram180_run0 :=
  box27686_8_gram180_run0_eq

def box27686_8_gram180 : Tree 12 := .close 24 0x758385b995b885a787a375a387939873b57395738573a3519740b7a8b39887a375a3b78398739073a371537175317031
private theorem box27686_8_gram180_checked : box27686_8_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram179_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram180_run (by decide +kernel)

private def box27686_8_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram179_right.bind (run row27686Orientation.signs 32 0xb265b573b253b562b7a8b39852b6b265b2a39873b5735273ba329740b398b375b265b79475a397839873b573a27352735371403132709740b7a887a375a3b783a371537143717031))).map Grid.toRows)
private def box27686_8_gram181_run0 : Option (Grid 12) := box27686_8_gram181_run0Rows.map Grid.ofRows
private theorem box27686_8_gram181_run0_eq : (box27686_8_gram179_right.bind (run row27686Orientation.signs 32 0xb265b573b253b562b7a8b39852b6b265b2a39873b5735273ba329740b398b375b265b79475a397839873b573a27352735371403132709740b7a887a375a3b783a371537143717031)) = box27686_8_gram181_run0 := by decide +kernel

private def box27686_8_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram181_run0.bind (run row27686Orientation.signs 4 0xb265b573b253b562))).map Grid.toRows)
private def box27686_8_gram181_run32 : Option (Grid 12) := box27686_8_gram181_run32Rows.map Grid.ofRows
private theorem box27686_8_gram181_run32_eq : (box27686_8_gram181_run0.bind (run row27686Orientation.signs 4 0xb265b573b253b562)) = box27686_8_gram181_run32 := by decide +kernel

private theorem box27686_8_gram181_run : box27686_8_gram179_right.bind (run row27686Orientation.signs 36 0xb265b573b253b562b7a8b39852b6b265b2a39873b5735273ba329740b398b375b265b79475a397839873b573a27352735371403132709740b7a887a375a3b783a371537143717031) = box27686_8_gram181_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb265b573b253b562b7a8b39852b6b265b2a39873b5735273ba329740b398b375b265b79475a397839873b573a27352735371403132709740b7a887a375a3b783a371537143717031 box27686_8_gram181_run0_eq (box27686_8_gram181_run32_eq)

def box27686_8_gram181 : Tree 12 := .close 36 0xb265b573b253b562b7a8b39852b6b265b2a39873b5735273ba329740b398b375b265b79475a397839873b573a27352735371403132709740b7a887a375a3b783a371537143717031
private theorem box27686_8_gram181_checked : box27686_8_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram179_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram181_run (by decide +kernel)

def box27686_8_gram179 : Tree 12 := .split 15 0xb39887a387939873a3519740879390735371974087a375a3a35153717031 1 7 (-123399230123299) box27686_8_gram180 box27686_8_gram181
private theorem box27686_8_gram179_checked : box27686_8_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram177_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram179_run box27686_8_gram179_left_eq box27686_8_gram179_right_eq box27686_8_gram180_checked box27686_8_gram181_checked

def box27686_8_gram177 : Tree 12 := .split 29 0x9840847184a78793984084a787938493984084a787938493984084a78793849398719173a9409740914080a3a041403175a1a471437197417031 3 7 (613663746450) box27686_8_gram178 box27686_8_gram179
private theorem box27686_8_gram177_checked : box27686_8_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram175_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram177_run box27686_8_gram177_left_eq box27686_8_gram177_right_eq box27686_8_gram178_checked box27686_8_gram179_checked

def box27686_8_gram175 : Tree 12 := .split 6 0x87a375a3a341a451a051a931 1 7 (-135120817922786) box27686_8_gram176 box27686_8_gram177
private theorem box27686_8_gram175_checked : box27686_8_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram174_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram175_run box27686_8_gram175_left_eq box27686_8_gram175_right_eq box27686_8_gram176_checked box27686_8_gram177_checked

private def box27686_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram174_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_8_gram182_run0 : Option (Grid 12) := box27686_8_gram182_run0Rows.map Grid.ofRows
private theorem box27686_8_gram182_run0_eq : (box27686_8_gram174_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_8_gram182_run0 := by decide +kernel

private theorem box27686_8_gram182_run : box27686_8_gram174_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_8_gram182_run0 :=
  box27686_8_gram182_run0_eq

def box27686_8_gram182 : Tree 12 := .close 1 0xa031
private theorem box27686_8_gram182_checked : box27686_8_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram174_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram182_run (by decide +kernel)

def box27686_8_gram174 : Tree 12 := .split 1 0x9541 1 10 (182007169120735) box27686_8_gram175 box27686_8_gram182
private theorem box27686_8_gram174_checked : box27686_8_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram174_run box27686_8_gram174_left_eq box27686_8_gram174_right_eq box27686_8_gram175_checked box27686_8_gram182_checked

def box27686_8_gram164 : Tree 12 := .split 2 0x43755471 3 7 (-11435552781389) box27686_8_gram165 box27686_8_gram174
private theorem box27686_8_gram164_checked : box27686_8_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram158_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram164_run box27686_8_gram164_left_eq box27686_8_gram164_right_eq box27686_8_gram165_checked box27686_8_gram174_checked

def box27686_8_gram158 : Tree 12 := .split 2 0x75a3a351 1 7 (-158563993521761) box27686_8_gram159 box27686_8_gram164
theorem box27686_8_gram158_checked : box27686_8_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram110_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram158_run box27686_8_gram158_left_eq box27686_8_gram158_right_eq box27686_8_gram159_checked box27686_8_gram164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
