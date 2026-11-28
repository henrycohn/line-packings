module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_7_gram159_run : box36653_7_gram158_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram158_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram158_left

private def box36653_7_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram158_left 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram159_left : Option (Grid 11) := box36653_7_gram159_leftRows.map Grid.ofRows
private theorem box36653_7_gram159_left_eq : splitChild? row36653Orientation.signs box36653_7_gram158_left 0 0 5 8 (-146971197012410) false = box36653_7_gram159_left := by decide +kernel

private def box36653_7_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram158_left 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram159_right : Option (Grid 11) := box36653_7_gram159_rightRows.map Grid.ofRows
private theorem box36653_7_gram159_right_eq : splitChild? row36653Orientation.signs box36653_7_gram158_left 0 0 5 8 (-146971197012410) true = box36653_7_gram159_right := by decide +kernel

private def box36653_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram159_left.bind (run row36653Orientation.signs 8 0x605265206184a1546052405165a854a881a5))).map Grid.toRows)
private def box36653_7_gram160_run0 : Option (Grid 11) := box36653_7_gram160_run0Rows.map Grid.ofRows
private theorem box36653_7_gram160_run0_eq : (box36653_7_gram159_left.bind (run row36653Orientation.signs 8 0x605265206184a1546052405165a854a881a5)) = box36653_7_gram160_run0 := by decide +kernel

private def box36653_7_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram160_run0.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_7_gram160_run8 : Option (Grid 11) := box36653_7_gram160_run8Rows.map Grid.ofRows
private theorem box36653_7_gram160_run8_eq : (box36653_7_gram160_run0.bind (run row36653Orientation.signs 1 0x6052)) = box36653_7_gram160_run8 := by decide +kernel

private theorem box36653_7_gram160_run : box36653_7_gram159_left.bind (run row36653Orientation.signs 9 0x605265206184a1546052405165a854a881a5) = box36653_7_gram160_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x605265206184a1546052405165a854a881a5 box36653_7_gram160_run0_eq (box36653_7_gram160_run8_eq)

private def box36653_7_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram160_run8 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram160_left : Option (Grid 11) := box36653_7_gram160_leftRows.map Grid.ofRows
private theorem box36653_7_gram160_left_eq : splitChild? row36653Orientation.signs box36653_7_gram160_run8 0 0 0 5 (172313925735362) false = box36653_7_gram160_left := by decide +kernel

private def box36653_7_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram160_run8 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram160_right : Option (Grid 11) := box36653_7_gram160_rightRows.map Grid.ofRows
private theorem box36653_7_gram160_right_eq : splitChild? row36653Orientation.signs box36653_7_gram160_run8 0 0 0 5 (172313925735362) true = box36653_7_gram160_right := by decide +kernel

private def box36653_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram160_left.bind (run row36653Orientation.signs 8 0x6480643040868063605264a06520a685a0836052a0516520))).map Grid.toRows)
private def box36653_7_gram161_run0 : Option (Grid 11) := box36653_7_gram161_run0Rows.map Grid.ofRows
private theorem box36653_7_gram161_run0_eq : (box36653_7_gram160_left.bind (run row36653Orientation.signs 8 0x6480643040868063605264a06520a685a0836052a0516520)) = box36653_7_gram161_run0 := by decide +kernel

private def box36653_7_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram161_run0.bind (run row36653Orientation.signs 4 0x6480643040868063))).map Grid.toRows)
private def box36653_7_gram161_run8 : Option (Grid 11) := box36653_7_gram161_run8Rows.map Grid.ofRows
private theorem box36653_7_gram161_run8_eq : (box36653_7_gram161_run0.bind (run row36653Orientation.signs 4 0x6480643040868063)) = box36653_7_gram161_run8 := by decide +kernel

private theorem box36653_7_gram161_run : box36653_7_gram160_left.bind (run row36653Orientation.signs 12 0x6480643040868063605264a06520a685a0836052a0516520) = box36653_7_gram161_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x6480643040868063605264a06520a685a0836052a0516520 box36653_7_gram161_run0_eq (box36653_7_gram161_run8_eq)

def box36653_7_gram161 : Tree 11 := .close 12 0x6480643040868063605264a06520a685a0836052a0516520
private theorem box36653_7_gram161_checked : box36653_7_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram160_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram161_run (by decide +kernel)

private def box36653_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram160_right.bind (run row36653Orientation.signs 8 0x4083406343616480638031803160612064a8a68580636052405121506520))).map Grid.toRows)
private def box36653_7_gram162_run0 : Option (Grid 11) := box36653_7_gram162_run0Rows.map Grid.ofRows
private theorem box36653_7_gram162_run0_eq : (box36653_7_gram160_right.bind (run row36653Orientation.signs 8 0x4083406343616480638031803160612064a8a68580636052405121506520)) = box36653_7_gram162_run0 := by decide +kernel

private def box36653_7_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram162_run0.bind (run row36653Orientation.signs 7 0x4083406343616480638031803160))).map Grid.toRows)
private def box36653_7_gram162_run8 : Option (Grid 11) := box36653_7_gram162_run8Rows.map Grid.ofRows
private theorem box36653_7_gram162_run8_eq : (box36653_7_gram162_run0.bind (run row36653Orientation.signs 7 0x4083406343616480638031803160)) = box36653_7_gram162_run8 := by decide +kernel

private theorem box36653_7_gram162_run : box36653_7_gram160_right.bind (run row36653Orientation.signs 15 0x4083406343616480638031803160612064a8a68580636052405121506520) = box36653_7_gram162_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x4083406343616480638031803160612064a8a68580636052405121506520 box36653_7_gram162_run0_eq (box36653_7_gram162_run8_eq)

def box36653_7_gram162 : Tree 11 := .close 15 0x4083406343616480638031803160612064a8a68580636052405121506520
private theorem box36653_7_gram162_checked : box36653_7_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram160_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram162_run (by decide +kernel)

def box36653_7_gram160 : Tree 11 := .split 9 0x605265206184a1546052405165a854a881a5 0 5 (172313925735362) box36653_7_gram161 box36653_7_gram162
private theorem box36653_7_gram160_checked : box36653_7_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram159_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram160_run box36653_7_gram160_left_eq box36653_7_gram160_right_eq box36653_7_gram161_checked box36653_7_gram162_checked

private def box36653_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram159_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_7_gram163_run0 : Option (Grid 11) := box36653_7_gram163_run0Rows.map Grid.ofRows
private theorem box36653_7_gram163_run0_eq : (box36653_7_gram159_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_7_gram163_run0 := by decide +kernel

private theorem box36653_7_gram163_run : box36653_7_gram159_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_7_gram163_run0 :=
  box36653_7_gram163_run0_eq

private def box36653_7_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram163_run0 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram163_left : Option (Grid 11) := box36653_7_gram163_leftRows.map Grid.ofRows
private theorem box36653_7_gram163_left_eq : splitChild? row36653Orientation.signs box36653_7_gram163_run0 0 0 0 5 (172313925735362) false = box36653_7_gram163_left := by decide +kernel

private def box36653_7_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram163_run0 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram163_right : Option (Grid 11) := box36653_7_gram163_rightRows.map Grid.ofRows
private theorem box36653_7_gram163_right_eq : splitChild? row36653Orientation.signs box36653_7_gram163_run0 0 0 0 5 (172313925735362) true = box36653_7_gram163_right := by decide +kernel

private def box36653_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram163_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram164_run0 : Option (Grid 11) := box36653_7_gram164_run0Rows.map Grid.ofRows
private theorem box36653_7_gram164_run0_eq : (box36653_7_gram163_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram164_run0 := by decide +kernel

private theorem box36653_7_gram164_run : box36653_7_gram163_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram164_run0 :=
  box36653_7_gram164_run0_eq

private def box36653_7_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram164_run0 0 0 0 8 (20257553397646) false).map Grid.toRows)
private def box36653_7_gram164_left : Option (Grid 11) := box36653_7_gram164_leftRows.map Grid.ofRows
private theorem box36653_7_gram164_left_eq : splitChild? row36653Orientation.signs box36653_7_gram164_run0 0 0 0 8 (20257553397646) false = box36653_7_gram164_left := by decide +kernel

private def box36653_7_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram164_run0 0 0 0 8 (20257553397646) true).map Grid.toRows)
private def box36653_7_gram164_right : Option (Grid 11) := box36653_7_gram164_rightRows.map Grid.ofRows
private theorem box36653_7_gram164_right_eq : splitChild? row36653Orientation.signs box36653_7_gram164_run0 0 0 0 8 (20257553397646) true = box36653_7_gram164_right := by decide +kernel

private def box36653_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram164_left.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a854a6a680a085a0626520a68560526520a08360838250))).map Grid.toRows)
private def box36653_7_gram165_run0 : Option (Grid 11) := box36653_7_gram165_run0Rows.map Grid.ofRows
private theorem box36653_7_gram165_run0_eq : (box36653_7_gram164_left.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a854a6a680a085a0626520a68560526520a08360838250)) = box36653_7_gram165_run0 := by decide +kernel

private def box36653_7_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram165_run0.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a854a6a680a085))).map Grid.toRows)
private def box36653_7_gram165_run8 : Option (Grid 11) := box36653_7_gram165_run8Rows.map Grid.ofRows
private theorem box36653_7_gram165_run8_eq : (box36653_7_gram165_run0.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a854a6a680a085)) = box36653_7_gram165_run8 := by decide +kernel

private def box36653_7_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram165_run8.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_7_gram165_run16 : Option (Grid 11) := box36653_7_gram165_run16Rows.map Grid.ofRows
private theorem box36653_7_gram165_run16_eq : (box36653_7_gram165_run8.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_7_gram165_run16 := by decide +kernel

private theorem box36653_7_gram165_run : box36653_7_gram164_left.bind (run row36653Orientation.signs 18 0x54205410428640866084405164a854a6a680a085a0626520a68560526520a08360838250) = box36653_7_gram165_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x54205410428640866084405164a854a6a680a085a0626520a68560526520a08360838250 box36653_7_gram165_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x54205410428640866084405164a854a6a680a085 box36653_7_gram165_run8_eq (box36653_7_gram165_run16_eq))

def box36653_7_gram165 : Tree 11 := .close 18 0x54205410428640866084405164a854a6a680a085a0626520a68560526520a08360838250
private theorem box36653_7_gram165_checked : box36653_7_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram164_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram165_run (by decide +kernel)

private theorem box36653_7_gram166_run : box36653_7_gram164_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram164_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram164_right

private def box36653_7_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram164_right 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram166_left : Option (Grid 11) := box36653_7_gram166_leftRows.map Grid.ofRows
private theorem box36653_7_gram166_left_eq : splitChild? row36653Orientation.signs box36653_7_gram164_right 0 0 5 8 (-121628468289458) false = box36653_7_gram166_left := by decide +kernel

private def box36653_7_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram164_right 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram166_right : Option (Grid 11) := box36653_7_gram166_rightRows.map Grid.ofRows
private theorem box36653_7_gram166_right_eq : splitChild? row36653Orientation.signs box36653_7_gram164_right 0 0 5 8 (-121628468289458) true = box36653_7_gram166_right := by decide +kernel

private def box36653_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram166_left.bind (run row36653Orientation.signs 8 0x421042a621a64086a16560a46184a083405164a0a6806580a180a360541040a6a685a085a0836152a0526052405165a854a8a386a685a285658282508150))).map Grid.toRows)
private def box36653_7_gram167_run0 : Option (Grid 11) := box36653_7_gram167_run0Rows.map Grid.ofRows
private theorem box36653_7_gram167_run0_eq : (box36653_7_gram166_left.bind (run row36653Orientation.signs 8 0x421042a621a64086a16560a46184a083405164a0a6806580a180a360541040a6a685a085a0836152a0526052405165a854a8a386a685a285658282508150)) = box36653_7_gram167_run0 := by decide +kernel

private def box36653_7_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram167_run0.bind (run row36653Orientation.signs 8 0x421042a621a64086a16560a46184a083405164a0a6806580a180a360541040a6a685a085a0836152a05260524051))).map Grid.toRows)
private def box36653_7_gram167_run8 : Option (Grid 11) := box36653_7_gram167_run8Rows.map Grid.ofRows
private theorem box36653_7_gram167_run8_eq : (box36653_7_gram167_run0.bind (run row36653Orientation.signs 8 0x421042a621a64086a16560a46184a083405164a0a6806580a180a360541040a6a685a085a0836152a05260524051)) = box36653_7_gram167_run8 := by decide +kernel

private def box36653_7_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram167_run8.bind (run row36653Orientation.signs 8 0x421042a621a64086a16560a46184a083405164a0a6806580a180a3605410))).map Grid.toRows)
private def box36653_7_gram167_run16 : Option (Grid 11) := box36653_7_gram167_run16Rows.map Grid.ofRows
private theorem box36653_7_gram167_run16_eq : (box36653_7_gram167_run8.bind (run row36653Orientation.signs 8 0x421042a621a64086a16560a46184a083405164a0a6806580a180a3605410)) = box36653_7_gram167_run16 := by decide +kernel

private def box36653_7_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram167_run16.bind (run row36653Orientation.signs 7 0x421042a621a64086a16560a46184))).map Grid.toRows)
private def box36653_7_gram167_run24 : Option (Grid 11) := box36653_7_gram167_run24Rows.map Grid.ofRows
private theorem box36653_7_gram167_run24_eq : (box36653_7_gram167_run16.bind (run row36653Orientation.signs 7 0x421042a621a64086a16560a46184)) = box36653_7_gram167_run24 := by decide +kernel

private theorem box36653_7_gram167_run : box36653_7_gram166_left.bind (run row36653Orientation.signs 31 0x421042a621a64086a16560a46184a083405164a0a6806580a180a360541040a6a685a085a0836152a0526052405165a854a8a386a685a285658282508150) = box36653_7_gram167_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x421042a621a64086a16560a46184a083405164a0a6806580a180a360541040a6a685a085a0836152a0526052405165a854a8a386a685a285658282508150 box36653_7_gram167_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x421042a621a64086a16560a46184a083405164a0a6806580a180a360541040a6a685a085a0836152a05260524051 box36653_7_gram167_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x421042a621a64086a16560a46184a083405164a0a6806580a180a3605410 box36653_7_gram167_run16_eq (box36653_7_gram167_run24_eq)))

def box36653_7_gram167 : Tree 11 := .close 31 0x421042a621a64086a16560a46184a083405164a0a6806580a180a360541040a6a685a085a0836152a0526052405165a854a8a386a685a285658282508150
private theorem box36653_7_gram167_checked : box36653_7_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram166_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram167_run (by decide +kernel)

private def box36653_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram166_right.bind (run row36653Orientation.signs 8 0x541050a854a640a6a685a083605265324051325053a8a085a365a052538053103210a685a2856582318082508150))).map Grid.toRows)
private def box36653_7_gram168_run0 : Option (Grid 11) := box36653_7_gram168_run0Rows.map Grid.ofRows
private theorem box36653_7_gram168_run0_eq : (box36653_7_gram166_right.bind (run row36653Orientation.signs 8 0x541050a854a640a6a685a083605265324051325053a8a085a365a052538053103210a685a2856582318082508150)) = box36653_7_gram168_run0 := by decide +kernel

private def box36653_7_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram168_run0.bind (run row36653Orientation.signs 8 0x541050a854a640a6a685a083605265324051325053a8a085a365a0525380))).map Grid.toRows)
private def box36653_7_gram168_run8 : Option (Grid 11) := box36653_7_gram168_run8Rows.map Grid.ofRows
private theorem box36653_7_gram168_run8_eq : (box36653_7_gram168_run0.bind (run row36653Orientation.signs 8 0x541050a854a640a6a685a083605265324051325053a8a085a365a0525380)) = box36653_7_gram168_run8 := by decide +kernel

private def box36653_7_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram168_run8.bind (run row36653Orientation.signs 7 0x541050a854a640a6a685a0836052))).map Grid.toRows)
private def box36653_7_gram168_run16 : Option (Grid 11) := box36653_7_gram168_run16Rows.map Grid.ofRows
private theorem box36653_7_gram168_run16_eq : (box36653_7_gram168_run8.bind (run row36653Orientation.signs 7 0x541050a854a640a6a685a0836052)) = box36653_7_gram168_run16 := by decide +kernel

private theorem box36653_7_gram168_run : box36653_7_gram166_right.bind (run row36653Orientation.signs 23 0x541050a854a640a6a685a083605265324051325053a8a085a365a052538053103210a685a2856582318082508150) = box36653_7_gram168_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x541050a854a640a6a685a083605265324051325053a8a085a365a052538053103210a685a2856582318082508150 box36653_7_gram168_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x541050a854a640a6a685a083605265324051325053a8a085a365a0525380 box36653_7_gram168_run8_eq (box36653_7_gram168_run16_eq))

def box36653_7_gram168 : Tree 11 := .close 23 0x541050a854a640a6a685a083605265324051325053a8a085a365a052538053103210a685a2856582318082508150
private theorem box36653_7_gram168_checked : box36653_7_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram166_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram168_run (by decide +kernel)

def box36653_7_gram166 : Tree 11 := .split 0 0x0 5 8 (-121628468289458) box36653_7_gram167 box36653_7_gram168
private theorem box36653_7_gram166_checked : box36653_7_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram164_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram166_run box36653_7_gram166_left_eq box36653_7_gram166_right_eq box36653_7_gram167_checked box36653_7_gram168_checked

def box36653_7_gram164 : Tree 11 := .split 1 0x2150 0 8 (20257553397646) box36653_7_gram165 box36653_7_gram166
private theorem box36653_7_gram164_checked : box36653_7_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram163_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram164_run box36653_7_gram164_left_eq box36653_7_gram164_right_eq box36653_7_gram165_checked box36653_7_gram166_checked

private theorem box36653_7_gram169_run : box36653_7_gram163_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram163_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram163_right

private def box36653_7_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram163_right 0 0 0 8 (20257553397646) false).map Grid.toRows)
private def box36653_7_gram169_left : Option (Grid 11) := box36653_7_gram169_leftRows.map Grid.ofRows
private theorem box36653_7_gram169_left_eq : splitChild? row36653Orientation.signs box36653_7_gram163_right 0 0 0 8 (20257553397646) false = box36653_7_gram169_left := by decide +kernel

private def box36653_7_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram163_right 0 0 0 8 (20257553397646) true).map Grid.toRows)
private def box36653_7_gram169_right : Option (Grid 11) := box36653_7_gram169_rightRows.map Grid.ofRows
private theorem box36653_7_gram169_right_eq : splitChild? row36653Orientation.signs box36653_7_gram163_right 0 0 0 8 (20257553397646) true = box36653_7_gram169_right := by decide +kernel

private def box36653_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram169_left.bind (run row36653Orientation.signs 8 0x5420541042864086405164a0a68054a6a685a085a065a0624051652054a6a685605265206052652060838250))).map Grid.toRows)
private def box36653_7_gram170_run0 : Option (Grid 11) := box36653_7_gram170_run0Rows.map Grid.ofRows
private theorem box36653_7_gram170_run0_eq : (box36653_7_gram169_left.bind (run row36653Orientation.signs 8 0x5420541042864086405164a0a68054a6a685a085a065a0624051652054a6a685605265206052652060838250)) = box36653_7_gram170_run0 := by decide +kernel

private def box36653_7_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram170_run0.bind (run row36653Orientation.signs 8 0x5420541042864086405164a0a68054a6a685a085a065a06240516520))).map Grid.toRows)
private def box36653_7_gram170_run8 : Option (Grid 11) := box36653_7_gram170_run8Rows.map Grid.ofRows
private theorem box36653_7_gram170_run8_eq : (box36653_7_gram170_run0.bind (run row36653Orientation.signs 8 0x5420541042864086405164a0a68054a6a685a085a065a06240516520)) = box36653_7_gram170_run8 := by decide +kernel

private def box36653_7_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram170_run8.bind (run row36653Orientation.signs 6 0x5420541042864086405164a0))).map Grid.toRows)
private def box36653_7_gram170_run16 : Option (Grid 11) := box36653_7_gram170_run16Rows.map Grid.ofRows
private theorem box36653_7_gram170_run16_eq : (box36653_7_gram170_run8.bind (run row36653Orientation.signs 6 0x5420541042864086405164a0)) = box36653_7_gram170_run16 := by decide +kernel

private theorem box36653_7_gram170_run : box36653_7_gram169_left.bind (run row36653Orientation.signs 22 0x5420541042864086405164a0a68054a6a685a085a065a0624051652054a6a685605265206052652060838250) = box36653_7_gram170_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x5420541042864086405164a0a68054a6a685a085a065a0624051652054a6a685605265206052652060838250 box36653_7_gram170_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x5420541042864086405164a0a68054a6a685a085a065a06240516520 box36653_7_gram170_run8_eq (box36653_7_gram170_run16_eq))

def box36653_7_gram170 : Tree 11 := .close 22 0x5420541042864086405164a0a68054a6a685a085a065a0624051652054a6a685605265206052652060838250
private theorem box36653_7_gram170_checked : box36653_7_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram169_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram170_run (by decide +kernel)

private theorem box36653_7_gram171_run : box36653_7_gram169_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram169_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram169_right

private def box36653_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram169_right 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram171_left : Option (Grid 11) := box36653_7_gram171_leftRows.map Grid.ofRows
private theorem box36653_7_gram171_left_eq : splitChild? row36653Orientation.signs box36653_7_gram169_right 0 0 5 8 (-121628468289458) false = box36653_7_gram171_left := by decide +kernel

private def box36653_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram169_right 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram171_right : Option (Grid 11) := box36653_7_gram171_rightRows.map Grid.ofRows
private theorem box36653_7_gram171_right_eq : splitChild? row36653Orientation.signs box36653_7_gram169_right 0 0 5 8 (-121628468289458) true = box36653_7_gram171_right := by decide +kernel

private def box36653_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram171_left.bind (run row36653Orientation.signs 8 0x64a8a6856520605265206052a05265a854a8a285))).map Grid.toRows)
private def box36653_7_gram172_run0 : Option (Grid 11) := box36653_7_gram172_run0Rows.map Grid.ofRows
private theorem box36653_7_gram172_run0_eq : (box36653_7_gram171_left.bind (run row36653Orientation.signs 8 0x64a8a6856520605265206052a05265a854a8a285)) = box36653_7_gram172_run0 := by decide +kernel

private def box36653_7_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram172_run0.bind (run row36653Orientation.signs 2 0x64a8a685))).map Grid.toRows)
private def box36653_7_gram172_run8 : Option (Grid 11) := box36653_7_gram172_run8Rows.map Grid.ofRows
private theorem box36653_7_gram172_run8_eq : (box36653_7_gram172_run0.bind (run row36653Orientation.signs 2 0x64a8a685)) = box36653_7_gram172_run8 := by decide +kernel

private theorem box36653_7_gram172_run : box36653_7_gram171_left.bind (run row36653Orientation.signs 10 0x64a8a6856520605265206052a05265a854a8a285) = box36653_7_gram172_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x64a8a6856520605265206052a05265a854a8a285 box36653_7_gram172_run0_eq (box36653_7_gram172_run8_eq)

private def box36653_7_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram172_run8 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram172_left : Option (Grid 11) := box36653_7_gram172_leftRows.map Grid.ofRows
private theorem box36653_7_gram172_left_eq : splitChild? row36653Orientation.signs box36653_7_gram172_run8 0 0 0 5 (184985290096838) false = box36653_7_gram172_left := by decide +kernel

private def box36653_7_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram172_run8 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram172_right : Option (Grid 11) := box36653_7_gram172_rightRows.map Grid.ofRows
private theorem box36653_7_gram172_right_eq : splitChild? row36653Orientation.signs box36653_7_gram172_run8 0 0 0 5 (184985290096838) true = box36653_7_gram172_right := by decide +kernel

private def box36653_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram172_left.bind (run row36653Orientation.signs 8 0x80328261326131606120618460523180825081502150))).map Grid.toRows)
private def box36653_7_gram173_run0 : Option (Grid 11) := box36653_7_gram173_run0Rows.map Grid.ofRows
private theorem box36653_7_gram173_run0_eq : (box36653_7_gram172_left.bind (run row36653Orientation.signs 8 0x80328261326131606120618460523180825081502150)) = box36653_7_gram173_run0 := by decide +kernel

private def box36653_7_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram173_run0.bind (run row36653Orientation.signs 3 0x803282613261))).map Grid.toRows)
private def box36653_7_gram173_run8 : Option (Grid 11) := box36653_7_gram173_run8Rows.map Grid.ofRows
private theorem box36653_7_gram173_run8_eq : (box36653_7_gram173_run0.bind (run row36653Orientation.signs 3 0x803282613261)) = box36653_7_gram173_run8 := by decide +kernel

private theorem box36653_7_gram173_run : box36653_7_gram172_left.bind (run row36653Orientation.signs 11 0x80328261326131606120618460523180825081502150) = box36653_7_gram173_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80328261326131606120618460523180825081502150 box36653_7_gram173_run0_eq (box36653_7_gram173_run8_eq)

def box36653_7_gram173 : Tree 11 := .close 11 0x80328261326131606120618460523180825081502150
private theorem box36653_7_gram173_checked : box36653_7_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram172_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram173_run (by decide +kernel)

private def box36653_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram172_right.bind (run row36653Orientation.signs 8 0x504242514051504154104286408664a2421040a64286a685a08360524051548082506520821064a8a386a68560524051815021506520))).map Grid.toRows)
private def box36653_7_gram174_run0 : Option (Grid 11) := box36653_7_gram174_run0Rows.map Grid.ofRows
private theorem box36653_7_gram174_run0_eq : (box36653_7_gram172_right.bind (run row36653Orientation.signs 8 0x504242514051504154104286408664a2421040a64286a685a08360524051548082506520821064a8a386a68560524051815021506520)) = box36653_7_gram174_run0 := by decide +kernel

private def box36653_7_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram174_run0.bind (run row36653Orientation.signs 8 0x504242514051504154104286408664a2421040a64286a685a083605240515480825065208210))).map Grid.toRows)
private def box36653_7_gram174_run8 : Option (Grid 11) := box36653_7_gram174_run8Rows.map Grid.ofRows
private theorem box36653_7_gram174_run8_eq : (box36653_7_gram174_run0.bind (run row36653Orientation.signs 8 0x504242514051504154104286408664a2421040a64286a685a083605240515480825065208210)) = box36653_7_gram174_run8 := by decide +kernel

private def box36653_7_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram174_run8.bind (run row36653Orientation.signs 8 0x504242514051504154104286408664a2421040a64286))).map Grid.toRows)
private def box36653_7_gram174_run16 : Option (Grid 11) := box36653_7_gram174_run16Rows.map Grid.ofRows
private theorem box36653_7_gram174_run16_eq : (box36653_7_gram174_run8.bind (run row36653Orientation.signs 8 0x504242514051504154104286408664a2421040a64286)) = box36653_7_gram174_run16 := by decide +kernel

private def box36653_7_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram174_run16.bind (run row36653Orientation.signs 3 0x504242514051))).map Grid.toRows)
private def box36653_7_gram174_run24 : Option (Grid 11) := box36653_7_gram174_run24Rows.map Grid.ofRows
private theorem box36653_7_gram174_run24_eq : (box36653_7_gram174_run16.bind (run row36653Orientation.signs 3 0x504242514051)) = box36653_7_gram174_run24 := by decide +kernel

private theorem box36653_7_gram174_run : box36653_7_gram172_right.bind (run row36653Orientation.signs 27 0x504242514051504154104286408664a2421040a64286a685a08360524051548082506520821064a8a386a68560524051815021506520) = box36653_7_gram174_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x504242514051504154104286408664a2421040a64286a685a08360524051548082506520821064a8a386a68560524051815021506520 box36653_7_gram174_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x504242514051504154104286408664a2421040a64286a685a083605240515480825065208210 box36653_7_gram174_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x504242514051504154104286408664a2421040a64286 box36653_7_gram174_run16_eq (box36653_7_gram174_run24_eq)))

def box36653_7_gram174 : Tree 11 := .close 27 0x504242514051504154104286408664a2421040a64286a685a08360524051548082506520821064a8a386a68560524051815021506520
private theorem box36653_7_gram174_checked : box36653_7_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram172_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram174_run (by decide +kernel)

def box36653_7_gram172 : Tree 11 := .split 10 0x64a8a6856520605265206052a05265a854a8a285 0 5 (184985290096838) box36653_7_gram173 box36653_7_gram174
private theorem box36653_7_gram172_checked : box36653_7_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram171_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram172_run box36653_7_gram172_left_eq box36653_7_gram172_right_eq box36653_7_gram173_checked box36653_7_gram174_checked

private def box36653_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram171_right.bind (run row36653Orientation.signs 8 0x4051a052605264a8a685a2856582318082508150))).map Grid.toRows)
private def box36653_7_gram175_run0 : Option (Grid 11) := box36653_7_gram175_run0Rows.map Grid.ofRows
private theorem box36653_7_gram175_run0_eq : (box36653_7_gram171_right.bind (run row36653Orientation.signs 8 0x4051a052605264a8a685a2856582318082508150)) = box36653_7_gram175_run0 := by decide +kernel

private def box36653_7_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram175_run0.bind (run row36653Orientation.signs 2 0x4051a052))).map Grid.toRows)
private def box36653_7_gram175_run8 : Option (Grid 11) := box36653_7_gram175_run8Rows.map Grid.ofRows
private theorem box36653_7_gram175_run8_eq : (box36653_7_gram175_run0.bind (run row36653Orientation.signs 2 0x4051a052)) = box36653_7_gram175_run8 := by decide +kernel

private theorem box36653_7_gram175_run : box36653_7_gram171_right.bind (run row36653Orientation.signs 10 0x4051a052605264a8a685a2856582318082508150) = box36653_7_gram175_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4051a052605264a8a685a2856582318082508150 box36653_7_gram175_run0_eq (box36653_7_gram175_run8_eq)

private def box36653_7_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram175_run8 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram175_left : Option (Grid 11) := box36653_7_gram175_leftRows.map Grid.ofRows
private theorem box36653_7_gram175_left_eq : splitChild? row36653Orientation.signs box36653_7_gram175_run8 0 0 0 5 (184985290096838) false = box36653_7_gram175_left := by decide +kernel

private def box36653_7_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram175_run8 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram175_right : Option (Grid 11) := box36653_7_gram175_rightRows.map Grid.ofRows
private theorem box36653_7_gram175_right_eq : splitChild? row36653Orientation.signs box36653_7_gram175_run8 0 0 0 5 (184985290096838) true = box36653_7_gram175_right := by decide +kernel

private def box36653_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram175_left.bind (run row36653Orientation.signs 8 0x612021a6a685a16560a46184a0836453816261526052653254a14380321053a8a685a285a185a085a365618465824081538031808250815021505310))).map Grid.toRows)
private def box36653_7_gram176_run0 : Option (Grid 11) := box36653_7_gram176_run0Rows.map Grid.ofRows
private theorem box36653_7_gram176_run0_eq : (box36653_7_gram175_left.bind (run row36653Orientation.signs 8 0x612021a6a685a16560a46184a0836453816261526052653254a14380321053a8a685a285a185a085a365618465824081538031808250815021505310)) = box36653_7_gram176_run0 := by decide +kernel

private def box36653_7_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram176_run0.bind (run row36653Orientation.signs 8 0x612021a6a685a16560a46184a0836453816261526052653254a14380321053a8a685a285a185a085a3656184))).map Grid.toRows)
private def box36653_7_gram176_run8 : Option (Grid 11) := box36653_7_gram176_run8Rows.map Grid.ofRows
private theorem box36653_7_gram176_run8_eq : (box36653_7_gram176_run0.bind (run row36653Orientation.signs 8 0x612021a6a685a16560a46184a0836453816261526052653254a14380321053a8a685a285a185a085a3656184)) = box36653_7_gram176_run8 := by decide +kernel

private def box36653_7_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram176_run8.bind (run row36653Orientation.signs 8 0x612021a6a685a16560a46184a0836453816261526052653254a14380))).map Grid.toRows)
private def box36653_7_gram176_run16 : Option (Grid 11) := box36653_7_gram176_run16Rows.map Grid.ofRows
private theorem box36653_7_gram176_run16_eq : (box36653_7_gram176_run8.bind (run row36653Orientation.signs 8 0x612021a6a685a16560a46184a0836453816261526052653254a14380)) = box36653_7_gram176_run16 := by decide +kernel

private def box36653_7_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram176_run16.bind (run row36653Orientation.signs 6 0x612021a6a685a16560a46184))).map Grid.toRows)
private def box36653_7_gram176_run24 : Option (Grid 11) := box36653_7_gram176_run24Rows.map Grid.ofRows
private theorem box36653_7_gram176_run24_eq : (box36653_7_gram176_run16.bind (run row36653Orientation.signs 6 0x612021a6a685a16560a46184)) = box36653_7_gram176_run24 := by decide +kernel

private theorem box36653_7_gram176_run : box36653_7_gram175_left.bind (run row36653Orientation.signs 30 0x612021a6a685a16560a46184a0836453816261526052653254a14380321053a8a685a285a185a085a365618465824081538031808250815021505310) = box36653_7_gram176_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x612021a6a685a16560a46184a0836453816261526052653254a14380321053a8a685a285a185a085a365618465824081538031808250815021505310 box36653_7_gram176_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x612021a6a685a16560a46184a0836453816261526052653254a14380321053a8a685a285a185a085a3656184 box36653_7_gram176_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x612021a6a685a16560a46184a0836453816261526052653254a14380 box36653_7_gram176_run16_eq (box36653_7_gram176_run24_eq)))

def box36653_7_gram176 : Tree 11 := .close 30 0x612021a6a685a16560a46184a0836453816261526052653254a14380321053a8a685a285a185a085a365618465824081538031808250815021505310
private theorem box36653_7_gram176_checked : box36653_7_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram175_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram176_run (by decide +kernel)

private def box36653_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram175_right.bind (run row36653Orientation.signs 8 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152605264a0538053103210a685a285a085a3656184658231808250815021505310))).map Grid.toRows)
private def box36653_7_gram177_run0 : Option (Grid 11) := box36653_7_gram177_run0Rows.map Grid.ofRows
private theorem box36653_7_gram177_run0_eq : (box36653_7_gram175_right.bind (run row36653Orientation.signs 8 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152605264a0538053103210a685a285a085a3656184658231808250815021505310)) = box36653_7_gram177_run0 := by decide +kernel

private def box36653_7_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram177_run0.bind (run row36653Orientation.signs 8 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152605264a0538053103210a685a285a085))).map Grid.toRows)
private def box36653_7_gram177_run8 : Option (Grid 11) := box36653_7_gram177_run8Rows.map Grid.ofRows
private theorem box36653_7_gram177_run8_eq : (box36653_7_gram177_run0.bind (run row36653Orientation.signs 8 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152605264a0538053103210a685a285a085)) = box36653_7_gram177_run8 := by decide +kernel

private def box36653_7_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram177_run8.bind (run row36653Orientation.signs 8 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152))).map Grid.toRows)
private def box36653_7_gram177_run16 : Option (Grid 11) := box36653_7_gram177_run16Rows.map Grid.ofRows
private theorem box36653_7_gram177_run16_eq : (box36653_7_gram177_run8.bind (run row36653Orientation.signs 8 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152)) = box36653_7_gram177_run16 := by decide +kernel

private def box36653_7_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram177_run16.bind (run row36653Orientation.signs 8 0x61a56184a16281626532613264a0a680a18061203210))).map Grid.toRows)
private def box36653_7_gram177_run24 : Option (Grid 11) := box36653_7_gram177_run24Rows.map Grid.ofRows
private theorem box36653_7_gram177_run24_eq : (box36653_7_gram177_run16.bind (run row36653Orientation.signs 8 0x61a56184a16281626532613264a0a680a18061203210)) = box36653_7_gram177_run24 := by decide +kernel

private def box36653_7_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram177_run24.bind (run row36653Orientation.signs 3 0x61a56184a162))).map Grid.toRows)
private def box36653_7_gram177_run32 : Option (Grid 11) := box36653_7_gram177_run32Rows.map Grid.ofRows
private theorem box36653_7_gram177_run32_eq : (box36653_7_gram177_run24.bind (run row36653Orientation.signs 3 0x61a56184a162)) = box36653_7_gram177_run32 := by decide +kernel

private theorem box36653_7_gram177_run : box36653_7_gram175_right.bind (run row36653Orientation.signs 35 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152605264a0538053103210a685a285a085a3656184658231808250815021505310) = box36653_7_gram177_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152605264a0538053103210a685a285a085a3656184658231808250815021505310 box36653_7_gram177_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152605264a0538053103210a685a285a085 box36653_7_gram177_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152 box36653_7_gram177_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x61a56184a16281626532613264a0a680a18061203210 box36653_7_gram177_run24_eq (box36653_7_gram177_run32_eq))))

def box36653_7_gram177 : Tree 11 := .close 35 0x61a56184a16281626532613264a0a680a1806120321053a8a36560a46184a083816231626152605264a0538053103210a685a285a085a3656184658231808250815021505310
private theorem box36653_7_gram177_checked : box36653_7_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram175_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram177_run (by decide +kernel)

def box36653_7_gram175 : Tree 11 := .split 10 0x4051a052605264a8a685a2856582318082508150 0 5 (184985290096838) box36653_7_gram176 box36653_7_gram177
private theorem box36653_7_gram175_checked : box36653_7_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram171_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram175_run box36653_7_gram175_left_eq box36653_7_gram175_right_eq box36653_7_gram176_checked box36653_7_gram177_checked

def box36653_7_gram171 : Tree 11 := .split 0 0x0 5 8 (-121628468289458) box36653_7_gram172 box36653_7_gram175
private theorem box36653_7_gram171_checked : box36653_7_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram169_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram171_run box36653_7_gram171_left_eq box36653_7_gram171_right_eq box36653_7_gram172_checked box36653_7_gram175_checked

def box36653_7_gram169 : Tree 11 := .split 0 0x0 0 8 (20257553397646) box36653_7_gram170 box36653_7_gram171
private theorem box36653_7_gram169_checked : box36653_7_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram163_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram169_run box36653_7_gram169_left_eq box36653_7_gram169_right_eq box36653_7_gram170_checked box36653_7_gram171_checked

def box36653_7_gram163 : Tree 11 := .split 1 0xa285 0 5 (172313925735362) box36653_7_gram164 box36653_7_gram169
private theorem box36653_7_gram163_checked : box36653_7_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram159_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram163_run box36653_7_gram163_left_eq box36653_7_gram163_right_eq box36653_7_gram164_checked box36653_7_gram169_checked

def box36653_7_gram159 : Tree 11 := .split 0 0x0 5 8 (-146971197012410) box36653_7_gram160 box36653_7_gram163
theorem box36653_7_gram159_checked : box36653_7_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram158_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram159_run box36653_7_gram159_left_eq box36653_7_gram159_right_eq box36653_7_gram160_checked box36653_7_gram163_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
