module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_5_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram128_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_5_gram164_run0 : Option (Grid 11) := box36653_5_gram164_run0Rows.map Grid.ofRows
private theorem box36653_5_gram164_run0_eq : (box36653_5_gram128_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_5_gram164_run0 := by decide +kernel

private theorem box36653_5_gram164_run : box36653_5_gram128_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_5_gram164_run0 :=
  box36653_5_gram164_run0_eq

private def box36653_5_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram164_run0 0 0 0 8 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram164_left : Option (Grid 11) := box36653_5_gram164_leftRows.map Grid.ofRows
private theorem box36653_5_gram164_left_eq : splitChild? row36653Orientation.signs box36653_5_gram164_run0 0 0 0 8 (43582074770383) false = box36653_5_gram164_left := by decide +kernel

private def box36653_5_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram164_run0 0 0 0 8 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram164_right : Option (Grid 11) := box36653_5_gram164_rightRows.map Grid.ofRows
private theorem box36653_5_gram164_right_eq : splitChild? row36653Orientation.signs box36653_5_gram164_run0 0 0 0 8 (43582074770383) true = box36653_5_gram164_right := by decide +kernel

private def box36653_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram164_left.bind (run row36653Orientation.signs 1 0x6083))).map Grid.toRows)
private def box36653_5_gram165_run0 : Option (Grid 11) := box36653_5_gram165_run0Rows.map Grid.ofRows
private theorem box36653_5_gram165_run0_eq : (box36653_5_gram164_left.bind (run row36653Orientation.signs 1 0x6083)) = box36653_5_gram165_run0 := by decide +kernel

private theorem box36653_5_gram165_run : box36653_5_gram164_left.bind (run row36653Orientation.signs 1 0x6083) = box36653_5_gram165_run0 :=
  box36653_5_gram165_run0_eq

private def box36653_5_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram165_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram165_left : Option (Grid 11) := box36653_5_gram165_leftRows.map Grid.ofRows
private theorem box36653_5_gram165_left_eq : splitChild? row36653Orientation.signs box36653_5_gram165_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram165_left := by decide +kernel

private def box36653_5_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram165_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram165_right : Option (Grid 11) := box36653_5_gram165_rightRows.map Grid.ofRows
private theorem box36653_5_gram165_right_eq : splitChild? row36653Orientation.signs box36653_5_gram165_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram165_right := by decide +kernel

private def box36653_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram165_left.bind (run row36653Orientation.signs 8 0x648064304086806360526380652064a8a685605265206052405165a854a8))).map Grid.toRows)
private def box36653_5_gram166_run0 : Option (Grid 11) := box36653_5_gram166_run0Rows.map Grid.ofRows
private theorem box36653_5_gram166_run0_eq : (box36653_5_gram165_left.bind (run row36653Orientation.signs 8 0x648064304086806360526380652064a8a685605265206052405165a854a8)) = box36653_5_gram166_run0 := by decide +kernel

private def box36653_5_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram166_run0.bind (run row36653Orientation.signs 7 0x6480643040868063605263806520))).map Grid.toRows)
private def box36653_5_gram166_run8 : Option (Grid 11) := box36653_5_gram166_run8Rows.map Grid.ofRows
private theorem box36653_5_gram166_run8_eq : (box36653_5_gram166_run0.bind (run row36653Orientation.signs 7 0x6480643040868063605263806520)) = box36653_5_gram166_run8 := by decide +kernel

private theorem box36653_5_gram166_run : box36653_5_gram165_left.bind (run row36653Orientation.signs 15 0x648064304086806360526380652064a8a685605265206052405165a854a8) = box36653_5_gram166_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x648064304086806360526380652064a8a685605265206052405165a854a8 box36653_5_gram166_run0_eq (box36653_5_gram166_run8_eq)

def box36653_5_gram166 : Tree 11 := .close 15 0x648064304086806360526380652064a8a685605265206052405165a854a8
private theorem box36653_5_gram166_checked : box36653_5_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram165_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram166_run (by decide +kernel)

private def box36653_5_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram165_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_5_gram167_run0 : Option (Grid 11) := box36653_5_gram167_run0Rows.map Grid.ofRows
private theorem box36653_5_gram167_run0_eq : (box36653_5_gram165_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_5_gram167_run0 := by decide +kernel

private theorem box36653_5_gram167_run : box36653_5_gram165_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_5_gram167_run0 :=
  box36653_5_gram167_run0_eq

private def box36653_5_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram167_run0 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram167_left : Option (Grid 11) := box36653_5_gram167_leftRows.map Grid.ofRows
private theorem box36653_5_gram167_left_eq : splitChild? row36653Orientation.signs box36653_5_gram167_run0 0 0 0 5 (171261116067000) false = box36653_5_gram167_left := by decide +kernel

private def box36653_5_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram167_run0 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram167_right : Option (Grid 11) := box36653_5_gram167_rightRows.map Grid.ofRows
private theorem box36653_5_gram167_right_eq : splitChild? row36653Orientation.signs box36653_5_gram167_run0 0 0 0 5 (171261116067000) true = box36653_5_gram167_right := by decide +kernel

private def box36653_5_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram167_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_5_gram168_run0 : Option (Grid 11) := box36653_5_gram168_run0Rows.map Grid.ofRows
private theorem box36653_5_gram168_run0_eq : (box36653_5_gram167_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_5_gram168_run0 := by decide +kernel

private theorem box36653_5_gram168_run : box36653_5_gram167_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_5_gram168_run0 :=
  box36653_5_gram168_run0_eq

private def box36653_5_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram168_run0 0 0 0 8 (18046266511059) false).map Grid.toRows)
private def box36653_5_gram168_left : Option (Grid 11) := box36653_5_gram168_leftRows.map Grid.ofRows
private theorem box36653_5_gram168_left_eq : splitChild? row36653Orientation.signs box36653_5_gram168_run0 0 0 0 8 (18046266511059) false = box36653_5_gram168_left := by decide +kernel

private def box36653_5_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram168_run0 0 0 0 8 (18046266511059) true).map Grid.toRows)
private def box36653_5_gram168_right : Option (Grid 11) := box36653_5_gram168_rightRows.map Grid.ofRows
private theorem box36653_5_gram168_right_eq : splitChild? row36653Orientation.signs box36653_5_gram168_run0 0 0 0 8 (18046266511059) true = box36653_5_gram168_right := by decide +kernel

private def box36653_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram168_left.bind (run row36653Orientation.signs 8 0x504154a64086653264a0a68053a8a085a365a0526052652053103210a286a685a08360836582318082508150))).map Grid.toRows)
private def box36653_5_gram169_run0 : Option (Grid 11) := box36653_5_gram169_run0Rows.map Grid.ofRows
private theorem box36653_5_gram169_run0_eq : (box36653_5_gram168_left.bind (run row36653Orientation.signs 8 0x504154a64086653264a0a68053a8a085a365a0526052652053103210a286a685a08360836582318082508150)) = box36653_5_gram169_run0 := by decide +kernel

private def box36653_5_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram169_run0.bind (run row36653Orientation.signs 8 0x504154a64086653264a0a68053a8a085a365a0526052652053103210))).map Grid.toRows)
private def box36653_5_gram169_run8 : Option (Grid 11) := box36653_5_gram169_run8Rows.map Grid.ofRows
private theorem box36653_5_gram169_run8_eq : (box36653_5_gram169_run0.bind (run row36653Orientation.signs 8 0x504154a64086653264a0a68053a8a085a365a0526052652053103210)) = box36653_5_gram169_run8 := by decide +kernel

private def box36653_5_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram169_run8.bind (run row36653Orientation.signs 6 0x504154a64086653264a0a680))).map Grid.toRows)
private def box36653_5_gram169_run16 : Option (Grid 11) := box36653_5_gram169_run16Rows.map Grid.ofRows
private theorem box36653_5_gram169_run16_eq : (box36653_5_gram169_run8.bind (run row36653Orientation.signs 6 0x504154a64086653264a0a680)) = box36653_5_gram169_run16 := by decide +kernel

private theorem box36653_5_gram169_run : box36653_5_gram168_left.bind (run row36653Orientation.signs 22 0x504154a64086653264a0a68053a8a085a365a0526052652053103210a286a685a08360836582318082508150) = box36653_5_gram169_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x504154a64086653264a0a68053a8a085a365a0526052652053103210a286a685a08360836582318082508150 box36653_5_gram169_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x504154a64086653264a0a68053a8a085a365a0526052652053103210 box36653_5_gram169_run8_eq (box36653_5_gram169_run16_eq))

def box36653_5_gram169 : Tree 11 := .close 22 0x504154a64086653264a0a68053a8a085a365a0526052652053103210a286a685a08360836582318082508150
private theorem box36653_5_gram169_checked : box36653_5_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram168_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram169_run (by decide +kernel)

private theorem box36653_5_gram170_run : box36653_5_gram168_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram168_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram168_right

private def box36653_5_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram168_right 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram170_left : Option (Grid 11) := box36653_5_gram170_leftRows.map Grid.ofRows
private theorem box36653_5_gram170_left_eq : splitChild? row36653Orientation.signs box36653_5_gram168_right 0 0 5 8 (-120189499548354) false = box36653_5_gram170_left := by decide +kernel

private def box36653_5_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram168_right 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram170_right : Option (Grid 11) := box36653_5_gram170_rightRows.map Grid.ofRows
private theorem box36653_5_gram170_right_eq : splitChild? row36653Orientation.signs box36653_5_gram168_right 0 0 5 8 (-120189499548354) true = box36653_5_gram170_right := by decide +kernel

private def box36653_5_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram170_left.bind (run row36653Orientation.signs 8 0x864164806180816081406430612043a64086a68561846052405165a864a854a8a685658282508150))).map Grid.toRows)
private def box36653_5_gram171_run0 : Option (Grid 11) := box36653_5_gram171_run0Rows.map Grid.ofRows
private theorem box36653_5_gram171_run0_eq : (box36653_5_gram170_left.bind (run row36653Orientation.signs 8 0x864164806180816081406430612043a64086a68561846052405165a864a854a8a685658282508150)) = box36653_5_gram171_run0 := by decide +kernel

private def box36653_5_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram171_run0.bind (run row36653Orientation.signs 8 0x864164806180816081406430612043a64086a68561846052))).map Grid.toRows)
private def box36653_5_gram171_run8 : Option (Grid 11) := box36653_5_gram171_run8Rows.map Grid.ofRows
private theorem box36653_5_gram171_run8_eq : (box36653_5_gram171_run0.bind (run row36653Orientation.signs 8 0x864164806180816081406430612043a64086a68561846052)) = box36653_5_gram171_run8 := by decide +kernel

private def box36653_5_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram171_run8.bind (run row36653Orientation.signs 4 0x8641648061808160))).map Grid.toRows)
private def box36653_5_gram171_run16 : Option (Grid 11) := box36653_5_gram171_run16Rows.map Grid.ofRows
private theorem box36653_5_gram171_run16_eq : (box36653_5_gram171_run8.bind (run row36653Orientation.signs 4 0x8641648061808160)) = box36653_5_gram171_run16 := by decide +kernel

private theorem box36653_5_gram171_run : box36653_5_gram170_left.bind (run row36653Orientation.signs 20 0x864164806180816081406430612043a64086a68561846052405165a864a854a8a685658282508150) = box36653_5_gram171_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x864164806180816081406430612043a64086a68561846052405165a864a854a8a685658282508150 box36653_5_gram171_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x864164806180816081406430612043a64086a68561846052 box36653_5_gram171_run8_eq (box36653_5_gram171_run16_eq))

def box36653_5_gram171 : Tree 11 := .close 20 0x864164806180816081406430612043a64086a68561846052405165a864a854a8a685658282508150
private theorem box36653_5_gram171_checked : box36653_5_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram170_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram171_run (by decide +kernel)

private def box36653_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram170_right.bind (run row36653Orientation.signs 8 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a3656184a083a0526052538061205310321064a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_5_gram172_run0 : Option (Grid 11) := box36653_5_gram172_run0Rows.map Grid.ofRows
private theorem box36653_5_gram172_run0_eq : (box36653_5_gram170_right.bind (run row36653Orientation.signs 8 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a3656184a083a0526052538061205310321064a8a386a685a2856582318082508150)) = box36653_5_gram172_run0 := by decide +kernel

private def box36653_5_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram172_run0.bind (run row36653Orientation.signs 8 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a3656184a083a05260525380612053103210))).map Grid.toRows)
private def box36653_5_gram172_run8 : Option (Grid 11) := box36653_5_gram172_run8Rows.map Grid.ofRows
private theorem box36653_5_gram172_run8_eq : (box36653_5_gram172_run0.bind (run row36653Orientation.signs 8 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a3656184a083a05260525380612053103210)) = box36653_5_gram172_run8 := by decide +kernel

private def box36653_5_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram172_run8.bind (run row36653Orientation.signs 8 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a365))).map Grid.toRows)
private def box36653_5_gram172_run16 : Option (Grid 11) := box36653_5_gram172_run16Rows.map Grid.ofRows
private theorem box36653_5_gram172_run16_eq : (box36653_5_gram172_run8.bind (run row36653Orientation.signs 8 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a365)) = box36653_5_gram172_run16 := by decide +kernel

private def box36653_5_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram172_run16.bind (run row36653Orientation.signs 8 0xa1656184a16464536532613254a1a680))).map Grid.toRows)
private def box36653_5_gram172_run24 : Option (Grid 11) := box36653_5_gram172_run24Rows.map Grid.ofRows
private theorem box36653_5_gram172_run24_eq : (box36653_5_gram172_run16.bind (run row36653Orientation.signs 8 0xa1656184a16464536532613254a1a680)) = box36653_5_gram172_run24 := by decide +kernel

private theorem box36653_5_gram172_run : box36653_5_gram170_right.bind (run row36653Orientation.signs 32 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a3656184a083a0526052538061205310321064a8a386a685a2856582318082508150) = box36653_5_gram172_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a3656184a083a0526052538061205310321064a8a386a685a2856582318082508150 box36653_5_gram172_run0_eq (run_from_eq row36653Orientation.signs 8 16 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a3656184a083a05260525380612053103210 box36653_5_gram172_run8_eq (run_from_eq row36653Orientation.signs 8 8 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a365 box36653_5_gram172_run16_eq (box36653_5_gram172_run24_eq)))

def box36653_5_gram172 : Tree 11 := .close 32 0xa1656184a16464536532613254a1a6804380a18032508150853053a8a085a3656184a083a0526052538061205310321064a8a386a685a2856582318082508150
private theorem box36653_5_gram172_checked : box36653_5_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram170_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram172_run (by decide +kernel)

def box36653_5_gram170 : Tree 11 := .split 0 0x0 5 8 (-120189499548354) box36653_5_gram171 box36653_5_gram172
private theorem box36653_5_gram170_checked : box36653_5_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram168_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram170_run box36653_5_gram170_left_eq box36653_5_gram170_right_eq box36653_5_gram171_checked box36653_5_gram172_checked

def box36653_5_gram168 : Tree 11 := .split 2 0x40512150 0 8 (18046266511059) box36653_5_gram169 box36653_5_gram170
private theorem box36653_5_gram168_checked : box36653_5_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram167_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram168_run box36653_5_gram168_left_eq box36653_5_gram168_right_eq box36653_5_gram169_checked box36653_5_gram170_checked

private def box36653_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram167_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram173_run0 : Option (Grid 11) := box36653_5_gram173_run0Rows.map Grid.ofRows
private theorem box36653_5_gram173_run0_eq : (box36653_5_gram167_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram173_run0 := by decide +kernel

private theorem box36653_5_gram173_run : box36653_5_gram167_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram173_run0 :=
  box36653_5_gram173_run0_eq

private def box36653_5_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram173_run0 0 0 0 8 (18046266511059) false).map Grid.toRows)
private def box36653_5_gram173_left : Option (Grid 11) := box36653_5_gram173_leftRows.map Grid.ofRows
private theorem box36653_5_gram173_left_eq : splitChild? row36653Orientation.signs box36653_5_gram173_run0 0 0 0 8 (18046266511059) false = box36653_5_gram173_left := by decide +kernel

private def box36653_5_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram173_run0 0 0 0 8 (18046266511059) true).map Grid.toRows)
private def box36653_5_gram173_right : Option (Grid 11) := box36653_5_gram173_rightRows.map Grid.ofRows
private theorem box36653_5_gram173_right_eq : splitChild? row36653Orientation.signs box36653_5_gram173_run0 0 0 0 8 (18046266511059) true = box36653_5_gram173_right := by decide +kernel

private def box36653_5_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram173_left.bind (run row36653Orientation.signs 8 0x541054a6408660846052405164a0a68054a6a685a085a065a0626520a685605265206083))).map Grid.toRows)
private def box36653_5_gram174_run0 : Option (Grid 11) := box36653_5_gram174_run0Rows.map Grid.ofRows
private theorem box36653_5_gram174_run0_eq : (box36653_5_gram173_left.bind (run row36653Orientation.signs 8 0x541054a6408660846052405164a0a68054a6a685a085a065a0626520a685605265206083)) = box36653_5_gram174_run0 := by decide +kernel

private def box36653_5_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram174_run0.bind (run row36653Orientation.signs 8 0x541054a6408660846052405164a0a68054a6a685))).map Grid.toRows)
private def box36653_5_gram174_run8 : Option (Grid 11) := box36653_5_gram174_run8Rows.map Grid.ofRows
private theorem box36653_5_gram174_run8_eq : (box36653_5_gram174_run0.bind (run row36653Orientation.signs 8 0x541054a6408660846052405164a0a68054a6a685)) = box36653_5_gram174_run8 := by decide +kernel

private def box36653_5_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram174_run8.bind (run row36653Orientation.signs 2 0x541054a6))).map Grid.toRows)
private def box36653_5_gram174_run16 : Option (Grid 11) := box36653_5_gram174_run16Rows.map Grid.ofRows
private theorem box36653_5_gram174_run16_eq : (box36653_5_gram174_run8.bind (run row36653Orientation.signs 2 0x541054a6)) = box36653_5_gram174_run16 := by decide +kernel

private theorem box36653_5_gram174_run : box36653_5_gram173_left.bind (run row36653Orientation.signs 18 0x541054a6408660846052405164a0a68054a6a685a085a065a0626520a685605265206083) = box36653_5_gram174_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x541054a6408660846052405164a0a68054a6a685a085a065a0626520a685605265206083 box36653_5_gram174_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x541054a6408660846052405164a0a68054a6a685 box36653_5_gram174_run8_eq (box36653_5_gram174_run16_eq))

def box36653_5_gram174 : Tree 11 := .close 18 0x541054a6408660846052405164a0a68054a6a685a085a065a0626520a685605265206083
private theorem box36653_5_gram174_checked : box36653_5_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram173_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram174_run (by decide +kernel)

private def box36653_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram173_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram175_run0 : Option (Grid 11) := box36653_5_gram175_run0Rows.map Grid.ofRows
private theorem box36653_5_gram175_run0_eq : (box36653_5_gram173_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram175_run0 := by decide +kernel

private theorem box36653_5_gram175_run : box36653_5_gram173_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_5_gram175_run0 :=
  box36653_5_gram175_run0_eq

private def box36653_5_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram175_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram175_left : Option (Grid 11) := box36653_5_gram175_leftRows.map Grid.ofRows
private theorem box36653_5_gram175_left_eq : splitChild? row36653Orientation.signs box36653_5_gram175_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram175_left := by decide +kernel

private def box36653_5_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram175_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram175_right : Option (Grid 11) := box36653_5_gram175_rightRows.map Grid.ofRows
private theorem box36653_5_gram175_right_eq : splitChild? row36653Orientation.signs box36653_5_gram175_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram175_right := by decide +kernel

private def box36653_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram175_left.bind (run row36653Orientation.signs 8 0x6084645360524051438053606520541053a8a3864086a685605264a06520a685a06260526520a6856052405165a854a8a2855380))).map Grid.toRows)
private def box36653_5_gram176_run0 : Option (Grid 11) := box36653_5_gram176_run0Rows.map Grid.ofRows
private theorem box36653_5_gram176_run0_eq : (box36653_5_gram175_left.bind (run row36653Orientation.signs 8 0x6084645360524051438053606520541053a8a3864086a685605264a06520a685a06260526520a6856052405165a854a8a2855380)) = box36653_5_gram176_run0 := by decide +kernel

private def box36653_5_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram176_run0.bind (run row36653Orientation.signs 8 0x6084645360524051438053606520541053a8a3864086a685605264a06520a685a0626052))).map Grid.toRows)
private def box36653_5_gram176_run8 : Option (Grid 11) := box36653_5_gram176_run8Rows.map Grid.ofRows
private theorem box36653_5_gram176_run8_eq : (box36653_5_gram176_run0.bind (run row36653Orientation.signs 8 0x6084645360524051438053606520541053a8a3864086a685605264a06520a685a0626052)) = box36653_5_gram176_run8 := by decide +kernel

private def box36653_5_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram176_run8.bind (run row36653Orientation.signs 8 0x6084645360524051438053606520541053a8a386))).map Grid.toRows)
private def box36653_5_gram176_run16 : Option (Grid 11) := box36653_5_gram176_run16Rows.map Grid.ofRows
private theorem box36653_5_gram176_run16_eq : (box36653_5_gram176_run8.bind (run row36653Orientation.signs 8 0x6084645360524051438053606520541053a8a386)) = box36653_5_gram176_run16 := by decide +kernel

private def box36653_5_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram176_run16.bind (run row36653Orientation.signs 2 0x60846453))).map Grid.toRows)
private def box36653_5_gram176_run24 : Option (Grid 11) := box36653_5_gram176_run24Rows.map Grid.ofRows
private theorem box36653_5_gram176_run24_eq : (box36653_5_gram176_run16.bind (run row36653Orientation.signs 2 0x60846453)) = box36653_5_gram176_run24 := by decide +kernel

private theorem box36653_5_gram176_run : box36653_5_gram175_left.bind (run row36653Orientation.signs 26 0x6084645360524051438053606520541053a8a3864086a685605264a06520a685a06260526520a6856052405165a854a8a2855380) = box36653_5_gram176_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x6084645360524051438053606520541053a8a3864086a685605264a06520a685a06260526520a6856052405165a854a8a2855380 box36653_5_gram176_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x6084645360524051438053606520541053a8a3864086a685605264a06520a685a0626052 box36653_5_gram176_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6084645360524051438053606520541053a8a386 box36653_5_gram176_run16_eq (box36653_5_gram176_run24_eq)))

def box36653_5_gram176 : Tree 11 := .close 26 0x6084645360524051438053606520541053a8a3864086a685605264a06520a685a06260526520a6856052405165a854a8a2855380
private theorem box36653_5_gram176_checked : box36653_5_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram175_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram176_run (by decide +kernel)

private def box36653_5_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram175_right.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a164a0a680a180a085a365a083a05260525310a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_5_gram177_run0 : Option (Grid 11) := box36653_5_gram177_run0Rows.map Grid.ofRows
private theorem box36653_5_gram177_run0_eq : (box36653_5_gram175_right.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a164a0a680a180a085a365a083a05260525310a386a685a2856582318082508150)) = box36653_5_gram177_run0 := by decide +kernel

private def box36653_5_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram177_run0.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a164a0a680a180a085a365a083a0526052))).map Grid.toRows)
private def box36653_5_gram177_run8 : Option (Grid 11) := box36653_5_gram177_run8Rows.map Grid.ofRows
private theorem box36653_5_gram177_run8_eq : (box36653_5_gram177_run0.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a164a0a680a180a085a365a083a0526052)) = box36653_5_gram177_run8 := by decide +kernel

private def box36653_5_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram177_run8.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a1))).map Grid.toRows)
private def box36653_5_gram177_run16 : Option (Grid 11) := box36653_5_gram177_run16Rows.map Grid.ofRows
private theorem box36653_5_gram177_run16_eq : (box36653_5_gram177_run8.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a1)) = box36653_5_gram177_run16 := by decide +kernel

private def box36653_5_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram177_run16.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a0))).map Grid.toRows)
private def box36653_5_gram177_run24 : Option (Grid 11) := box36653_5_gram177_run24Rows.map Grid.ofRows
private theorem box36653_5_gram177_run24_eq : (box36653_5_gram177_run16.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a0)) = box36653_5_gram177_run24 := by decide +kernel

private def box36653_5_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram177_run24.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a64286))).map Grid.toRows)
private def box36653_5_gram177_run32 : Option (Grid 11) := box36653_5_gram177_run32Rows.map Grid.ofRows
private theorem box36653_5_gram177_run32_eq : (box36653_5_gram177_run24.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a64286)) = box36653_5_gram177_run32 := by decide +kernel

private def box36653_5_gram177_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram177_run32.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083))).map Grid.toRows)
private def box36653_5_gram177_run40 : Option (Grid 11) := box36653_5_gram177_run40Rows.map Grid.ofRows
private theorem box36653_5_gram177_run40_eq : (box36653_5_gram177_run32.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083)) = box36653_5_gram177_run40 := by decide +kernel

private def box36653_5_gram177_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram177_run40.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a1426051))).map Grid.toRows)
private def box36653_5_gram177_run48 : Option (Grid 11) := box36653_5_gram177_run48Rows.map Grid.ofRows
private theorem box36653_5_gram177_run48_eq : (box36653_5_gram177_run40.bind (run row36653Orientation.signs 8 0x632161203210218681a561a53165618460a28162a1426051)) = box36653_5_gram177_run48 := by decide +kernel

private def box36653_5_gram177_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram177_run48.bind (run row36653Orientation.signs 4 0x6321612032102186))).map Grid.toRows)
private def box36653_5_gram177_run56 : Option (Grid 11) := box36653_5_gram177_run56Rows.map Grid.ofRows
private theorem box36653_5_gram177_run56_eq : (box36653_5_gram177_run48.bind (run row36653Orientation.signs 4 0x6321612032102186)) = box36653_5_gram177_run56 := by decide +kernel

private theorem box36653_5_gram177_run : box36653_5_gram175_right.bind (run row36653Orientation.signs 60 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a164a0a680a180a085a365a083a05260525310a386a685a2856582318082508150) = box36653_5_gram177_run56 :=
  run_from_eq row36653Orientation.signs 8 52 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a164a0a680a180a085a365a083a05260525310a386a685a2856582318082508150 box36653_5_gram177_run0_eq (run_from_eq row36653Orientation.signs 8 44 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a164a0a680a180a085a365a083a0526052 box36653_5_gram177_run8_eq (run_from_eq row36653Orientation.signs 8 36 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a1 box36653_5_gram177_run16_eq (run_from_eq row36653Orientation.signs 8 28 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a0 box36653_5_gram177_run24_eq (run_from_eq row36653Orientation.signs 8 20 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a64286 box36653_5_gram177_run32_eq (run_from_eq row36653Orientation.signs 8 12 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083 box36653_5_gram177_run40_eq (run_from_eq row36653Orientation.signs 8 4 0x632161203210218681a561a53165618460a28162a1426051 box36653_5_gram177_run48_eq (box36653_5_gram177_run56_eq)))))))

def box36653_5_gram177 : Tree 11 := .close 60 0x632161203210218681a561a53165618460a28162a142605164a053a8428681a561a5a3656184a083a14264a042a0a6806520421040a6428681a5a36560a4a0836052a142405164a06520421040a64286a36560a4a08354a164a0a680a180a085a365a083a05260525310a386a685a2856582318082508150
private theorem box36653_5_gram177_checked : box36653_5_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram175_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram177_run (by decide +kernel)

def box36653_5_gram175 : Tree 11 := .split 1 0xa083 5 8 (-120189499548354) box36653_5_gram176 box36653_5_gram177
private theorem box36653_5_gram175_checked : box36653_5_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram173_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram175_run box36653_5_gram175_left_eq box36653_5_gram175_right_eq box36653_5_gram176_checked box36653_5_gram177_checked

def box36653_5_gram173 : Tree 11 := .split 1 0x2150 0 8 (18046266511059) box36653_5_gram174 box36653_5_gram175
private theorem box36653_5_gram173_checked : box36653_5_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram167_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram173_run box36653_5_gram173_left_eq box36653_5_gram173_right_eq box36653_5_gram174_checked box36653_5_gram175_checked

def box36653_5_gram167 : Tree 11 := .split 1 0xa285 0 5 (171261116067000) box36653_5_gram168 box36653_5_gram173
private theorem box36653_5_gram167_checked : box36653_5_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram165_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram167_run box36653_5_gram167_left_eq box36653_5_gram167_right_eq box36653_5_gram168_checked box36653_5_gram173_checked

def box36653_5_gram165 : Tree 11 := .split 1 0x6083 5 8 (-145725307807677) box36653_5_gram166 box36653_5_gram167
private theorem box36653_5_gram165_checked : box36653_5_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram164_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram165_run box36653_5_gram165_left_eq box36653_5_gram165_right_eq box36653_5_gram166_checked box36653_5_gram167_checked

private def box36653_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram164_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram178_run0 : Option (Grid 11) := box36653_5_gram178_run0Rows.map Grid.ofRows
private theorem box36653_5_gram178_run0_eq : (box36653_5_gram164_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram178_run0 := by decide +kernel

private theorem box36653_5_gram178_run : box36653_5_gram164_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_5_gram178_run0 :=
  box36653_5_gram178_run0_eq

private def box36653_5_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram178_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram178_left : Option (Grid 11) := box36653_5_gram178_leftRows.map Grid.ofRows
private theorem box36653_5_gram178_left_eq : splitChild? row36653Orientation.signs box36653_5_gram178_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram178_left := by decide +kernel

private def box36653_5_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram178_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram178_right : Option (Grid 11) := box36653_5_gram178_rightRows.map Grid.ofRows
private theorem box36653_5_gram178_right_eq : splitChild? row36653Orientation.signs box36653_5_gram178_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram178_right := by decide +kernel

private def box36653_5_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram178_left.bind (run row36653Orientation.signs 8 0x60526520a2856052405165a854a882a5))).map Grid.toRows)
private def box36653_5_gram179_run0 : Option (Grid 11) := box36653_5_gram179_run0Rows.map Grid.ofRows
private theorem box36653_5_gram179_run0_eq : (box36653_5_gram178_left.bind (run row36653Orientation.signs 8 0x60526520a2856052405165a854a882a5)) = box36653_5_gram179_run0 := by decide +kernel

private theorem box36653_5_gram179_run : box36653_5_gram178_left.bind (run row36653Orientation.signs 8 0x60526520a2856052405165a854a882a5) = box36653_5_gram179_run0 :=
  box36653_5_gram179_run0_eq

private def box36653_5_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram179_run0 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram179_left : Option (Grid 11) := box36653_5_gram179_leftRows.map Grid.ofRows
private theorem box36653_5_gram179_left_eq : splitChild? row36653Orientation.signs box36653_5_gram179_run0 0 0 0 5 (171261116067000) false = box36653_5_gram179_left := by decide +kernel

private def box36653_5_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram179_run0 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram179_right : Option (Grid 11) := box36653_5_gram179_rightRows.map Grid.ofRows
private theorem box36653_5_gram179_right_eq : splitChild? row36653Orientation.signs box36653_5_gram179_run0 0 0 0 5 (171261116067000) true = box36653_5_gram179_right := by decide +kernel

private def box36653_5_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram179_left.bind (run row36653Orientation.signs 8 0x504154606450654065205410408664a040a6a685a05260526520))).map Grid.toRows)
private def box36653_5_gram180_run0 : Option (Grid 11) := box36653_5_gram180_run0Rows.map Grid.ofRows
private theorem box36653_5_gram180_run0_eq : (box36653_5_gram179_left.bind (run row36653Orientation.signs 8 0x504154606450654065205410408664a040a6a685a05260526520)) = box36653_5_gram180_run0 := by decide +kernel

private def box36653_5_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram180_run0.bind (run row36653Orientation.signs 5 0x50415460645065406520))).map Grid.toRows)
private def box36653_5_gram180_run8 : Option (Grid 11) := box36653_5_gram180_run8Rows.map Grid.ofRows
private theorem box36653_5_gram180_run8_eq : (box36653_5_gram180_run0.bind (run row36653Orientation.signs 5 0x50415460645065406520)) = box36653_5_gram180_run8 := by decide +kernel

private theorem box36653_5_gram180_run : box36653_5_gram179_left.bind (run row36653Orientation.signs 13 0x504154606450654065205410408664a040a6a685a05260526520) = box36653_5_gram180_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x504154606450654065205410408664a040a6a685a05260526520 box36653_5_gram180_run0_eq (box36653_5_gram180_run8_eq)

def box36653_5_gram180 : Tree 11 := .close 13 0x504154606450654065205410408664a040a6a685a05260526520
private theorem box36653_5_gram180_checked : box36653_5_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram179_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram180_run (by decide +kernel)

private def box36653_5_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram179_right.bind (run row36653Orientation.signs 8 0x54606540643065205410408664536052438053606520408560524051548065205320))).map Grid.toRows)
private def box36653_5_gram181_run0 : Option (Grid 11) := box36653_5_gram181_run0Rows.map Grid.ofRows
private theorem box36653_5_gram181_run0_eq : (box36653_5_gram179_right.bind (run row36653Orientation.signs 8 0x54606540643065205410408664536052438053606520408560524051548065205320)) = box36653_5_gram181_run0 := by decide +kernel

private def box36653_5_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram181_run0.bind (run row36653Orientation.signs 8 0x546065406430652054104086645360524380))).map Grid.toRows)
private def box36653_5_gram181_run8 : Option (Grid 11) := box36653_5_gram181_run8Rows.map Grid.ofRows
private theorem box36653_5_gram181_run8_eq : (box36653_5_gram181_run0.bind (run row36653Orientation.signs 8 0x546065406430652054104086645360524380)) = box36653_5_gram181_run8 := by decide +kernel

private def box36653_5_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram181_run8.bind (run row36653Orientation.signs 1 0x5460))).map Grid.toRows)
private def box36653_5_gram181_run16 : Option (Grid 11) := box36653_5_gram181_run16Rows.map Grid.ofRows
private theorem box36653_5_gram181_run16_eq : (box36653_5_gram181_run8.bind (run row36653Orientation.signs 1 0x5460)) = box36653_5_gram181_run16 := by decide +kernel

private theorem box36653_5_gram181_run : box36653_5_gram179_right.bind (run row36653Orientation.signs 17 0x54606540643065205410408664536052438053606520408560524051548065205320) = box36653_5_gram181_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x54606540643065205410408664536052438053606520408560524051548065205320 box36653_5_gram181_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x546065406430652054104086645360524380 box36653_5_gram181_run8_eq (box36653_5_gram181_run16_eq))

def box36653_5_gram181 : Tree 11 := .close 17 0x54606540643065205410408664536052438053606520408560524051548065205320
private theorem box36653_5_gram181_checked : box36653_5_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram179_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram181_run (by decide +kernel)

def box36653_5_gram179 : Tree 11 := .split 8 0x60526520a2856052405165a854a882a5 0 5 (171261116067000) box36653_5_gram180 box36653_5_gram181
private theorem box36653_5_gram179_checked : box36653_5_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram178_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram179_run box36653_5_gram179_left_eq box36653_5_gram179_right_eq box36653_5_gram180_checked box36653_5_gram181_checked

private theorem box36653_5_gram182_run : box36653_5_gram178_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram178_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram178_right

private def box36653_5_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram178_right 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram182_left : Option (Grid 11) := box36653_5_gram182_leftRows.map Grid.ofRows
private theorem box36653_5_gram182_left_eq : splitChild? row36653Orientation.signs box36653_5_gram178_right 0 0 0 5 (171261116067000) false = box36653_5_gram182_left := by decide +kernel

private def box36653_5_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram178_right 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram182_right : Option (Grid 11) := box36653_5_gram182_rightRows.map Grid.ofRows
private theorem box36653_5_gram182_right_eq : splitChild? row36653Orientation.signs box36653_5_gram178_right 0 0 0 5 (171261116067000) true = box36653_5_gram182_right := by decide +kernel

private def box36653_5_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram182_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram183_run0 : Option (Grid 11) := box36653_5_gram183_run0Rows.map Grid.ofRows
private theorem box36653_5_gram183_run0_eq : (box36653_5_gram182_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram183_run0 := by decide +kernel

private theorem box36653_5_gram183_run : box36653_5_gram182_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram183_run0 :=
  box36653_5_gram183_run0_eq

private def box36653_5_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram183_run0 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram183_left : Option (Grid 11) := box36653_5_gram183_leftRows.map Grid.ofRows
private theorem box36653_5_gram183_left_eq : splitChild? row36653Orientation.signs box36653_5_gram183_run0 0 0 0 8 (69117883029706) false = box36653_5_gram183_left := by decide +kernel

private def box36653_5_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram183_run0 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram183_right : Option (Grid 11) := box36653_5_gram183_rightRows.map Grid.ofRows
private theorem box36653_5_gram183_right_eq : splitChild? row36653Orientation.signs box36653_5_gram183_run0 0 0 0 8 (69117883029706) true = box36653_5_gram183_right := by decide +kernel

private theorem box36653_5_gram184_run : box36653_5_gram183_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram183_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram183_left

private def box36653_5_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram183_left 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram184_left : Option (Grid 11) := box36653_5_gram184_leftRows.map Grid.ofRows
private theorem box36653_5_gram184_left_eq : splitChild? row36653Orientation.signs box36653_5_gram183_left 0 0 5 8 (-120189499548354) false = box36653_5_gram184_left := by decide +kernel

private def box36653_5_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram183_left 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram184_right : Option (Grid 11) := box36653_5_gram184_rightRows.map Grid.ofRows
private theorem box36653_5_gram184_right_eq : splitChild? row36653Orientation.signs box36653_5_gram183_left 0 0 5 8 (-120189499548354) true = box36653_5_gram184_right := by decide +kernel

private def box36653_5_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram184_left.bind (run row36653Orientation.signs 8 0x3160421053a840a64286618464a0a083a360a083a386a6856052652061206052652060526520a0526052405165a854a8a285318082508150))).map Grid.toRows)
private def box36653_5_gram185_run0 : Option (Grid 11) := box36653_5_gram185_run0Rows.map Grid.ofRows
private theorem box36653_5_gram185_run0_eq : (box36653_5_gram184_left.bind (run row36653Orientation.signs 8 0x3160421053a840a64286618464a0a083a360a083a386a6856052652061206052652060526520a0526052405165a854a8a285318082508150)) = box36653_5_gram185_run0 := by decide +kernel

private def box36653_5_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram185_run0.bind (run row36653Orientation.signs 8 0x3160421053a840a64286618464a0a083a360a083a386a6856052652061206052652060526520a052))).map Grid.toRows)
private def box36653_5_gram185_run8 : Option (Grid 11) := box36653_5_gram185_run8Rows.map Grid.ofRows
private theorem box36653_5_gram185_run8_eq : (box36653_5_gram185_run0.bind (run row36653Orientation.signs 8 0x3160421053a840a64286618464a0a083a360a083a386a6856052652061206052652060526520a052)) = box36653_5_gram185_run8 := by decide +kernel

private def box36653_5_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram185_run8.bind (run row36653Orientation.signs 8 0x3160421053a840a64286618464a0a083a360a083a386a685))).map Grid.toRows)
private def box36653_5_gram185_run16 : Option (Grid 11) := box36653_5_gram185_run16Rows.map Grid.ofRows
private theorem box36653_5_gram185_run16_eq : (box36653_5_gram185_run8.bind (run row36653Orientation.signs 8 0x3160421053a840a64286618464a0a083a360a083a386a685)) = box36653_5_gram185_run16 := by decide +kernel

private def box36653_5_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram185_run16.bind (run row36653Orientation.signs 4 0x3160421053a840a6))).map Grid.toRows)
private def box36653_5_gram185_run24 : Option (Grid 11) := box36653_5_gram185_run24Rows.map Grid.ofRows
private theorem box36653_5_gram185_run24_eq : (box36653_5_gram185_run16.bind (run row36653Orientation.signs 4 0x3160421053a840a6)) = box36653_5_gram185_run24 := by decide +kernel

private theorem box36653_5_gram185_run : box36653_5_gram184_left.bind (run row36653Orientation.signs 28 0x3160421053a840a64286618464a0a083a360a083a386a6856052652061206052652060526520a0526052405165a854a8a285318082508150) = box36653_5_gram185_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x3160421053a840a64286618464a0a083a360a083a386a6856052652061206052652060526520a0526052405165a854a8a285318082508150 box36653_5_gram185_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x3160421053a840a64286618464a0a083a360a083a386a6856052652061206052652060526520a052 box36653_5_gram185_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x3160421053a840a64286618464a0a083a360a083a386a685 box36653_5_gram185_run16_eq (box36653_5_gram185_run24_eq)))

private def box36653_5_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram185_run24 0 0 0 5 (158493211937338) false).map Grid.toRows)
private def box36653_5_gram185_left : Option (Grid 11) := box36653_5_gram185_leftRows.map Grid.ofRows
private theorem box36653_5_gram185_left_eq : splitChild? row36653Orientation.signs box36653_5_gram185_run24 0 0 0 5 (158493211937338) false = box36653_5_gram185_left := by decide +kernel

private def box36653_5_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram185_run24 0 0 0 5 (158493211937338) true).map Grid.toRows)
private def box36653_5_gram185_right : Option (Grid 11) := box36653_5_gram185_rightRows.map Grid.ofRows
private theorem box36653_5_gram185_right_eq : splitChild? row36653Orientation.signs box36653_5_gram185_run24 0 0 0 5 (158493211937338) true = box36653_5_gram185_right := by decide +kernel

private def box36653_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram185_left.bind (run row36653Orientation.signs 7 0x853053a8a3656582538082505310))).map Grid.toRows)
private def box36653_5_gram186_run0 : Option (Grid 11) := box36653_5_gram186_run0Rows.map Grid.ofRows
private theorem box36653_5_gram186_run0_eq : (box36653_5_gram185_left.bind (run row36653Orientation.signs 7 0x853053a8a3656582538082505310)) = box36653_5_gram186_run0 := by decide +kernel

private theorem box36653_5_gram186_run : box36653_5_gram185_left.bind (run row36653Orientation.signs 7 0x853053a8a3656582538082505310) = box36653_5_gram186_run0 :=
  box36653_5_gram186_run0_eq

def box36653_5_gram186 : Tree 11 := .close 7 0x853053a8a3656582538082505310
private theorem box36653_5_gram186_checked : box36653_5_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram185_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram186_run (by decide +kernel)

private def box36653_5_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram185_right.bind (run row36653Orientation.signs 8 0x32818261326161803160612081a561846052a142815021506520))).map Grid.toRows)
private def box36653_5_gram187_run0 : Option (Grid 11) := box36653_5_gram187_run0Rows.map Grid.ofRows
private theorem box36653_5_gram187_run0_eq : (box36653_5_gram185_right.bind (run row36653Orientation.signs 8 0x32818261326161803160612081a561846052a142815021506520)) = box36653_5_gram187_run0 := by decide +kernel

private def box36653_5_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram187_run0.bind (run row36653Orientation.signs 5 0x32818261326161803160))).map Grid.toRows)
private def box36653_5_gram187_run8 : Option (Grid 11) := box36653_5_gram187_run8Rows.map Grid.ofRows
private theorem box36653_5_gram187_run8_eq : (box36653_5_gram187_run0.bind (run row36653Orientation.signs 5 0x32818261326161803160)) = box36653_5_gram187_run8 := by decide +kernel

private theorem box36653_5_gram187_run : box36653_5_gram185_right.bind (run row36653Orientation.signs 13 0x32818261326161803160612081a561846052a142815021506520) = box36653_5_gram187_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x32818261326161803160612081a561846052a142815021506520 box36653_5_gram187_run0_eq (box36653_5_gram187_run8_eq)

def box36653_5_gram187 : Tree 11 := .close 13 0x32818261326161803160612081a561846052a142815021506520
private theorem box36653_5_gram187_checked : box36653_5_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram185_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram187_run (by decide +kernel)

def box36653_5_gram185 : Tree 11 := .split 28 0x3160421053a840a64286618464a0a083a360a083a386a6856052652061206052652060526520a0526052405165a854a8a285318082508150 0 5 (158493211937338) box36653_5_gram186 box36653_5_gram187
private theorem box36653_5_gram185_checked : box36653_5_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram184_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram185_run box36653_5_gram185_left_eq box36653_5_gram185_right_eq box36653_5_gram186_checked box36653_5_gram187_checked

private def box36653_5_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram184_right.bind (run row36653Orientation.signs 8 0x531053a8a386a6856582318082508150))).map Grid.toRows)
private def box36653_5_gram188_run0 : Option (Grid 11) := box36653_5_gram188_run0Rows.map Grid.ofRows
private theorem box36653_5_gram188_run0_eq : (box36653_5_gram184_right.bind (run row36653Orientation.signs 8 0x531053a8a386a6856582318082508150)) = box36653_5_gram188_run0 := by decide +kernel

private theorem box36653_5_gram188_run : box36653_5_gram184_right.bind (run row36653Orientation.signs 8 0x531053a8a386a6856582318082508150) = box36653_5_gram188_run0 :=
  box36653_5_gram188_run0_eq

private def box36653_5_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram188_run0 0 0 5 8 (-107421595418692) false).map Grid.toRows)
private def box36653_5_gram188_left : Option (Grid 11) := box36653_5_gram188_leftRows.map Grid.ofRows
private theorem box36653_5_gram188_left_eq : splitChild? row36653Orientation.signs box36653_5_gram188_run0 0 0 5 8 (-107421595418692) false = box36653_5_gram188_left := by decide +kernel

private def box36653_5_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram188_run0 0 0 5 8 (-107421595418692) true).map Grid.toRows)
private def box36653_5_gram188_right : Option (Grid 11) := box36653_5_gram188_rightRows.map Grid.ofRows
private theorem box36653_5_gram188_right_eq : splitChild? row36653Orientation.signs box36653_5_gram188_run0 0 0 5 8 (-107421595418692) true = box36653_5_gram188_right := by decide +kernel

private def box36653_5_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram188_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250))).map Grid.toRows)
private def box36653_5_gram189_run0 : Option (Grid 11) := box36653_5_gram189_run0Rows.map Grid.ofRows
private theorem box36653_5_gram189_run0_eq : (box36653_5_gram188_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250)) = box36653_5_gram189_run0 := by decide +kernel

private theorem box36653_5_gram189_run : box36653_5_gram188_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250) = box36653_5_gram189_run0 :=
  box36653_5_gram189_run0_eq

def box36653_5_gram189 : Tree 11 := .close 7 0x853053a8a365a685658253808250
private theorem box36653_5_gram189_checked : box36653_5_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram188_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram189_run (by decide +kernel)

private def box36653_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram188_right.bind (run row36653Orientation.signs 6 0x853053a8a365658253808250))).map Grid.toRows)
private def box36653_5_gram190_run0 : Option (Grid 11) := box36653_5_gram190_run0Rows.map Grid.ofRows
private theorem box36653_5_gram190_run0_eq : (box36653_5_gram188_right.bind (run row36653Orientation.signs 6 0x853053a8a365658253808250)) = box36653_5_gram190_run0 := by decide +kernel

private theorem box36653_5_gram190_run : box36653_5_gram188_right.bind (run row36653Orientation.signs 6 0x853053a8a365658253808250) = box36653_5_gram190_run0 :=
  box36653_5_gram190_run0_eq

def box36653_5_gram190 : Tree 11 := .close 6 0x853053a8a365658253808250
private theorem box36653_5_gram190_checked : box36653_5_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram188_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram190_run (by decide +kernel)

def box36653_5_gram188 : Tree 11 := .split 8 0x531053a8a386a6856582318082508150 5 8 (-107421595418692) box36653_5_gram189 box36653_5_gram190
private theorem box36653_5_gram188_checked : box36653_5_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram184_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram188_run box36653_5_gram188_left_eq box36653_5_gram188_right_eq box36653_5_gram189_checked box36653_5_gram190_checked

def box36653_5_gram184 : Tree 11 := .split 0 0x0 5 8 (-120189499548354) box36653_5_gram185 box36653_5_gram188
private theorem box36653_5_gram184_checked : box36653_5_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram183_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram184_run box36653_5_gram184_left_eq box36653_5_gram184_right_eq box36653_5_gram185_checked box36653_5_gram188_checked

private theorem box36653_5_gram191_run : box36653_5_gram183_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram183_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram183_right

private def box36653_5_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram183_right 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram191_left : Option (Grid 11) := box36653_5_gram191_leftRows.map Grid.ofRows
private theorem box36653_5_gram191_left_eq : splitChild? row36653Orientation.signs box36653_5_gram183_right 0 0 5 8 (-120189499548354) false = box36653_5_gram191_left := by decide +kernel

private def box36653_5_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram183_right 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram191_right : Option (Grid 11) := box36653_5_gram191_rightRows.map Grid.ofRows
private theorem box36653_5_gram191_right_eq : splitChild? row36653Orientation.signs box36653_5_gram183_right 0 0 5 8 (-120189499548354) true = box36653_5_gram191_right := by decide +kernel

private def box36653_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram191_left.bind (run row36653Orientation.signs 8 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a0836052a68532606520a0526052405154805320321065a8a2854051548031808150))).map Grid.toRows)
private def box36653_5_gram192_run0 : Option (Grid 11) := box36653_5_gram192_run0Rows.map Grid.ofRows
private theorem box36653_5_gram192_run0_eq : (box36653_5_gram191_left.bind (run row36653Orientation.signs 8 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a0836052a68532606520a0526052405154805320321065a8a2854051548031808150)) = box36653_5_gram192_run0 := by decide +kernel

private def box36653_5_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram192_run0.bind (run row36653Orientation.signs 8 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a0836052a68532606520a052605240515480))).map Grid.toRows)
private def box36653_5_gram192_run8 : Option (Grid 11) := box36653_5_gram192_run8Rows.map Grid.ofRows
private theorem box36653_5_gram192_run8_eq : (box36653_5_gram192_run0.bind (run row36653Orientation.signs 8 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a0836052a68532606520a052605240515480)) = box36653_5_gram192_run8 := by decide +kernel

private def box36653_5_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram192_run8.bind (run row36653Orientation.signs 8 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a083))).map Grid.toRows)
private def box36653_5_gram192_run16 : Option (Grid 11) := box36653_5_gram192_run16Rows.map Grid.ofRows
private theorem box36653_5_gram192_run16_eq : (box36653_5_gram192_run8.bind (run row36653Orientation.signs 8 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a083)) = box36653_5_gram192_run16 := by decide +kernel

private def box36653_5_gram192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram192_run16.bind (run row36653Orientation.signs 8 0x53a840a6a364a08364a0438040a6a685a364a0835360))).map Grid.toRows)
private def box36653_5_gram192_run24 : Option (Grid 11) := box36653_5_gram192_run24Rows.map Grid.ofRows
private theorem box36653_5_gram192_run24_eq : (box36653_5_gram192_run16.bind (run row36653Orientation.signs 8 0x53a840a6a364a08364a0438040a6a685a364a0835360)) = box36653_5_gram192_run24 := by decide +kernel

private def box36653_5_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram192_run24.bind (run row36653Orientation.signs 3 0x53a840a6a364))).map Grid.toRows)
private def box36653_5_gram192_run32 : Option (Grid 11) := box36653_5_gram192_run32Rows.map Grid.ofRows
private theorem box36653_5_gram192_run32_eq : (box36653_5_gram192_run24.bind (run row36653Orientation.signs 3 0x53a840a6a364)) = box36653_5_gram192_run32 := by decide +kernel

private theorem box36653_5_gram192_run : box36653_5_gram191_left.bind (run row36653Orientation.signs 35 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a0836052a68532606520a0526052405154805320321065a8a2854051548031808150) = box36653_5_gram192_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a0836052a68532606520a0526052405154805320321065a8a2854051548031808150 box36653_5_gram192_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a0836052a68532606520a052605240515480 box36653_5_gram192_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a083 box36653_5_gram192_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x53a840a6a364a08364a0438040a6a685a364a0835360 box36653_5_gram192_run24_eq (box36653_5_gram192_run32_eq))))

private def box36653_5_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram192_run32 0 0 0 8 (81885787159368) false).map Grid.toRows)
private def box36653_5_gram192_left : Option (Grid 11) := box36653_5_gram192_leftRows.map Grid.ofRows
private theorem box36653_5_gram192_left_eq : splitChild? row36653Orientation.signs box36653_5_gram192_run32 0 0 0 8 (81885787159368) false = box36653_5_gram192_left := by decide +kernel

private def box36653_5_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram192_run32 0 0 0 8 (81885787159368) true).map Grid.toRows)
private def box36653_5_gram192_right : Option (Grid 11) := box36653_5_gram192_rightRows.map Grid.ofRows
private theorem box36653_5_gram192_right_eq : splitChild? row36653Orientation.signs box36653_5_gram192_run32 0 0 0 8 (81885787159368) true = box36653_5_gram192_right := by decide +kernel

private def box36653_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram192_left.bind (run row36653Orientation.signs 7 0x408660844063605265a8a6434380))).map Grid.toRows)
private def box36653_5_gram193_run0 : Option (Grid 11) := box36653_5_gram193_run0Rows.map Grid.ofRows
private theorem box36653_5_gram193_run0_eq : (box36653_5_gram192_left.bind (run row36653Orientation.signs 7 0x408660844063605265a8a6434380)) = box36653_5_gram193_run0 := by decide +kernel

private theorem box36653_5_gram193_run : box36653_5_gram192_left.bind (run row36653Orientation.signs 7 0x408660844063605265a8a6434380) = box36653_5_gram193_run0 :=
  box36653_5_gram193_run0_eq

def box36653_5_gram193 : Tree 11 := .close 7 0x408660844063605265a8a6434380
private theorem box36653_5_gram193_checked : box36653_5_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram192_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram193_run (by decide +kernel)

private def box36653_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram192_right.bind (run row36653Orientation.signs 8 0x60844063645360524051543143805320321065a853a8a3544063a64340515431438031808150))).map Grid.toRows)
private def box36653_5_gram194_run0 : Option (Grid 11) := box36653_5_gram194_run0Rows.map Grid.ofRows
private theorem box36653_5_gram194_run0_eq : (box36653_5_gram192_right.bind (run row36653Orientation.signs 8 0x60844063645360524051543143805320321065a853a8a3544063a64340515431438031808150)) = box36653_5_gram194_run0 := by decide +kernel

private def box36653_5_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram194_run0.bind (run row36653Orientation.signs 8 0x60844063645360524051543143805320321065a853a8))).map Grid.toRows)
private def box36653_5_gram194_run8 : Option (Grid 11) := box36653_5_gram194_run8Rows.map Grid.ofRows
private theorem box36653_5_gram194_run8_eq : (box36653_5_gram194_run0.bind (run row36653Orientation.signs 8 0x60844063645360524051543143805320321065a853a8)) = box36653_5_gram194_run8 := by decide +kernel

private def box36653_5_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram194_run8.bind (run row36653Orientation.signs 3 0x608440636453))).map Grid.toRows)
private def box36653_5_gram194_run16 : Option (Grid 11) := box36653_5_gram194_run16Rows.map Grid.ofRows
private theorem box36653_5_gram194_run16_eq : (box36653_5_gram194_run8.bind (run row36653Orientation.signs 3 0x608440636453)) = box36653_5_gram194_run16 := by decide +kernel

private theorem box36653_5_gram194_run : box36653_5_gram192_right.bind (run row36653Orientation.signs 19 0x60844063645360524051543143805320321065a853a8a3544063a64340515431438031808150) = box36653_5_gram194_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x60844063645360524051543143805320321065a853a8a3544063a64340515431438031808150 box36653_5_gram194_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x60844063645360524051543143805320321065a853a8 box36653_5_gram194_run8_eq (box36653_5_gram194_run16_eq))

def box36653_5_gram194 : Tree 11 := .close 19 0x60844063645360524051543143805320321065a853a8a3544063a64340515431438031808150
private theorem box36653_5_gram194_checked : box36653_5_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram192_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram194_run (by decide +kernel)

def box36653_5_gram192 : Tree 11 := .split 35 0x53a840a6a364a08364a0438040a6a685a364a08353606520a685a364605264a043806520a0836052a68532606520a0526052405154805320321065a8a2854051548031808150 0 8 (81885787159368) box36653_5_gram193 box36653_5_gram194
private theorem box36653_5_gram192_checked : box36653_5_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram191_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram192_run box36653_5_gram192_left_eq box36653_5_gram192_right_eq box36653_5_gram193_checked box36653_5_gram194_checked

private def box36653_5_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram191_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_5_gram195_run0 : Option (Grid 11) := box36653_5_gram195_run0Rows.map Grid.ofRows
private theorem box36653_5_gram195_run0_eq : (box36653_5_gram191_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_5_gram195_run0 := by decide +kernel

private theorem box36653_5_gram195_run : box36653_5_gram191_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_5_gram195_run0 :=
  box36653_5_gram195_run0_eq

private def box36653_5_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram195_run0 0 0 0 8 (81885787159368) false).map Grid.toRows)
private def box36653_5_gram195_left : Option (Grid 11) := box36653_5_gram195_leftRows.map Grid.ofRows
private theorem box36653_5_gram195_left_eq : splitChild? row36653Orientation.signs box36653_5_gram195_run0 0 0 0 8 (81885787159368) false = box36653_5_gram195_left := by decide +kernel

private def box36653_5_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram195_run0 0 0 0 8 (81885787159368) true).map Grid.toRows)
private def box36653_5_gram195_right : Option (Grid 11) := box36653_5_gram195_rightRows.map Grid.ofRows
private theorem box36653_5_gram195_right_eq : splitChild? row36653Orientation.signs box36653_5_gram195_run0 0 0 0 8 (81885787159368) true = box36653_5_gram195_right := by decide +kernel

private def box36653_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram195_left.bind (run row36653Orientation.signs 8 0xa083a384a05243805310a285318082508150))).map Grid.toRows)
private def box36653_5_gram196_run0 : Option (Grid 11) := box36653_5_gram196_run0Rows.map Grid.ofRows
private theorem box36653_5_gram196_run0_eq : (box36653_5_gram195_left.bind (run row36653Orientation.signs 8 0xa083a384a05243805310a285318082508150)) = box36653_5_gram196_run0 := by decide +kernel

private def box36653_5_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram196_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram196_run8 : Option (Grid 11) := box36653_5_gram196_run8Rows.map Grid.ofRows
private theorem box36653_5_gram196_run8_eq : (box36653_5_gram196_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram196_run8 := by decide +kernel

private theorem box36653_5_gram196_run : box36653_5_gram195_left.bind (run row36653Orientation.signs 9 0xa083a384a05243805310a285318082508150) = box36653_5_gram196_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a384a05243805310a285318082508150 box36653_5_gram196_run0_eq (box36653_5_gram196_run8_eq)

private def box36653_5_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram196_run8 0 0 5 8 (-107421595418692) false).map Grid.toRows)
private def box36653_5_gram196_left : Option (Grid 11) := box36653_5_gram196_leftRows.map Grid.ofRows
private theorem box36653_5_gram196_left_eq : splitChild? row36653Orientation.signs box36653_5_gram196_run8 0 0 5 8 (-107421595418692) false = box36653_5_gram196_left := by decide +kernel

private def box36653_5_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram196_run8 0 0 5 8 (-107421595418692) true).map Grid.toRows)
private def box36653_5_gram196_right : Option (Grid 11) := box36653_5_gram196_rightRows.map Grid.ofRows
private theorem box36653_5_gram196_right_eq : splitChild? row36653Orientation.signs box36653_5_gram196_run8 0 0 5 8 (-107421595418692) true = box36653_5_gram196_right := by decide +kernel

private def box36653_5_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram196_left.bind (run row36653Orientation.signs 3 0xa083a340a085))).map Grid.toRows)
private def box36653_5_gram197_run0 : Option (Grid 11) := box36653_5_gram197_run0Rows.map Grid.ofRows
private theorem box36653_5_gram197_run0_eq : (box36653_5_gram196_left.bind (run row36653Orientation.signs 3 0xa083a340a085)) = box36653_5_gram197_run0 := by decide +kernel

private theorem box36653_5_gram197_run : box36653_5_gram196_left.bind (run row36653Orientation.signs 3 0xa083a340a085) = box36653_5_gram197_run0 :=
  box36653_5_gram197_run0_eq

def box36653_5_gram197 : Tree 11 := .close 3 0xa083a340a085
private theorem box36653_5_gram197_checked : box36653_5_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram196_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram197_run (by decide +kernel)

private def box36653_5_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram196_right.bind (run row36653Orientation.signs 8 0xa853a380a34053a8a386a685a085658253808250))).map Grid.toRows)
private def box36653_5_gram198_run0 : Option (Grid 11) := box36653_5_gram198_run0Rows.map Grid.ofRows
private theorem box36653_5_gram198_run0_eq : (box36653_5_gram196_right.bind (run row36653Orientation.signs 8 0xa853a380a34053a8a386a685a085658253808250)) = box36653_5_gram198_run0 := by decide +kernel

private def box36653_5_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram198_run0.bind (run row36653Orientation.signs 2 0xa853a380))).map Grid.toRows)
private def box36653_5_gram198_run8 : Option (Grid 11) := box36653_5_gram198_run8Rows.map Grid.ofRows
private theorem box36653_5_gram198_run8_eq : (box36653_5_gram198_run0.bind (run row36653Orientation.signs 2 0xa853a380)) = box36653_5_gram198_run8 := by decide +kernel

private theorem box36653_5_gram198_run : box36653_5_gram196_right.bind (run row36653Orientation.signs 10 0xa853a380a34053a8a386a685a085658253808250) = box36653_5_gram198_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa853a380a34053a8a386a685a085658253808250 box36653_5_gram198_run0_eq (box36653_5_gram198_run8_eq)

def box36653_5_gram198 : Tree 11 := .close 10 0xa853a380a34053a8a386a685a085658253808250
private theorem box36653_5_gram198_checked : box36653_5_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram196_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram198_run (by decide +kernel)

def box36653_5_gram196 : Tree 11 := .split 9 0xa083a384a05243805310a285318082508150 5 8 (-107421595418692) box36653_5_gram197 box36653_5_gram198
private theorem box36653_5_gram196_checked : box36653_5_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram195_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram196_run box36653_5_gram196_left_eq box36653_5_gram196_right_eq box36653_5_gram197_checked box36653_5_gram198_checked

private def box36653_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram195_right.bind (run row36653Orientation.signs 8 0x806440636052648043806520651040a6a6856184a083605264316520612065a8a643a0526052438065a8a285a38461846483a643405154804380318082508150))).map Grid.toRows)
private def box36653_5_gram199_run0 : Option (Grid 11) := box36653_5_gram199_run0Rows.map Grid.ofRows
private theorem box36653_5_gram199_run0_eq : (box36653_5_gram195_right.bind (run row36653Orientation.signs 8 0x806440636052648043806520651040a6a6856184a083605264316520612065a8a643a0526052438065a8a285a38461846483a643405154804380318082508150)) = box36653_5_gram199_run0 := by decide +kernel

private def box36653_5_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram199_run0.bind (run row36653Orientation.signs 8 0x806440636052648043806520651040a6a6856184a083605264316520612065a8a643a0526052438065a8a285a3846184))).map Grid.toRows)
private def box36653_5_gram199_run8 : Option (Grid 11) := box36653_5_gram199_run8Rows.map Grid.ofRows
private theorem box36653_5_gram199_run8_eq : (box36653_5_gram199_run0.bind (run row36653Orientation.signs 8 0x806440636052648043806520651040a6a6856184a083605264316520612065a8a643a0526052438065a8a285a3846184)) = box36653_5_gram199_run8 := by decide +kernel

private def box36653_5_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram199_run8.bind (run row36653Orientation.signs 8 0x806440636052648043806520651040a6a6856184a083605264316520612065a8))).map Grid.toRows)
private def box36653_5_gram199_run16 : Option (Grid 11) := box36653_5_gram199_run16Rows.map Grid.ofRows
private theorem box36653_5_gram199_run16_eq : (box36653_5_gram199_run8.bind (run row36653Orientation.signs 8 0x806440636052648043806520651040a6a6856184a083605264316520612065a8)) = box36653_5_gram199_run16 := by decide +kernel

private def box36653_5_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram199_run16.bind (run row36653Orientation.signs 8 0x806440636052648043806520651040a6))).map Grid.toRows)
private def box36653_5_gram199_run24 : Option (Grid 11) := box36653_5_gram199_run24Rows.map Grid.ofRows
private theorem box36653_5_gram199_run24_eq : (box36653_5_gram199_run16.bind (run row36653Orientation.signs 8 0x806440636052648043806520651040a6)) = box36653_5_gram199_run24 := by decide +kernel

private theorem box36653_5_gram199_run : box36653_5_gram195_right.bind (run row36653Orientation.signs 32 0x806440636052648043806520651040a6a6856184a083605264316520612065a8a643a0526052438065a8a285a38461846483a643405154804380318082508150) = box36653_5_gram199_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x806440636052648043806520651040a6a6856184a083605264316520612065a8a643a0526052438065a8a285a38461846483a643405154804380318082508150 box36653_5_gram199_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x806440636052648043806520651040a6a6856184a083605264316520612065a8a643a0526052438065a8a285a3846184 box36653_5_gram199_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x806440636052648043806520651040a6a6856184a083605264316520612065a8 box36653_5_gram199_run16_eq (box36653_5_gram199_run24_eq)))

def box36653_5_gram199 : Tree 11 := .close 32 0x806440636052648043806520651040a6a6856184a083605264316520612065a8a643a0526052438065a8a285a38461846483a643405154804380318082508150
private theorem box36653_5_gram199_checked : box36653_5_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram195_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram199_run (by decide +kernel)

def box36653_5_gram195 : Tree 11 := .split 1 0x4051 0 8 (81885787159368) box36653_5_gram196 box36653_5_gram199
private theorem box36653_5_gram195_checked : box36653_5_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram191_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram195_run box36653_5_gram195_left_eq box36653_5_gram195_right_eq box36653_5_gram196_checked box36653_5_gram199_checked

def box36653_5_gram191 : Tree 11 := .split 0 0x0 5 8 (-120189499548354) box36653_5_gram192 box36653_5_gram195
private theorem box36653_5_gram191_checked : box36653_5_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram183_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram191_run box36653_5_gram191_left_eq box36653_5_gram191_right_eq box36653_5_gram192_checked box36653_5_gram195_checked

def box36653_5_gram183 : Tree 11 := .split 1 0x2150 0 8 (69117883029706) box36653_5_gram184 box36653_5_gram191
private theorem box36653_5_gram183_checked : box36653_5_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram182_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram183_run box36653_5_gram183_left_eq box36653_5_gram183_right_eq box36653_5_gram184_checked box36653_5_gram191_checked

private theorem box36653_5_gram200_run : box36653_5_gram182_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram182_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram182_right

private def box36653_5_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram182_right 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram200_left : Option (Grid 11) := box36653_5_gram200_leftRows.map Grid.ofRows
private theorem box36653_5_gram200_left_eq : splitChild? row36653Orientation.signs box36653_5_gram182_right 0 0 0 8 (69117883029706) false = box36653_5_gram200_left := by decide +kernel

private def box36653_5_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram182_right 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram200_right : Option (Grid 11) := box36653_5_gram200_rightRows.map Grid.ofRows
private theorem box36653_5_gram200_right_eq : splitChild? row36653Orientation.signs box36653_5_gram182_right 0 0 0 8 (69117883029706) true = box36653_5_gram200_right := by decide +kernel

private theorem box36653_5_gram201_run : box36653_5_gram200_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram200_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram200_left

private def box36653_5_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram200_left 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram201_left : Option (Grid 11) := box36653_5_gram201_leftRows.map Grid.ofRows
private theorem box36653_5_gram201_left_eq : splitChild? row36653Orientation.signs box36653_5_gram200_left 0 0 5 8 (-120189499548354) false = box36653_5_gram201_left := by decide +kernel

private def box36653_5_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram200_left 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram201_right : Option (Grid 11) := box36653_5_gram201_rightRows.map Grid.ofRows
private theorem box36653_5_gram201_right_eq : splitChild? row36653Orientation.signs box36653_5_gram200_left 0 0 5 8 (-120189499548354) true = box36653_5_gram201_right := by decide +kernel

private def box36653_5_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram201_left.bind (run row36653Orientation.signs 8 0x64a8a386a6856052652060524051548065206052405154806520a05260524051548065a8a285))).map Grid.toRows)
private def box36653_5_gram202_run0 : Option (Grid 11) := box36653_5_gram202_run0Rows.map Grid.ofRows
private theorem box36653_5_gram202_run0_eq : (box36653_5_gram201_left.bind (run row36653Orientation.signs 8 0x64a8a386a6856052652060524051548065206052405154806520a05260524051548065a8a285)) = box36653_5_gram202_run0 := by decide +kernel

private def box36653_5_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram202_run0.bind (run row36653Orientation.signs 8 0x64a8a386a68560526520605240515480652060524051))).map Grid.toRows)
private def box36653_5_gram202_run8 : Option (Grid 11) := box36653_5_gram202_run8Rows.map Grid.ofRows
private theorem box36653_5_gram202_run8_eq : (box36653_5_gram202_run0.bind (run row36653Orientation.signs 8 0x64a8a386a68560526520605240515480652060524051)) = box36653_5_gram202_run8 := by decide +kernel

private def box36653_5_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram202_run8.bind (run row36653Orientation.signs 3 0x64a8a386a685))).map Grid.toRows)
private def box36653_5_gram202_run16 : Option (Grid 11) := box36653_5_gram202_run16Rows.map Grid.ofRows
private theorem box36653_5_gram202_run16_eq : (box36653_5_gram202_run8.bind (run row36653Orientation.signs 3 0x64a8a386a685)) = box36653_5_gram202_run16 := by decide +kernel

private theorem box36653_5_gram202_run : box36653_5_gram201_left.bind (run row36653Orientation.signs 19 0x64a8a386a6856052652060524051548065206052405154806520a05260524051548065a8a285) = box36653_5_gram202_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x64a8a386a6856052652060524051548065206052405154806520a05260524051548065a8a285 box36653_5_gram202_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x64a8a386a68560526520605240515480652060524051 box36653_5_gram202_run8_eq (box36653_5_gram202_run16_eq))

private def box36653_5_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram202_run16 0 0 0 5 (184029020196662) false).map Grid.toRows)
private def box36653_5_gram202_left : Option (Grid 11) := box36653_5_gram202_leftRows.map Grid.ofRows
private theorem box36653_5_gram202_left_eq : splitChild? row36653Orientation.signs box36653_5_gram202_run16 0 0 0 5 (184029020196662) false = box36653_5_gram202_left := by decide +kernel

private def box36653_5_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram202_run16 0 0 0 5 (184029020196662) true).map Grid.toRows)
private def box36653_5_gram202_right : Option (Grid 11) := box36653_5_gram202_rightRows.map Grid.ofRows
private theorem box36653_5_gram202_right_eq : splitChild? row36653Orientation.signs box36653_5_gram202_run16 0 0 0 5 (184029020196662) true = box36653_5_gram202_right := by decide +kernel

private def box36653_5_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram202_left.bind (run row36653Orientation.signs 8 0x504242514051541042864086826360523261405164314380326031608250652061205410821040a6a6856184a083a0526052405154803180815021506520))).map Grid.toRows)
private def box36653_5_gram203_run0 : Option (Grid 11) := box36653_5_gram203_run0Rows.map Grid.ofRows
private theorem box36653_5_gram203_run0_eq : (box36653_5_gram202_left.bind (run row36653Orientation.signs 8 0x504242514051541042864086826360523261405164314380326031608250652061205410821040a6a6856184a083a0526052405154803180815021506520)) = box36653_5_gram203_run0 := by decide +kernel

private def box36653_5_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram203_run0.bind (run row36653Orientation.signs 8 0x504242514051541042864086826360523261405164314380326031608250652061205410821040a6a6856184a083))).map Grid.toRows)
private def box36653_5_gram203_run8 : Option (Grid 11) := box36653_5_gram203_run8Rows.map Grid.ofRows
private theorem box36653_5_gram203_run8_eq : (box36653_5_gram203_run0.bind (run row36653Orientation.signs 8 0x504242514051541042864086826360523261405164314380326031608250652061205410821040a6a6856184a083)) = box36653_5_gram203_run8 := by decide +kernel

private def box36653_5_gram203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram203_run8.bind (run row36653Orientation.signs 8 0x504242514051541042864086826360523261405164314380326031608250))).map Grid.toRows)
private def box36653_5_gram203_run16 : Option (Grid 11) := box36653_5_gram203_run16Rows.map Grid.ofRows
private theorem box36653_5_gram203_run16_eq : (box36653_5_gram203_run8.bind (run row36653Orientation.signs 8 0x504242514051541042864086826360523261405164314380326031608250)) = box36653_5_gram203_run16 := by decide +kernel

private def box36653_5_gram203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram203_run16.bind (run row36653Orientation.signs 7 0x5042425140515410428640868263))).map Grid.toRows)
private def box36653_5_gram203_run24 : Option (Grid 11) := box36653_5_gram203_run24Rows.map Grid.ofRows
private theorem box36653_5_gram203_run24_eq : (box36653_5_gram203_run16.bind (run row36653Orientation.signs 7 0x5042425140515410428640868263)) = box36653_5_gram203_run24 := by decide +kernel

private theorem box36653_5_gram203_run : box36653_5_gram202_left.bind (run row36653Orientation.signs 31 0x504242514051541042864086826360523261405164314380326031608250652061205410821040a6a6856184a083a0526052405154803180815021506520) = box36653_5_gram203_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x504242514051541042864086826360523261405164314380326031608250652061205410821040a6a6856184a083a0526052405154803180815021506520 box36653_5_gram203_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x504242514051541042864086826360523261405164314380326031608250652061205410821040a6a6856184a083 box36653_5_gram203_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x504242514051541042864086826360523261405164314380326031608250 box36653_5_gram203_run16_eq (box36653_5_gram203_run24_eq)))

def box36653_5_gram203 : Tree 11 := .close 31 0x504242514051541042864086826360523261405164314380326031608250652061205410821040a6a6856184a083a0526052405154803180815021506520
private theorem box36653_5_gram203_checked : box36653_5_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram202_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram203_run (by decide +kernel)

private def box36653_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram202_right.bind (run row36653Orientation.signs 8 0x50414086608464a2605264306520421043a640a64286a685a08360524051548043806520821064a8a386a6856052815021506520))).map Grid.toRows)
private def box36653_5_gram204_run0 : Option (Grid 11) := box36653_5_gram204_run0Rows.map Grid.ofRows
private theorem box36653_5_gram204_run0_eq : (box36653_5_gram202_right.bind (run row36653Orientation.signs 8 0x50414086608464a2605264306520421043a640a64286a685a08360524051548043806520821064a8a386a6856052815021506520)) = box36653_5_gram204_run0 := by decide +kernel

private def box36653_5_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram204_run0.bind (run row36653Orientation.signs 8 0x50414086608464a2605264306520421043a640a64286a685a08360524051548043806520))).map Grid.toRows)
private def box36653_5_gram204_run8 : Option (Grid 11) := box36653_5_gram204_run8Rows.map Grid.ofRows
private theorem box36653_5_gram204_run8_eq : (box36653_5_gram204_run0.bind (run row36653Orientation.signs 8 0x50414086608464a2605264306520421043a640a64286a685a08360524051548043806520)) = box36653_5_gram204_run8 := by decide +kernel

private def box36653_5_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram204_run8.bind (run row36653Orientation.signs 8 0x50414086608464a2605264306520421043a640a6))).map Grid.toRows)
private def box36653_5_gram204_run16 : Option (Grid 11) := box36653_5_gram204_run16Rows.map Grid.ofRows
private theorem box36653_5_gram204_run16_eq : (box36653_5_gram204_run8.bind (run row36653Orientation.signs 8 0x50414086608464a2605264306520421043a640a6)) = box36653_5_gram204_run16 := by decide +kernel

private def box36653_5_gram204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram204_run16.bind (run row36653Orientation.signs 2 0x50414086))).map Grid.toRows)
private def box36653_5_gram204_run24 : Option (Grid 11) := box36653_5_gram204_run24Rows.map Grid.ofRows
private theorem box36653_5_gram204_run24_eq : (box36653_5_gram204_run16.bind (run row36653Orientation.signs 2 0x50414086)) = box36653_5_gram204_run24 := by decide +kernel

private theorem box36653_5_gram204_run : box36653_5_gram202_right.bind (run row36653Orientation.signs 26 0x50414086608464a2605264306520421043a640a64286a685a08360524051548043806520821064a8a386a6856052815021506520) = box36653_5_gram204_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x50414086608464a2605264306520421043a640a64286a685a08360524051548043806520821064a8a386a6856052815021506520 box36653_5_gram204_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x50414086608464a2605264306520421043a640a64286a685a08360524051548043806520 box36653_5_gram204_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x50414086608464a2605264306520421043a640a6 box36653_5_gram204_run16_eq (box36653_5_gram204_run24_eq)))

def box36653_5_gram204 : Tree 11 := .close 26 0x50414086608464a2605264306520421043a640a64286a685a08360524051548043806520821064a8a386a6856052815021506520
private theorem box36653_5_gram204_checked : box36653_5_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram202_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram204_run (by decide +kernel)

def box36653_5_gram202 : Tree 11 := .split 19 0x64a8a386a6856052652060524051548065206052405154806520a05260524051548065a8a285 0 5 (184029020196662) box36653_5_gram203 box36653_5_gram204
private theorem box36653_5_gram202_checked : box36653_5_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram201_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram202_run box36653_5_gram202_left_eq box36653_5_gram202_right_eq box36653_5_gram203_checked box36653_5_gram204_checked

private theorem box36653_5_gram205_run : box36653_5_gram201_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram201_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram201_right

private def box36653_5_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram201_right 0 0 0 5 (184029020196662) false).map Grid.toRows)
private def box36653_5_gram205_left : Option (Grid 11) := box36653_5_gram205_leftRows.map Grid.ofRows
private theorem box36653_5_gram205_left_eq : splitChild? row36653Orientation.signs box36653_5_gram201_right 0 0 0 5 (184029020196662) false = box36653_5_gram205_left := by decide +kernel

private def box36653_5_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram201_right 0 0 0 5 (184029020196662) true).map Grid.toRows)
private def box36653_5_gram205_right : Option (Grid 11) := box36653_5_gram205_rightRows.map Grid.ofRows
private theorem box36653_5_gram205_right_eq : splitChild? row36653Orientation.signs box36653_5_gram201_right 0 0 0 5 (184029020196662) true = box36653_5_gram205_right := by decide +kernel

private def box36653_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram205_left.bind (run row36653Orientation.signs 8 0x80a5a085a083805353a8a38553a8a36553805310a6856582318082508150))).map Grid.toRows)
private def box36653_5_gram206_run0 : Option (Grid 11) := box36653_5_gram206_run0Rows.map Grid.ofRows
private theorem box36653_5_gram206_run0_eq : (box36653_5_gram205_left.bind (run row36653Orientation.signs 8 0x80a5a085a083805353a8a38553a8a36553805310a6856582318082508150)) = box36653_5_gram206_run0 := by decide +kernel

private def box36653_5_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram206_run0.bind (run row36653Orientation.signs 7 0x80a5a085a083805353a8a38553a8))).map Grid.toRows)
private def box36653_5_gram206_run8 : Option (Grid 11) := box36653_5_gram206_run8Rows.map Grid.ofRows
private theorem box36653_5_gram206_run8_eq : (box36653_5_gram206_run0.bind (run row36653Orientation.signs 7 0x80a5a085a083805353a8a38553a8)) = box36653_5_gram206_run8 := by decide +kernel

private theorem box36653_5_gram206_run : box36653_5_gram205_left.bind (run row36653Orientation.signs 15 0x80a5a085a083805353a8a38553a8a36553805310a6856582318082508150) = box36653_5_gram206_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80a5a085a083805353a8a38553a8a36553805310a6856582318082508150 box36653_5_gram206_run0_eq (box36653_5_gram206_run8_eq)

def box36653_5_gram206 : Tree 11 := .close 15 0x80a5a085a083805353a8a38553a8a36553805310a6856582318082508150
private theorem box36653_5_gram206_checked : box36653_5_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram205_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram206_run (by decide +kernel)

private def box36653_5_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram205_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_5_gram207_run0 : Option (Grid 11) := box36653_5_gram207_run0Rows.map Grid.ofRows
private theorem box36653_5_gram207_run0_eq : (box36653_5_gram205_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_5_gram207_run0 := by decide +kernel

private theorem box36653_5_gram207_run : box36653_5_gram205_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_5_gram207_run0 :=
  box36653_5_gram207_run0_eq

private def box36653_5_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram207_run0 0 0 5 8 (-107421595418692) false).map Grid.toRows)
private def box36653_5_gram207_left : Option (Grid 11) := box36653_5_gram207_leftRows.map Grid.ofRows
private theorem box36653_5_gram207_left_eq : splitChild? row36653Orientation.signs box36653_5_gram207_run0 0 0 5 8 (-107421595418692) false = box36653_5_gram207_left := by decide +kernel

private def box36653_5_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram207_run0 0 0 5 8 (-107421595418692) true).map Grid.toRows)
private def box36653_5_gram207_right : Option (Grid 11) := box36653_5_gram207_rightRows.map Grid.ofRows
private theorem box36653_5_gram207_right_eq : splitChild? row36653Orientation.signs box36653_5_gram207_run0 0 0 5 8 (-107421595418692) true = box36653_5_gram207_right := by decide +kernel

private def box36653_5_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram207_left.bind (run row36653Orientation.signs 8 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a18032606120a685a0856184a05260524051548065a864a8a685a2856582318082508150))).map Grid.toRows)
private def box36653_5_gram208_run0 : Option (Grid 11) := box36653_5_gram208_run0Rows.map Grid.ofRows
private theorem box36653_5_gram208_run0_eq : (box36653_5_gram207_left.bind (run row36653Orientation.signs 8 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a18032606120a685a0856184a05260524051548065a864a8a685a2856582318082508150)) = box36653_5_gram208_run0 := by decide +kernel

private def box36653_5_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram208_run0.bind (run row36653Orientation.signs 8 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a18032606120a685a0856184a052605240515480))).map Grid.toRows)
private def box36653_5_gram208_run8 : Option (Grid 11) := box36653_5_gram208_run8Rows.map Grid.ofRows
private theorem box36653_5_gram208_run8_eq : (box36653_5_gram208_run0.bind (run row36653Orientation.signs 8 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a18032606120a685a0856184a052605240515480)) = box36653_5_gram208_run8 := by decide +kernel

private def box36653_5_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram208_run8.bind (run row36653Orientation.signs 8 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a1803260))).map Grid.toRows)
private def box36653_5_gram208_run16 : Option (Grid 11) := box36653_5_gram208_run16Rows.map Grid.ofRows
private theorem box36653_5_gram208_run16_eq : (box36653_5_gram208_run8.bind (run row36653Orientation.signs 8 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a1803260)) = box36653_5_gram208_run16 := by decide +kernel

private def box36653_5_gram208_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram208_run16.bind (run row36653Orientation.signs 8 0x218681a56184826361a2a1628162326164a0a6806184))).map Grid.toRows)
private def box36653_5_gram208_run24 : Option (Grid 11) := box36653_5_gram208_run24Rows.map Grid.ofRows
private theorem box36653_5_gram208_run24_eq : (box36653_5_gram208_run16.bind (run row36653Orientation.signs 8 0x218681a56184826361a2a1628162326164a0a6806184)) = box36653_5_gram208_run24 := by decide +kernel

private def box36653_5_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram208_run24.bind (run row36653Orientation.signs 3 0x218681a56184))).map Grid.toRows)
private def box36653_5_gram208_run32 : Option (Grid 11) := box36653_5_gram208_run32Rows.map Grid.ofRows
private theorem box36653_5_gram208_run32_eq : (box36653_5_gram208_run24.bind (run row36653Orientation.signs 3 0x218681a56184)) = box36653_5_gram208_run32 := by decide +kernel

private theorem box36653_5_gram208_run : box36653_5_gram207_left.bind (run row36653Orientation.signs 35 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a18032606120a685a0856184a05260524051548065a864a8a685a2856582318082508150) = box36653_5_gram208_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a18032606120a685a0856184a05260524051548065a864a8a685a2856582318082508150 box36653_5_gram208_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a18032606120a685a0856184a052605240515480 box36653_5_gram208_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a1803260 box36653_5_gram208_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x218681a56184826361a2a1628162326164a0a6806184 box36653_5_gram208_run24_eq (box36653_5_gram208_run32_eq))))

def box36653_5_gram208 : Tree 11 := .close 35 0x218681a56184826361a2a1628162326164a0a6806184816260323261405164a05480a18032606120a685a0856184a05260524051548065a864a8a685a2856582318082508150
private theorem box36653_5_gram208_checked : box36653_5_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram207_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram208_run (by decide +kernel)

private def box36653_5_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram207_right.bind (run row36653Orientation.signs 8 0x5062605165316520612053a8a36560a46184a0836453a05260525480438053a8a386a685a28565824081538082508150))).map Grid.toRows)
private def box36653_5_gram209_run0 : Option (Grid 11) := box36653_5_gram209_run0Rows.map Grid.ofRows
private theorem box36653_5_gram209_run0_eq : (box36653_5_gram207_right.bind (run row36653Orientation.signs 8 0x5062605165316520612053a8a36560a46184a0836453a05260525480438053a8a386a685a28565824081538082508150)) = box36653_5_gram209_run0 := by decide +kernel

private def box36653_5_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram209_run0.bind (run row36653Orientation.signs 8 0x5062605165316520612053a8a36560a46184a0836453a05260525480438053a8))).map Grid.toRows)
private def box36653_5_gram209_run8 : Option (Grid 11) := box36653_5_gram209_run8Rows.map Grid.ofRows
private theorem box36653_5_gram209_run8_eq : (box36653_5_gram209_run0.bind (run row36653Orientation.signs 8 0x5062605165316520612053a8a36560a46184a0836453a05260525480438053a8)) = box36653_5_gram209_run8 := by decide +kernel

private def box36653_5_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram209_run8.bind (run row36653Orientation.signs 8 0x5062605165316520612053a8a36560a4))).map Grid.toRows)
private def box36653_5_gram209_run16 : Option (Grid 11) := box36653_5_gram209_run16Rows.map Grid.ofRows
private theorem box36653_5_gram209_run16_eq : (box36653_5_gram209_run8.bind (run row36653Orientation.signs 8 0x5062605165316520612053a8a36560a4)) = box36653_5_gram209_run16 := by decide +kernel

private theorem box36653_5_gram209_run : box36653_5_gram207_right.bind (run row36653Orientation.signs 24 0x5062605165316520612053a8a36560a46184a0836453a05260525480438053a8a386a685a28565824081538082508150) = box36653_5_gram209_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5062605165316520612053a8a36560a46184a0836453a05260525480438053a8a386a685a28565824081538082508150 box36653_5_gram209_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5062605165316520612053a8a36560a46184a0836453a05260525480438053a8 box36653_5_gram209_run8_eq (box36653_5_gram209_run16_eq))

def box36653_5_gram209 : Tree 11 := .close 24 0x5062605165316520612053a8a36560a46184a0836453a05260525480438053a8a386a685a28565824081538082508150
private theorem box36653_5_gram209_checked : box36653_5_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram207_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram209_run (by decide +kernel)

def box36653_5_gram207 : Tree 11 := .split 4 0x5310318081502150 5 8 (-107421595418692) box36653_5_gram208 box36653_5_gram209
private theorem box36653_5_gram207_checked : box36653_5_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram205_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram207_run box36653_5_gram207_left_eq box36653_5_gram207_right_eq box36653_5_gram208_checked box36653_5_gram209_checked

def box36653_5_gram205 : Tree 11 := .split 0 0x0 0 5 (184029020196662) box36653_5_gram206 box36653_5_gram207
private theorem box36653_5_gram205_checked : box36653_5_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram201_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram205_run box36653_5_gram205_left_eq box36653_5_gram205_right_eq box36653_5_gram206_checked box36653_5_gram207_checked

def box36653_5_gram201 : Tree 11 := .split 0 0x0 5 8 (-120189499548354) box36653_5_gram202 box36653_5_gram205
private theorem box36653_5_gram201_checked : box36653_5_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram200_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram201_run box36653_5_gram201_left_eq box36653_5_gram201_right_eq box36653_5_gram202_checked box36653_5_gram205_checked

private theorem box36653_5_gram210_run : box36653_5_gram200_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram200_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram200_right

private def box36653_5_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram200_right 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram210_left : Option (Grid 11) := box36653_5_gram210_leftRows.map Grid.ofRows
private theorem box36653_5_gram210_left_eq : splitChild? row36653Orientation.signs box36653_5_gram200_right 0 0 5 8 (-120189499548354) false = box36653_5_gram210_left := by decide +kernel

private def box36653_5_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram200_right 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram210_right : Option (Grid 11) := box36653_5_gram210_rightRows.map Grid.ofRows
private theorem box36653_5_gram210_right_eq : splitChild? row36653Orientation.signs box36653_5_gram200_right 0 0 5 8 (-120189499548354) true = box36653_5_gram210_right := by decide +kernel

private def box36653_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram210_left.bind (run row36653Orientation.signs 8 0x408660846052648064306520605240515480652065a8a64360524380652040856052405165805480))).map Grid.toRows)
private def box36653_5_gram211_run0 : Option (Grid 11) := box36653_5_gram211_run0Rows.map Grid.ofRows
private theorem box36653_5_gram211_run0_eq : (box36653_5_gram210_left.bind (run row36653Orientation.signs 8 0x408660846052648064306520605240515480652065a8a64360524380652040856052405165805480)) = box36653_5_gram211_run0 := by decide +kernel

private def box36653_5_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram211_run0.bind (run row36653Orientation.signs 8 0x408660846052648064306520605240515480652065a8a643))).map Grid.toRows)
private def box36653_5_gram211_run8 : Option (Grid 11) := box36653_5_gram211_run8Rows.map Grid.ofRows
private theorem box36653_5_gram211_run8_eq : (box36653_5_gram211_run0.bind (run row36653Orientation.signs 8 0x408660846052648064306520605240515480652065a8a643)) = box36653_5_gram211_run8 := by decide +kernel

private def box36653_5_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram211_run8.bind (run row36653Orientation.signs 4 0x4086608460526480))).map Grid.toRows)
private def box36653_5_gram211_run16 : Option (Grid 11) := box36653_5_gram211_run16Rows.map Grid.ofRows
private theorem box36653_5_gram211_run16_eq : (box36653_5_gram211_run8.bind (run row36653Orientation.signs 4 0x4086608460526480)) = box36653_5_gram211_run16 := by decide +kernel

private theorem box36653_5_gram211_run : box36653_5_gram210_left.bind (run row36653Orientation.signs 20 0x408660846052648064306520605240515480652065a8a64360524380652040856052405165805480) = box36653_5_gram211_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x408660846052648064306520605240515480652065a8a64360524380652040856052405165805480 box36653_5_gram211_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x408660846052648064306520605240515480652065a8a643 box36653_5_gram211_run8_eq (box36653_5_gram211_run16_eq))

def box36653_5_gram211 : Tree 11 := .close 20 0x408660846052648064306520605240515480652065a8a64360524380652040856052405165805480
private theorem box36653_5_gram211_checked : box36653_5_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram210_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram211_run (by decide +kernel)

private theorem box36653_5_gram212_run : box36653_5_gram210_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram210_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram210_right

private def box36653_5_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram210_right 0 0 0 5 (184029020196662) false).map Grid.toRows)
private def box36653_5_gram212_left : Option (Grid 11) := box36653_5_gram212_leftRows.map Grid.ofRows
private theorem box36653_5_gram212_left_eq : splitChild? row36653Orientation.signs box36653_5_gram210_right 0 0 0 5 (184029020196662) false = box36653_5_gram212_left := by decide +kernel

private def box36653_5_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram210_right 0 0 0 5 (184029020196662) true).map Grid.toRows)
private def box36653_5_gram212_right : Option (Grid 11) := box36653_5_gram212_rightRows.map Grid.ofRows
private theorem box36653_5_gram212_right_eq : splitChild? row36653Orientation.signs box36653_5_gram210_right 0 0 0 5 (184029020196662) true = box36653_5_gram212_right := by decide +kernel

private def box36653_5_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram212_left.bind (run row36653Orientation.signs 8 0x61846483405154804380532061206032405154804210321040515480318081502150))).map Grid.toRows)
private def box36653_5_gram213_run0 : Option (Grid 11) := box36653_5_gram213_run0Rows.map Grid.ofRows
private theorem box36653_5_gram213_run0_eq : (box36653_5_gram212_left.bind (run row36653Orientation.signs 8 0x61846483405154804380532061206032405154804210321040515480318081502150)) = box36653_5_gram213_run0 := by decide +kernel

private def box36653_5_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram213_run0.bind (run row36653Orientation.signs 8 0x618464834051548043805320612060324051))).map Grid.toRows)
private def box36653_5_gram213_run8 : Option (Grid 11) := box36653_5_gram213_run8Rows.map Grid.ofRows
private theorem box36653_5_gram213_run8_eq : (box36653_5_gram213_run0.bind (run row36653Orientation.signs 8 0x618464834051548043805320612060324051)) = box36653_5_gram213_run8 := by decide +kernel

private def box36653_5_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram213_run8.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_5_gram213_run16 : Option (Grid 11) := box36653_5_gram213_run16Rows.map Grid.ofRows
private theorem box36653_5_gram213_run16_eq : (box36653_5_gram213_run8.bind (run row36653Orientation.signs 1 0x6184)) = box36653_5_gram213_run16 := by decide +kernel

private theorem box36653_5_gram213_run : box36653_5_gram212_left.bind (run row36653Orientation.signs 17 0x61846483405154804380532061206032405154804210321040515480318081502150) = box36653_5_gram213_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x61846483405154804380532061206032405154804210321040515480318081502150 box36653_5_gram213_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x618464834051548043805320612060324051 box36653_5_gram213_run8_eq (box36653_5_gram213_run16_eq))

private def box36653_5_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram213_run16 0 0 0 8 (81885787159368) false).map Grid.toRows)
private def box36653_5_gram213_left : Option (Grid 11) := box36653_5_gram213_leftRows.map Grid.ofRows
private theorem box36653_5_gram213_left_eq : splitChild? row36653Orientation.signs box36653_5_gram213_run16 0 0 0 8 (81885787159368) false = box36653_5_gram213_left := by decide +kernel

private def box36653_5_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram213_run16 0 0 0 8 (81885787159368) true).map Grid.toRows)
private def box36653_5_gram213_right : Option (Grid 11) := box36653_5_gram213_rightRows.map Grid.ofRows
private theorem box36653_5_gram213_right_eq : splitChild? row36653Orientation.signs box36653_5_gram213_run16 0 0 0 8 (81885787159368) true = box36653_5_gram213_right := by decide +kernel

private def box36653_5_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram213_left.bind (run row36653Orientation.signs 8 0x318281623162613232618241612042866184603232616431423143806184645365824081548053804380318082508150))).map Grid.toRows)
private def box36653_5_gram214_run0 : Option (Grid 11) := box36653_5_gram214_run0Rows.map Grid.ofRows
private theorem box36653_5_gram214_run0_eq : (box36653_5_gram213_left.bind (run row36653Orientation.signs 8 0x318281623162613232618241612042866184603232616431423143806184645365824081548053804380318082508150)) = box36653_5_gram214_run0 := by decide +kernel

private def box36653_5_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram214_run0.bind (run row36653Orientation.signs 8 0x3182816231626132326182416120428661846032326164314231438061846453))).map Grid.toRows)
private def box36653_5_gram214_run8 : Option (Grid 11) := box36653_5_gram214_run8Rows.map Grid.ofRows
private theorem box36653_5_gram214_run8_eq : (box36653_5_gram214_run0.bind (run row36653Orientation.signs 8 0x3182816231626132326182416120428661846032326164314231438061846453)) = box36653_5_gram214_run8 := by decide +kernel

private def box36653_5_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram214_run8.bind (run row36653Orientation.signs 8 0x31828162316261323261824161204286))).map Grid.toRows)
private def box36653_5_gram214_run16 : Option (Grid 11) := box36653_5_gram214_run16Rows.map Grid.ofRows
private theorem box36653_5_gram214_run16_eq : (box36653_5_gram214_run8.bind (run row36653Orientation.signs 8 0x31828162316261323261824161204286)) = box36653_5_gram214_run16 := by decide +kernel

private theorem box36653_5_gram214_run : box36653_5_gram213_left.bind (run row36653Orientation.signs 24 0x318281623162613232618241612042866184603232616431423143806184645365824081548053804380318082508150) = box36653_5_gram214_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x318281623162613232618241612042866184603232616431423143806184645365824081548053804380318082508150 box36653_5_gram214_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x3182816231626132326182416120428661846032326164314231438061846453 box36653_5_gram214_run8_eq (box36653_5_gram214_run16_eq))

def box36653_5_gram214 : Tree 11 := .close 24 0x318281623162613232618241612042866184603232616431423143806184645365824081548053804380318082508150
private theorem box36653_5_gram214_checked : box36653_5_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram213_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram214_run (by decide +kernel)

private def box36653_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram213_right.bind (run row36653Orientation.signs 8 0x8164645361538143658281623162615231423261824165315431423143214380531053a84286a384618440516431543153804380318082508150))).map Grid.toRows)
private def box36653_5_gram215_run0 : Option (Grid 11) := box36653_5_gram215_run0Rows.map Grid.ofRows
private theorem box36653_5_gram215_run0_eq : (box36653_5_gram213_right.bind (run row36653Orientation.signs 8 0x8164645361538143658281623162615231423261824165315431423143214380531053a84286a384618440516431543153804380318082508150)) = box36653_5_gram215_run0 := by decide +kernel

private def box36653_5_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram215_run0.bind (run row36653Orientation.signs 8 0x8164645361538143658281623162615231423261824165315431423143214380531053a84286a3846184))).map Grid.toRows)
private def box36653_5_gram215_run8 : Option (Grid 11) := box36653_5_gram215_run8Rows.map Grid.ofRows
private theorem box36653_5_gram215_run8_eq : (box36653_5_gram215_run0.bind (run row36653Orientation.signs 8 0x8164645361538143658281623162615231423261824165315431423143214380531053a84286a3846184)) = box36653_5_gram215_run8 := by decide +kernel

private def box36653_5_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram215_run8.bind (run row36653Orientation.signs 8 0x8164645361538143658281623162615231423261824165315431))).map Grid.toRows)
private def box36653_5_gram215_run16 : Option (Grid 11) := box36653_5_gram215_run16Rows.map Grid.ofRows
private theorem box36653_5_gram215_run16_eq : (box36653_5_gram215_run8.bind (run row36653Orientation.signs 8 0x8164645361538143658281623162615231423261824165315431)) = box36653_5_gram215_run16 := by decide +kernel

private def box36653_5_gram215_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram215_run16.bind (run row36653Orientation.signs 5 0x81646453615381436582))).map Grid.toRows)
private def box36653_5_gram215_run24 : Option (Grid 11) := box36653_5_gram215_run24Rows.map Grid.ofRows
private theorem box36653_5_gram215_run24_eq : (box36653_5_gram215_run16.bind (run row36653Orientation.signs 5 0x81646453615381436582)) = box36653_5_gram215_run24 := by decide +kernel

private theorem box36653_5_gram215_run : box36653_5_gram213_right.bind (run row36653Orientation.signs 29 0x8164645361538143658281623162615231423261824165315431423143214380531053a84286a384618440516431543153804380318082508150) = box36653_5_gram215_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x8164645361538143658281623162615231423261824165315431423143214380531053a84286a384618440516431543153804380318082508150 box36653_5_gram215_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x8164645361538143658281623162615231423261824165315431423143214380531053a84286a3846184 box36653_5_gram215_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x8164645361538143658281623162615231423261824165315431 box36653_5_gram215_run16_eq (box36653_5_gram215_run24_eq)))

def box36653_5_gram215 : Tree 11 := .close 29 0x8164645361538143658281623162615231423261824165315431423143214380531053a84286a384618440516431543153804380318082508150
private theorem box36653_5_gram215_checked : box36653_5_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram213_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram215_run (by decide +kernel)

def box36653_5_gram213 : Tree 11 := .split 17 0x61846483405154804380532061206032405154804210321040515480318081502150 0 8 (81885787159368) box36653_5_gram214 box36653_5_gram215
private theorem box36653_5_gram213_checked : box36653_5_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram212_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram213_run box36653_5_gram213_left_eq box36653_5_gram213_right_eq box36653_5_gram214_checked box36653_5_gram215_checked

private def box36653_5_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram212_right.bind (run row36653Orientation.signs 8 0x652061206032405154805320321040515480318081502150))).map Grid.toRows)
private def box36653_5_gram216_run0 : Option (Grid 11) := box36653_5_gram216_run0Rows.map Grid.ofRows
private theorem box36653_5_gram216_run0_eq : (box36653_5_gram212_right.bind (run row36653Orientation.signs 8 0x652061206032405154805320321040515480318081502150)) = box36653_5_gram216_run0 := by decide +kernel

private def box36653_5_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram216_run0.bind (run row36653Orientation.signs 4 0x6520612060324051))).map Grid.toRows)
private def box36653_5_gram216_run8 : Option (Grid 11) := box36653_5_gram216_run8Rows.map Grid.ofRows
private theorem box36653_5_gram216_run8_eq : (box36653_5_gram216_run0.bind (run row36653Orientation.signs 4 0x6520612060324051)) = box36653_5_gram216_run8 := by decide +kernel

private theorem box36653_5_gram216_run : box36653_5_gram212_right.bind (run row36653Orientation.signs 12 0x652061206032405154805320321040515480318081502150) = box36653_5_gram216_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x652061206032405154805320321040515480318081502150 box36653_5_gram216_run0_eq (box36653_5_gram216_run8_eq)

private def box36653_5_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram216_run8 0 0 0 8 (81885787159368) false).map Grid.toRows)
private def box36653_5_gram216_left : Option (Grid 11) := box36653_5_gram216_leftRows.map Grid.ofRows
private theorem box36653_5_gram216_left_eq : splitChild? row36653Orientation.signs box36653_5_gram216_run8 0 0 0 8 (81885787159368) false = box36653_5_gram216_left := by decide +kernel

private def box36653_5_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram216_run8 0 0 0 8 (81885787159368) true).map Grid.toRows)
private def box36653_5_gram216_right : Option (Grid 11) := box36653_5_gram216_rightRows.map Grid.ofRows
private theorem box36653_5_gram216_right_eq : splitChild? row36653Orientation.signs box36653_5_gram216_run8 0 0 0 8 (81885787159368) true = box36653_5_gram216_right := by decide +kernel

private def box36653_5_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram216_left.bind (run row36653Orientation.signs 8 0x108381623162613232613260612061846032326164314380618464534051543153804380318082508150))).map Grid.toRows)
private def box36653_5_gram217_run0 : Option (Grid 11) := box36653_5_gram217_run0Rows.map Grid.ofRows
private theorem box36653_5_gram217_run0_eq : (box36653_5_gram216_left.bind (run row36653Orientation.signs 8 0x108381623162613232613260612061846032326164314380618464534051543153804380318082508150)) = box36653_5_gram217_run0 := by decide +kernel

private def box36653_5_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram217_run0.bind (run row36653Orientation.signs 8 0x1083816231626132326132606120618460323261643143806184))).map Grid.toRows)
private def box36653_5_gram217_run8 : Option (Grid 11) := box36653_5_gram217_run8Rows.map Grid.ofRows
private theorem box36653_5_gram217_run8_eq : (box36653_5_gram217_run0.bind (run row36653Orientation.signs 8 0x1083816231626132326132606120618460323261643143806184)) = box36653_5_gram217_run8 := by decide +kernel

private def box36653_5_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram217_run8.bind (run row36653Orientation.signs 5 0x10838162316261323261))).map Grid.toRows)
private def box36653_5_gram217_run16 : Option (Grid 11) := box36653_5_gram217_run16Rows.map Grid.ofRows
private theorem box36653_5_gram217_run16_eq : (box36653_5_gram217_run8.bind (run row36653Orientation.signs 5 0x10838162316261323261)) = box36653_5_gram217_run16 := by decide +kernel

private theorem box36653_5_gram217_run : box36653_5_gram216_left.bind (run row36653Orientation.signs 21 0x108381623162613232613260612061846032326164314380618464534051543153804380318082508150) = box36653_5_gram217_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x108381623162613232613260612061846032326164314380618464534051543153804380318082508150 box36653_5_gram217_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x1083816231626132326132606120618460323261643143806184 box36653_5_gram217_run8_eq (box36653_5_gram217_run16_eq))

def box36653_5_gram217 : Tree 11 := .close 21 0x108381623162613232613260612061846032326164314380618464534051543153804380318082508150
private theorem box36653_5_gram217_checked : box36653_5_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram216_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram217_run (by decide +kernel)

private def box36653_5_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram216_right.bind (run row36653Orientation.signs 8 0x408660844063645360524051543165205320321065a8a643605265805380438031808150))).map Grid.toRows)
private def box36653_5_gram218_run0 : Option (Grid 11) := box36653_5_gram218_run0Rows.map Grid.ofRows
private theorem box36653_5_gram218_run0_eq : (box36653_5_gram216_right.bind (run row36653Orientation.signs 8 0x408660844063645360524051543165205320321065a8a643605265805380438031808150)) = box36653_5_gram218_run0 := by decide +kernel

private def box36653_5_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram218_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431652053203210))).map Grid.toRows)
private def box36653_5_gram218_run8 : Option (Grid 11) := box36653_5_gram218_run8Rows.map Grid.ofRows
private theorem box36653_5_gram218_run8_eq : (box36653_5_gram218_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431652053203210)) = box36653_5_gram218_run8 := by decide +kernel

private def box36653_5_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram218_run8.bind (run row36653Orientation.signs 2 0x40866084))).map Grid.toRows)
private def box36653_5_gram218_run16 : Option (Grid 11) := box36653_5_gram218_run16Rows.map Grid.ofRows
private theorem box36653_5_gram218_run16_eq : (box36653_5_gram218_run8.bind (run row36653Orientation.signs 2 0x40866084)) = box36653_5_gram218_run16 := by decide +kernel

private theorem box36653_5_gram218_run : box36653_5_gram216_right.bind (run row36653Orientation.signs 18 0x408660844063645360524051543165205320321065a8a643605265805380438031808150) = box36653_5_gram218_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x408660844063645360524051543165205320321065a8a643605265805380438031808150 box36653_5_gram218_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4086608440636453605240515431652053203210 box36653_5_gram218_run8_eq (box36653_5_gram218_run16_eq))

def box36653_5_gram218 : Tree 11 := .close 18 0x408660844063645360524051543165205320321065a8a643605265805380438031808150
private theorem box36653_5_gram218_checked : box36653_5_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram216_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram218_run (by decide +kernel)

def box36653_5_gram216 : Tree 11 := .split 12 0x652061206032405154805320321040515480318081502150 0 8 (81885787159368) box36653_5_gram217 box36653_5_gram218
private theorem box36653_5_gram216_checked : box36653_5_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram212_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram216_run box36653_5_gram216_left_eq box36653_5_gram216_right_eq box36653_5_gram217_checked box36653_5_gram218_checked

def box36653_5_gram212 : Tree 11 := .split 0 0x0 0 5 (184029020196662) box36653_5_gram213 box36653_5_gram216
private theorem box36653_5_gram212_checked : box36653_5_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram210_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram212_run box36653_5_gram212_left_eq box36653_5_gram212_right_eq box36653_5_gram213_checked box36653_5_gram216_checked

def box36653_5_gram210 : Tree 11 := .split 0 0x0 5 8 (-120189499548354) box36653_5_gram211 box36653_5_gram212
private theorem box36653_5_gram210_checked : box36653_5_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram200_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram210_run box36653_5_gram210_left_eq box36653_5_gram210_right_eq box36653_5_gram211_checked box36653_5_gram212_checked

def box36653_5_gram200 : Tree 11 := .split 0 0x0 0 8 (69117883029706) box36653_5_gram201 box36653_5_gram210
private theorem box36653_5_gram200_checked : box36653_5_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram182_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram200_run box36653_5_gram200_left_eq box36653_5_gram200_right_eq box36653_5_gram201_checked box36653_5_gram210_checked

def box36653_5_gram182 : Tree 11 := .split 0 0x0 0 5 (171261116067000) box36653_5_gram183 box36653_5_gram200
private theorem box36653_5_gram182_checked : box36653_5_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram178_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram182_run box36653_5_gram182_left_eq box36653_5_gram182_right_eq box36653_5_gram183_checked box36653_5_gram200_checked

def box36653_5_gram178 : Tree 11 := .split 1 0xa083 5 8 (-145725307807677) box36653_5_gram179 box36653_5_gram182
private theorem box36653_5_gram178_checked : box36653_5_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram164_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram178_run box36653_5_gram178_left_eq box36653_5_gram178_right_eq box36653_5_gram179_checked box36653_5_gram182_checked

def box36653_5_gram164 : Tree 11 := .split 1 0x4051 0 8 (43582074770383) box36653_5_gram165 box36653_5_gram178
theorem box36653_5_gram164_checked : box36653_5_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram128_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram164_run box36653_5_gram164_left_eq box36653_5_gram164_right_eq box36653_5_gram165_checked box36653_5_gram178_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
