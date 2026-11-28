module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_10_gram236_run : box36653_10_gram206_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram206_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram206_right

private def box36653_10_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram206_right 0 0 5 8 (-148844954453674) false).map Grid.toRows)
private def box36653_10_gram236_left : Option (Grid 11) := box36653_10_gram236_leftRows.map Grid.ofRows
private theorem box36653_10_gram236_left_eq : splitChild? row36653Orientation.signs box36653_10_gram206_right 0 0 5 8 (-148844954453674) false = box36653_10_gram236_left := by decide +kernel

private def box36653_10_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram206_right 0 0 5 8 (-148844954453674) true).map Grid.toRows)
private def box36653_10_gram236_right : Option (Grid 11) := box36653_10_gram236_rightRows.map Grid.ofRows
private theorem box36653_10_gram236_right_eq : splitChild? row36653Orientation.signs box36653_10_gram206_right 0 0 5 8 (-148844954453674) true = box36653_10_gram236_right := by decide +kernel

private def box36653_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram236_left.bind (run row36653Orientation.signs 4 0x6052405165a854a8))).map Grid.toRows)
private def box36653_10_gram237_run0 : Option (Grid 11) := box36653_10_gram237_run0Rows.map Grid.ofRows
private theorem box36653_10_gram237_run0_eq : (box36653_10_gram236_left.bind (run row36653Orientation.signs 4 0x6052405165a854a8)) = box36653_10_gram237_run0 := by decide +kernel

private theorem box36653_10_gram237_run : box36653_10_gram236_left.bind (run row36653Orientation.signs 4 0x6052405165a854a8) = box36653_10_gram237_run0 :=
  box36653_10_gram237_run0_eq

private def box36653_10_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram237_run0 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram237_left : Option (Grid 11) := box36653_10_gram237_leftRows.map Grid.ofRows
private theorem box36653_10_gram237_left_eq : splitChild? row36653Orientation.signs box36653_10_gram237_run0 0 0 0 5 (173895602054986) false = box36653_10_gram237_left := by decide +kernel

private def box36653_10_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram237_run0 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram237_right : Option (Grid 11) := box36653_10_gram237_rightRows.map Grid.ofRows
private theorem box36653_10_gram237_right_eq : splitChild? row36653Orientation.signs box36653_10_gram237_run0 0 0 0 5 (173895602054986) true = box36653_10_gram237_right := by decide +kernel

private def box36653_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram237_left.bind (run row36653Orientation.signs 8 0x605264506520612060526520408561846052815021506520))).map Grid.toRows)
private def box36653_10_gram238_run0 : Option (Grid 11) := box36653_10_gram238_run0Rows.map Grid.ofRows
private theorem box36653_10_gram238_run0_eq : (box36653_10_gram237_left.bind (run row36653Orientation.signs 8 0x605264506520612060526520408561846052815021506520)) = box36653_10_gram238_run0 := by decide +kernel

private def box36653_10_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram238_run0.bind (run row36653Orientation.signs 4 0x6052645065206120))).map Grid.toRows)
private def box36653_10_gram238_run8 : Option (Grid 11) := box36653_10_gram238_run8Rows.map Grid.ofRows
private theorem box36653_10_gram238_run8_eq : (box36653_10_gram238_run0.bind (run row36653Orientation.signs 4 0x6052645065206120)) = box36653_10_gram238_run8 := by decide +kernel

private theorem box36653_10_gram238_run : box36653_10_gram237_left.bind (run row36653Orientation.signs 12 0x605264506520612060526520408561846052815021506520) = box36653_10_gram238_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x605264506520612060526520408561846052815021506520 box36653_10_gram238_run0_eq (box36653_10_gram238_run8_eq)

private def box36653_10_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram238_run8 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram238_left : Option (Grid 11) := box36653_10_gram238_leftRows.map Grid.ofRows
private theorem box36653_10_gram238_left_eq : splitChild? row36653Orientation.signs box36653_10_gram238_run8 0 0 0 8 (73693011649733) false = box36653_10_gram238_left := by decide +kernel

private def box36653_10_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram238_run8 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram238_right : Option (Grid 11) := box36653_10_gram238_rightRows.map Grid.ofRows
private theorem box36653_10_gram238_right_eq : splitChild? row36653Orientation.signs box36653_10_gram238_run8 0 0 0 8 (73693011649733) true = box36653_10_gram238_right := by decide +kernel

private def box36653_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram238_left.bind (run row36653Orientation.signs 4 0x8064648064304086))).map Grid.toRows)
private def box36653_10_gram239_run0 : Option (Grid 11) := box36653_10_gram239_run0Rows.map Grid.ofRows
private theorem box36653_10_gram239_run0_eq : (box36653_10_gram238_left.bind (run row36653Orientation.signs 4 0x8064648064304086)) = box36653_10_gram239_run0 := by decide +kernel

private theorem box36653_10_gram239_run : box36653_10_gram238_left.bind (run row36653Orientation.signs 4 0x8064648064304086) = box36653_10_gram239_run0 :=
  box36653_10_gram239_run0_eq

def box36653_10_gram239 : Tree 11 := .close 4 0x8064648064304086
private theorem box36653_10_gram239_checked : box36653_10_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram238_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram239_run (by decide +kernel)

private def box36653_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram238_right.bind (run row36653Orientation.signs 6 0x504140866431438031808150))).map Grid.toRows)
private def box36653_10_gram240_run0 : Option (Grid 11) := box36653_10_gram240_run0Rows.map Grid.ofRows
private theorem box36653_10_gram240_run0_eq : (box36653_10_gram238_right.bind (run row36653Orientation.signs 6 0x504140866431438031808150)) = box36653_10_gram240_run0 := by decide +kernel

private theorem box36653_10_gram240_run : box36653_10_gram238_right.bind (run row36653Orientation.signs 6 0x504140866431438031808150) = box36653_10_gram240_run0 :=
  box36653_10_gram240_run0_eq

def box36653_10_gram240 : Tree 11 := .close 6 0x504140866431438031808150
private theorem box36653_10_gram240_checked : box36653_10_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram238_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram240_run (by decide +kernel)

def box36653_10_gram238 : Tree 11 := .split 12 0x605264506520612060526520408561846052815021506520 0 8 (73693011649733) box36653_10_gram239 box36653_10_gram240
private theorem box36653_10_gram238_checked : box36653_10_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram237_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram238_run box36653_10_gram238_left_eq box36653_10_gram238_right_eq box36653_10_gram239_checked box36653_10_gram240_checked

private def box36653_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram237_right.bind (run row36653Orientation.signs 8 0x50414086645360524380536065205320541040856052405154806520))).map Grid.toRows)
private def box36653_10_gram241_run0 : Option (Grid 11) := box36653_10_gram241_run0Rows.map Grid.ofRows
private theorem box36653_10_gram241_run0_eq : (box36653_10_gram237_right.bind (run row36653Orientation.signs 8 0x50414086645360524380536065205320541040856052405154806520)) = box36653_10_gram241_run0 := by decide +kernel

private def box36653_10_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram241_run0.bind (run row36653Orientation.signs 6 0x504140866453605243805360))).map Grid.toRows)
private def box36653_10_gram241_run8 : Option (Grid 11) := box36653_10_gram241_run8Rows.map Grid.ofRows
private theorem box36653_10_gram241_run8_eq : (box36653_10_gram241_run0.bind (run row36653Orientation.signs 6 0x504140866453605243805360)) = box36653_10_gram241_run8 := by decide +kernel

private theorem box36653_10_gram241_run : box36653_10_gram237_right.bind (run row36653Orientation.signs 14 0x50414086645360524380536065205320541040856052405154806520) = box36653_10_gram241_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x50414086645360524380536065205320541040856052405154806520 box36653_10_gram241_run0_eq (box36653_10_gram241_run8_eq)

def box36653_10_gram241 : Tree 11 := .close 14 0x50414086645360524380536065205320541040856052405154806520
private theorem box36653_10_gram241_checked : box36653_10_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram237_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram241_run (by decide +kernel)

def box36653_10_gram237 : Tree 11 := .split 4 0x6052405165a854a8 0 5 (173895602054986) box36653_10_gram238 box36653_10_gram241
private theorem box36653_10_gram237_checked : box36653_10_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram236_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram237_run box36653_10_gram237_left_eq box36653_10_gram237_right_eq box36653_10_gram238_checked box36653_10_gram241_checked

private theorem box36653_10_gram242_run : box36653_10_gram236_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram236_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram236_right

private def box36653_10_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram236_right 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram242_left : Option (Grid 11) := box36653_10_gram242_leftRows.map Grid.ofRows
private theorem box36653_10_gram242_left_eq : splitChild? row36653Orientation.signs box36653_10_gram236_right 0 0 0 5 (173895602054986) false = box36653_10_gram242_left := by decide +kernel

private def box36653_10_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram236_right 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram242_right : Option (Grid 11) := box36653_10_gram242_rightRows.map Grid.ofRows
private theorem box36653_10_gram242_right_eq : splitChild? row36653Orientation.signs box36653_10_gram236_right 0 0 0 5 (173895602054986) true = box36653_10_gram242_right := by decide +kernel

private def box36653_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram242_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_10_gram243_run0 : Option (Grid 11) := box36653_10_gram243_run0Rows.map Grid.ofRows
private theorem box36653_10_gram243_run0_eq : (box36653_10_gram242_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_10_gram243_run0 := by decide +kernel

private theorem box36653_10_gram243_run : box36653_10_gram242_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_10_gram243_run0 :=
  box36653_10_gram243_run0_eq

private def box36653_10_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram243_run0 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram243_left : Option (Grid 11) := box36653_10_gram243_leftRows.map Grid.ofRows
private theorem box36653_10_gram243_left_eq : splitChild? row36653Orientation.signs box36653_10_gram243_run0 0 0 0 8 (73693011649733) false = box36653_10_gram243_left := by decide +kernel

private def box36653_10_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram243_run0 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram243_right : Option (Grid 11) := box36653_10_gram243_rightRows.map Grid.ofRows
private theorem box36653_10_gram243_right_eq : splitChild? row36653Orientation.signs box36653_10_gram243_run0 0 0 0 8 (73693011649733) true = box36653_10_gram243_right := by decide +kernel

private def box36653_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram243_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram244_run0 : Option (Grid 11) := box36653_10_gram244_run0Rows.map Grid.ofRows
private theorem box36653_10_gram244_run0_eq : (box36653_10_gram243_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram244_run0 := by decide +kernel

private theorem box36653_10_gram244_run : box36653_10_gram243_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_10_gram244_run0 :=
  box36653_10_gram244_run0_eq

private def box36653_10_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram244_run0 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram244_left : Option (Grid 11) := box36653_10_gram244_leftRows.map Grid.ofRows
private theorem box36653_10_gram244_left_eq : splitChild? row36653Orientation.signs box36653_10_gram244_run0 0 0 5 8 (-123794306852361) false = box36653_10_gram244_left := by decide +kernel

private def box36653_10_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram244_run0 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram244_right : Option (Grid 11) := box36653_10_gram244_rightRows.map Grid.ofRows
private theorem box36653_10_gram244_right_eq : splitChild? row36653Orientation.signs box36653_10_gram244_run0 0 0 5 8 (-123794306852361) true = box36653_10_gram244_right := by decide +kernel

private def box36653_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram244_left.bind (run row36653Orientation.signs 3 0x605265a8a285))).map Grid.toRows)
private def box36653_10_gram245_run0 : Option (Grid 11) := box36653_10_gram245_run0Rows.map Grid.ofRows
private theorem box36653_10_gram245_run0_eq : (box36653_10_gram244_left.bind (run row36653Orientation.signs 3 0x605265a8a285)) = box36653_10_gram245_run0 := by decide +kernel

private theorem box36653_10_gram245_run : box36653_10_gram244_left.bind (run row36653Orientation.signs 3 0x605265a8a285) = box36653_10_gram245_run0 :=
  box36653_10_gram245_run0_eq

private def box36653_10_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram245_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram245_left : Option (Grid 11) := box36653_10_gram245_leftRows.map Grid.ofRows
private theorem box36653_10_gram245_left_eq : splitChild? row36653Orientation.signs box36653_10_gram245_run0 0 0 0 5 (161370278254329) false = box36653_10_gram245_left := by decide +kernel

private def box36653_10_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram245_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram245_right : Option (Grid 11) := box36653_10_gram245_rightRows.map Grid.ofRows
private theorem box36653_10_gram245_right_eq : splitChild? row36653Orientation.signs box36653_10_gram245_run0 0 0 0 5 (161370278254329) true = box36653_10_gram245_right := by decide +kernel

private def box36653_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram245_left.bind (run row36653Orientation.signs 8 0x8261823161808160316061206052326165106184605264a065206120a685a05260524051548031808250815021506520))).map Grid.toRows)
private def box36653_10_gram246_run0 : Option (Grid 11) := box36653_10_gram246_run0Rows.map Grid.ofRows
private theorem box36653_10_gram246_run0_eq : (box36653_10_gram245_left.bind (run row36653Orientation.signs 8 0x8261823161808160316061206052326165106184605264a065206120a685a05260524051548031808250815021506520)) = box36653_10_gram246_run0 := by decide +kernel

private def box36653_10_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram246_run0.bind (run row36653Orientation.signs 8 0x8261823161808160316061206052326165106184605264a065206120a685a052))).map Grid.toRows)
private def box36653_10_gram246_run8 : Option (Grid 11) := box36653_10_gram246_run8Rows.map Grid.ofRows
private theorem box36653_10_gram246_run8_eq : (box36653_10_gram246_run0.bind (run row36653Orientation.signs 8 0x8261823161808160316061206052326165106184605264a065206120a685a052)) = box36653_10_gram246_run8 := by decide +kernel

private def box36653_10_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram246_run8.bind (run row36653Orientation.signs 8 0x82618231618081603160612060523261))).map Grid.toRows)
private def box36653_10_gram246_run16 : Option (Grid 11) := box36653_10_gram246_run16Rows.map Grid.ofRows
private theorem box36653_10_gram246_run16_eq : (box36653_10_gram246_run8.bind (run row36653Orientation.signs 8 0x82618231618081603160612060523261)) = box36653_10_gram246_run16 := by decide +kernel

private theorem box36653_10_gram246_run : box36653_10_gram245_left.bind (run row36653Orientation.signs 24 0x8261823161808160316061206052326165106184605264a065206120a685a05260524051548031808250815021506520) = box36653_10_gram246_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x8261823161808160316061206052326165106184605264a065206120a685a05260524051548031808250815021506520 box36653_10_gram246_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x8261823161808160316061206052326165106184605264a065206120a685a052 box36653_10_gram246_run8_eq (box36653_10_gram246_run16_eq))

def box36653_10_gram246 : Tree 11 := .close 24 0x8261823161808160316061206052326165106184605264a065206120a685a05260524051548031808250815021506520
private theorem box36653_10_gram246_checked : box36653_10_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram245_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram246_run (by decide +kernel)

private def box36653_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram245_right.bind (run row36653Orientation.signs 8 0x6120618460524251405164a8a6855480815021506520))).map Grid.toRows)
private def box36653_10_gram247_run0 : Option (Grid 11) := box36653_10_gram247_run0Rows.map Grid.ofRows
private theorem box36653_10_gram247_run0_eq : (box36653_10_gram245_right.bind (run row36653Orientation.signs 8 0x6120618460524251405164a8a6855480815021506520)) = box36653_10_gram247_run0 := by decide +kernel

private def box36653_10_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram247_run0.bind (run row36653Orientation.signs 3 0x612061846052))).map Grid.toRows)
private def box36653_10_gram247_run8 : Option (Grid 11) := box36653_10_gram247_run8Rows.map Grid.ofRows
private theorem box36653_10_gram247_run8_eq : (box36653_10_gram247_run0.bind (run row36653Orientation.signs 3 0x612061846052)) = box36653_10_gram247_run8 := by decide +kernel

private theorem box36653_10_gram247_run : box36653_10_gram245_right.bind (run row36653Orientation.signs 11 0x6120618460524251405164a8a6855480815021506520) = box36653_10_gram247_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x6120618460524251405164a8a6855480815021506520 box36653_10_gram247_run0_eq (box36653_10_gram247_run8_eq)

private def box36653_10_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram247_run8 0 0 0 8 (61167687849076) false).map Grid.toRows)
private def box36653_10_gram247_left : Option (Grid 11) := box36653_10_gram247_leftRows.map Grid.ofRows
private theorem box36653_10_gram247_left_eq : splitChild? row36653Orientation.signs box36653_10_gram247_run8 0 0 0 8 (61167687849076) false = box36653_10_gram247_left := by decide +kernel

private def box36653_10_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram247_run8 0 0 0 8 (61167687849076) true).map Grid.toRows)
private def box36653_10_gram247_right : Option (Grid 11) := box36653_10_gram247_rightRows.map Grid.ofRows
private theorem box36653_10_gram247_right_eq : splitChild? row36653Orientation.signs box36653_10_gram247_run8 0 0 0 8 (61167687849076) true = box36653_10_gram247_right := by decide +kernel

private def box36653_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram247_left.bind (run row36653Orientation.signs 8 0x632131808160321021866184643143806180318082508150))).map Grid.toRows)
private def box36653_10_gram248_run0 : Option (Grid 11) := box36653_10_gram248_run0Rows.map Grid.ofRows
private theorem box36653_10_gram248_run0_eq : (box36653_10_gram247_left.bind (run row36653Orientation.signs 8 0x632131808160321021866184643143806180318082508150)) = box36653_10_gram248_run0 := by decide +kernel

private def box36653_10_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram248_run0.bind (run row36653Orientation.signs 4 0x6321318081603210))).map Grid.toRows)
private def box36653_10_gram248_run8 : Option (Grid 11) := box36653_10_gram248_run8Rows.map Grid.ofRows
private theorem box36653_10_gram248_run8_eq : (box36653_10_gram248_run0.bind (run row36653Orientation.signs 4 0x6321318081603210)) = box36653_10_gram248_run8 := by decide +kernel

private theorem box36653_10_gram248_run : box36653_10_gram247_left.bind (run row36653Orientation.signs 12 0x632131808160321021866184643143806180318082508150) = box36653_10_gram248_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x632131808160321021866184643143806180318082508150 box36653_10_gram248_run0_eq (box36653_10_gram248_run8_eq)

def box36653_10_gram248 : Tree 11 := .close 12 0x632131808160321021866184643143806180318082508150
private theorem box36653_10_gram248_checked : box36653_10_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram247_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram248_run (by decide +kernel)

private def box36653_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram247_right.bind (run row36653Orientation.signs 8 0x608460524052425140515421648065104286618464314231548043806180318082508150))).map Grid.toRows)
private def box36653_10_gram249_run0 : Option (Grid 11) := box36653_10_gram249_run0Rows.map Grid.ofRows
private theorem box36653_10_gram249_run0_eq : (box36653_10_gram247_right.bind (run row36653Orientation.signs 8 0x608460524052425140515421648065104286618464314231548043806180318082508150)) = box36653_10_gram249_run0 := by decide +kernel

private def box36653_10_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram249_run0.bind (run row36653Orientation.signs 8 0x6084605240524251405154216480651042866184))).map Grid.toRows)
private def box36653_10_gram249_run8 : Option (Grid 11) := box36653_10_gram249_run8Rows.map Grid.ofRows
private theorem box36653_10_gram249_run8_eq : (box36653_10_gram249_run0.bind (run row36653Orientation.signs 8 0x6084605240524251405154216480651042866184)) = box36653_10_gram249_run8 := by decide +kernel

private def box36653_10_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram249_run8.bind (run row36653Orientation.signs 2 0x60846052))).map Grid.toRows)
private def box36653_10_gram249_run16 : Option (Grid 11) := box36653_10_gram249_run16Rows.map Grid.ofRows
private theorem box36653_10_gram249_run16_eq : (box36653_10_gram249_run8.bind (run row36653Orientation.signs 2 0x60846052)) = box36653_10_gram249_run16 := by decide +kernel

private theorem box36653_10_gram249_run : box36653_10_gram247_right.bind (run row36653Orientation.signs 18 0x608460524052425140515421648065104286618464314231548043806180318082508150) = box36653_10_gram249_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x608460524052425140515421648065104286618464314231548043806180318082508150 box36653_10_gram249_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6084605240524251405154216480651042866184 box36653_10_gram249_run8_eq (box36653_10_gram249_run16_eq))

def box36653_10_gram249 : Tree 11 := .close 18 0x608460524052425140515421648065104286618464314231548043806180318082508150
private theorem box36653_10_gram249_checked : box36653_10_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram247_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram249_run (by decide +kernel)

def box36653_10_gram247 : Tree 11 := .split 11 0x6120618460524251405164a8a6855480815021506520 0 8 (61167687849076) box36653_10_gram248 box36653_10_gram249
private theorem box36653_10_gram247_checked : box36653_10_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram245_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram247_run box36653_10_gram247_left_eq box36653_10_gram247_right_eq box36653_10_gram248_checked box36653_10_gram249_checked

def box36653_10_gram245 : Tree 11 := .split 3 0x605265a8a285 0 5 (161370278254329) box36653_10_gram246 box36653_10_gram247
private theorem box36653_10_gram245_checked : box36653_10_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram244_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram245_run box36653_10_gram245_left_eq box36653_10_gram245_right_eq box36653_10_gram246_checked box36653_10_gram247_checked

private def box36653_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram244_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_10_gram250_run0 : Option (Grid 11) := box36653_10_gram250_run0Rows.map Grid.ofRows
private theorem box36653_10_gram250_run0_eq : (box36653_10_gram244_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_10_gram250_run0 := by decide +kernel

private theorem box36653_10_gram250_run : box36653_10_gram244_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_10_gram250_run0 :=
  box36653_10_gram250_run0_eq

private def box36653_10_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram250_run0 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram250_left : Option (Grid 11) := box36653_10_gram250_leftRows.map Grid.ofRows
private theorem box36653_10_gram250_left_eq : splitChild? row36653Orientation.signs box36653_10_gram250_run0 0 0 5 8 (-111268983051704) false = box36653_10_gram250_left := by decide +kernel

private def box36653_10_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram250_run0 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram250_right : Option (Grid 11) := box36653_10_gram250_rightRows.map Grid.ofRows
private theorem box36653_10_gram250_right_eq : splitChild? row36653Orientation.signs box36653_10_gram250_run0 0 0 5 8 (-111268983051704) true = box36653_10_gram250_right := by decide +kernel

private def box36653_10_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram250_left.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_10_gram251_run0 : Option (Grid 11) := box36653_10_gram251_run0Rows.map Grid.ofRows
private theorem box36653_10_gram251_run0_eq : (box36653_10_gram250_left.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_10_gram251_run0 := by decide +kernel

private theorem box36653_10_gram251_run : box36653_10_gram250_left.bind (run row36653Orientation.signs 2 0x31808150) = box36653_10_gram251_run0 :=
  box36653_10_gram251_run0_eq

private def box36653_10_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram251_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram251_left : Option (Grid 11) := box36653_10_gram251_leftRows.map Grid.ofRows
private theorem box36653_10_gram251_left_eq : splitChild? row36653Orientation.signs box36653_10_gram251_run0 0 0 0 5 (161370278254329) false = box36653_10_gram251_left := by decide +kernel

private def box36653_10_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram251_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram251_right : Option (Grid 11) := box36653_10_gram251_rightRows.map Grid.ofRows
private theorem box36653_10_gram251_right_eq : splitChild? row36653Orientation.signs box36653_10_gram251_run0 0 0 0 5 (161370278254329) true = box36653_10_gram251_right := by decide +kernel

private def box36653_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram251_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a08553805310))).map Grid.toRows)
private def box36653_10_gram252_run0 : Option (Grid 11) := box36653_10_gram252_run0Rows.map Grid.ofRows
private theorem box36653_10_gram252_run0_eq : (box36653_10_gram251_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a08553805310)) = box36653_10_gram252_run0 := by decide +kernel

private theorem box36653_10_gram252_run : box36653_10_gram251_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a08553805310) = box36653_10_gram252_run0 :=
  box36653_10_gram252_run0_eq

def box36653_10_gram252 : Tree 11 := .close 6 0x80a5a083a350a08553805310
private theorem box36653_10_gram252_checked : box36653_10_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram251_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram252_run (by decide +kernel)

private def box36653_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram251_right.bind (run row36653Orientation.signs 8 0x853053a8a36553a8a386a6856582538082505310))).map Grid.toRows)
private def box36653_10_gram253_run0 : Option (Grid 11) := box36653_10_gram253_run0Rows.map Grid.ofRows
private theorem box36653_10_gram253_run0_eq : (box36653_10_gram251_right.bind (run row36653Orientation.signs 8 0x853053a8a36553a8a386a6856582538082505310)) = box36653_10_gram253_run0 := by decide +kernel

private def box36653_10_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram253_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_10_gram253_run8 : Option (Grid 11) := box36653_10_gram253_run8Rows.map Grid.ofRows
private theorem box36653_10_gram253_run8_eq : (box36653_10_gram253_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_10_gram253_run8 := by decide +kernel

private theorem box36653_10_gram253_run : box36653_10_gram251_right.bind (run row36653Orientation.signs 10 0x853053a8a36553a8a386a6856582538082505310) = box36653_10_gram253_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a8a36553a8a386a6856582538082505310 box36653_10_gram253_run0_eq (box36653_10_gram253_run8_eq)

def box36653_10_gram253 : Tree 11 := .close 10 0x853053a8a36553a8a386a6856582538082505310
private theorem box36653_10_gram253_checked : box36653_10_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram251_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram253_run (by decide +kernel)

def box36653_10_gram251 : Tree 11 := .split 2 0x31808150 0 5 (161370278254329) box36653_10_gram252 box36653_10_gram253
private theorem box36653_10_gram251_checked : box36653_10_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram250_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram251_run box36653_10_gram251_left_eq box36653_10_gram251_right_eq box36653_10_gram252_checked box36653_10_gram253_checked

private def box36653_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram250_right.bind (run row36653Orientation.signs 7 0x53a8a350a685a085658253808250))).map Grid.toRows)
private def box36653_10_gram254_run0 : Option (Grid 11) := box36653_10_gram254_run0Rows.map Grid.ofRows
private theorem box36653_10_gram254_run0_eq : (box36653_10_gram250_right.bind (run row36653Orientation.signs 7 0x53a8a350a685a085658253808250)) = box36653_10_gram254_run0 := by decide +kernel

private theorem box36653_10_gram254_run : box36653_10_gram250_right.bind (run row36653Orientation.signs 7 0x53a8a350a685a085658253808250) = box36653_10_gram254_run0 :=
  box36653_10_gram254_run0_eq

private def box36653_10_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram254_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram254_left : Option (Grid 11) := box36653_10_gram254_leftRows.map Grid.ofRows
private theorem box36653_10_gram254_left_eq : splitChild? row36653Orientation.signs box36653_10_gram254_run0 0 0 0 5 (161370278254329) false = box36653_10_gram254_left := by decide +kernel

private def box36653_10_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram254_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram254_right : Option (Grid 11) := box36653_10_gram254_rightRows.map Grid.ofRows
private theorem box36653_10_gram254_right_eq : splitChild? row36653Orientation.signs box36653_10_gram254_run0 0 0 0 5 (161370278254329) true = box36653_10_gram254_right := by decide +kernel

private def box36653_10_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram254_left.bind (run row36653Orientation.signs 6 0x53a8a385a365658253808250))).map Grid.toRows)
private def box36653_10_gram255_run0 : Option (Grid 11) := box36653_10_gram255_run0Rows.map Grid.ofRows
private theorem box36653_10_gram255_run0_eq : (box36653_10_gram254_left.bind (run row36653Orientation.signs 6 0x53a8a385a365658253808250)) = box36653_10_gram255_run0 := by decide +kernel

private theorem box36653_10_gram255_run : box36653_10_gram254_left.bind (run row36653Orientation.signs 6 0x53a8a385a365658253808250) = box36653_10_gram255_run0 :=
  box36653_10_gram255_run0_eq

def box36653_10_gram255 : Tree 11 := .close 6 0x53a8a385a365658253808250
private theorem box36653_10_gram255_checked : box36653_10_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram254_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram255_run (by decide +kernel)

private def box36653_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram254_right.bind (run row36653Orientation.signs 8 0x80a5a083a310a365a0836582a1803180a35082508150))).map Grid.toRows)
private def box36653_10_gram256_run0 : Option (Grid 11) := box36653_10_gram256_run0Rows.map Grid.ofRows
private theorem box36653_10_gram256_run0_eq : (box36653_10_gram254_right.bind (run row36653Orientation.signs 8 0x80a5a083a310a365a0836582a1803180a35082508150)) = box36653_10_gram256_run0 := by decide +kernel

private def box36653_10_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram256_run0.bind (run row36653Orientation.signs 3 0x80a5a083a310))).map Grid.toRows)
private def box36653_10_gram256_run8 : Option (Grid 11) := box36653_10_gram256_run8Rows.map Grid.ofRows
private theorem box36653_10_gram256_run8_eq : (box36653_10_gram256_run0.bind (run row36653Orientation.signs 3 0x80a5a083a310)) = box36653_10_gram256_run8 := by decide +kernel

private theorem box36653_10_gram256_run : box36653_10_gram254_right.bind (run row36653Orientation.signs 11 0x80a5a083a310a365a0836582a1803180a35082508150) = box36653_10_gram256_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a310a365a0836582a1803180a35082508150 box36653_10_gram256_run0_eq (box36653_10_gram256_run8_eq)

def box36653_10_gram256 : Tree 11 := .close 11 0x80a5a083a310a365a0836582a1803180a35082508150
private theorem box36653_10_gram256_checked : box36653_10_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram254_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram256_run (by decide +kernel)

def box36653_10_gram254 : Tree 11 := .split 7 0x53a8a350a685a085658253808250 0 5 (161370278254329) box36653_10_gram255 box36653_10_gram256
private theorem box36653_10_gram254_checked : box36653_10_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram250_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram254_run box36653_10_gram254_left_eq box36653_10_gram254_right_eq box36653_10_gram255_checked box36653_10_gram256_checked

def box36653_10_gram250 : Tree 11 := .split 6 0xa0525310a285318082508150 5 8 (-111268983051704) box36653_10_gram251 box36653_10_gram254
private theorem box36653_10_gram250_checked : box36653_10_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram244_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram250_run box36653_10_gram250_left_eq box36653_10_gram250_right_eq box36653_10_gram251_checked box36653_10_gram254_checked

def box36653_10_gram244 : Tree 11 := .split 1 0xa083 5 8 (-123794306852361) box36653_10_gram245 box36653_10_gram250
private theorem box36653_10_gram244_checked : box36653_10_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram243_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram244_run box36653_10_gram244_left_eq box36653_10_gram244_right_eq box36653_10_gram245_checked box36653_10_gram250_checked

private theorem box36653_10_gram257_run : box36653_10_gram243_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram243_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram243_right

private def box36653_10_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram243_right 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram257_left : Option (Grid 11) := box36653_10_gram257_leftRows.map Grid.ofRows
private theorem box36653_10_gram257_left_eq : splitChild? row36653Orientation.signs box36653_10_gram243_right 0 0 5 8 (-123794306852361) false = box36653_10_gram257_left := by decide +kernel

private def box36653_10_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram243_right 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram257_right : Option (Grid 11) := box36653_10_gram257_rightRows.map Grid.ofRows
private theorem box36653_10_gram257_right_eq : splitChild? row36653Orientation.signs box36653_10_gram243_right 0 0 5 8 (-123794306852361) true = box36653_10_gram257_right := by decide +kernel

private def box36653_10_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram257_left.bind (run row36653Orientation.signs 8 0x6520a05260524051548065a8a285408540515480))).map Grid.toRows)
private def box36653_10_gram258_run0 : Option (Grid 11) := box36653_10_gram258_run0Rows.map Grid.ofRows
private theorem box36653_10_gram258_run0_eq : (box36653_10_gram257_left.bind (run row36653Orientation.signs 8 0x6520a05260524051548065a8a285408540515480)) = box36653_10_gram258_run0 := by decide +kernel

private def box36653_10_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram258_run0.bind (run row36653Orientation.signs 2 0x6520a052))).map Grid.toRows)
private def box36653_10_gram258_run8 : Option (Grid 11) := box36653_10_gram258_run8Rows.map Grid.ofRows
private theorem box36653_10_gram258_run8_eq : (box36653_10_gram258_run0.bind (run row36653Orientation.signs 2 0x6520a052)) = box36653_10_gram258_run8 := by decide +kernel

private theorem box36653_10_gram258_run : box36653_10_gram257_left.bind (run row36653Orientation.signs 10 0x6520a05260524051548065a8a285408540515480) = box36653_10_gram258_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6520a05260524051548065a8a285408540515480 box36653_10_gram258_run0_eq (box36653_10_gram258_run8_eq)

private def box36653_10_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram258_run8 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram258_left : Option (Grid 11) := box36653_10_gram258_leftRows.map Grid.ofRows
private theorem box36653_10_gram258_left_eq : splitChild? row36653Orientation.signs box36653_10_gram258_run8 0 0 0 8 (86218335450390) false = box36653_10_gram258_left := by decide +kernel

private def box36653_10_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram258_run8 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram258_right : Option (Grid 11) := box36653_10_gram258_rightRows.map Grid.ofRows
private theorem box36653_10_gram258_right_eq : splitChild? row36653Orientation.signs box36653_10_gram258_run8 0 0 0 8 (86218335450390) true = box36653_10_gram258_right := by decide +kernel

private def box36653_10_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram258_left.bind (run row36653Orientation.signs 8 0x846040866084648040a6a685a0836052643164a061806520612065a8a685a6436052438065a8a3846184a083a64340515480438031808150))).map Grid.toRows)
private def box36653_10_gram259_run0 : Option (Grid 11) := box36653_10_gram259_run0Rows.map Grid.ofRows
private theorem box36653_10_gram259_run0_eq : (box36653_10_gram258_left.bind (run row36653Orientation.signs 8 0x846040866084648040a6a685a0836052643164a061806520612065a8a685a6436052438065a8a3846184a083a64340515480438031808150)) = box36653_10_gram259_run0 := by decide +kernel

private def box36653_10_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram259_run0.bind (run row36653Orientation.signs 8 0x846040866084648040a6a685a0836052643164a061806520612065a8a685a6436052438065a8a384))).map Grid.toRows)
private def box36653_10_gram259_run8 : Option (Grid 11) := box36653_10_gram259_run8Rows.map Grid.ofRows
private theorem box36653_10_gram259_run8_eq : (box36653_10_gram259_run0.bind (run row36653Orientation.signs 8 0x846040866084648040a6a685a0836052643164a061806520612065a8a685a6436052438065a8a384)) = box36653_10_gram259_run8 := by decide +kernel

private def box36653_10_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram259_run8.bind (run row36653Orientation.signs 8 0x846040866084648040a6a685a0836052643164a061806520))).map Grid.toRows)
private def box36653_10_gram259_run16 : Option (Grid 11) := box36653_10_gram259_run16Rows.map Grid.ofRows
private theorem box36653_10_gram259_run16_eq : (box36653_10_gram259_run8.bind (run row36653Orientation.signs 8 0x846040866084648040a6a685a0836052643164a061806520)) = box36653_10_gram259_run16 := by decide +kernel

private def box36653_10_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram259_run16.bind (run row36653Orientation.signs 4 0x8460408660846480))).map Grid.toRows)
private def box36653_10_gram259_run24 : Option (Grid 11) := box36653_10_gram259_run24Rows.map Grid.ofRows
private theorem box36653_10_gram259_run24_eq : (box36653_10_gram259_run16.bind (run row36653Orientation.signs 4 0x8460408660846480)) = box36653_10_gram259_run24 := by decide +kernel

private theorem box36653_10_gram259_run : box36653_10_gram258_left.bind (run row36653Orientation.signs 28 0x846040866084648040a6a685a0836052643164a061806520612065a8a685a6436052438065a8a3846184a083a64340515480438031808150) = box36653_10_gram259_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x846040866084648040a6a685a0836052643164a061806520612065a8a685a6436052438065a8a3846184a083a64340515480438031808150 box36653_10_gram259_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x846040866084648040a6a685a0836052643164a061806520612065a8a685a6436052438065a8a384 box36653_10_gram259_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x846040866084648040a6a685a0836052643164a061806520 box36653_10_gram259_run16_eq (box36653_10_gram259_run24_eq)))

def box36653_10_gram259 : Tree 11 := .close 28 0x846040866084648040a6a685a0836052643164a061806520612065a8a685a6436052438065a8a3846184a083a64340515480438031808150
private theorem box36653_10_gram259_checked : box36653_10_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram258_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram259_run (by decide +kernel)

private def box36653_10_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram258_right.bind (run row36653Orientation.signs 8 0x4086605264314380612065a840856184a64360526580438031808150))).map Grid.toRows)
private def box36653_10_gram260_run0 : Option (Grid 11) := box36653_10_gram260_run0Rows.map Grid.ofRows
private theorem box36653_10_gram260_run0_eq : (box36653_10_gram258_right.bind (run row36653Orientation.signs 8 0x4086605264314380612065a840856184a64360526580438031808150)) = box36653_10_gram260_run0 := by decide +kernel

private def box36653_10_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram260_run0.bind (run row36653Orientation.signs 6 0x4086605264314380612065a8))).map Grid.toRows)
private def box36653_10_gram260_run8 : Option (Grid 11) := box36653_10_gram260_run8Rows.map Grid.ofRows
private theorem box36653_10_gram260_run8_eq : (box36653_10_gram260_run0.bind (run row36653Orientation.signs 6 0x4086605264314380612065a8)) = box36653_10_gram260_run8 := by decide +kernel

private theorem box36653_10_gram260_run : box36653_10_gram258_right.bind (run row36653Orientation.signs 14 0x4086605264314380612065a840856184a64360526580438031808150) = box36653_10_gram260_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x4086605264314380612065a840856184a64360526580438031808150 box36653_10_gram260_run0_eq (box36653_10_gram260_run8_eq)

def box36653_10_gram260 : Tree 11 := .close 14 0x4086605264314380612065a840856184a64360526580438031808150
private theorem box36653_10_gram260_checked : box36653_10_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram258_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram260_run (by decide +kernel)

def box36653_10_gram258 : Tree 11 := .split 10 0x6520a05260524051548065a8a285408540515480 0 8 (86218335450390) box36653_10_gram259 box36653_10_gram260
private theorem box36653_10_gram258_checked : box36653_10_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram257_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram258_run box36653_10_gram258_left_eq box36653_10_gram258_right_eq box36653_10_gram259_checked box36653_10_gram260_checked

private theorem box36653_10_gram261_run : box36653_10_gram257_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram257_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram257_right

private def box36653_10_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram257_right 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram261_left : Option (Grid 11) := box36653_10_gram261_leftRows.map Grid.ofRows
private theorem box36653_10_gram261_left_eq : splitChild? row36653Orientation.signs box36653_10_gram257_right 0 0 0 8 (86218335450390) false = box36653_10_gram261_left := by decide +kernel

private def box36653_10_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram257_right 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram261_right : Option (Grid 11) := box36653_10_gram261_rightRows.map Grid.ofRows
private theorem box36653_10_gram261_right_eq : splitChild? row36653Orientation.signs box36653_10_gram257_right 0 0 0 8 (86218335450390) true = box36653_10_gram261_right := by decide +kernel

private def box36653_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram261_left.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_10_gram262_run0 : Option (Grid 11) := box36653_10_gram262_run0Rows.map Grid.ofRows
private theorem box36653_10_gram262_run0_eq : (box36653_10_gram261_left.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_10_gram262_run0 := by decide +kernel

private theorem box36653_10_gram262_run : box36653_10_gram261_left.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_10_gram262_run0 :=
  box36653_10_gram262_run0_eq

private def box36653_10_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram262_run0 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram262_left : Option (Grid 11) := box36653_10_gram262_leftRows.map Grid.ofRows
private theorem box36653_10_gram262_left_eq : splitChild? row36653Orientation.signs box36653_10_gram262_run0 0 0 5 8 (-111268983051704) false = box36653_10_gram262_left := by decide +kernel

private def box36653_10_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram262_run0 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram262_right : Option (Grid 11) := box36653_10_gram262_rightRows.map Grid.ofRows
private theorem box36653_10_gram262_right_eq : splitChild? row36653Orientation.signs box36653_10_gram262_run0 0 0 5 8 (-111268983051704) true = box36653_10_gram262_right := by decide +kernel

private def box36653_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram262_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285405154808250))).map Grid.toRows)
private def box36653_10_gram263_run0 : Option (Grid 11) := box36653_10_gram263_run0Rows.map Grid.ofRows
private theorem box36653_10_gram263_run0_eq : (box36653_10_gram262_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285405154808250)) = box36653_10_gram263_run0 := by decide +kernel

private def box36653_10_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram263_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_10_gram263_run8 : Option (Grid 11) := box36653_10_gram263_run8Rows.map Grid.ofRows
private theorem box36653_10_gram263_run8_eq : (box36653_10_gram263_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_10_gram263_run8 := by decide +kernel

private theorem box36653_10_gram263_run : box36653_10_gram262_left.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a0524380a285405154808250) = box36653_10_gram263_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a0524380a285405154808250 box36653_10_gram263_run0_eq (box36653_10_gram263_run8_eq)

def box36653_10_gram263 : Tree 11 := .close 10 0x80a5a083a340a085a0524380a285405154808250
private theorem box36653_10_gram263_checked : box36653_10_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram262_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram263_run (by decide +kernel)

private def box36653_10_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram262_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_10_gram264_run0 : Option (Grid 11) := box36653_10_gram264_run0Rows.map Grid.ofRows
private theorem box36653_10_gram264_run0_eq : (box36653_10_gram262_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_10_gram264_run0 := by decide +kernel

private theorem box36653_10_gram264_run : box36653_10_gram262_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_10_gram264_run0 :=
  box36653_10_gram264_run0_eq

def box36653_10_gram264 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_10_gram264_checked : box36653_10_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram262_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram264_run (by decide +kernel)

def box36653_10_gram262 : Tree 11 := .split 3 0xa083a3844380 5 8 (-111268983051704) box36653_10_gram263 box36653_10_gram264
private theorem box36653_10_gram262_checked : box36653_10_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram261_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram262_run box36653_10_gram262_left_eq box36653_10_gram262_right_eq box36653_10_gram263_checked box36653_10_gram264_checked

private def box36653_10_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram261_right.bind (run row36653Orientation.signs 8 0x50415480408640636052643165106184605264316520612065a8a6436052438065a861846483a64340515480438031808150))).map Grid.toRows)
private def box36653_10_gram265_run0 : Option (Grid 11) := box36653_10_gram265_run0Rows.map Grid.ofRows
private theorem box36653_10_gram265_run0_eq : (box36653_10_gram261_right.bind (run row36653Orientation.signs 8 0x50415480408640636052643165106184605264316520612065a8a6436052438065a861846483a64340515480438031808150)) = box36653_10_gram265_run0 := by decide +kernel

private def box36653_10_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram265_run0.bind (run row36653Orientation.signs 8 0x50415480408640636052643165106184605264316520612065a8a6436052438065a8))).map Grid.toRows)
private def box36653_10_gram265_run8 : Option (Grid 11) := box36653_10_gram265_run8Rows.map Grid.ofRows
private theorem box36653_10_gram265_run8_eq : (box36653_10_gram265_run0.bind (run row36653Orientation.signs 8 0x50415480408640636052643165106184605264316520612065a8a6436052438065a8)) = box36653_10_gram265_run8 := by decide +kernel

private def box36653_10_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram265_run8.bind (run row36653Orientation.signs 8 0x504154804086406360526431651061846052))).map Grid.toRows)
private def box36653_10_gram265_run16 : Option (Grid 11) := box36653_10_gram265_run16Rows.map Grid.ofRows
private theorem box36653_10_gram265_run16_eq : (box36653_10_gram265_run8.bind (run row36653Orientation.signs 8 0x504154804086406360526431651061846052)) = box36653_10_gram265_run16 := by decide +kernel

private def box36653_10_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram265_run16.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_10_gram265_run24 : Option (Grid 11) := box36653_10_gram265_run24Rows.map Grid.ofRows
private theorem box36653_10_gram265_run24_eq : (box36653_10_gram265_run16.bind (run row36653Orientation.signs 1 0x5041)) = box36653_10_gram265_run24 := by decide +kernel

private theorem box36653_10_gram265_run : box36653_10_gram261_right.bind (run row36653Orientation.signs 25 0x50415480408640636052643165106184605264316520612065a8a6436052438065a861846483a64340515480438031808150) = box36653_10_gram265_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x50415480408640636052643165106184605264316520612065a8a6436052438065a861846483a64340515480438031808150 box36653_10_gram265_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x50415480408640636052643165106184605264316520612065a8a6436052438065a8 box36653_10_gram265_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x504154804086406360526431651061846052 box36653_10_gram265_run16_eq (box36653_10_gram265_run24_eq)))

def box36653_10_gram265 : Tree 11 := .close 25 0x50415480408640636052643165106184605264316520612065a8a6436052438065a861846483a64340515480438031808150
private theorem box36653_10_gram265_checked : box36653_10_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram261_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram265_run (by decide +kernel)

def box36653_10_gram261 : Tree 11 := .split 0 0x0 0 8 (86218335450390) box36653_10_gram262 box36653_10_gram265
private theorem box36653_10_gram261_checked : box36653_10_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram257_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram261_run box36653_10_gram261_left_eq box36653_10_gram261_right_eq box36653_10_gram262_checked box36653_10_gram265_checked

def box36653_10_gram257 : Tree 11 := .split 0 0x0 5 8 (-123794306852361) box36653_10_gram258 box36653_10_gram261
private theorem box36653_10_gram257_checked : box36653_10_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram243_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram257_run box36653_10_gram257_left_eq box36653_10_gram257_right_eq box36653_10_gram258_checked box36653_10_gram261_checked

def box36653_10_gram243 : Tree 11 := .split 2 0x40512150 0 8 (73693011649733) box36653_10_gram244 box36653_10_gram257
private theorem box36653_10_gram243_checked : box36653_10_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram242_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram243_run box36653_10_gram243_left_eq box36653_10_gram243_right_eq box36653_10_gram244_checked box36653_10_gram257_checked

private theorem box36653_10_gram266_run : box36653_10_gram242_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram242_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram242_right

private def box36653_10_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram242_right 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram266_left : Option (Grid 11) := box36653_10_gram266_leftRows.map Grid.ofRows
private theorem box36653_10_gram266_left_eq : splitChild? row36653Orientation.signs box36653_10_gram242_right 0 0 0 8 (73693011649733) false = box36653_10_gram266_left := by decide +kernel

private def box36653_10_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram242_right 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram266_right : Option (Grid 11) := box36653_10_gram266_rightRows.map Grid.ofRows
private theorem box36653_10_gram266_right_eq : splitChild? row36653Orientation.signs box36653_10_gram242_right 0 0 0 8 (73693011649733) true = box36653_10_gram266_right := by decide +kernel

private theorem box36653_10_gram267_run : box36653_10_gram266_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram266_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram266_left

private def box36653_10_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram266_left 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram267_left : Option (Grid 11) := box36653_10_gram267_leftRows.map Grid.ofRows
private theorem box36653_10_gram267_left_eq : splitChild? row36653Orientation.signs box36653_10_gram266_left 0 0 5 8 (-123794306852361) false = box36653_10_gram267_left := by decide +kernel

private def box36653_10_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram266_left 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram267_right : Option (Grid 11) := box36653_10_gram267_rightRows.map Grid.ofRows
private theorem box36653_10_gram267_right_eq : splitChild? row36653Orientation.signs box36653_10_gram266_left 0 0 5 8 (-123794306852361) true = box36653_10_gram267_right := by decide +kernel

private def box36653_10_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram267_left.bind (run row36653Orientation.signs 1 0x65a8))).map Grid.toRows)
private def box36653_10_gram268_run0 : Option (Grid 11) := box36653_10_gram268_run0Rows.map Grid.ofRows
private theorem box36653_10_gram268_run0_eq : (box36653_10_gram267_left.bind (run row36653Orientation.signs 1 0x65a8)) = box36653_10_gram268_run0 := by decide +kernel

private theorem box36653_10_gram268_run : box36653_10_gram267_left.bind (run row36653Orientation.signs 1 0x65a8) = box36653_10_gram268_run0 :=
  box36653_10_gram268_run0_eq

private def box36653_10_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram268_run0 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram268_left : Option (Grid 11) := box36653_10_gram268_leftRows.map Grid.ofRows
private theorem box36653_10_gram268_left_eq : splitChild? row36653Orientation.signs box36653_10_gram268_run0 0 0 0 5 (186420925855643) false = box36653_10_gram268_left := by decide +kernel

private def box36653_10_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram268_run0 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram268_right : Option (Grid 11) := box36653_10_gram268_rightRows.map Grid.ofRows
private theorem box36653_10_gram268_right_eq : splitChild? row36653Orientation.signs box36653_10_gram268_run0 0 0 0 5 (186420925855643) true = box36653_10_gram268_right := by decide +kernel

private def box36653_10_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram268_left.bind (run row36653Orientation.signs 8 0x6520612064a8a6856052405165204085605281502150))).map Grid.toRows)
private def box36653_10_gram269_run0 : Option (Grid 11) := box36653_10_gram269_run0Rows.map Grid.ofRows
private theorem box36653_10_gram269_run0_eq : (box36653_10_gram268_left.bind (run row36653Orientation.signs 8 0x6520612064a8a6856052405165204085605281502150)) = box36653_10_gram269_run0 := by decide +kernel

private def box36653_10_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram269_run0.bind (run row36653Orientation.signs 3 0x6520612064a8))).map Grid.toRows)
private def box36653_10_gram269_run8 : Option (Grid 11) := box36653_10_gram269_run8Rows.map Grid.ofRows
private theorem box36653_10_gram269_run8_eq : (box36653_10_gram269_run0.bind (run row36653Orientation.signs 3 0x6520612064a8)) = box36653_10_gram269_run8 := by decide +kernel

private theorem box36653_10_gram269_run : box36653_10_gram268_left.bind (run row36653Orientation.signs 11 0x6520612064a8a6856052405165204085605281502150) = box36653_10_gram269_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x6520612064a8a6856052405165204085605281502150 box36653_10_gram269_run0_eq (box36653_10_gram269_run8_eq)

private def box36653_10_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram269_run8 0 0 0 8 (61167687849076) false).map Grid.toRows)
private def box36653_10_gram269_left : Option (Grid 11) := box36653_10_gram269_leftRows.map Grid.ofRows
private theorem box36653_10_gram269_left_eq : splitChild? row36653Orientation.signs box36653_10_gram269_run8 0 0 0 8 (61167687849076) false = box36653_10_gram269_left := by decide +kernel

private def box36653_10_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram269_run8 0 0 0 8 (61167687849076) true).map Grid.toRows)
private def box36653_10_gram269_right : Option (Grid 11) := box36653_10_gram269_rightRows.map Grid.ofRows
private theorem box36653_10_gram269_right_eq : splitChild? row36653Orientation.signs box36653_10_gram269_run8 0 0 0 8 (61167687849076) true = box36653_10_gram269_right := by decide +kernel

private def box36653_10_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram269_left.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143806184405154806180318082508150))).map Grid.toRows)
private def box36653_10_gram270_run0 : Option (Grid 11) := box36653_10_gram270_run0Rows.map Grid.ofRows
private theorem box36653_10_gram270_run0_eq : (box36653_10_gram269_left.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143806184405154806180318082508150)) = box36653_10_gram270_run0 := by decide +kernel

private def box36653_10_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram270_run0.bind (run row36653Orientation.signs 8 0x50424251405154104286408660526431))).map Grid.toRows)
private def box36653_10_gram270_run8 : Option (Grid 11) := box36653_10_gram270_run8Rows.map Grid.ofRows
private theorem box36653_10_gram270_run8_eq : (box36653_10_gram270_run0.bind (run row36653Orientation.signs 8 0x50424251405154104286408660526431)) = box36653_10_gram270_run8 := by decide +kernel

private theorem box36653_10_gram270_run : box36653_10_gram269_left.bind (run row36653Orientation.signs 16 0x5042425140515410428640866052643143806184405154806180318082508150) = box36653_10_gram270_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x5042425140515410428640866052643143806184405154806180318082508150 box36653_10_gram270_run0_eq (box36653_10_gram270_run8_eq)

def box36653_10_gram270 : Tree 11 := .close 16 0x5042425140515410428640866052643143806184405154806180318082508150
private theorem box36653_10_gram270_checked : box36653_10_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram269_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram270_run (by decide +kernel)

private def box36653_10_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram269_right.bind (run row36653Orientation.signs 8 0x5042425140515410428640866084405164315480438061204085618460524051658054803180825081508210))).map Grid.toRows)
private def box36653_10_gram271_run0 : Option (Grid 11) := box36653_10_gram271_run0Rows.map Grid.ofRows
private theorem box36653_10_gram271_run0_eq : (box36653_10_gram269_right.bind (run row36653Orientation.signs 8 0x5042425140515410428640866084405164315480438061204085618460524051658054803180825081508210)) = box36653_10_gram271_run0 := by decide +kernel

private def box36653_10_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram271_run0.bind (run row36653Orientation.signs 8 0x50424251405154104286408660844051643154804380612040856184))).map Grid.toRows)
private def box36653_10_gram271_run8 : Option (Grid 11) := box36653_10_gram271_run8Rows.map Grid.ofRows
private theorem box36653_10_gram271_run8_eq : (box36653_10_gram271_run0.bind (run row36653Orientation.signs 8 0x50424251405154104286408660844051643154804380612040856184)) = box36653_10_gram271_run8 := by decide +kernel

private def box36653_10_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram271_run8.bind (run row36653Orientation.signs 6 0x504242514051541042864086))).map Grid.toRows)
private def box36653_10_gram271_run16 : Option (Grid 11) := box36653_10_gram271_run16Rows.map Grid.ofRows
private theorem box36653_10_gram271_run16_eq : (box36653_10_gram271_run8.bind (run row36653Orientation.signs 6 0x504242514051541042864086)) = box36653_10_gram271_run16 := by decide +kernel

private theorem box36653_10_gram271_run : box36653_10_gram269_right.bind (run row36653Orientation.signs 22 0x5042425140515410428640866084405164315480438061204085618460524051658054803180825081508210) = box36653_10_gram271_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x5042425140515410428640866084405164315480438061204085618460524051658054803180825081508210 box36653_10_gram271_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x50424251405154104286408660844051643154804380612040856184 box36653_10_gram271_run8_eq (box36653_10_gram271_run16_eq))

def box36653_10_gram271 : Tree 11 := .close 22 0x5042425140515410428640866084405164315480438061204085618460524051658054803180825081508210
private theorem box36653_10_gram271_checked : box36653_10_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram269_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram271_run (by decide +kernel)

def box36653_10_gram269 : Tree 11 := .split 11 0x6520612064a8a6856052405165204085605281502150 0 8 (61167687849076) box36653_10_gram270 box36653_10_gram271
private theorem box36653_10_gram269_checked : box36653_10_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram268_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram269_run box36653_10_gram269_left_eq box36653_10_gram269_right_eq box36653_10_gram270_checked box36653_10_gram271_checked

private def box36653_10_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram268_right.bind (run row36653Orientation.signs 8 0x43856453605240515480652053a8a35460524380652053a8a3546052405154804380652053206052405154803260405154804051548065203210408560524051318081502150))).map Grid.toRows)
private def box36653_10_gram272_run0 : Option (Grid 11) := box36653_10_gram272_run0Rows.map Grid.ofRows
private theorem box36653_10_gram272_run0_eq : (box36653_10_gram268_right.bind (run row36653Orientation.signs 8 0x43856453605240515480652053a8a35460524380652053a8a3546052405154804380652053206052405154803260405154804051548065203210408560524051318081502150)) = box36653_10_gram272_run0 := by decide +kernel

private def box36653_10_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram272_run0.bind (run row36653Orientation.signs 8 0x43856453605240515480652053a8a35460524380652053a8a35460524051548043806520532060524051548032604051548040515480))).map Grid.toRows)
private def box36653_10_gram272_run8 : Option (Grid 11) := box36653_10_gram272_run8Rows.map Grid.ofRows
private theorem box36653_10_gram272_run8_eq : (box36653_10_gram272_run0.bind (run row36653Orientation.signs 8 0x43856453605240515480652053a8a35460524380652053a8a35460524051548043806520532060524051548032604051548040515480)) = box36653_10_gram272_run8 := by decide +kernel

private def box36653_10_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram272_run8.bind (run row36653Orientation.signs 8 0x43856453605240515480652053a8a35460524380652053a8a354605240515480438065205320))).map Grid.toRows)
private def box36653_10_gram272_run16 : Option (Grid 11) := box36653_10_gram272_run16Rows.map Grid.ofRows
private theorem box36653_10_gram272_run16_eq : (box36653_10_gram272_run8.bind (run row36653Orientation.signs 8 0x43856453605240515480652053a8a35460524380652053a8a354605240515480438065205320)) = box36653_10_gram272_run16 := by decide +kernel

private def box36653_10_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram272_run16.bind (run row36653Orientation.signs 8 0x43856453605240515480652053a8a354605243806520))).map Grid.toRows)
private def box36653_10_gram272_run24 : Option (Grid 11) := box36653_10_gram272_run24Rows.map Grid.ofRows
private theorem box36653_10_gram272_run24_eq : (box36653_10_gram272_run16.bind (run row36653Orientation.signs 8 0x43856453605240515480652053a8a354605243806520)) = box36653_10_gram272_run24 := by decide +kernel

private def box36653_10_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram272_run24.bind (run row36653Orientation.signs 3 0x438564536052))).map Grid.toRows)
private def box36653_10_gram272_run32 : Option (Grid 11) := box36653_10_gram272_run32Rows.map Grid.ofRows
private theorem box36653_10_gram272_run32_eq : (box36653_10_gram272_run24.bind (run row36653Orientation.signs 3 0x438564536052)) = box36653_10_gram272_run32 := by decide +kernel

private theorem box36653_10_gram272_run : box36653_10_gram268_right.bind (run row36653Orientation.signs 35 0x43856453605240515480652053a8a35460524380652053a8a3546052405154804380652053206052405154803260405154804051548065203210408560524051318081502150) = box36653_10_gram272_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x43856453605240515480652053a8a35460524380652053a8a3546052405154804380652053206052405154803260405154804051548065203210408560524051318081502150 box36653_10_gram272_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x43856453605240515480652053a8a35460524380652053a8a35460524051548043806520532060524051548032604051548040515480 box36653_10_gram272_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x43856453605240515480652053a8a35460524380652053a8a354605240515480438065205320 box36653_10_gram272_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x43856453605240515480652053a8a354605243806520 box36653_10_gram272_run24_eq (box36653_10_gram272_run32_eq))))

private def box36653_10_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram272_run32 0 0 0 8 (61167687849076) false).map Grid.toRows)
private def box36653_10_gram272_left : Option (Grid 11) := box36653_10_gram272_leftRows.map Grid.ofRows
private theorem box36653_10_gram272_left_eq : splitChild? row36653Orientation.signs box36653_10_gram272_run32 0 0 0 8 (61167687849076) false = box36653_10_gram272_left := by decide +kernel

private def box36653_10_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram272_run32 0 0 0 8 (61167687849076) true).map Grid.toRows)
private def box36653_10_gram272_right : Option (Grid 11) := box36653_10_gram272_rightRows.map Grid.ofRows
private theorem box36653_10_gram272_right_eq : splitChild? row36653Orientation.signs box36653_10_gram272_run32 0 0 0 8 (61167687849076) true = box36653_10_gram272_right := by decide +kernel

private def box36653_10_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram272_left.bind (run row36653Orientation.signs 8 0x6531632153213180326081406520612053a840866194918460849864a3544051648054808150))).map Grid.toRows)
private def box36653_10_gram273_run0 : Option (Grid 11) := box36653_10_gram273_run0Rows.map Grid.ofRows
private theorem box36653_10_gram273_run0_eq : (box36653_10_gram272_left.bind (run row36653Orientation.signs 8 0x6531632153213180326081406520612053a840866194918460849864a3544051648054808150)) = box36653_10_gram273_run0 := by decide +kernel

private def box36653_10_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram273_run0.bind (run row36653Orientation.signs 8 0x6531632153213180326081406520612053a840866194))).map Grid.toRows)
private def box36653_10_gram273_run8 : Option (Grid 11) := box36653_10_gram273_run8Rows.map Grid.ofRows
private theorem box36653_10_gram273_run8_eq : (box36653_10_gram273_run0.bind (run row36653Orientation.signs 8 0x6531632153213180326081406520612053a840866194)) = box36653_10_gram273_run8 := by decide +kernel

private def box36653_10_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram273_run8.bind (run row36653Orientation.signs 3 0x653163215321))).map Grid.toRows)
private def box36653_10_gram273_run16 : Option (Grid 11) := box36653_10_gram273_run16Rows.map Grid.ofRows
private theorem box36653_10_gram273_run16_eq : (box36653_10_gram273_run8.bind (run row36653Orientation.signs 3 0x653163215321)) = box36653_10_gram273_run16 := by decide +kernel

private theorem box36653_10_gram273_run : box36653_10_gram272_left.bind (run row36653Orientation.signs 19 0x6531632153213180326081406520612053a840866194918460849864a3544051648054808150) = box36653_10_gram273_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6531632153213180326081406520612053a840866194918460849864a3544051648054808150 box36653_10_gram273_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x6531632153213180326081406520612053a840866194 box36653_10_gram273_run8_eq (box36653_10_gram273_run16_eq))

def box36653_10_gram273 : Tree 11 := .close 19 0x6531632153213180326081406520612053a840866194918460849864a3544051648054808150
private theorem box36653_10_gram273_checked : box36653_10_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram272_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram273_run (by decide +kernel)

private def box36653_10_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram272_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240516580548043806520))).map Grid.toRows)
private def box36653_10_gram274_run0 : Option (Grid 11) := box36653_10_gram274_run0Rows.map Grid.ofRows
private theorem box36653_10_gram274_run0_eq : (box36653_10_gram272_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240516580548043806520)) = box36653_10_gram274_run0 := by decide +kernel

private def box36653_10_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram274_run0.bind (run row36653Orientation.signs 2 0x40866084))).map Grid.toRows)
private def box36653_10_gram274_run8 : Option (Grid 11) := box36653_10_gram274_run8Rows.map Grid.ofRows
private theorem box36653_10_gram274_run8_eq : (box36653_10_gram274_run0.bind (run row36653Orientation.signs 2 0x40866084)) = box36653_10_gram274_run8 := by decide +kernel

private theorem box36653_10_gram274_run : box36653_10_gram272_right.bind (run row36653Orientation.signs 10 0x4086608440636453605240516580548043806520) = box36653_10_gram274_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4086608440636453605240516580548043806520 box36653_10_gram274_run0_eq (box36653_10_gram274_run8_eq)

def box36653_10_gram274 : Tree 11 := .close 10 0x4086608440636453605240516580548043806520
private theorem box36653_10_gram274_checked : box36653_10_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram272_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram274_run (by decide +kernel)

def box36653_10_gram272 : Tree 11 := .split 35 0x43856453605240515480652053a8a35460524380652053a8a3546052405154804380652053206052405154803260405154804051548065203210408560524051318081502150 0 8 (61167687849076) box36653_10_gram273 box36653_10_gram274
private theorem box36653_10_gram272_checked : box36653_10_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram268_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram272_run box36653_10_gram272_left_eq box36653_10_gram272_right_eq box36653_10_gram273_checked box36653_10_gram274_checked

def box36653_10_gram268 : Tree 11 := .split 1 0x65a8 0 5 (186420925855643) box36653_10_gram269 box36653_10_gram272
private theorem box36653_10_gram268_checked : box36653_10_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram267_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram268_run box36653_10_gram268_left_eq box36653_10_gram268_right_eq box36653_10_gram269_checked box36653_10_gram272_checked

private theorem box36653_10_gram275_run : box36653_10_gram267_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram267_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram267_right

private def box36653_10_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram267_right 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram275_left : Option (Grid 11) := box36653_10_gram275_leftRows.map Grid.ofRows
private theorem box36653_10_gram275_left_eq : splitChild? row36653Orientation.signs box36653_10_gram267_right 0 0 0 5 (186420925855643) false = box36653_10_gram275_left := by decide +kernel

private def box36653_10_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram267_right 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram275_right : Option (Grid 11) := box36653_10_gram275_rightRows.map Grid.ofRows
private theorem box36653_10_gram275_right_eq : splitChild? row36653Orientation.signs box36653_10_gram267_right 0 0 0 5 (186420925855643) true = box36653_10_gram275_right := by decide +kernel

private def box36653_10_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram275_left.bind (run row36653Orientation.signs 5 0x61205310318081502150))).map Grid.toRows)
private def box36653_10_gram276_run0 : Option (Grid 11) := box36653_10_gram276_run0Rows.map Grid.ofRows
private theorem box36653_10_gram276_run0_eq : (box36653_10_gram275_left.bind (run row36653Orientation.signs 5 0x61205310318081502150)) = box36653_10_gram276_run0 := by decide +kernel

private theorem box36653_10_gram276_run : box36653_10_gram275_left.bind (run row36653Orientation.signs 5 0x61205310318081502150) = box36653_10_gram276_run0 :=
  box36653_10_gram276_run0_eq

private def box36653_10_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram276_run0 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram276_left : Option (Grid 11) := box36653_10_gram276_leftRows.map Grid.ofRows
private theorem box36653_10_gram276_left_eq : splitChild? row36653Orientation.signs box36653_10_gram276_run0 0 0 5 8 (-111268983051704) false = box36653_10_gram276_left := by decide +kernel

private def box36653_10_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram276_run0 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram276_right : Option (Grid 11) := box36653_10_gram276_rightRows.map Grid.ofRows
private theorem box36653_10_gram276_right_eq : splitChild? row36653Orientation.signs box36653_10_gram276_run0 0 0 5 8 (-111268983051704) true = box36653_10_gram276_right := by decide +kernel

private def box36653_10_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram276_left.bind (run row36653Orientation.signs 8 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260a3506120a085a052603240515480538053103210a685a2854051318082508150))).map Grid.toRows)
private def box36653_10_gram277_run0 : Option (Grid 11) := box36653_10_gram277_run0Rows.map Grid.ofRows
private theorem box36653_10_gram277_run0_eq : (box36653_10_gram276_left.bind (run row36653Orientation.signs 8 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260a3506120a085a052603240515480538053103210a685a2854051318082508150)) = box36653_10_gram277_run0 := by decide +kernel

private def box36653_10_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram277_run0.bind (run row36653Orientation.signs 8 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260a3506120a085a0526032405154805380))).map Grid.toRows)
private def box36653_10_gram277_run8 : Option (Grid 11) := box36653_10_gram277_run8Rows.map Grid.ofRows
private theorem box36653_10_gram277_run8_eq : (box36653_10_gram277_run0.bind (run row36653Orientation.signs 8 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260a3506120a085a0526032405154805380)) = box36653_10_gram277_run8 := by decide +kernel

private def box36653_10_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram277_run8.bind (run row36653Orientation.signs 8 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260))).map Grid.toRows)
private def box36653_10_gram277_run16 : Option (Grid 11) := box36653_10_gram277_run16Rows.map Grid.ofRows
private theorem box36653_10_gram277_run16_eq : (box36653_10_gram277_run8.bind (run row36653Orientation.signs 8 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260)) = box36653_10_gram277_run16 := by decide +kernel

private def box36653_10_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram277_run16.bind (run row36653Orientation.signs 8 0xa185a162816261323261a68031803260823061203120618481626032326164a061203120))).map Grid.toRows)
private def box36653_10_gram277_run24 : Option (Grid 11) := box36653_10_gram277_run24Rows.map Grid.ofRows
private theorem box36653_10_gram277_run24_eq : (box36653_10_gram277_run16.bind (run row36653Orientation.signs 8 0xa185a162816261323261a68031803260823061203120618481626032326164a061203120)) = box36653_10_gram277_run24 := by decide +kernel

private def box36653_10_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram277_run24.bind (run row36653Orientation.signs 8 0xa185a162816261323261a6803180326082306120))).map Grid.toRows)
private def box36653_10_gram277_run32 : Option (Grid 11) := box36653_10_gram277_run32Rows.map Grid.ofRows
private theorem box36653_10_gram277_run32_eq : (box36653_10_gram277_run24.bind (run row36653Orientation.signs 8 0xa185a162816261323261a6803180326082306120)) = box36653_10_gram277_run32 := by decide +kernel

private def box36653_10_gram277_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram277_run32.bind (run row36653Orientation.signs 2 0xa185a162))).map Grid.toRows)
private def box36653_10_gram277_run40 : Option (Grid 11) := box36653_10_gram277_run40Rows.map Grid.ofRows
private theorem box36653_10_gram277_run40_eq : (box36653_10_gram277_run32.bind (run row36653Orientation.signs 2 0xa185a162)) = box36653_10_gram277_run40 := by decide +kernel

private theorem box36653_10_gram277_run : box36653_10_gram276_left.bind (run row36653Orientation.signs 42 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260a3506120a085a052603240515480538053103210a685a2854051318082508150) = box36653_10_gram277_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260a3506120a085a052603240515480538053103210a685a2854051318082508150 box36653_10_gram277_run0_eq (run_from_eq row36653Orientation.signs 8 26 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260a3506120a085a0526032405154805380 box36653_10_gram277_run8_eq (run_from_eq row36653Orientation.signs 8 18 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260 box36653_10_gram277_run16_eq (run_from_eq row36653Orientation.signs 8 10 0xa185a162816261323261a68031803260823061203120618481626032326164a061203120 box36653_10_gram277_run24_eq (run_from_eq row36653Orientation.signs 8 2 0xa185a162816261323261a6803180326082306120 box36653_10_gram277_run32_eq (box36653_10_gram277_run40_eq)))))

def box36653_10_gram277 : Tree 11 := .close 42 0xa185a162816261323261a68031803260823061203120618481626032326164a06120312060323261618464a0a083405154803260a3506120a085a052603240515480538053103210a685a2854051318082508150
private theorem box36653_10_gram277_checked : box36653_10_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram276_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram277_run (by decide +kernel)

private def box36653_10_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram276_right.bind (run row36653Orientation.signs 8 0x63213180326063206120312060a46184a08381626032326164a0a085a365618461a2a05264a8a685a285a18565824081538082508150))).map Grid.toRows)
private def box36653_10_gram278_run0 : Option (Grid 11) := box36653_10_gram278_run0Rows.map Grid.ofRows
private theorem box36653_10_gram278_run0_eq : (box36653_10_gram276_right.bind (run row36653Orientation.signs 8 0x63213180326063206120312060a46184a08381626032326164a0a085a365618461a2a05264a8a685a285a18565824081538082508150)) = box36653_10_gram278_run0 := by decide +kernel

private def box36653_10_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram278_run0.bind (run row36653Orientation.signs 8 0x63213180326063206120312060a46184a08381626032326164a0a085a365618461a2a05264a8))).map Grid.toRows)
private def box36653_10_gram278_run8 : Option (Grid 11) := box36653_10_gram278_run8Rows.map Grid.ofRows
private theorem box36653_10_gram278_run8_eq : (box36653_10_gram278_run0.bind (run row36653Orientation.signs 8 0x63213180326063206120312060a46184a08381626032326164a0a085a365618461a2a05264a8)) = box36653_10_gram278_run8 := by decide +kernel

private def box36653_10_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram278_run8.bind (run row36653Orientation.signs 8 0x63213180326063206120312060a46184a08381626032))).map Grid.toRows)
private def box36653_10_gram278_run16 : Option (Grid 11) := box36653_10_gram278_run16Rows.map Grid.ofRows
private theorem box36653_10_gram278_run16_eq : (box36653_10_gram278_run8.bind (run row36653Orientation.signs 8 0x63213180326063206120312060a46184a08381626032)) = box36653_10_gram278_run16 := by decide +kernel

private def box36653_10_gram278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram278_run16.bind (run row36653Orientation.signs 3 0x632131803260))).map Grid.toRows)
private def box36653_10_gram278_run24 : Option (Grid 11) := box36653_10_gram278_run24Rows.map Grid.ofRows
private theorem box36653_10_gram278_run24_eq : (box36653_10_gram278_run16.bind (run row36653Orientation.signs 3 0x632131803260)) = box36653_10_gram278_run24 := by decide +kernel

private theorem box36653_10_gram278_run : box36653_10_gram276_right.bind (run row36653Orientation.signs 27 0x63213180326063206120312060a46184a08381626032326164a0a085a365618461a2a05264a8a685a285a18565824081538082508150) = box36653_10_gram278_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x63213180326063206120312060a46184a08381626032326164a0a085a365618461a2a05264a8a685a285a18565824081538082508150 box36653_10_gram278_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x63213180326063206120312060a46184a08381626032326164a0a085a365618461a2a05264a8 box36653_10_gram278_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x63213180326063206120312060a46184a08381626032 box36653_10_gram278_run16_eq (box36653_10_gram278_run24_eq)))

def box36653_10_gram278 : Tree 11 := .close 27 0x63213180326063206120312060a46184a08381626032326164a0a085a365618461a2a05264a8a685a285a18565824081538082508150
private theorem box36653_10_gram278_checked : box36653_10_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram276_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram278_run (by decide +kernel)

def box36653_10_gram276 : Tree 11 := .split 5 0x61205310318081502150 5 8 (-111268983051704) box36653_10_gram277 box36653_10_gram278
private theorem box36653_10_gram276_checked : box36653_10_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram275_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram276_run box36653_10_gram276_left_eq box36653_10_gram276_right_eq box36653_10_gram277_checked box36653_10_gram278_checked

private def box36653_10_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram275_right.bind (run row36653Orientation.signs 8 0x405154804051548040515480405161202150))).map Grid.toRows)
private def box36653_10_gram279_run0 : Option (Grid 11) := box36653_10_gram279_run0Rows.map Grid.ofRows
private theorem box36653_10_gram279_run0_eq : (box36653_10_gram275_right.bind (run row36653Orientation.signs 8 0x405154804051548040515480405161202150)) = box36653_10_gram279_run0 := by decide +kernel

private def box36653_10_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram279_run0.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_10_gram279_run8 : Option (Grid 11) := box36653_10_gram279_run8Rows.map Grid.ofRows
private theorem box36653_10_gram279_run8_eq : (box36653_10_gram279_run0.bind (run row36653Orientation.signs 1 0x4051)) = box36653_10_gram279_run8 := by decide +kernel

private theorem box36653_10_gram279_run : box36653_10_gram275_right.bind (run row36653Orientation.signs 9 0x405154804051548040515480405161202150) = box36653_10_gram279_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x405154804051548040515480405161202150 box36653_10_gram279_run0_eq (box36653_10_gram279_run8_eq)

private def box36653_10_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram279_run8 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram279_left : Option (Grid 11) := box36653_10_gram279_leftRows.map Grid.ofRows
private theorem box36653_10_gram279_left_eq : splitChild? row36653Orientation.signs box36653_10_gram279_run8 0 0 5 8 (-111268983051704) false = box36653_10_gram279_left := by decide +kernel

private def box36653_10_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram279_run8 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram279_right : Option (Grid 11) := box36653_10_gram279_rightRows.map Grid.ofRows
private theorem box36653_10_gram279_right_eq : splitChild? row36653Orientation.signs box36653_10_gram279_run8 0 0 5 8 (-111268983051704) true = box36653_10_gram279_right := by decide +kernel

private def box36653_10_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram279_left.bind (run row36653Orientation.signs 8 0x425140516184548064a8a685652061206032405154805310321031808150))).map Grid.toRows)
private def box36653_10_gram280_run0 : Option (Grid 11) := box36653_10_gram280_run0Rows.map Grid.ofRows
private theorem box36653_10_gram280_run0_eq : (box36653_10_gram279_left.bind (run row36653Orientation.signs 8 0x425140516184548064a8a685652061206032405154805310321031808150)) = box36653_10_gram280_run0 := by decide +kernel

private def box36653_10_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram280_run0.bind (run row36653Orientation.signs 7 0x425140516184548064a8a6856520))).map Grid.toRows)
private def box36653_10_gram280_run8 : Option (Grid 11) := box36653_10_gram280_run8Rows.map Grid.ofRows
private theorem box36653_10_gram280_run8_eq : (box36653_10_gram280_run0.bind (run row36653Orientation.signs 7 0x425140516184548064a8a6856520)) = box36653_10_gram280_run8 := by decide +kernel

private theorem box36653_10_gram280_run : box36653_10_gram279_left.bind (run row36653Orientation.signs 15 0x425140516184548064a8a685652061206032405154805310321031808150) = box36653_10_gram280_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x425140516184548064a8a685652061206032405154805310321031808150 box36653_10_gram280_run0_eq (box36653_10_gram280_run8_eq)

private def box36653_10_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram280_run8 0 0 0 8 (61167687849076) false).map Grid.toRows)
private def box36653_10_gram280_left : Option (Grid 11) := box36653_10_gram280_leftRows.map Grid.ofRows
private theorem box36653_10_gram280_left_eq : splitChild? row36653Orientation.signs box36653_10_gram280_run8 0 0 0 8 (61167687849076) false = box36653_10_gram280_left := by decide +kernel

private def box36653_10_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram280_run8 0 0 0 8 (61167687849076) true).map Grid.toRows)
private def box36653_10_gram280_right : Option (Grid 11) := box36653_10_gram280_rightRows.map Grid.ofRows
private theorem box36653_10_gram280_right_eq : splitChild? row36653Orientation.signs box36653_10_gram280_run8 0 0 0 8 (61167687849076) true = box36653_10_gram280_right := by decide +kernel

private def box36653_10_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram280_left.bind (run row36653Orientation.signs 8 0x108681a5a185618464a2a16281626152605265314286a685a285618464536582548053804380318082508150))).map Grid.toRows)
private def box36653_10_gram281_run0 : Option (Grid 11) := box36653_10_gram281_run0Rows.map Grid.ofRows
private theorem box36653_10_gram281_run0_eq : (box36653_10_gram280_left.bind (run row36653Orientation.signs 8 0x108681a5a185618464a2a16281626152605265314286a685a285618464536582548053804380318082508150)) = box36653_10_gram281_run0 := by decide +kernel

private def box36653_10_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram281_run0.bind (run row36653Orientation.signs 8 0x108681a5a185618464a2a16281626152605265314286a685a2856184))).map Grid.toRows)
private def box36653_10_gram281_run8 : Option (Grid 11) := box36653_10_gram281_run8Rows.map Grid.ofRows
private theorem box36653_10_gram281_run8_eq : (box36653_10_gram281_run0.bind (run row36653Orientation.signs 8 0x108681a5a185618464a2a16281626152605265314286a685a2856184)) = box36653_10_gram281_run8 := by decide +kernel

private def box36653_10_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram281_run8.bind (run row36653Orientation.signs 6 0x108681a5a185618464a2a162))).map Grid.toRows)
private def box36653_10_gram281_run16 : Option (Grid 11) := box36653_10_gram281_run16Rows.map Grid.ofRows
private theorem box36653_10_gram281_run16_eq : (box36653_10_gram281_run8.bind (run row36653Orientation.signs 6 0x108681a5a185618464a2a162)) = box36653_10_gram281_run16 := by decide +kernel

private theorem box36653_10_gram281_run : box36653_10_gram280_left.bind (run row36653Orientation.signs 22 0x108681a5a185618464a2a16281626152605265314286a685a285618464536582548053804380318082508150) = box36653_10_gram281_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x108681a5a185618464a2a16281626152605265314286a685a285618464536582548053804380318082508150 box36653_10_gram281_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x108681a5a185618464a2a16281626152605265314286a685a2856184 box36653_10_gram281_run8_eq (box36653_10_gram281_run16_eq))

def box36653_10_gram281 : Tree 11 := .close 22 0x108681a5a185618464a2a16281626152605265314286a685a285618464536582548053804380318082508150
private theorem box36653_10_gram281_checked : box36653_10_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram280_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram281_run (by decide +kernel)

private def box36653_10_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram280_right.bind (run row36653Orientation.signs 8 0x108440638162605261323261405165315431432143803260652061205310321053a8428640856184a3546052405164316580548053804380318082508150))).map Grid.toRows)
private def box36653_10_gram282_run0 : Option (Grid 11) := box36653_10_gram282_run0Rows.map Grid.ofRows
private theorem box36653_10_gram282_run0_eq : (box36653_10_gram280_right.bind (run row36653Orientation.signs 8 0x108440638162605261323261405165315431432143803260652061205310321053a8428640856184a3546052405164316580548053804380318082508150)) = box36653_10_gram282_run0 := by decide +kernel

private def box36653_10_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram282_run0.bind (run row36653Orientation.signs 8 0x108440638162605261323261405165315431432143803260652061205310321053a8428640856184a35460524051))).map Grid.toRows)
private def box36653_10_gram282_run8 : Option (Grid 11) := box36653_10_gram282_run8Rows.map Grid.ofRows
private theorem box36653_10_gram282_run8_eq : (box36653_10_gram282_run0.bind (run row36653Orientation.signs 8 0x108440638162605261323261405165315431432143803260652061205310321053a8428640856184a35460524051)) = box36653_10_gram282_run8 := by decide +kernel

private def box36653_10_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram282_run8.bind (run row36653Orientation.signs 8 0x108440638162605261323261405165315431432143803260652061205310))).map Grid.toRows)
private def box36653_10_gram282_run16 : Option (Grid 11) := box36653_10_gram282_run16Rows.map Grid.ofRows
private theorem box36653_10_gram282_run16_eq : (box36653_10_gram282_run8.bind (run row36653Orientation.signs 8 0x108440638162605261323261405165315431432143803260652061205310)) = box36653_10_gram282_run16 := by decide +kernel

private def box36653_10_gram282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram282_run16.bind (run row36653Orientation.signs 7 0x1084406381626052613232614051))).map Grid.toRows)
private def box36653_10_gram282_run24 : Option (Grid 11) := box36653_10_gram282_run24Rows.map Grid.ofRows
private theorem box36653_10_gram282_run24_eq : (box36653_10_gram282_run16.bind (run row36653Orientation.signs 7 0x1084406381626052613232614051)) = box36653_10_gram282_run24 := by decide +kernel

private theorem box36653_10_gram282_run : box36653_10_gram280_right.bind (run row36653Orientation.signs 31 0x108440638162605261323261405165315431432143803260652061205310321053a8428640856184a3546052405164316580548053804380318082508150) = box36653_10_gram282_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x108440638162605261323261405165315431432143803260652061205310321053a8428640856184a3546052405164316580548053804380318082508150 box36653_10_gram282_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x108440638162605261323261405165315431432143803260652061205310321053a8428640856184a35460524051 box36653_10_gram282_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x108440638162605261323261405165315431432143803260652061205310 box36653_10_gram282_run16_eq (box36653_10_gram282_run24_eq)))

def box36653_10_gram282 : Tree 11 := .close 31 0x108440638162605261323261405165315431432143803260652061205310321053a8428640856184a3546052405164316580548053804380318082508150
private theorem box36653_10_gram282_checked : box36653_10_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram280_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram282_run (by decide +kernel)

def box36653_10_gram280 : Tree 11 := .split 15 0x425140516184548064a8a685652061206032405154805310321031808150 0 8 (61167687849076) box36653_10_gram281 box36653_10_gram282
private theorem box36653_10_gram280_checked : box36653_10_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram279_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram280_run box36653_10_gram280_left_eq box36653_10_gram280_right_eq box36653_10_gram281_checked box36653_10_gram282_checked

private def box36653_10_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram279_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_10_gram283_run0 : Option (Grid 11) := box36653_10_gram283_run0Rows.map Grid.ofRows
private theorem box36653_10_gram283_run0_eq : (box36653_10_gram279_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_10_gram283_run0 := by decide +kernel

private theorem box36653_10_gram283_run : box36653_10_gram279_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_10_gram283_run0 :=
  box36653_10_gram283_run0_eq

private def box36653_10_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram283_run0 0 0 0 8 (61167687849076) false).map Grid.toRows)
private def box36653_10_gram283_left : Option (Grid 11) := box36653_10_gram283_leftRows.map Grid.ofRows
private theorem box36653_10_gram283_left_eq : splitChild? row36653Orientation.signs box36653_10_gram283_run0 0 0 0 8 (61167687849076) false = box36653_10_gram283_left := by decide +kernel

private def box36653_10_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram283_run0 0 0 0 8 (61167687849076) true).map Grid.toRows)
private def box36653_10_gram283_right : Option (Grid 11) := box36653_10_gram283_rightRows.map Grid.ofRows
private theorem box36653_10_gram283_right_eq : splitChild? row36653Orientation.signs box36653_10_gram283_run0 0 0 0 8 (61167687849076) true = box36653_10_gram283_right := by decide +kernel

private def box36653_10_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram283_left.bind (run row36653Orientation.signs 8 0x8032826132616120618460846453658260324081548053804380328082508150))).map Grid.toRows)
private def box36653_10_gram284_run0 : Option (Grid 11) := box36653_10_gram284_run0Rows.map Grid.ofRows
private theorem box36653_10_gram284_run0_eq : (box36653_10_gram283_left.bind (run row36653Orientation.signs 8 0x8032826132616120618460846453658260324081548053804380328082508150)) = box36653_10_gram284_run0 := by decide +kernel

private def box36653_10_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram284_run0.bind (run row36653Orientation.signs 8 0x80328261326161206184608464536582))).map Grid.toRows)
private def box36653_10_gram284_run8 : Option (Grid 11) := box36653_10_gram284_run8Rows.map Grid.ofRows
private theorem box36653_10_gram284_run8_eq : (box36653_10_gram284_run0.bind (run row36653Orientation.signs 8 0x80328261326161206184608464536582)) = box36653_10_gram284_run8 := by decide +kernel

private theorem box36653_10_gram284_run : box36653_10_gram283_left.bind (run row36653Orientation.signs 16 0x8032826132616120618460846453658260324081548053804380328082508150) = box36653_10_gram284_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8032826132616120618460846453658260324081548053804380328082508150 box36653_10_gram284_run0_eq (box36653_10_gram284_run8_eq)

def box36653_10_gram284 : Tree 11 := .close 16 0x8032826132616120618460846453658260324081548053804380328082508150
private theorem box36653_10_gram284_checked : box36653_10_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram283_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram284_run (by decide +kernel)

private def box36653_10_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram283_right.bind (run row36653Orientation.signs 8 0x5062608165316184645361536582548053804380318082508150))).map Grid.toRows)
private def box36653_10_gram285_run0 : Option (Grid 11) := box36653_10_gram285_run0Rows.map Grid.ofRows
private theorem box36653_10_gram285_run0_eq : (box36653_10_gram283_right.bind (run row36653Orientation.signs 8 0x5062608165316184645361536582548053804380318082508150)) = box36653_10_gram285_run0 := by decide +kernel

private def box36653_10_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram285_run0.bind (run row36653Orientation.signs 5 0x50626081653161846453))).map Grid.toRows)
private def box36653_10_gram285_run8 : Option (Grid 11) := box36653_10_gram285_run8Rows.map Grid.ofRows
private theorem box36653_10_gram285_run8_eq : (box36653_10_gram285_run0.bind (run row36653Orientation.signs 5 0x50626081653161846453)) = box36653_10_gram285_run8 := by decide +kernel

private theorem box36653_10_gram285_run : box36653_10_gram283_right.bind (run row36653Orientation.signs 13 0x5062608165316184645361536582548053804380318082508150) = box36653_10_gram285_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5062608165316184645361536582548053804380318082508150 box36653_10_gram285_run0_eq (box36653_10_gram285_run8_eq)

def box36653_10_gram285 : Tree 11 := .close 13 0x5062608165316184645361536582548053804380318082508150
private theorem box36653_10_gram285_checked : box36653_10_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram283_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram285_run (by decide +kernel)

def box36653_10_gram283 : Tree 11 := .split 3 0x531031808150 0 8 (61167687849076) box36653_10_gram284 box36653_10_gram285
private theorem box36653_10_gram283_checked : box36653_10_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram279_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram283_run box36653_10_gram283_left_eq box36653_10_gram283_right_eq box36653_10_gram284_checked box36653_10_gram285_checked

def box36653_10_gram279 : Tree 11 := .split 9 0x405154804051548040515480405161202150 5 8 (-111268983051704) box36653_10_gram280 box36653_10_gram283
private theorem box36653_10_gram279_checked : box36653_10_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram275_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram279_run box36653_10_gram279_left_eq box36653_10_gram279_right_eq box36653_10_gram280_checked box36653_10_gram283_checked

def box36653_10_gram275 : Tree 11 := .split 0 0x0 0 5 (186420925855643) box36653_10_gram276 box36653_10_gram279
private theorem box36653_10_gram275_checked : box36653_10_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram267_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram275_run box36653_10_gram275_left_eq box36653_10_gram275_right_eq box36653_10_gram276_checked box36653_10_gram279_checked

def box36653_10_gram267 : Tree 11 := .split 0 0x0 5 8 (-123794306852361) box36653_10_gram268 box36653_10_gram275
private theorem box36653_10_gram267_checked : box36653_10_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram266_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram267_run box36653_10_gram267_left_eq box36653_10_gram267_right_eq box36653_10_gram268_checked box36653_10_gram275_checked

private def box36653_10_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram266_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_10_gram286_run0 : Option (Grid 11) := box36653_10_gram286_run0Rows.map Grid.ofRows
private theorem box36653_10_gram286_run0_eq : (box36653_10_gram266_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_10_gram286_run0 := by decide +kernel

private theorem box36653_10_gram286_run : box36653_10_gram266_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_10_gram286_run0 :=
  box36653_10_gram286_run0_eq

private def box36653_10_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram286_run0 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram286_left : Option (Grid 11) := box36653_10_gram286_leftRows.map Grid.ofRows
private theorem box36653_10_gram286_left_eq : splitChild? row36653Orientation.signs box36653_10_gram286_run0 0 0 5 8 (-123794306852361) false = box36653_10_gram286_left := by decide +kernel

private def box36653_10_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram286_run0 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram286_right : Option (Grid 11) := box36653_10_gram286_rightRows.map Grid.ofRows
private theorem box36653_10_gram286_right_eq : splitChild? row36653Orientation.signs box36653_10_gram286_run0 0 0 5 8 (-123794306852361) true = box36653_10_gram286_right := by decide +kernel

private def box36653_10_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram286_left.bind (run row36653Orientation.signs 8 0x408660526430652065a8a64360524380652040856052405165805480))).map Grid.toRows)
private def box36653_10_gram287_run0 : Option (Grid 11) := box36653_10_gram287_run0Rows.map Grid.ofRows
private theorem box36653_10_gram287_run0_eq : (box36653_10_gram286_left.bind (run row36653Orientation.signs 8 0x408660526430652065a8a64360524380652040856052405165805480)) = box36653_10_gram287_run0 := by decide +kernel

private def box36653_10_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram287_run0.bind (run row36653Orientation.signs 6 0x408660526430652065a8a643))).map Grid.toRows)
private def box36653_10_gram287_run8 : Option (Grid 11) := box36653_10_gram287_run8Rows.map Grid.ofRows
private theorem box36653_10_gram287_run8_eq : (box36653_10_gram287_run0.bind (run row36653Orientation.signs 6 0x408660526430652065a8a643)) = box36653_10_gram287_run8 := by decide +kernel

private theorem box36653_10_gram287_run : box36653_10_gram286_left.bind (run row36653Orientation.signs 14 0x408660526430652065a8a64360524380652040856052405165805480) = box36653_10_gram287_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x408660526430652065a8a64360524380652040856052405165805480 box36653_10_gram287_run0_eq (box36653_10_gram287_run8_eq)

def box36653_10_gram287 : Tree 11 := .close 14 0x408660526430652065a8a64360524380652040856052405165805480
private theorem box36653_10_gram287_checked : box36653_10_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram286_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram287_run (by decide +kernel)

private theorem box36653_10_gram288_run : box36653_10_gram286_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram286_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram286_right

private def box36653_10_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram286_right 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram288_left : Option (Grid 11) := box36653_10_gram288_leftRows.map Grid.ofRows
private theorem box36653_10_gram288_left_eq : splitChild? row36653Orientation.signs box36653_10_gram286_right 0 0 0 5 (186420925855643) false = box36653_10_gram288_left := by decide +kernel

private def box36653_10_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram286_right 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram288_right : Option (Grid 11) := box36653_10_gram288_rightRows.map Grid.ofRows
private theorem box36653_10_gram288_right_eq : splitChild? row36653Orientation.signs box36653_10_gram286_right 0 0 0 5 (186420925855643) true = box36653_10_gram288_right := by decide +kernel

private def box36653_10_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram288_left.bind (run row36653Orientation.signs 8 0xa38453206120312060324051548043803210425140515480318081502150))).map Grid.toRows)
private def box36653_10_gram289_run0 : Option (Grid 11) := box36653_10_gram289_run0Rows.map Grid.ofRows
private theorem box36653_10_gram289_run0_eq : (box36653_10_gram288_left.bind (run row36653Orientation.signs 8 0xa38453206120312060324051548043803210425140515480318081502150)) = box36653_10_gram289_run0 := by decide +kernel

private def box36653_10_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram289_run0.bind (run row36653Orientation.signs 7 0xa384532061203120603240515480))).map Grid.toRows)
private def box36653_10_gram289_run8 : Option (Grid 11) := box36653_10_gram289_run8Rows.map Grid.ofRows
private theorem box36653_10_gram289_run8_eq : (box36653_10_gram289_run0.bind (run row36653Orientation.signs 7 0xa384532061203120603240515480)) = box36653_10_gram289_run8 := by decide +kernel

private theorem box36653_10_gram289_run : box36653_10_gram288_left.bind (run row36653Orientation.signs 15 0xa38453206120312060324051548043803210425140515480318081502150) = box36653_10_gram289_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa38453206120312060324051548043803210425140515480318081502150 box36653_10_gram289_run0_eq (box36653_10_gram289_run8_eq)

private def box36653_10_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram289_run8 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram289_left : Option (Grid 11) := box36653_10_gram289_leftRows.map Grid.ofRows
private theorem box36653_10_gram289_left_eq : splitChild? row36653Orientation.signs box36653_10_gram289_run8 0 0 0 8 (86218335450390) false = box36653_10_gram289_left := by decide +kernel

private def box36653_10_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram289_run8 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram289_right : Option (Grid 11) := box36653_10_gram289_rightRows.map Grid.ofRows
private theorem box36653_10_gram289_right_eq : splitChild? row36653Orientation.signs box36653_10_gram289_run8 0 0 0 8 (86218335450390) true = box36653_10_gram289_right := by decide +kernel

private def box36653_10_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram289_left.bind (run row36653Orientation.signs 8 0x824181408230421042864086406381626052405232616531643154314231432132606120428661846032326164315380438061846483405154804380318082508150))).map Grid.toRows)
private def box36653_10_gram290_run0 : Option (Grid 11) := box36653_10_gram290_run0Rows.map Grid.ofRows
private theorem box36653_10_gram290_run0_eq : (box36653_10_gram289_left.bind (run row36653Orientation.signs 8 0x824181408230421042864086406381626052405232616531643154314231432132606120428661846032326164315380438061846483405154804380318082508150)) = box36653_10_gram290_run0 := by decide +kernel

private def box36653_10_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram290_run0.bind (run row36653Orientation.signs 8 0x8241814082304210428640864063816260524052326165316431543142314321326061204286618460323261643153804380))).map Grid.toRows)
private def box36653_10_gram290_run8 : Option (Grid 11) := box36653_10_gram290_run8Rows.map Grid.ofRows
private theorem box36653_10_gram290_run8_eq : (box36653_10_gram290_run0.bind (run row36653Orientation.signs 8 0x8241814082304210428640864063816260524052326165316431543142314321326061204286618460323261643153804380)) = box36653_10_gram290_run8 := by decide +kernel

private def box36653_10_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram290_run8.bind (run row36653Orientation.signs 8 0x82418140823042104286408640638162605240523261653164315431423143213260))).map Grid.toRows)
private def box36653_10_gram290_run16 : Option (Grid 11) := box36653_10_gram290_run16Rows.map Grid.ofRows
private theorem box36653_10_gram290_run16_eq : (box36653_10_gram290_run8.bind (run row36653Orientation.signs 8 0x82418140823042104286408640638162605240523261653164315431423143213260)) = box36653_10_gram290_run16 := by decide +kernel

private def box36653_10_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram290_run16.bind (run row36653Orientation.signs 8 0x824181408230421042864086406381626052))).map Grid.toRows)
private def box36653_10_gram290_run24 : Option (Grid 11) := box36653_10_gram290_run24Rows.map Grid.ofRows
private theorem box36653_10_gram290_run24_eq : (box36653_10_gram290_run16.bind (run row36653Orientation.signs 8 0x824181408230421042864086406381626052)) = box36653_10_gram290_run24 := by decide +kernel

private def box36653_10_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram290_run24.bind (run row36653Orientation.signs 1 0x8241))).map Grid.toRows)
private def box36653_10_gram290_run32 : Option (Grid 11) := box36653_10_gram290_run32Rows.map Grid.ofRows
private theorem box36653_10_gram290_run32_eq : (box36653_10_gram290_run24.bind (run row36653Orientation.signs 1 0x8241)) = box36653_10_gram290_run32 := by decide +kernel

private theorem box36653_10_gram290_run : box36653_10_gram289_left.bind (run row36653Orientation.signs 33 0x824181408230421042864086406381626052405232616531643154314231432132606120428661846032326164315380438061846483405154804380318082508150) = box36653_10_gram290_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x824181408230421042864086406381626052405232616531643154314231432132606120428661846032326164315380438061846483405154804380318082508150 box36653_10_gram290_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x8241814082304210428640864063816260524052326165316431543142314321326061204286618460323261643153804380 box36653_10_gram290_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x82418140823042104286408640638162605240523261653164315431423143213260 box36653_10_gram290_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x824181408230421042864086406381626052 box36653_10_gram290_run24_eq (box36653_10_gram290_run32_eq))))

def box36653_10_gram290 : Tree 11 := .close 33 0x824181408230421042864086406381626052405232616531643154314231432132606120428661846032326164315380438061846483405154804380318082508150
private theorem box36653_10_gram290_checked : box36653_10_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram289_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram290_run (by decide +kernel)

private def box36653_10_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram289_right.bind (run row36653Orientation.signs 8 0x542054104210428640866052405165316431543143806520612053a840856184a3546483605240515431658053804380318082508150))).map Grid.toRows)
private def box36653_10_gram291_run0 : Option (Grid 11) := box36653_10_gram291_run0Rows.map Grid.ofRows
private theorem box36653_10_gram291_run0_eq : (box36653_10_gram289_right.bind (run row36653Orientation.signs 8 0x542054104210428640866052405165316431543143806520612053a840856184a3546483605240515431658053804380318082508150)) = box36653_10_gram291_run0 := by decide +kernel

private def box36653_10_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram291_run0.bind (run row36653Orientation.signs 8 0x542054104210428640866052405165316431543143806520612053a840856184a35464836052))).map Grid.toRows)
private def box36653_10_gram291_run8 : Option (Grid 11) := box36653_10_gram291_run8Rows.map Grid.ofRows
private theorem box36653_10_gram291_run8_eq : (box36653_10_gram291_run0.bind (run row36653Orientation.signs 8 0x542054104210428640866052405165316431543143806520612053a840856184a35464836052)) = box36653_10_gram291_run8 := by decide +kernel

private def box36653_10_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram291_run8.bind (run row36653Orientation.signs 8 0x54205410421042864086605240516531643154314380))).map Grid.toRows)
private def box36653_10_gram291_run16 : Option (Grid 11) := box36653_10_gram291_run16Rows.map Grid.ofRows
private theorem box36653_10_gram291_run16_eq : (box36653_10_gram291_run8.bind (run row36653Orientation.signs 8 0x54205410421042864086605240516531643154314380)) = box36653_10_gram291_run16 := by decide +kernel

private def box36653_10_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram291_run16.bind (run row36653Orientation.signs 3 0x542054104210))).map Grid.toRows)
private def box36653_10_gram291_run24 : Option (Grid 11) := box36653_10_gram291_run24Rows.map Grid.ofRows
private theorem box36653_10_gram291_run24_eq : (box36653_10_gram291_run16.bind (run row36653Orientation.signs 3 0x542054104210)) = box36653_10_gram291_run24 := by decide +kernel

private theorem box36653_10_gram291_run : box36653_10_gram289_right.bind (run row36653Orientation.signs 27 0x542054104210428640866052405165316431543143806520612053a840856184a3546483605240515431658053804380318082508150) = box36653_10_gram291_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x542054104210428640866052405165316431543143806520612053a840856184a3546483605240515431658053804380318082508150 box36653_10_gram291_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x542054104210428640866052405165316431543143806520612053a840856184a35464836052 box36653_10_gram291_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x54205410421042864086605240516531643154314380 box36653_10_gram291_run16_eq (box36653_10_gram291_run24_eq)))

def box36653_10_gram291 : Tree 11 := .close 27 0x542054104210428640866052405165316431543143806520612053a840856184a3546483605240515431658053804380318082508150
private theorem box36653_10_gram291_checked : box36653_10_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram289_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram291_run (by decide +kernel)

def box36653_10_gram289 : Tree 11 := .split 15 0xa38453206120312060324051548043803210425140515480318081502150 0 8 (86218335450390) box36653_10_gram290 box36653_10_gram291
private theorem box36653_10_gram289_checked : box36653_10_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram288_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram289_run box36653_10_gram289_left_eq box36653_10_gram289_right_eq box36653_10_gram290_checked box36653_10_gram291_checked

private def box36653_10_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram288_right.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051548043803260652053203210a085408560524051658054803180815021506520))).map Grid.toRows)
private def box36653_10_gram292_run0 : Option (Grid 11) := box36653_10_gram292_run0Rows.map Grid.ofRows
private theorem box36653_10_gram292_run0_eq : (box36653_10_gram288_right.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051548043803260652053203210a085408560524051658054803180815021506520)) = box36653_10_gram292_run0 := by decide +kernel

private def box36653_10_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram292_run0.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051548043803260652053203210a0854085))).map Grid.toRows)
private def box36653_10_gram292_run8 : Option (Grid 11) := box36653_10_gram292_run8Rows.map Grid.ofRows
private theorem box36653_10_gram292_run8_eq : (box36653_10_gram292_run0.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051548043803260652053203210a0854085)) = box36653_10_gram292_run8 := by decide +kernel

private def box36653_10_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram292_run8.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051))).map Grid.toRows)
private def box36653_10_gram292_run16 : Option (Grid 11) := box36653_10_gram292_run16Rows.map Grid.ofRows
private theorem box36653_10_gram292_run16_eq : (box36653_10_gram292_run8.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051)) = box36653_10_gram292_run16 := by decide +kernel

private def box36653_10_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram292_run16.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a38460524051))).map Grid.toRows)
private def box36653_10_gram292_run24 : Option (Grid 11) := box36653_10_gram292_run24Rows.map Grid.ofRows
private theorem box36653_10_gram292_run24_eq : (box36653_10_gram292_run16.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a38460524051)) = box36653_10_gram292_run24 := by decide +kernel

private def box36653_10_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram292_run24.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a3546052))).map Grid.toRows)
private def box36653_10_gram292_run32 : Option (Grid 11) := box36653_10_gram292_run32Rows.map Grid.ofRows
private theorem box36653_10_gram292_run32_eq : (box36653_10_gram292_run24.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a3546052)) = box36653_10_gram292_run32 := by decide +kernel

private def box36653_10_gram292_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram292_run32.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a35460526132))).map Grid.toRows)
private def box36653_10_gram292_run40 : Option (Grid 11) := box36653_10_gram292_run40Rows.map Grid.ofRows
private theorem box36653_10_gram292_run40_eq : (box36653_10_gram292_run32.bind (run row36653Orientation.signs 8 0x53a8a6856184a3546052548043806520312053a8a35460526132)) = box36653_10_gram292_run40 := by decide +kernel

private def box36653_10_gram292_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram292_run40.bind (run row36653Orientation.signs 5 0x53a8a6856184a3546052))).map Grid.toRows)
private def box36653_10_gram292_run48 : Option (Grid 11) := box36653_10_gram292_run48Rows.map Grid.ofRows
private theorem box36653_10_gram292_run48_eq : (box36653_10_gram292_run40.bind (run row36653Orientation.signs 5 0x53a8a6856184a3546052)) = box36653_10_gram292_run48 := by decide +kernel

private theorem box36653_10_gram292_run : box36653_10_gram288_right.bind (run row36653Orientation.signs 53 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051548043803260652053203210a085408560524051658054803180815021506520) = box36653_10_gram292_run48 :=
  run_from_eq row36653Orientation.signs 8 45 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051548043803260652053203210a085408560524051658054803180815021506520 box36653_10_gram292_run0_eq (run_from_eq row36653Orientation.signs 8 37 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051548043803260652053203210a0854085 box36653_10_gram292_run8_eq (run_from_eq row36653Orientation.signs 8 29 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051 box36653_10_gram292_run16_eq (run_from_eq row36653Orientation.signs 8 21 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a38460524051 box36653_10_gram292_run24_eq (run_from_eq row36653Orientation.signs 8 13 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a3546052 box36653_10_gram292_run32_eq (run_from_eq row36653Orientation.signs 8 5 0x53a8a6856184a3546052548043806520312053a8a35460526132 box36653_10_gram292_run40_eq (box36653_10_gram292_run48_eq))))))

private def box36653_10_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram292_run48 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram292_left : Option (Grid 11) := box36653_10_gram292_leftRows.map Grid.ofRows
private theorem box36653_10_gram292_left_eq : splitChild? row36653Orientation.signs box36653_10_gram292_run48 0 0 0 8 (86218335450390) false = box36653_10_gram292_left := by decide +kernel

private def box36653_10_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram292_run48 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram292_right : Option (Grid 11) := box36653_10_gram292_rightRows.map Grid.ofRows
private theorem box36653_10_gram292_right_eq : splitChild? row36653Orientation.signs box36653_10_gram292_run48 0 0 0 8 (86218335450390) true = box36653_10_gram292_right := by decide +kernel

private def box36653_10_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram292_left.bind (run row36653Orientation.signs 8 0x50414086406360526431432165a842866184a6436431438031808250815082304210))).map Grid.toRows)
private def box36653_10_gram293_run0 : Option (Grid 11) := box36653_10_gram293_run0Rows.map Grid.ofRows
private theorem box36653_10_gram293_run0_eq : (box36653_10_gram292_left.bind (run row36653Orientation.signs 8 0x50414086406360526431432165a842866184a6436431438031808250815082304210)) = box36653_10_gram293_run0 := by decide +kernel

private def box36653_10_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram293_run0.bind (run row36653Orientation.signs 8 0x50414086406360526431432165a842866184))).map Grid.toRows)
private def box36653_10_gram293_run8 : Option (Grid 11) := box36653_10_gram293_run8Rows.map Grid.ofRows
private theorem box36653_10_gram293_run8_eq : (box36653_10_gram293_run0.bind (run row36653Orientation.signs 8 0x50414086406360526431432165a842866184)) = box36653_10_gram293_run8 := by decide +kernel

private def box36653_10_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram293_run8.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_10_gram293_run16 : Option (Grid 11) := box36653_10_gram293_run16Rows.map Grid.ofRows
private theorem box36653_10_gram293_run16_eq : (box36653_10_gram293_run8.bind (run row36653Orientation.signs 1 0x5041)) = box36653_10_gram293_run16 := by decide +kernel

private theorem box36653_10_gram293_run : box36653_10_gram292_left.bind (run row36653Orientation.signs 17 0x50414086406360526431432165a842866184a6436431438031808250815082304210) = box36653_10_gram293_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x50414086406360526431432165a842866184a6436431438031808250815082304210 box36653_10_gram293_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x50414086406360526431432165a842866184 box36653_10_gram293_run8_eq (box36653_10_gram293_run16_eq))

def box36653_10_gram293 : Tree 11 := .close 17 0x50414086406360526431432165a842866184a6436431438031808250815082304210
private theorem box36653_10_gram293_checked : box36653_10_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram292_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram293_run (by decide +kernel)

private def box36653_10_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram292_right.bind (run row36653Orientation.signs 8 0x6043605240516341504143803180814065206120541065a84086408560a46184a054a083a643605240516431543165804380318081506520))).map Grid.toRows)
private def box36653_10_gram294_run0 : Option (Grid 11) := box36653_10_gram294_run0Rows.map Grid.ofRows
private theorem box36653_10_gram294_run0_eq : (box36653_10_gram292_right.bind (run row36653Orientation.signs 8 0x6043605240516341504143803180814065206120541065a84086408560a46184a054a083a643605240516431543165804380318081506520)) = box36653_10_gram294_run0 := by decide +kernel

private def box36653_10_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram294_run0.bind (run row36653Orientation.signs 8 0x6043605240516341504143803180814065206120541065a84086408560a46184a054a083a6436052))).map Grid.toRows)
private def box36653_10_gram294_run8 : Option (Grid 11) := box36653_10_gram294_run8Rows.map Grid.ofRows
private theorem box36653_10_gram294_run8_eq : (box36653_10_gram294_run0.bind (run row36653Orientation.signs 8 0x6043605240516341504143803180814065206120541065a84086408560a46184a054a083a6436052)) = box36653_10_gram294_run8 := by decide +kernel

private def box36653_10_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram294_run8.bind (run row36653Orientation.signs 8 0x6043605240516341504143803180814065206120541065a8))).map Grid.toRows)
private def box36653_10_gram294_run16 : Option (Grid 11) := box36653_10_gram294_run16Rows.map Grid.ofRows
private theorem box36653_10_gram294_run16_eq : (box36653_10_gram294_run8.bind (run row36653Orientation.signs 8 0x6043605240516341504143803180814065206120541065a8)) = box36653_10_gram294_run16 := by decide +kernel

private def box36653_10_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram294_run16.bind (run row36653Orientation.signs 4 0x6043605240516341))).map Grid.toRows)
private def box36653_10_gram294_run24 : Option (Grid 11) := box36653_10_gram294_run24Rows.map Grid.ofRows
private theorem box36653_10_gram294_run24_eq : (box36653_10_gram294_run16.bind (run row36653Orientation.signs 4 0x6043605240516341)) = box36653_10_gram294_run24 := by decide +kernel

private theorem box36653_10_gram294_run : box36653_10_gram292_right.bind (run row36653Orientation.signs 28 0x6043605240516341504143803180814065206120541065a84086408560a46184a054a083a643605240516431543165804380318081506520) = box36653_10_gram294_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6043605240516341504143803180814065206120541065a84086408560a46184a054a083a643605240516431543165804380318081506520 box36653_10_gram294_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6043605240516341504143803180814065206120541065a84086408560a46184a054a083a6436052 box36653_10_gram294_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x6043605240516341504143803180814065206120541065a8 box36653_10_gram294_run16_eq (box36653_10_gram294_run24_eq)))

def box36653_10_gram294 : Tree 11 := .close 28 0x6043605240516341504143803180814065206120541065a84086408560a46184a054a083a643605240516431543165804380318081506520
private theorem box36653_10_gram294_checked : box36653_10_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram292_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram294_run (by decide +kernel)

def box36653_10_gram292 : Tree 11 := .split 53 0x53a8a6856184a3546052548043806520312053a8a354605261324051548043806520532053a8a354605240515480438032606520a3846052405154804380652053206120645360524051548043803260652053203210a085408560524051658054803180815021506520 0 8 (86218335450390) box36653_10_gram293 box36653_10_gram294
private theorem box36653_10_gram292_checked : box36653_10_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram288_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram292_run box36653_10_gram292_left_eq box36653_10_gram292_right_eq box36653_10_gram293_checked box36653_10_gram294_checked

def box36653_10_gram288 : Tree 11 := .split 0 0x0 0 5 (186420925855643) box36653_10_gram289 box36653_10_gram292
private theorem box36653_10_gram288_checked : box36653_10_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram286_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram288_run box36653_10_gram288_left_eq box36653_10_gram288_right_eq box36653_10_gram289_checked box36653_10_gram292_checked

def box36653_10_gram286 : Tree 11 := .split 1 0x4051 5 8 (-123794306852361) box36653_10_gram287 box36653_10_gram288
private theorem box36653_10_gram286_checked : box36653_10_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram266_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram286_run box36653_10_gram286_left_eq box36653_10_gram286_right_eq box36653_10_gram287_checked box36653_10_gram288_checked

def box36653_10_gram266 : Tree 11 := .split 0 0x0 0 8 (73693011649733) box36653_10_gram267 box36653_10_gram286
private theorem box36653_10_gram266_checked : box36653_10_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram242_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram266_run box36653_10_gram266_left_eq box36653_10_gram266_right_eq box36653_10_gram267_checked box36653_10_gram286_checked

def box36653_10_gram242 : Tree 11 := .split 0 0x0 0 5 (173895602054986) box36653_10_gram243 box36653_10_gram266
private theorem box36653_10_gram242_checked : box36653_10_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram236_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram242_run box36653_10_gram242_left_eq box36653_10_gram242_right_eq box36653_10_gram243_checked box36653_10_gram266_checked

def box36653_10_gram236 : Tree 11 := .split 0 0x0 5 8 (-148844954453674) box36653_10_gram237 box36653_10_gram242
theorem box36653_10_gram236_checked : box36653_10_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram206_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram236_run box36653_10_gram236_left_eq box36653_10_gram236_right_eq box36653_10_gram237_checked box36653_10_gram242_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
