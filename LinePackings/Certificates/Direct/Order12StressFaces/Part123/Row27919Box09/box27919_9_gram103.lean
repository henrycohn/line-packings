module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram87_right.bind (run row27919Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27919_9_gram103_run0 : Option (Grid 12) := box27919_9_gram103_run0Rows.map Grid.ofRows
private theorem box27919_9_gram103_run0_eq : (box27919_9_gram87_right.bind (run row27919Orientation.signs 2 0x85415471)) = box27919_9_gram103_run0 := by decide +kernel

private theorem box27919_9_gram103_run : box27919_9_gram87_right.bind (run row27919Orientation.signs 2 0x85415471) = box27919_9_gram103_run0 :=
  box27919_9_gram103_run0_eq

private def box27919_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram103_run0 0 0 3 7 (80868917907515) false).map Grid.toRows)
private def box27919_9_gram103_left : Option (Grid 12) := box27919_9_gram103_leftRows.map Grid.ofRows
private theorem box27919_9_gram103_left_eq : splitChild? row27919Orientation.signs box27919_9_gram103_run0 0 0 3 7 (80868917907515) false = box27919_9_gram103_left := by decide +kernel

private def box27919_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram103_run0 0 0 3 7 (80868917907515) true).map Grid.toRows)
private def box27919_9_gram103_right : Option (Grid 12) := box27919_9_gram103_rightRows.map Grid.ofRows
private theorem box27919_9_gram103_right_eq : splitChild? row27919Orientation.signs box27919_9_gram103_run0 0 0 3 7 (80868917907515) true = box27919_9_gram103_right := by decide +kernel

private def box27919_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram103_left.bind (run row27919Orientation.signs 8 0x97839875437597838573985397535371))).map Grid.toRows)
private def box27919_9_gram104_run0 : Option (Grid 12) := box27919_9_gram104_run0Rows.map Grid.ofRows
private theorem box27919_9_gram104_run0_eq : (box27919_9_gram103_left.bind (run row27919Orientation.signs 8 0x97839875437597838573985397535371)) = box27919_9_gram104_run0 := by decide +kernel

private theorem box27919_9_gram104_run : box27919_9_gram103_left.bind (run row27919Orientation.signs 8 0x97839875437597838573985397535371) = box27919_9_gram104_run0 :=
  box27919_9_gram104_run0_eq

private def box27919_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram104_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27919_9_gram104_left : Option (Grid 12) := box27919_9_gram104_leftRows.map Grid.ofRows
private theorem box27919_9_gram104_left_eq : splitChild? row27919Orientation.signs box27919_9_gram104_run0 0 0 1 7 (-80539250930689) false = box27919_9_gram104_left := by decide +kernel

private def box27919_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram104_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27919_9_gram104_right : Option (Grid 12) := box27919_9_gram104_rightRows.map Grid.ofRows
private theorem box27919_9_gram104_right_eq : splitChild? row27919Orientation.signs box27919_9_gram104_run0 0 0 1 7 (-80539250930689) true = box27919_9_gram104_right := by decide +kernel

private def box27919_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram104_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_9_gram105_run0 : Option (Grid 12) := box27919_9_gram105_run0Rows.map Grid.ofRows
private theorem box27919_9_gram105_run0_eq : (box27919_9_gram104_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_9_gram105_run0 := by decide +kernel

private theorem box27919_9_gram105_run : box27919_9_gram104_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_9_gram105_run0 :=
  box27919_9_gram105_run0_eq

private def box27919_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram105_run0 0 0 3 7 (75113766802955) false).map Grid.toRows)
private def box27919_9_gram105_left : Option (Grid 12) := box27919_9_gram105_leftRows.map Grid.ofRows
private theorem box27919_9_gram105_left_eq : splitChild? row27919Orientation.signs box27919_9_gram105_run0 0 0 3 7 (75113766802955) false = box27919_9_gram105_left := by decide +kernel

private def box27919_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram105_run0 0 0 3 7 (75113766802955) true).map Grid.toRows)
private def box27919_9_gram105_right : Option (Grid 12) := box27919_9_gram105_rightRows.map Grid.ofRows
private theorem box27919_9_gram105_right_eq : splitChild? row27919Orientation.signs box27919_9_gram105_run0 0 0 3 7 (75113766802955) true = box27919_9_gram105_right := by decide +kernel

private def box27919_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram105_left.bind (run row27919Orientation.signs 5 0x82733270978398737031))).map Grid.toRows)
private def box27919_9_gram106_run0 : Option (Grid 12) := box27919_9_gram106_run0Rows.map Grid.ofRows
private theorem box27919_9_gram106_run0_eq : (box27919_9_gram105_left.bind (run row27919Orientation.signs 5 0x82733270978398737031)) = box27919_9_gram106_run0 := by decide +kernel

private theorem box27919_9_gram106_run : box27919_9_gram105_left.bind (run row27919Orientation.signs 5 0x82733270978398737031) = box27919_9_gram106_run0 :=
  box27919_9_gram106_run0_eq

private def box27919_9_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram106_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27919_9_gram106_left : Option (Grid 12) := box27919_9_gram106_leftRows.map Grid.ofRows
private theorem box27919_9_gram106_left_eq : splitChild? row27919Orientation.signs box27919_9_gram106_run0 0 0 1 7 (-86261435337567) false = box27919_9_gram106_left := by decide +kernel

private def box27919_9_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram106_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27919_9_gram106_right : Option (Grid 12) := box27919_9_gram106_rightRows.map Grid.ofRows
private theorem box27919_9_gram106_right_eq : splitChild? row27919Orientation.signs box27919_9_gram106_run0 0 0 1 7 (-86261435337567) true = box27919_9_gram106_right := by decide +kernel

private def box27919_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram106_left.bind (run row27919Orientation.signs 29 0x217552a4a274a754a793a593a753a543a3524271a395a5745273a7915341423121803270a1949173807397539453547153714371827132717031))).map Grid.toRows)
private def box27919_9_gram107_run0 : Option (Grid 12) := box27919_9_gram107_run0Rows.map Grid.ofRows
private theorem box27919_9_gram107_run0_eq : (box27919_9_gram106_left.bind (run row27919Orientation.signs 29 0x217552a4a274a754a793a593a753a543a3524271a395a5745273a7915341423121803270a1949173807397539453547153714371827132717031)) = box27919_9_gram107_run0 := by decide +kernel

private theorem box27919_9_gram107_run : box27919_9_gram106_left.bind (run row27919Orientation.signs 29 0x217552a4a274a754a793a593a753a543a3524271a395a5745273a7915341423121803270a1949173807397539453547153714371827132717031) = box27919_9_gram107_run0 :=
  box27919_9_gram107_run0_eq

def box27919_9_gram107 : Tree 12 := .close 29 0x217552a4a274a754a793a593a753a543a3524271a395a5745273a7915341423121803270a1949173807397539453547153714371827132717031
private theorem box27919_9_gram107_checked : box27919_9_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram106_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram107_run (by decide +kernel)

private def box27919_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram106_right.bind (run row27919Orientation.signs 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram108_run0 : Option (Grid 12) := box27919_9_gram108_run0Rows.map Grid.ofRows
private theorem box27919_9_gram108_run0_eq : (box27919_9_gram106_right.bind (run row27919Orientation.signs 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031)) = box27919_9_gram108_run0 := by decide +kernel

private theorem box27919_9_gram108_run : box27919_9_gram106_right.bind (run row27919Orientation.signs 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031) = box27919_9_gram108_run0 :=
  box27919_9_gram108_run0_eq

def box27919_9_gram108 : Tree 12 := .close 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031
private theorem box27919_9_gram108_checked : box27919_9_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram106_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram108_run (by decide +kernel)

def box27919_9_gram106 : Tree 12 := .split 5 0x82733270978398737031 1 7 (-86261435337567) box27919_9_gram107 box27919_9_gram108
private theorem box27919_9_gram106_checked : box27919_9_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram105_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram106_run box27919_9_gram106_left_eq box27919_9_gram106_right_eq box27919_9_gram107_checked box27919_9_gram108_checked

private def box27919_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram105_right.bind (run row27919Orientation.signs 2 0x97839873))).map Grid.toRows)
private def box27919_9_gram109_run0 : Option (Grid 12) := box27919_9_gram109_run0Rows.map Grid.ofRows
private theorem box27919_9_gram109_run0_eq : (box27919_9_gram105_right.bind (run row27919Orientation.signs 2 0x97839873)) = box27919_9_gram109_run0 := by decide +kernel

private theorem box27919_9_gram109_run : box27919_9_gram105_right.bind (run row27919Orientation.signs 2 0x97839873) = box27919_9_gram109_run0 :=
  box27919_9_gram109_run0_eq

private def box27919_9_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram109_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27919_9_gram109_left : Option (Grid 12) := box27919_9_gram109_leftRows.map Grid.ofRows
private theorem box27919_9_gram109_left_eq : splitChild? row27919Orientation.signs box27919_9_gram109_run0 0 0 1 7 (-86261435337567) false = box27919_9_gram109_left := by decide +kernel

private def box27919_9_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram109_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27919_9_gram109_right : Option (Grid 12) := box27919_9_gram109_rightRows.map Grid.ofRows
private theorem box27919_9_gram109_right_eq : splitChild? row27919Orientation.signs box27919_9_gram109_run0 0 0 1 7 (-86261435337567) true = box27919_9_gram109_right := by decide +kernel

private def box27919_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram109_left.bind (run row27919Orientation.signs 25 0x52a9a295a5939253a543a3525287a395a394a574857382739453a791827153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram110_run0 : Option (Grid 12) := box27919_9_gram110_run0Rows.map Grid.ofRows
private theorem box27919_9_gram110_run0_eq : (box27919_9_gram109_left.bind (run row27919Orientation.signs 25 0x52a9a295a5939253a543a3525287a395a394a574857382739453a791827153413270a1949173975394535471537143717031)) = box27919_9_gram110_run0 := by decide +kernel

private theorem box27919_9_gram110_run : box27919_9_gram109_left.bind (run row27919Orientation.signs 25 0x52a9a295a5939253a543a3525287a395a394a574857382739453a791827153413270a1949173975394535471537143717031) = box27919_9_gram110_run0 :=
  box27919_9_gram110_run0_eq

def box27919_9_gram110 : Tree 12 := .close 25 0x52a9a295a5939253a543a3525287a395a394a574857382739453a791827153413270a1949173975394535471537143717031
private theorem box27919_9_gram110_checked : box27919_9_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram109_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram110_run (by decide +kernel)

private def box27919_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram109_right.bind (run row27919Orientation.signs 18 0x32a5a395a593a543a352a395a5745273a7913270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram111_run0 : Option (Grid 12) := box27919_9_gram111_run0Rows.map Grid.ofRows
private theorem box27919_9_gram111_run0_eq : (box27919_9_gram109_right.bind (run row27919Orientation.signs 18 0x32a5a395a593a543a352a395a5745273a7913270a1949173975394535471537143717031)) = box27919_9_gram111_run0 := by decide +kernel

private theorem box27919_9_gram111_run : box27919_9_gram109_right.bind (run row27919Orientation.signs 18 0x32a5a395a593a543a352a395a5745273a7913270a1949173975394535471537143717031) = box27919_9_gram111_run0 :=
  box27919_9_gram111_run0_eq

def box27919_9_gram111 : Tree 12 := .close 18 0x32a5a395a593a543a352a395a5745273a7913270a1949173975394535471537143717031
private theorem box27919_9_gram111_checked : box27919_9_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram109_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram111_run (by decide +kernel)

def box27919_9_gram109 : Tree 12 := .split 2 0x97839873 1 7 (-86261435337567) box27919_9_gram110 box27919_9_gram111
private theorem box27919_9_gram109_checked : box27919_9_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram105_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram109_run box27919_9_gram109_left_eq box27919_9_gram109_right_eq box27919_9_gram110_checked box27919_9_gram111_checked

def box27919_9_gram105 : Tree 12 := .split 1 0x3271 3 7 (75113766802955) box27919_9_gram106 box27919_9_gram109
private theorem box27919_9_gram105_checked : box27919_9_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram104_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram105_run box27919_9_gram105_left_eq box27919_9_gram105_right_eq box27919_9_gram106_checked box27919_9_gram109_checked

private def box27919_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram104_right.bind (run row27919Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27919_9_gram112_run0 : Option (Grid 12) := box27919_9_gram112_run0Rows.map Grid.ofRows
private theorem box27919_9_gram112_run0_eq : (box27919_9_gram104_right.bind (run row27919Orientation.signs 1 0x7031)) = box27919_9_gram112_run0 := by decide +kernel

private theorem box27919_9_gram112_run : box27919_9_gram104_right.bind (run row27919Orientation.signs 1 0x7031) = box27919_9_gram112_run0 :=
  box27919_9_gram112_run0_eq

private def box27919_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram112_run0 0 0 3 7 (75113766802955) false).map Grid.toRows)
private def box27919_9_gram112_left : Option (Grid 12) := box27919_9_gram112_leftRows.map Grid.ofRows
private theorem box27919_9_gram112_left_eq : splitChild? row27919Orientation.signs box27919_9_gram112_run0 0 0 3 7 (75113766802955) false = box27919_9_gram112_left := by decide +kernel

private def box27919_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram112_run0 0 0 3 7 (75113766802955) true).map Grid.toRows)
private def box27919_9_gram112_right : Option (Grid 12) := box27919_9_gram112_rightRows.map Grid.ofRows
private theorem box27919_9_gram112_right_eq : splitChild? row27919Orientation.signs box27919_9_gram112_run0 0 0 3 7 (75113766802955) true = box27919_9_gram112_right := by decide +kernel

private def box27919_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram112_left.bind (run row27919Orientation.signs 4 0x9783987382733270))).map Grid.toRows)
private def box27919_9_gram113_run0 : Option (Grid 12) := box27919_9_gram113_run0Rows.map Grid.ofRows
private theorem box27919_9_gram113_run0_eq : (box27919_9_gram112_left.bind (run row27919Orientation.signs 4 0x9783987382733270)) = box27919_9_gram113_run0 := by decide +kernel

private theorem box27919_9_gram113_run : box27919_9_gram112_left.bind (run row27919Orientation.signs 4 0x9783987382733270) = box27919_9_gram113_run0 :=
  box27919_9_gram113_run0_eq

private def box27919_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram113_run0 0 0 1 7 (-74817066523812) false).map Grid.toRows)
private def box27919_9_gram113_left : Option (Grid 12) := box27919_9_gram113_leftRows.map Grid.ofRows
private theorem box27919_9_gram113_left_eq : splitChild? row27919Orientation.signs box27919_9_gram113_run0 0 0 1 7 (-74817066523812) false = box27919_9_gram113_left := by decide +kernel

private def box27919_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram113_run0 0 0 1 7 (-74817066523812) true).map Grid.toRows)
private def box27919_9_gram113_right : Option (Grid 12) := box27919_9_gram113_rightRows.map Grid.ofRows
private theorem box27919_9_gram113_right_eq : splitChild? row27919Orientation.signs box27919_9_gram113_run0 0 0 1 7 (-74817066523812) true = box27919_9_gram113_right := by decide +kernel

private def box27919_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram113_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a295a574a154a793a593a1939253a352a391a295a574a274a174527321739253a791423121803270a1945273917380739753945354715371437132717031))).map Grid.toRows)
private def box27919_9_gram114_run0 : Option (Grid 12) := box27919_9_gram114_run0Rows.map Grid.ofRows
private theorem box27919_9_gram114_run0_eq : (box27919_9_gram113_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a295a574a154a793a593a1939253a352a391a295a574a274a174527321739253a791423121803270a1945273917380739753945354715371437132717031)) = box27919_9_gram114_run0 := by decide +kernel

private def box27919_9_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram114_run0.bind (run row27919Orientation.signs 4 0x321021a992a532a5))).map Grid.toRows)
private def box27919_9_gram114_run32 : Option (Grid 12) := box27919_9_gram114_run32Rows.map Grid.ofRows
private theorem box27919_9_gram114_run32_eq : (box27919_9_gram114_run0.bind (run row27919Orientation.signs 4 0x321021a992a532a5)) = box27919_9_gram114_run32 := by decide +kernel

private theorem box27919_9_gram114_run : box27919_9_gram113_left.bind (run row27919Orientation.signs 36 0x321021a992a532a5a395a295a574a154a793a593a1939253a352a391a295a574a274a174527321739253a791423121803270a1945273917380739753945354715371437132717031) = box27919_9_gram114_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x321021a992a532a5a395a295a574a154a793a593a1939253a352a391a295a574a274a174527321739253a791423121803270a1945273917380739753945354715371437132717031 box27919_9_gram114_run0_eq (box27919_9_gram114_run32_eq)

def box27919_9_gram114 : Tree 12 := .close 36 0x321021a992a532a5a395a295a574a154a793a593a1939253a352a391a295a574a274a174527321739253a791423121803270a1945273917380739753945354715371437132717031
private theorem box27919_9_gram114_checked : box27919_9_gram114.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram113_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram114_run (by decide +kernel)

private def box27919_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram113_right.bind (run row27919Orientation.signs 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram115_run0 : Option (Grid 12) := box27919_9_gram115_run0Rows.map Grid.ofRows
private theorem box27919_9_gram115_run0_eq : (box27919_9_gram113_right.bind (run row27919Orientation.signs 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031)) = box27919_9_gram115_run0 := by decide +kernel

private theorem box27919_9_gram115_run : box27919_9_gram113_right.bind (run row27919Orientation.signs 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031) = box27919_9_gram115_run0 :=
  box27919_9_gram115_run0_eq

def box27919_9_gram115 : Tree 12 := .close 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031
private theorem box27919_9_gram115_checked : box27919_9_gram115.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram113_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram115_run (by decide +kernel)

def box27919_9_gram113 : Tree 12 := .split 4 0x9783987382733270 1 7 (-74817066523812) box27919_9_gram114 box27919_9_gram115
private theorem box27919_9_gram113_checked : box27919_9_gram113.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram112_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram113_run box27919_9_gram113_left_eq box27919_9_gram113_right_eq box27919_9_gram114_checked box27919_9_gram115_checked

private def box27919_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram112_right.bind (run row27919Orientation.signs 6 0x423197839873217343713270))).map Grid.toRows)
private def box27919_9_gram116_run0 : Option (Grid 12) := box27919_9_gram116_run0Rows.map Grid.ofRows
private theorem box27919_9_gram116_run0_eq : (box27919_9_gram112_right.bind (run row27919Orientation.signs 6 0x423197839873217343713270)) = box27919_9_gram116_run0 := by decide +kernel

private theorem box27919_9_gram116_run : box27919_9_gram112_right.bind (run row27919Orientation.signs 6 0x423197839873217343713270) = box27919_9_gram116_run0 :=
  box27919_9_gram116_run0_eq

private def box27919_9_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram116_run0 0 0 1 7 (-74817066523812) false).map Grid.toRows)
private def box27919_9_gram116_left : Option (Grid 12) := box27919_9_gram116_leftRows.map Grid.ofRows
private theorem box27919_9_gram116_left_eq : splitChild? row27919Orientation.signs box27919_9_gram116_run0 0 0 1 7 (-74817066523812) false = box27919_9_gram116_left := by decide +kernel

private def box27919_9_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram116_run0 0 0 1 7 (-74817066523812) true).map Grid.toRows)
private def box27919_9_gram116_right : Option (Grid 12) := box27919_9_gram116_rightRows.map Grid.ofRows
private theorem box27919_9_gram116_right_eq : splitChild? row27919Orientation.signs box27919_9_gram116_run0 0 0 1 7 (-74817066523812) true = box27919_9_gram116_right := by decide +kernel

private def box27919_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram116_left.bind (run row27919Orientation.signs 23 0x32a5a395a574a793a593a753a253a543a352a395a574a274a7913270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram117_run0 : Option (Grid 12) := box27919_9_gram117_run0Rows.map Grid.ofRows
private theorem box27919_9_gram117_run0_eq : (box27919_9_gram116_left.bind (run row27919Orientation.signs 23 0x32a5a395a574a793a593a753a253a543a352a395a574a274a7913270a19452739173975394535471537143717031)) = box27919_9_gram117_run0 := by decide +kernel

private theorem box27919_9_gram117_run : box27919_9_gram116_left.bind (run row27919Orientation.signs 23 0x32a5a395a574a793a593a753a253a543a352a395a574a274a7913270a19452739173975394535471537143717031) = box27919_9_gram117_run0 :=
  box27919_9_gram117_run0_eq

def box27919_9_gram117 : Tree 12 := .close 23 0x32a5a395a574a793a593a753a253a543a352a395a574a274a7913270a19452739173975394535471537143717031
private theorem box27919_9_gram117_checked : box27919_9_gram117.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram116_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram117_run (by decide +kernel)

private def box27919_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram116_right.bind (run row27919Orientation.signs 21 0xa354a593a352a395a295a574a27452739253a79153413270a19491739753945354715371437142717031))).map Grid.toRows)
private def box27919_9_gram118_run0 : Option (Grid 12) := box27919_9_gram118_run0Rows.map Grid.ofRows
private theorem box27919_9_gram118_run0_eq : (box27919_9_gram116_right.bind (run row27919Orientation.signs 21 0xa354a593a352a395a295a574a27452739253a79153413270a19491739753945354715371437142717031)) = box27919_9_gram118_run0 := by decide +kernel

private theorem box27919_9_gram118_run : box27919_9_gram116_right.bind (run row27919Orientation.signs 21 0xa354a593a352a395a295a574a27452739253a79153413270a19491739753945354715371437142717031) = box27919_9_gram118_run0 :=
  box27919_9_gram118_run0_eq

def box27919_9_gram118 : Tree 12 := .close 21 0xa354a593a352a395a295a574a27452739253a79153413270a19491739753945354715371437142717031
private theorem box27919_9_gram118_checked : box27919_9_gram118.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram116_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram118_run (by decide +kernel)

def box27919_9_gram116 : Tree 12 := .split 6 0x423197839873217343713270 1 7 (-74817066523812) box27919_9_gram117 box27919_9_gram118
private theorem box27919_9_gram116_checked : box27919_9_gram116.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram112_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram116_run box27919_9_gram116_left_eq box27919_9_gram116_right_eq box27919_9_gram117_checked box27919_9_gram118_checked

def box27919_9_gram112 : Tree 12 := .split 1 0x7031 3 7 (75113766802955) box27919_9_gram113 box27919_9_gram116
private theorem box27919_9_gram112_checked : box27919_9_gram112.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram104_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram112_run box27919_9_gram112_left_eq box27919_9_gram112_right_eq box27919_9_gram113_checked box27919_9_gram116_checked

def box27919_9_gram104 : Tree 12 := .split 8 0x97839875437597838573985397535371 1 7 (-80539250930689) box27919_9_gram105 box27919_9_gram112
private theorem box27919_9_gram104_checked : box27919_9_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram103_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram104_run box27919_9_gram104_left_eq box27919_9_gram104_right_eq box27919_9_gram105_checked box27919_9_gram112_checked

private def box27919_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram103_right.bind (run row27919Orientation.signs 8 0x98754375978385732173975353713271))).map Grid.toRows)
private def box27919_9_gram119_run0 : Option (Grid 12) := box27919_9_gram119_run0Rows.map Grid.ofRows
private theorem box27919_9_gram119_run0_eq : (box27919_9_gram103_right.bind (run row27919Orientation.signs 8 0x98754375978385732173975353713271)) = box27919_9_gram119_run0 := by decide +kernel

private theorem box27919_9_gram119_run : box27919_9_gram103_right.bind (run row27919Orientation.signs 8 0x98754375978385732173975353713271) = box27919_9_gram119_run0 :=
  box27919_9_gram119_run0_eq

private def box27919_9_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram119_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27919_9_gram119_left : Option (Grid 12) := box27919_9_gram119_leftRows.map Grid.ofRows
private theorem box27919_9_gram119_left_eq : splitChild? row27919Orientation.signs box27919_9_gram119_run0 0 0 1 7 (-80539250930689) false = box27919_9_gram119_left := by decide +kernel

private def box27919_9_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram119_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27919_9_gram119_right : Option (Grid 12) := box27919_9_gram119_rightRows.map Grid.ofRows
private theorem box27919_9_gram119_right_eq : splitChild? row27919Orientation.signs box27919_9_gram119_run0 0 0 1 7 (-80539250930689) true = box27919_9_gram119_right := by decide +kernel

private def box27919_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram119_left.bind (run row27919Orientation.signs 6 0x425354715371437182713210))).map Grid.toRows)
private def box27919_9_gram120_run0 : Option (Grid 12) := box27919_9_gram120_run0Rows.map Grid.ofRows
private theorem box27919_9_gram120_run0_eq : (box27919_9_gram119_left.bind (run row27919Orientation.signs 6 0x425354715371437182713210)) = box27919_9_gram120_run0 := by decide +kernel

private theorem box27919_9_gram120_run : box27919_9_gram119_left.bind (run row27919Orientation.signs 6 0x425354715371437182713210) = box27919_9_gram120_run0 :=
  box27919_9_gram120_run0_eq

private def box27919_9_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram120_run0 0 0 3 7 (86624069012075) false).map Grid.toRows)
private def box27919_9_gram120_left : Option (Grid 12) := box27919_9_gram120_leftRows.map Grid.ofRows
private theorem box27919_9_gram120_left_eq : splitChild? row27919Orientation.signs box27919_9_gram120_run0 0 0 3 7 (86624069012075) false = box27919_9_gram120_left := by decide +kernel

private def box27919_9_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram120_run0 0 0 3 7 (86624069012075) true).map Grid.toRows)
private def box27919_9_gram120_right : Option (Grid 12) := box27919_9_gram120_rightRows.map Grid.ofRows
private theorem box27919_9_gram120_right_eq : splitChild? row27919Orientation.signs box27919_9_gram120_run0 0 0 3 7 (86624069012075) true = box27919_9_gram120_right := by decide +kernel

private def box27919_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram120_left.bind (run row27919Orientation.signs 7 0x2180978398738273807397537031))).map Grid.toRows)
private def box27919_9_gram121_run0 : Option (Grid 12) := box27919_9_gram121_run0Rows.map Grid.ofRows
private theorem box27919_9_gram121_run0_eq : (box27919_9_gram120_left.bind (run row27919Orientation.signs 7 0x2180978398738273807397537031)) = box27919_9_gram121_run0 := by decide +kernel

private theorem box27919_9_gram121_run : box27919_9_gram120_left.bind (run row27919Orientation.signs 7 0x2180978398738273807397537031) = box27919_9_gram121_run0 :=
  box27919_9_gram121_run0_eq

private def box27919_9_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram121_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27919_9_gram121_left : Option (Grid 12) := box27919_9_gram121_leftRows.map Grid.ofRows
private theorem box27919_9_gram121_left_eq : splitChild? row27919Orientation.signs box27919_9_gram121_run0 0 0 1 7 (-86261435337567) false = box27919_9_gram121_left := by decide +kernel

private def box27919_9_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram121_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27919_9_gram121_right : Option (Grid 12) := box27919_9_gram121_rightRows.map Grid.ofRows
private theorem box27919_9_gram121_right_eq : splitChild? row27919Orientation.signs box27919_9_gram121_run0 0 0 1 7 (-86261435337567) true = box27919_9_gram121_right := by decide +kernel

private def box27919_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram121_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a793a593a352a590a740a395a095a593a543a062a352a3915287a2956084a574a274a17485739273a7918471827142715341a041403132702130a194527391738173907380739753945392535471537143713271507170313210))).map Grid.toRows)
private def box27919_9_gram122_run0 : Option (Grid 12) := box27919_9_gram122_run0Rows.map Grid.ofRows
private theorem box27919_9_gram122_run0_eq : (box27919_9_gram121_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a793a593a352a590a740a395a095a593a543a062a352a3915287a2956084a574a274a17485739273a7918471827142715341a041403132702130a194527391738173907380739753945392535471537143713271507170313210)) = box27919_9_gram122_run0 := by decide +kernel

private def box27919_9_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram122_run0.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a593a352a590a740a395a095a593a543a062a352a3915287))).map Grid.toRows)
private def box27919_9_gram122_run32 : Option (Grid 12) := box27919_9_gram122_run32Rows.map Grid.ofRows
private theorem box27919_9_gram122_run32_eq : (box27919_9_gram122_run0.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a593a352a590a740a395a095a593a543a062a352a3915287)) = box27919_9_gram122_run32 := by decide +kernel

private theorem box27919_9_gram122_run : box27919_9_gram121_left.bind (run row27919Orientation.signs 48 0x32a5a395a574a793a593a352a590a740a395a095a593a543a062a352a3915287a2956084a574a274a17485739273a7918471827142715341a041403132702130a194527391738173907380739753945392535471537143713271507170313210) = box27919_9_gram122_run32 :=
  run_from_eq row27919Orientation.signs 32 16 0x32a5a395a574a793a593a352a590a740a395a095a593a543a062a352a3915287a2956084a574a274a17485739273a7918471827142715341a041403132702130a194527391738173907380739753945392535471537143713271507170313210 box27919_9_gram122_run0_eq (box27919_9_gram122_run32_eq)

def box27919_9_gram122 : Tree 12 := .close 48 0x32a5a395a574a793a593a352a590a740a395a095a593a543a062a352a3915287a2956084a574a274a17485739273a7918471827142715341a041403132702130a194527391738173907380739753945392535471537143713271507170313210
private theorem box27919_9_gram122_checked : box27919_9_gram122.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram121_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram122_run (by decide +kernel)

private def box27919_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram121_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a174a793a593a193a253a543a35221805287a395a394a57492738273a79185713270a194917381739753945392535471537143717031))).map Grid.toRows)
private def box27919_9_gram123_run0 : Option (Grid 12) := box27919_9_gram123_run0Rows.map Grid.ofRows
private theorem box27919_9_gram123_run0_eq : (box27919_9_gram121_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a174a793a593a193a253a543a35221805287a395a394a57492738273a79185713270a194917381739753945392535471537143717031)) = box27919_9_gram123_run0 := by decide +kernel

private theorem box27919_9_gram123_run : box27919_9_gram121_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a174a793a593a193a253a543a35221805287a395a394a57492738273a79185713270a194917381739753945392535471537143717031) = box27919_9_gram123_run0 :=
  box27919_9_gram123_run0_eq

def box27919_9_gram123 : Tree 12 := .close 32 0x321021a992a532a5a395a174a793a593a193a253a543a35221805287a395a394a57492738273a79185713270a194917381739753945392535471537143717031
private theorem box27919_9_gram123_checked : box27919_9_gram123.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram121_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram123_run (by decide +kernel)

def box27919_9_gram121 : Tree 12 := .split 7 0x2180978398738273807397537031 1 7 (-86261435337567) box27919_9_gram122 box27919_9_gram123
private theorem box27919_9_gram121_checked : box27919_9_gram121.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram120_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram121_run box27919_9_gram121_left_eq box27919_9_gram121_right_eq box27919_9_gram122_checked box27919_9_gram123_checked

private def box27919_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram120_right.bind (run row27919Orientation.signs 16 0x8273b75332102130321021303210957340312130978398738173975343713271))).map Grid.toRows)
private def box27919_9_gram124_run0 : Option (Grid 12) := box27919_9_gram124_run0Rows.map Grid.ofRows
private theorem box27919_9_gram124_run0_eq : (box27919_9_gram120_right.bind (run row27919Orientation.signs 16 0x8273b75332102130321021303210957340312130978398738173975343713271)) = box27919_9_gram124_run0 := by decide +kernel

private theorem box27919_9_gram124_run : box27919_9_gram120_right.bind (run row27919Orientation.signs 16 0x8273b75332102130321021303210957340312130978398738173975343713271) = box27919_9_gram124_run0 :=
  box27919_9_gram124_run0_eq

private def box27919_9_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram124_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27919_9_gram124_left : Option (Grid 12) := box27919_9_gram124_leftRows.map Grid.ofRows
private theorem box27919_9_gram124_left_eq : splitChild? row27919Orientation.signs box27919_9_gram124_run0 0 0 1 7 (-86261435337567) false = box27919_9_gram124_left := by decide +kernel

private def box27919_9_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram124_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27919_9_gram124_right : Option (Grid 12) := box27919_9_gram124_rightRows.map Grid.ofRows
private theorem box27919_9_gram124_right_eq : splitChild? row27919Orientation.signs box27919_9_gram124_run0 0 0 1 7 (-86261435337567) true = box27919_9_gram124_right := by decide +kernel

private def box27919_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram124_left.bind (run row27919Orientation.signs 32 0xa174a754a793a593a193a3525271a59021303210a395a295a574a062a742a791a2914271a041403150212130a194608492739173907380735073975394539253847154715371437132717031))).map Grid.toRows)
private def box27919_9_gram125_run0 : Option (Grid 12) := box27919_9_gram125_run0Rows.map Grid.ofRows
private theorem box27919_9_gram125_run0_eq : (box27919_9_gram124_left.bind (run row27919Orientation.signs 32 0xa174a754a793a593a193a3525271a59021303210a395a295a574a062a742a791a2914271a041403150212130a194608492739173907380735073975394539253847154715371437132717031)) = box27919_9_gram125_run0 := by decide +kernel

private def box27919_9_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram125_run0.bind (run row27919Orientation.signs 6 0xa174a754a793a593a193a352))).map Grid.toRows)
private def box27919_9_gram125_run32 : Option (Grid 12) := box27919_9_gram125_run32Rows.map Grid.ofRows
private theorem box27919_9_gram125_run32_eq : (box27919_9_gram125_run0.bind (run row27919Orientation.signs 6 0xa174a754a793a593a193a352)) = box27919_9_gram125_run32 := by decide +kernel

private theorem box27919_9_gram125_run : box27919_9_gram124_left.bind (run row27919Orientation.signs 38 0xa174a754a793a593a193a3525271a59021303210a395a295a574a062a742a791a2914271a041403150212130a194608492739173907380735073975394539253847154715371437132717031) = box27919_9_gram125_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0xa174a754a793a593a193a3525271a59021303210a395a295a574a062a742a791a2914271a041403150212130a194608492739173907380735073975394539253847154715371437132717031 box27919_9_gram125_run0_eq (box27919_9_gram125_run32_eq)

def box27919_9_gram125 : Tree 12 := .close 38 0xa174a754a793a593a193a3525271a59021303210a395a295a574a062a742a791a2914271a041403150212130a194608492739173907380735073975394539253847154715371437132717031
private theorem box27919_9_gram125_checked : box27919_9_gram125.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram124_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram125_run (by decide +kernel)

private def box27919_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram124_right.bind (run row27919Orientation.signs 32 0x90a4a062a28194a0a8909480a8b9ba8660b5a095b084a574a1746582a062a842a742a791a291a28185718471827152714271a841a04140312180a8b9b475a1946084927391738173907380735073975394539253847154715371437150717031))).map Grid.toRows)
private def box27919_9_gram126_run0 : Option (Grid 12) := box27919_9_gram126_run0Rows.map Grid.ofRows
private theorem box27919_9_gram126_run0_eq : (box27919_9_gram124_right.bind (run row27919Orientation.signs 32 0x90a4a062a28194a0a8909480a8b9ba8660b5a095b084a574a1746582a062a842a742a791a291a28185718471827152714271a841a04140312180a8b9b475a1946084927391738173907380735073975394539253847154715371437150717031)) = box27919_9_gram126_run0 := by decide +kernel

private def box27919_9_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram126_run0.bind (run row27919Orientation.signs 16 0x90a4a062a28194a0a8909480a8b9ba8660b5a095b084a574a1746582a062a842))).map Grid.toRows)
private def box27919_9_gram126_run32 : Option (Grid 12) := box27919_9_gram126_run32Rows.map Grid.ofRows
private theorem box27919_9_gram126_run32_eq : (box27919_9_gram126_run0.bind (run row27919Orientation.signs 16 0x90a4a062a28194a0a8909480a8b9ba8660b5a095b084a574a1746582a062a842)) = box27919_9_gram126_run32 := by decide +kernel

private theorem box27919_9_gram126_run : box27919_9_gram124_right.bind (run row27919Orientation.signs 48 0x90a4a062a28194a0a8909480a8b9ba8660b5a095b084a574a1746582a062a842a742a791a291a28185718471827152714271a841a04140312180a8b9b475a1946084927391738173907380735073975394539253847154715371437150717031) = box27919_9_gram126_run32 :=
  run_from_eq row27919Orientation.signs 32 16 0x90a4a062a28194a0a8909480a8b9ba8660b5a095b084a574a1746582a062a842a742a791a291a28185718471827152714271a841a04140312180a8b9b475a1946084927391738173907380735073975394539253847154715371437150717031 box27919_9_gram126_run0_eq (box27919_9_gram126_run32_eq)

def box27919_9_gram126 : Tree 12 := .close 48 0x90a4a062a28194a0a8909480a8b9ba8660b5a095b084a574a1746582a062a842a742a791a291a28185718471827152714271a841a04140312180a8b9b475a1946084927391738173907380735073975394539253847154715371437150717031
private theorem box27919_9_gram126_checked : box27919_9_gram126.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram124_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram126_run (by decide +kernel)

def box27919_9_gram124 : Tree 12 := .split 16 0x8273b75332102130321021303210957340312130978398738173975343713271 1 7 (-86261435337567) box27919_9_gram125 box27919_9_gram126
private theorem box27919_9_gram124_checked : box27919_9_gram124.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram120_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram124_run box27919_9_gram124_left_eq box27919_9_gram124_right_eq box27919_9_gram125_checked box27919_9_gram126_checked

def box27919_9_gram120 : Tree 12 := .split 6 0x425354715371437182713210 3 7 (86624069012075) box27919_9_gram121 box27919_9_gram124
private theorem box27919_9_gram120_checked : box27919_9_gram120.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram119_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram120_run box27919_9_gram120_left_eq box27919_9_gram120_right_eq box27919_9_gram121_checked box27919_9_gram124_checked

private def box27919_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram119_right.bind (run row27919Orientation.signs 8 0x42312180327082738073437170313210))).map Grid.toRows)
private def box27919_9_gram127_run0 : Option (Grid 12) := box27919_9_gram127_run0Rows.map Grid.ofRows
private theorem box27919_9_gram127_run0_eq : (box27919_9_gram119_right.bind (run row27919Orientation.signs 8 0x42312180327082738073437170313210)) = box27919_9_gram127_run0 := by decide +kernel

private theorem box27919_9_gram127_run : box27919_9_gram119_right.bind (run row27919Orientation.signs 8 0x42312180327082738073437170313210) = box27919_9_gram127_run0 :=
  box27919_9_gram127_run0_eq

private def box27919_9_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram127_run0 0 0 3 7 (86624069012075) false).map Grid.toRows)
private def box27919_9_gram127_left : Option (Grid 12) := box27919_9_gram127_leftRows.map Grid.ofRows
private theorem box27919_9_gram127_left_eq : splitChild? row27919Orientation.signs box27919_9_gram127_run0 0 0 3 7 (86624069012075) false = box27919_9_gram127_left := by decide +kernel

private def box27919_9_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram127_run0 0 0 3 7 (86624069012075) true).map Grid.toRows)
private def box27919_9_gram127_right : Option (Grid 12) := box27919_9_gram127_rightRows.map Grid.ofRows
private theorem box27919_9_gram127_right_eq : splitChild? row27919Orientation.signs box27919_9_gram127_run0 0 0 3 7 (86624069012075) true = box27919_9_gram127_right := by decide +kernel

private def box27919_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram127_left.bind (run row27919Orientation.signs 10 0x2180b78597838573827352738173807353717031))).map Grid.toRows)
private def box27919_9_gram128_run0 : Option (Grid 12) := box27919_9_gram128_run0Rows.map Grid.ofRows
private theorem box27919_9_gram128_run0_eq : (box27919_9_gram127_left.bind (run row27919Orientation.signs 10 0x2180b78597838573827352738173807353717031)) = box27919_9_gram128_run0 := by decide +kernel

private theorem box27919_9_gram128_run : box27919_9_gram127_left.bind (run row27919Orientation.signs 10 0x2180b78597838573827352738173807353717031) = box27919_9_gram128_run0 :=
  box27919_9_gram128_run0_eq

private def box27919_9_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram128_run0 0 0 1 7 (-74817066523812) false).map Grid.toRows)
private def box27919_9_gram128_left : Option (Grid 12) := box27919_9_gram128_leftRows.map Grid.ofRows
private theorem box27919_9_gram128_left_eq : splitChild? row27919Orientation.signs box27919_9_gram128_run0 0 0 1 7 (-74817066523812) false = box27919_9_gram128_left := by decide +kernel

private def box27919_9_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram128_run0 0 0 1 7 (-74817066523812) true).map Grid.toRows)
private def box27919_9_gram128_right : Option (Grid 12) := box27919_9_gram128_rightRows.map Grid.ofRows
private theorem box27919_9_gram128_right_eq : splitChild? row27919Orientation.signs box27919_9_gram128_run0 0 0 1 7 (-74817066523812) true = box27919_9_gram128_right := by decide +kernel

private def box27919_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram128_left.bind (run row27919Orientation.signs 28 0x32a5a395a574a274a793a593a753a543a352a395a295a574a27492735273a7913270a1949173975394539253547153714371427132717031))).map Grid.toRows)
private def box27919_9_gram129_run0 : Option (Grid 12) := box27919_9_gram129_run0Rows.map Grid.ofRows
private theorem box27919_9_gram129_run0_eq : (box27919_9_gram128_left.bind (run row27919Orientation.signs 28 0x32a5a395a574a274a793a593a753a543a352a395a295a574a27492735273a7913270a1949173975394539253547153714371427132717031)) = box27919_9_gram129_run0 := by decide +kernel

private theorem box27919_9_gram129_run : box27919_9_gram128_left.bind (run row27919Orientation.signs 28 0x32a5a395a574a274a793a593a753a543a352a395a295a574a27492735273a7913270a1949173975394539253547153714371427132717031) = box27919_9_gram129_run0 :=
  box27919_9_gram129_run0_eq

def box27919_9_gram129 : Tree 12 := .close 28 0x32a5a395a574a274a793a593a753a543a352a395a295a574a27492735273a7913270a1949173975394539253547153714371427132717031
private theorem box27919_9_gram129_checked : box27919_9_gram129.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram128_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram129_run (by decide +kernel)

private def box27919_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram128_right.bind (run row27919Orientation.signs 32 0xa862a842a89182718620821021b660b5b285b1756184b084a874a274a1748273527365826182a791b781857184718271403121803270508761b5b785b475b175a194987385739173817380735073975394536582547153714371827142717031))).map Grid.toRows)
private def box27919_9_gram130_run0 : Option (Grid 12) := box27919_9_gram130_run0Rows.map Grid.ofRows
private theorem box27919_9_gram130_run0_eq : (box27919_9_gram128_right.bind (run row27919Orientation.signs 32 0xa862a842a89182718620821021b660b5b285b1756184b084a874a274a1748273527365826182a791b781857184718271403121803270508761b5b785b475b175a194987385739173817380735073975394536582547153714371827142717031)) = box27919_9_gram130_run0 := by decide +kernel

private def box27919_9_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram130_run0.bind (run row27919Orientation.signs 16 0xa862a842a89182718620821021b660b5b285b1756184b084a874a274a1748273))).map Grid.toRows)
private def box27919_9_gram130_run32 : Option (Grid 12) := box27919_9_gram130_run32Rows.map Grid.ofRows
private theorem box27919_9_gram130_run32_eq : (box27919_9_gram130_run0.bind (run row27919Orientation.signs 16 0xa862a842a89182718620821021b660b5b285b1756184b084a874a274a1748273)) = box27919_9_gram130_run32 := by decide +kernel

private theorem box27919_9_gram130_run : box27919_9_gram128_right.bind (run row27919Orientation.signs 48 0xa862a842a89182718620821021b660b5b285b1756184b084a874a274a1748273527365826182a791b781857184718271403121803270508761b5b785b475b175a194987385739173817380735073975394536582547153714371827142717031) = box27919_9_gram130_run32 :=
  run_from_eq row27919Orientation.signs 32 16 0xa862a842a89182718620821021b660b5b285b1756184b084a874a274a1748273527365826182a791b781857184718271403121803270508761b5b785b475b175a194987385739173817380735073975394536582547153714371827142717031 box27919_9_gram130_run0_eq (box27919_9_gram130_run32_eq)

def box27919_9_gram130 : Tree 12 := .close 48 0xa862a842a89182718620821021b660b5b285b1756184b084a874a274a1748273527365826182a791b781857184718271403121803270508761b5b785b475b175a194987385739173817380735073975394536582547153714371827142717031
private theorem box27919_9_gram130_checked : box27919_9_gram130.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram128_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram130_run (by decide +kernel)

def box27919_9_gram128 : Tree 12 := .split 10 0x2180b78597838573827352738173807353717031 1 7 (-74817066523812) box27919_9_gram129 box27919_9_gram130
private theorem box27919_9_gram128_checked : box27919_9_gram128.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram127_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram128_run box27919_9_gram128_left_eq box27919_9_gram128_right_eq box27919_9_gram129_checked box27919_9_gram130_checked

private def box27919_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram127_right.bind (run row27919Orientation.signs 11 0x95739173218097839873827381738073975353717031))).map Grid.toRows)
private def box27919_9_gram131_run0 : Option (Grid 12) := box27919_9_gram131_run0Rows.map Grid.ofRows
private theorem box27919_9_gram131_run0_eq : (box27919_9_gram127_right.bind (run row27919Orientation.signs 11 0x95739173218097839873827381738073975353717031)) = box27919_9_gram131_run0 := by decide +kernel

private theorem box27919_9_gram131_run : box27919_9_gram127_right.bind (run row27919Orientation.signs 11 0x95739173218097839873827381738073975353717031) = box27919_9_gram131_run0 :=
  box27919_9_gram131_run0_eq

private def box27919_9_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram131_run0 0 0 1 7 (-74817066523812) false).map Grid.toRows)
private def box27919_9_gram131_left : Option (Grid 12) := box27919_9_gram131_leftRows.map Grid.ofRows
private theorem box27919_9_gram131_left_eq : splitChild? row27919Orientation.signs box27919_9_gram131_run0 0 0 1 7 (-74817066523812) false = box27919_9_gram131_left := by decide +kernel

private def box27919_9_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram131_run0 0 0 1 7 (-74817066523812) true).map Grid.toRows)
private def box27919_9_gram131_right : Option (Grid 12) := box27919_9_gram131_rightRows.map Grid.ofRows
private theorem box27919_9_gram131_right_eq : splitChild? row27919Orientation.signs box27919_9_gram131_run0 0 0 1 7 (-74817066523812) true = box27919_9_gram131_right := by decide +kernel

private def box27919_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram131_left.bind (run row27919Orientation.signs 32 0x90a4a072a742a791427194802180a29592a4a184a574a1749273a842a742a791a291a281947184718271527142714031218092703270a8b9a19491738173907380739753945392539471547153714371827132717031))).map Grid.toRows)
private def box27919_9_gram132_run0 : Option (Grid 12) := box27919_9_gram132_run0Rows.map Grid.ofRows
private theorem box27919_9_gram132_run0_eq : (box27919_9_gram131_left.bind (run row27919Orientation.signs 32 0x90a4a072a742a791427194802180a29592a4a184a574a1749273a842a742a791a291a281947184718271527142714031218092703270a8b9a19491738173907380739753945392539471547153714371827132717031)) = box27919_9_gram132_run0 := by decide +kernel

private def box27919_9_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram132_run0.bind (run row27919Orientation.signs 11 0x90a4a072a742a791427194802180a29592a4a184a574))).map Grid.toRows)
private def box27919_9_gram132_run32 : Option (Grid 12) := box27919_9_gram132_run32Rows.map Grid.ofRows
private theorem box27919_9_gram132_run32_eq : (box27919_9_gram132_run0.bind (run row27919Orientation.signs 11 0x90a4a072a742a791427194802180a29592a4a184a574)) = box27919_9_gram132_run32 := by decide +kernel

private theorem box27919_9_gram132_run : box27919_9_gram131_left.bind (run row27919Orientation.signs 43 0x90a4a072a742a791427194802180a29592a4a184a574a1749273a842a742a791a291a281947184718271527142714031218092703270a8b9a19491738173907380739753945392539471547153714371827132717031) = box27919_9_gram132_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0x90a4a072a742a791427194802180a29592a4a184a574a1749273a842a742a791a291a281947184718271527142714031218092703270a8b9a19491738173907380739753945392539471547153714371827132717031 box27919_9_gram132_run0_eq (box27919_9_gram132_run32_eq)

def box27919_9_gram132 : Tree 12 := .close 43 0x90a4a072a742a791427194802180a29592a4a184a574a1749273a842a742a791a291a281947184718271527142714031218092703270a8b9a19491738173907380739753945392539471547153714371827132717031
private theorem box27919_9_gram132_checked : box27919_9_gram132.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram131_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram132_run (by decide +kernel)

private def box27919_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram131_right.bind (run row27919Orientation.signs 21 0x21b6b285b1756184b753618285718471827152712180b397b78561758173807365828571827152717031))).map Grid.toRows)
private def box27919_9_gram133_run0 : Option (Grid 12) := box27919_9_gram133_run0Rows.map Grid.ofRows
private theorem box27919_9_gram133_run0_eq : (box27919_9_gram131_right.bind (run row27919Orientation.signs 21 0x21b6b285b1756184b753618285718471827152712180b397b78561758173807365828571827152717031)) = box27919_9_gram133_run0 := by decide +kernel

private theorem box27919_9_gram133_run : box27919_9_gram131_right.bind (run row27919Orientation.signs 21 0x21b6b285b1756184b753618285718471827152712180b397b78561758173807365828571827152717031) = box27919_9_gram133_run0 :=
  box27919_9_gram133_run0_eq

def box27919_9_gram133 : Tree 12 := .close 21 0x21b6b285b1756184b753618285718471827152712180b397b78561758173807365828571827152717031
private theorem box27919_9_gram133_checked : box27919_9_gram133.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram131_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram133_run (by decide +kernel)

def box27919_9_gram131 : Tree 12 := .split 11 0x95739173218097839873827381738073975353717031 1 7 (-74817066523812) box27919_9_gram132 box27919_9_gram133
private theorem box27919_9_gram131_checked : box27919_9_gram131.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram127_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram131_run box27919_9_gram131_left_eq box27919_9_gram131_right_eq box27919_9_gram132_checked box27919_9_gram133_checked

def box27919_9_gram127 : Tree 12 := .split 8 0x42312180327082738073437170313210 3 7 (86624069012075) box27919_9_gram128 box27919_9_gram131
private theorem box27919_9_gram127_checked : box27919_9_gram127.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram119_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram127_run box27919_9_gram127_left_eq box27919_9_gram127_right_eq box27919_9_gram128_checked box27919_9_gram131_checked

def box27919_9_gram119 : Tree 12 := .split 8 0x98754375978385732173975353713271 1 7 (-80539250930689) box27919_9_gram120 box27919_9_gram127
private theorem box27919_9_gram119_checked : box27919_9_gram119.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram103_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram119_run box27919_9_gram119_left_eq box27919_9_gram119_right_eq box27919_9_gram120_checked box27919_9_gram127_checked

def box27919_9_gram103 : Tree 12 := .split 2 0x85415471 3 7 (80868917907515) box27919_9_gram104 box27919_9_gram119
theorem box27919_9_gram103_checked : box27919_9_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram87_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram103_run box27919_9_gram103_left_eq box27919_9_gram103_right_eq box27919_9_gram104_checked box27919_9_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
