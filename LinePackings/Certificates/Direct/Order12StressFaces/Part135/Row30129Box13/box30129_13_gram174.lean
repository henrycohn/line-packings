module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

/-! # Gram checks for row 30129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_13_gram174_run : box30129_13_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram0_right

private def box30129_13_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram0_right 0 0 4 5 (117210918677219) false).map Grid.toRows)
private def box30129_13_gram174_left : Option (Grid 12) := box30129_13_gram174_leftRows.map Grid.ofRows
private theorem box30129_13_gram174_left_eq : splitChild? row30129Orientation.signs box30129_13_gram0_right 0 0 4 5 (117210918677219) false = box30129_13_gram174_left := by decide +kernel

private def box30129_13_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram0_right 0 0 4 5 (117210918677219) true).map Grid.toRows)
private def box30129_13_gram174_right : Option (Grid 12) := box30129_13_gram174_rightRows.map Grid.ofRows
private theorem box30129_13_gram174_right_eq : splitChild? row30129Orientation.signs box30129_13_gram0_right 0 0 4 5 (117210918677219) true = box30129_13_gram174_right := by decide +kernel

private def box30129_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram174_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_13_gram175_run0 : Option (Grid 12) := box30129_13_gram175_run0Rows.map Grid.ofRows
private theorem box30129_13_gram175_run0_eq : (box30129_13_gram174_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_13_gram175_run0 := by decide +kernel

private theorem box30129_13_gram175_run : box30129_13_gram174_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_13_gram175_run0 :=
  box30129_13_gram175_run0_eq

private def box30129_13_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram175_run0 0 0 2 8 (-2090895571509) false).map Grid.toRows)
private def box30129_13_gram175_left : Option (Grid 12) := box30129_13_gram175_leftRows.map Grid.ofRows
private theorem box30129_13_gram175_left_eq : splitChild? row30129Orientation.signs box30129_13_gram175_run0 0 0 2 8 (-2090895571509) false = box30129_13_gram175_left := by decide +kernel

private def box30129_13_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram175_run0 0 0 2 8 (-2090895571509) true).map Grid.toRows)
private def box30129_13_gram175_right : Option (Grid 12) := box30129_13_gram175_rightRows.map Grid.ofRows
private theorem box30129_13_gram175_right_eq : splitChild? row30129Orientation.signs box30129_13_gram175_run0 0 0 2 8 (-2090895571509) true = box30129_13_gram175_right := by decide +kernel

private def box30129_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram175_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_13_gram176_run0 : Option (Grid 12) := box30129_13_gram176_run0Rows.map Grid.ofRows
private theorem box30129_13_gram176_run0_eq : (box30129_13_gram175_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_13_gram176_run0 := by decide +kernel

private theorem box30129_13_gram176_run : box30129_13_gram175_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_13_gram176_run0 :=
  box30129_13_gram176_run0_eq

private def box30129_13_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram176_run0 0 0 5 8 (-86565624506368) false).map Grid.toRows)
private def box30129_13_gram176_left : Option (Grid 12) := box30129_13_gram176_leftRows.map Grid.ofRows
private theorem box30129_13_gram176_left_eq : splitChild? row30129Orientation.signs box30129_13_gram176_run0 0 0 5 8 (-86565624506368) false = box30129_13_gram176_left := by decide +kernel

private def box30129_13_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram176_run0 0 0 5 8 (-86565624506368) true).map Grid.toRows)
private def box30129_13_gram176_right : Option (Grid 12) := box30129_13_gram176_rightRows.map Grid.ofRows
private theorem box30129_13_gram176_right_eq : splitChild? row30129Orientation.signs box30129_13_gram176_run0 0 0 5 8 (-86565624506368) true = box30129_13_gram176_right := by decide +kernel

private def box30129_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram176_left.bind (run row30129Orientation.signs 28 0x42b882b5b285b28485b2b5824251542142b882b5b2852194b2845492425185ba42b8b28521945492ba8285ba42b8b498ba85b285a2859852))).map Grid.toRows)
private def box30129_13_gram177_run0 : Option (Grid 12) := box30129_13_gram177_run0Rows.map Grid.ofRows
private theorem box30129_13_gram177_run0_eq : (box30129_13_gram176_left.bind (run row30129Orientation.signs 28 0x42b882b5b285b28485b2b5824251542142b882b5b2852194b2845492425185ba42b8b28521945492ba8285ba42b8b498ba85b285a2859852)) = box30129_13_gram177_run0 := by decide +kernel

private theorem box30129_13_gram177_run : box30129_13_gram176_left.bind (run row30129Orientation.signs 28 0x42b882b5b285b28485b2b5824251542142b882b5b2852194b2845492425185ba42b8b28521945492ba8285ba42b8b498ba85b285a2859852) = box30129_13_gram177_run0 :=
  box30129_13_gram177_run0_eq

def box30129_13_gram177 : Tree 12 := .close 28 0x42b882b5b285b28485b2b5824251542142b882b5b2852194b2845492425185ba42b8b28521945492ba8285ba42b8b498ba85b285a2859852
private theorem box30129_13_gram177_checked : box30129_13_gram177.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram176_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram177_run (by decide +kernel)

private def box30129_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram176_right.bind (run row30129Orientation.signs 3 0x219442b8b285))).map Grid.toRows)
private def box30129_13_gram178_run0 : Option (Grid 12) := box30129_13_gram178_run0Rows.map Grid.ofRows
private theorem box30129_13_gram178_run0_eq : (box30129_13_gram176_right.bind (run row30129Orientation.signs 3 0x219442b8b285)) = box30129_13_gram178_run0 := by decide +kernel

private theorem box30129_13_gram178_run : box30129_13_gram176_right.bind (run row30129Orientation.signs 3 0x219442b8b285) = box30129_13_gram178_run0 :=
  box30129_13_gram178_run0_eq

private def box30129_13_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram178_run0 0 0 4 5 (74447340409643) false).map Grid.toRows)
private def box30129_13_gram178_left : Option (Grid 12) := box30129_13_gram178_leftRows.map Grid.ofRows
private theorem box30129_13_gram178_left_eq : splitChild? row30129Orientation.signs box30129_13_gram178_run0 0 0 4 5 (74447340409643) false = box30129_13_gram178_left := by decide +kernel

private def box30129_13_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram178_run0 0 0 4 5 (74447340409643) true).map Grid.toRows)
private def box30129_13_gram178_right : Option (Grid 12) := box30129_13_gram178_rightRows.map Grid.ofRows
private theorem box30129_13_gram178_right_eq : splitChild? row30129Orientation.signs box30129_13_gram178_run0 0 0 4 5 (74447340409643) true = box30129_13_gram178_right := by decide +kernel

private def box30129_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram178_left.bind (run row30129Orientation.signs 5 0xb984984242b84295b485))).map Grid.toRows)
private def box30129_13_gram179_run0 : Option (Grid 12) := box30129_13_gram179_run0Rows.map Grid.ofRows
private theorem box30129_13_gram179_run0_eq : (box30129_13_gram178_left.bind (run row30129Orientation.signs 5 0xb984984242b84295b485)) = box30129_13_gram179_run0 := by decide +kernel

private theorem box30129_13_gram179_run : box30129_13_gram178_left.bind (run row30129Orientation.signs 5 0xb984984242b84295b485) = box30129_13_gram179_run0 :=
  box30129_13_gram179_run0_eq

def box30129_13_gram179 : Tree 12 := .close 5 0xb984984242b84295b485
private theorem box30129_13_gram179_checked : box30129_13_gram179.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram178_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram179_run (by decide +kernel)

private def box30129_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram178_right.bind (run row30129Orientation.signs 11 0x4251219442b8b4989842425142b8b485219491544251))).map Grid.toRows)
private def box30129_13_gram180_run0 : Option (Grid 12) := box30129_13_gram180_run0Rows.map Grid.ofRows
private theorem box30129_13_gram180_run0_eq : (box30129_13_gram178_right.bind (run row30129Orientation.signs 11 0x4251219442b8b4989842425142b8b485219491544251)) = box30129_13_gram180_run0 := by decide +kernel

private theorem box30129_13_gram180_run : box30129_13_gram178_right.bind (run row30129Orientation.signs 11 0x4251219442b8b4989842425142b8b485219491544251) = box30129_13_gram180_run0 :=
  box30129_13_gram180_run0_eq

private def box30129_13_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram180_run0 0 0 2 8 (-36569077282187) false).map Grid.toRows)
private def box30129_13_gram180_left : Option (Grid 12) := box30129_13_gram180_leftRows.map Grid.ofRows
private theorem box30129_13_gram180_left_eq : splitChild? row30129Orientation.signs box30129_13_gram180_run0 0 0 2 8 (-36569077282187) false = box30129_13_gram180_left := by decide +kernel

private def box30129_13_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram180_run0 0 0 2 8 (-36569077282187) true).map Grid.toRows)
private def box30129_13_gram180_right : Option (Grid 12) := box30129_13_gram180_rightRows.map Grid.ofRows
private theorem box30129_13_gram180_right_eq : splitChild? row30129Orientation.signs box30129_13_gram180_run0 0 0 2 8 (-36569077282187) true = box30129_13_gram180_right := by decide +kernel

private def box30129_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram180_left.bind (run row30129Orientation.signs 8 0xb58485b2b562b498b298b284984242b8))).map Grid.toRows)
private def box30129_13_gram181_run0 : Option (Grid 12) := box30129_13_gram181_run0Rows.map Grid.ofRows
private theorem box30129_13_gram181_run0_eq : (box30129_13_gram180_left.bind (run row30129Orientation.signs 8 0xb58485b2b562b498b298b284984242b8)) = box30129_13_gram181_run0 := by decide +kernel

private theorem box30129_13_gram181_run : box30129_13_gram180_left.bind (run row30129Orientation.signs 8 0xb58485b2b562b498b298b284984242b8) = box30129_13_gram181_run0 :=
  box30129_13_gram181_run0_eq

def box30129_13_gram181 : Tree 12 := .close 8 0xb58485b2b562b498b298b284984242b8
private theorem box30129_13_gram181_checked : box30129_13_gram181.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram180_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram181_run (by decide +kernel)

private def box30129_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram180_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284))).map Grid.toRows)
private def box30129_13_gram182_run0 : Option (Grid 12) := box30129_13_gram182_run0Rows.map Grid.ofRows
private theorem box30129_13_gram182_run0_eq : (box30129_13_gram180_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284)) = box30129_13_gram182_run0 := by decide +kernel

private theorem box30129_13_gram182_run : box30129_13_gram180_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284) = box30129_13_gram182_run0 :=
  box30129_13_gram182_run0_eq

def box30129_13_gram182 : Tree 12 := .close 4 0x42b882b5b285b284
private theorem box30129_13_gram182_checked : box30129_13_gram182.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram180_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram182_run (by decide +kernel)

def box30129_13_gram180 : Tree 12 := .split 11 0x4251219442b8b4989842425142b8b485219491544251 2 8 (-36569077282187) box30129_13_gram181 box30129_13_gram182
private theorem box30129_13_gram180_checked : box30129_13_gram180.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram178_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram180_run box30129_13_gram180_left_eq box30129_13_gram180_right_eq box30129_13_gram181_checked box30129_13_gram182_checked

def box30129_13_gram178 : Tree 12 := .split 3 0x219442b8b285 4 5 (74447340409643) box30129_13_gram179 box30129_13_gram180
private theorem box30129_13_gram178_checked : box30129_13_gram178.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram176_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram178_run box30129_13_gram178_left_eq box30129_13_gram178_right_eq box30129_13_gram179_checked box30129_13_gram180_checked

def box30129_13_gram176 : Tree 12 := .split 1 0x9852 5 8 (-86565624506368) box30129_13_gram177 box30129_13_gram178
private theorem box30129_13_gram176_checked : box30129_13_gram176.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram175_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram176_run box30129_13_gram176_left_eq box30129_13_gram176_right_eq box30129_13_gram177_checked box30129_13_gram178_checked

private def box30129_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram175_right.bind (run row30129Orientation.signs 28 0x84b2b482b2514251542142b882b521b5b285b294b19485b25492b152425142b9b498b285219498b285b25492984242b8b498b28585929852))).map Grid.toRows)
private def box30129_13_gram183_run0 : Option (Grid 12) := box30129_13_gram183_run0Rows.map Grid.ofRows
private theorem box30129_13_gram183_run0_eq : (box30129_13_gram175_right.bind (run row30129Orientation.signs 28 0x84b2b482b2514251542142b882b521b5b285b294b19485b25492b152425142b9b498b285219498b285b25492984242b8b498b28585929852)) = box30129_13_gram183_run0 := by decide +kernel

private theorem box30129_13_gram183_run : box30129_13_gram175_right.bind (run row30129Orientation.signs 28 0x84b2b482b2514251542142b882b521b5b285b294b19485b25492b152425142b9b498b285219498b285b25492984242b8b498b28585929852) = box30129_13_gram183_run0 :=
  box30129_13_gram183_run0_eq

def box30129_13_gram183 : Tree 12 := .close 28 0x84b2b482b2514251542142b882b521b5b285b294b19485b25492b152425142b9b498b285219498b285b25492984242b8b498b28585929852
private theorem box30129_13_gram183_checked : box30129_13_gram183.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram175_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram183_run (by decide +kernel)

def box30129_13_gram175 : Tree 12 := .split 3 0xb49542959154 2 8 (-2090895571509) box30129_13_gram176 box30129_13_gram183
private theorem box30129_13_gram175_checked : box30129_13_gram175.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram174_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram175_run box30129_13_gram175_left_eq box30129_13_gram175_right_eq box30129_13_gram176_checked box30129_13_gram183_checked

private def box30129_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram174_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_13_gram184_run0 : Option (Grid 12) := box30129_13_gram184_run0Rows.map Grid.ofRows
private theorem box30129_13_gram184_run0_eq : (box30129_13_gram174_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_13_gram184_run0 := by decide +kernel

private theorem box30129_13_gram184_run : box30129_13_gram174_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_13_gram184_run0 :=
  box30129_13_gram184_run0_eq

private def box30129_13_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram184_run0 0 0 2 8 (-2090895571509) false).map Grid.toRows)
private def box30129_13_gram184_left : Option (Grid 12) := box30129_13_gram184_leftRows.map Grid.ofRows
private theorem box30129_13_gram184_left_eq : splitChild? row30129Orientation.signs box30129_13_gram184_run0 0 0 2 8 (-2090895571509) false = box30129_13_gram184_left := by decide +kernel

private def box30129_13_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram184_run0 0 0 2 8 (-2090895571509) true).map Grid.toRows)
private def box30129_13_gram184_right : Option (Grid 12) := box30129_13_gram184_rightRows.map Grid.ofRows
private theorem box30129_13_gram184_right_eq : splitChild? row30129Orientation.signs box30129_13_gram184_run0 0 0 2 8 (-2090895571509) true = box30129_13_gram184_right := by decide +kernel

private def box30129_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram184_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_13_gram185_run0 : Option (Grid 12) := box30129_13_gram185_run0Rows.map Grid.ofRows
private theorem box30129_13_gram185_run0_eq : (box30129_13_gram184_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_13_gram185_run0 := by decide +kernel

private theorem box30129_13_gram185_run : box30129_13_gram184_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_13_gram185_run0 :=
  box30129_13_gram185_run0_eq

private def box30129_13_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram185_run0 0 0 5 8 (-86565624506368) false).map Grid.toRows)
private def box30129_13_gram185_left : Option (Grid 12) := box30129_13_gram185_leftRows.map Grid.ofRows
private theorem box30129_13_gram185_left_eq : splitChild? row30129Orientation.signs box30129_13_gram185_run0 0 0 5 8 (-86565624506368) false = box30129_13_gram185_left := by decide +kernel

private def box30129_13_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram185_run0 0 0 5 8 (-86565624506368) true).map Grid.toRows)
private def box30129_13_gram185_right : Option (Grid 12) := box30129_13_gram185_rightRows.map Grid.ofRows
private theorem box30129_13_gram185_right_eq : splitChild? row30129Orientation.signs box30129_13_gram185_run0 0 0 5 8 (-86565624506368) true = box30129_13_gram185_right := by decide +kernel

private def box30129_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram185_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_13_gram186_run0 : Option (Grid 12) := box30129_13_gram186_run0Rows.map Grid.ofRows
private theorem box30129_13_gram186_run0_eq : (box30129_13_gram185_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_13_gram186_run0 := by decide +kernel

private theorem box30129_13_gram186_run : box30129_13_gram185_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_13_gram186_run0 :=
  box30129_13_gram186_run0_eq

def box30129_13_gram186 : Tree 12 := .close 1 0x8054
private theorem box30129_13_gram186_checked : box30129_13_gram186.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram185_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram186_run (by decide +kernel)

private def box30129_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram185_right.bind (run row30129Orientation.signs 3 0x42b8b285a285))).map Grid.toRows)
private def box30129_13_gram187_run0 : Option (Grid 12) := box30129_13_gram187_run0Rows.map Grid.ofRows
private theorem box30129_13_gram187_run0_eq : (box30129_13_gram185_right.bind (run row30129Orientation.signs 3 0x42b8b285a285)) = box30129_13_gram187_run0 := by decide +kernel

private theorem box30129_13_gram187_run : box30129_13_gram185_right.bind (run row30129Orientation.signs 3 0x42b8b285a285) = box30129_13_gram187_run0 :=
  box30129_13_gram187_run0_eq

private def box30129_13_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram187_run0 0 0 4 5 (159974496944795) false).map Grid.toRows)
private def box30129_13_gram187_left : Option (Grid 12) := box30129_13_gram187_leftRows.map Grid.ofRows
private theorem box30129_13_gram187_left_eq : splitChild? row30129Orientation.signs box30129_13_gram187_run0 0 0 4 5 (159974496944795) false = box30129_13_gram187_left := by decide +kernel

private def box30129_13_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram187_run0 0 0 4 5 (159974496944795) true).map Grid.toRows)
private def box30129_13_gram187_right : Option (Grid 12) := box30129_13_gram187_rightRows.map Grid.ofRows
private theorem box30129_13_gram187_right_eq : splitChild? row30129Orientation.signs box30129_13_gram187_run0 0 0 4 5 (159974496944795) true = box30129_13_gram187_right := by decide +kernel

private def box30129_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram187_left.bind (run row30129Orientation.signs 8 0x42512194425121944251219491544251))).map Grid.toRows)
private def box30129_13_gram188_run0 : Option (Grid 12) := box30129_13_gram188_run0Rows.map Grid.ofRows
private theorem box30129_13_gram188_run0_eq : (box30129_13_gram187_left.bind (run row30129Orientation.signs 8 0x42512194425121944251219491544251)) = box30129_13_gram188_run0 := by decide +kernel

private theorem box30129_13_gram188_run : box30129_13_gram187_left.bind (run row30129Orientation.signs 8 0x42512194425121944251219491544251) = box30129_13_gram188_run0 :=
  box30129_13_gram188_run0_eq

private def box30129_13_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram188_run0 0 0 2 8 (-36569077282187) false).map Grid.toRows)
private def box30129_13_gram188_left : Option (Grid 12) := box30129_13_gram188_leftRows.map Grid.ofRows
private theorem box30129_13_gram188_left_eq : splitChild? row30129Orientation.signs box30129_13_gram188_run0 0 0 2 8 (-36569077282187) false = box30129_13_gram188_left := by decide +kernel

private def box30129_13_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram188_run0 0 0 2 8 (-36569077282187) true).map Grid.toRows)
private def box30129_13_gram188_right : Option (Grid 12) := box30129_13_gram188_rightRows.map Grid.ofRows
private theorem box30129_13_gram188_right_eq : splitChild? row30129Orientation.signs box30129_13_gram188_run0 0 0 2 8 (-36569077282187) true = box30129_13_gram188_right := by decide +kernel

private def box30129_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram188_left.bind (run row30129Orientation.signs 9 0xb984984242b8b498b29898424251219442b8))).map Grid.toRows)
private def box30129_13_gram189_run0 : Option (Grid 12) := box30129_13_gram189_run0Rows.map Grid.ofRows
private theorem box30129_13_gram189_run0_eq : (box30129_13_gram188_left.bind (run row30129Orientation.signs 9 0xb984984242b8b498b29898424251219442b8)) = box30129_13_gram189_run0 := by decide +kernel

private theorem box30129_13_gram189_run : box30129_13_gram188_left.bind (run row30129Orientation.signs 9 0xb984984242b8b498b29898424251219442b8) = box30129_13_gram189_run0 :=
  box30129_13_gram189_run0_eq

def box30129_13_gram189 : Tree 12 := .close 9 0xb984984242b8b498b29898424251219442b8
private theorem box30129_13_gram189_checked : box30129_13_gram189.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram188_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram189_run (by decide +kernel)

private def box30129_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram188_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842))).map Grid.toRows)
private def box30129_13_gram190_run0 : Option (Grid 12) := box30129_13_gram190_run0Rows.map Grid.ofRows
private theorem box30129_13_gram190_run0_eq : (box30129_13_gram188_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842)) = box30129_13_gram190_run0 := by decide +kernel

private theorem box30129_13_gram190_run : box30129_13_gram188_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842) = box30129_13_gram190_run0 :=
  box30129_13_gram190_run0_eq

def box30129_13_gram190 : Tree 12 := .close 7 0xb284425142b8b4982198b2859842
private theorem box30129_13_gram190_checked : box30129_13_gram190.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram188_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram190_run (by decide +kernel)

def box30129_13_gram188 : Tree 12 := .split 8 0x42512194425121944251219491544251 2 8 (-36569077282187) box30129_13_gram189 box30129_13_gram190
private theorem box30129_13_gram188_checked : box30129_13_gram188.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram187_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram188_run box30129_13_gram188_left_eq box30129_13_gram188_right_eq box30129_13_gram189_checked box30129_13_gram190_checked

private def box30129_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram187_right.bind (run row30129Orientation.signs 25 0x2174425172a52174a2544251217472a5a2544251217472a5a254425121987295b485428575a491a481a471a498549154a451))).map Grid.toRows)
private def box30129_13_gram191_run0 : Option (Grid 12) := box30129_13_gram191_run0Rows.map Grid.ofRows
private theorem box30129_13_gram191_run0_eq : (box30129_13_gram187_right.bind (run row30129Orientation.signs 25 0x2174425172a52174a2544251217472a5a2544251217472a5a254425121987295b485428575a491a481a471a498549154a451)) = box30129_13_gram191_run0 := by decide +kernel

private theorem box30129_13_gram191_run : box30129_13_gram187_right.bind (run row30129Orientation.signs 25 0x2174425172a52174a2544251217472a5a2544251217472a5a254425121987295b485428575a491a481a471a498549154a451) = box30129_13_gram191_run0 :=
  box30129_13_gram191_run0_eq

private def box30129_13_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram191_run0 0 0 2 8 (-36569077282187) false).map Grid.toRows)
private def box30129_13_gram191_left : Option (Grid 12) := box30129_13_gram191_leftRows.map Grid.ofRows
private theorem box30129_13_gram191_left_eq : splitChild? row30129Orientation.signs box30129_13_gram191_run0 0 0 2 8 (-36569077282187) false = box30129_13_gram191_left := by decide +kernel

private def box30129_13_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram191_run0 0 0 2 8 (-36569077282187) true).map Grid.toRows)
private def box30129_13_gram191_right : Option (Grid 12) := box30129_13_gram191_rightRows.map Grid.ofRows
private theorem box30129_13_gram191_right_eq : splitChild? row30129Orientation.signs box30129_13_gram191_run0 0 0 2 8 (-36569077282187) true = box30129_13_gram191_right := by decide +kernel

private theorem box30129_13_gram192_run : box30129_13_gram191_left.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram191_left :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram191_left

private def box30129_13_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram191_left 0 0 5 8 (-57123958304348) false).map Grid.toRows)
private def box30129_13_gram192_left : Option (Grid 12) := box30129_13_gram192_leftRows.map Grid.ofRows
private theorem box30129_13_gram192_left_eq : splitChild? row30129Orientation.signs box30129_13_gram191_left 0 0 5 8 (-57123958304348) false = box30129_13_gram192_left := by decide +kernel

private def box30129_13_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram191_left 0 0 5 8 (-57123958304348) true).map Grid.toRows)
private def box30129_13_gram192_right : Option (Grid 12) := box30129_13_gram192_rightRows.map Grid.ofRows
private theorem box30129_13_gram192_right_eq : splitChild? row30129Orientation.signs box30129_13_gram191_left 0 0 5 8 (-57123958304348) true = box30129_13_gram192_right := by decide +kernel

private def box30129_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram192_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_13_gram193_run0 : Option (Grid 12) := box30129_13_gram193_run0Rows.map Grid.ofRows
private theorem box30129_13_gram193_run0_eq : (box30129_13_gram192_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_13_gram193_run0 := by decide +kernel

private theorem box30129_13_gram193_run : box30129_13_gram192_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_13_gram193_run0 :=
  box30129_13_gram193_run0_eq

def box30129_13_gram193 : Tree 12 := .close 1 0x8054
private theorem box30129_13_gram193_checked : box30129_13_gram193.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram192_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram193_run (by decide +kernel)

private def box30129_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram192_right.bind (run row30129Orientation.signs 32 0x5021215050b1b581b08180b5b18581a4b0628152b0528052605250b1b581b2518541a485b285b1852185b1846582b0628152b052603250b1b581b25185413210b285b1852185b18486b2b0628152b0526032854131203210b284815242515021312032102185218481524251217472a5b285a28572854285))).map Grid.toRows)
private def box30129_13_gram194_run0 : Option (Grid 12) := box30129_13_gram194_run0Rows.map Grid.ofRows
private theorem box30129_13_gram194_run0_eq : (box30129_13_gram192_right.bind (run row30129Orientation.signs 32 0x5021215050b1b581b08180b5b18581a4b0628152b0528052605250b1b581b2518541a485b285b1852185b1846582b0628152b052603250b1b581b25185413210b285b1852185b18486b2b0628152b0526032854131203210b284815242515021312032102185218481524251217472a5b285a28572854285)) = box30129_13_gram194_run0 := by decide +kernel

private def box30129_13_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram194_run0.bind (run row30129Orientation.signs 28 0x5021215050b1b581b08180b5b18581a4b0628152b0528052605250b1b581b2518541a485b285b1852185b1846582b0628152b052603250b1))).map Grid.toRows)
private def box30129_13_gram194_run32 : Option (Grid 12) := box30129_13_gram194_run32Rows.map Grid.ofRows
private theorem box30129_13_gram194_run32_eq : (box30129_13_gram194_run0.bind (run row30129Orientation.signs 28 0x5021215050b1b581b08180b5b18581a4b0628152b0528052605250b1b581b2518541a485b285b1852185b1846582b0628152b052603250b1)) = box30129_13_gram194_run32 := by decide +kernel

private theorem box30129_13_gram194_run : box30129_13_gram192_right.bind (run row30129Orientation.signs 60 0x5021215050b1b581b08180b5b18581a4b0628152b0528052605250b1b581b2518541a485b285b1852185b1846582b0628152b052603250b1b581b25185413210b285b1852185b18486b2b0628152b0526032854131203210b284815242515021312032102185218481524251217472a5b285a28572854285) = box30129_13_gram194_run32 :=
  run_from_eq row30129Orientation.signs 32 28 0x5021215050b1b581b08180b5b18581a4b0628152b0528052605250b1b581b2518541a485b285b1852185b1846582b0628152b052603250b1b581b25185413210b285b1852185b18486b2b0628152b0526032854131203210b284815242515021312032102185218481524251217472a5b285a28572854285 box30129_13_gram194_run0_eq (box30129_13_gram194_run32_eq)

def box30129_13_gram194 : Tree 12 := .close 60 0x5021215050b1b581b08180b5b18581a4b0628152b0528052605250b1b581b2518541a485b285b1852185b1846582b0628152b052603250b1b581b25185413210b285b1852185b18486b2b0628152b0526032854131203210b284815242515021312032102185218481524251217472a5b285a28572854285
private theorem box30129_13_gram194_checked : box30129_13_gram194.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram192_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram194_run (by decide +kernel)

def box30129_13_gram192 : Tree 12 := .split 0 0x0 5 8 (-57123958304348) box30129_13_gram193 box30129_13_gram194
private theorem box30129_13_gram192_checked : box30129_13_gram192.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram191_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram192_run box30129_13_gram192_left_eq box30129_13_gram192_right_eq box30129_13_gram193_checked box30129_13_gram194_checked

private def box30129_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram191_right.bind (run row30129Orientation.signs 13 0x2194918281529842854292814251219842858192918298424251))).map Grid.toRows)
private def box30129_13_gram195_run0 : Option (Grid 12) := box30129_13_gram195_run0Rows.map Grid.ofRows
private theorem box30129_13_gram195_run0_eq : (box30129_13_gram191_right.bind (run row30129Orientation.signs 13 0x2194918281529842854292814251219842858192918298424251)) = box30129_13_gram195_run0 := by decide +kernel

private theorem box30129_13_gram195_run : box30129_13_gram191_right.bind (run row30129Orientation.signs 13 0x2194918281529842854292814251219842858192918298424251) = box30129_13_gram195_run0 :=
  box30129_13_gram195_run0_eq

def box30129_13_gram195 : Tree 12 := .close 13 0x2194918281529842854292814251219842858192918298424251
private theorem box30129_13_gram195_checked : box30129_13_gram195.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram191_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram195_run (by decide +kernel)

def box30129_13_gram191 : Tree 12 := .split 25 0x2174425172a52174a2544251217472a5a2544251217472a5a254425121987295b485428575a491a481a471a498549154a451 2 8 (-36569077282187) box30129_13_gram192 box30129_13_gram195
private theorem box30129_13_gram191_checked : box30129_13_gram191.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram187_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram191_run box30129_13_gram191_left_eq box30129_13_gram191_right_eq box30129_13_gram192_checked box30129_13_gram195_checked

def box30129_13_gram187 : Tree 12 := .split 3 0x42b8b285a285 4 5 (159974496944795) box30129_13_gram188 box30129_13_gram191
private theorem box30129_13_gram187_checked : box30129_13_gram187.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram185_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram187_run box30129_13_gram187_left_eq box30129_13_gram187_right_eq box30129_13_gram188_checked box30129_13_gram191_checked

def box30129_13_gram185 : Tree 12 := .split 1 0x9852 5 8 (-86565624506368) box30129_13_gram186 box30129_13_gram187
private theorem box30129_13_gram185_checked : box30129_13_gram185.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram184_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram185_run box30129_13_gram185_left_eq box30129_13_gram185_right_eq box30129_13_gram186_checked box30129_13_gram187_checked

private def box30129_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram184_right.bind (run row30129Orientation.signs 31 0x542142b882b521b5b285b194b2849154b48254828542425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b285859291829852))).map Grid.toRows)
private def box30129_13_gram196_run0 : Option (Grid 12) := box30129_13_gram196_run0Rows.map Grid.ofRows
private theorem box30129_13_gram196_run0_eq : (box30129_13_gram184_right.bind (run row30129Orientation.signs 31 0x542142b882b521b5b285b194b2849154b48254828542425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b285859291829852)) = box30129_13_gram196_run0 := by decide +kernel

private theorem box30129_13_gram196_run : box30129_13_gram184_right.bind (run row30129Orientation.signs 31 0x542142b882b521b5b285b194b2849154b48254828542425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b285859291829852) = box30129_13_gram196_run0 :=
  box30129_13_gram196_run0_eq

def box30129_13_gram196 : Tree 12 := .close 31 0x542142b882b521b5b285b194b2849154b48254828542425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b285859291829852
private theorem box30129_13_gram196_checked : box30129_13_gram196.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram184_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram196_run (by decide +kernel)

def box30129_13_gram184 : Tree 12 := .split 3 0xb48581a4a451 2 8 (-2090895571509) box30129_13_gram185 box30129_13_gram196
private theorem box30129_13_gram184_checked : box30129_13_gram184.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram174_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram184_run box30129_13_gram184_left_eq box30129_13_gram184_right_eq box30129_13_gram185_checked box30129_13_gram196_checked

def box30129_13_gram174 : Tree 12 := .split 0 0x0 4 5 (117210918677219) box30129_13_gram175 box30129_13_gram184
theorem box30129_13_gram174_checked : box30129_13_gram174.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram174_run box30129_13_gram174_left_eq box30129_13_gram174_right_eq box30129_13_gram175_checked box30129_13_gram184_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
