module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

/-! # Gram checks for row 30129 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_12_gram156_run : box30129_12_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram0_right

private def box30129_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram0_right 0 0 4 5 (117166467163331) false).map Grid.toRows)
private def box30129_12_gram156_left : Option (Grid 12) := box30129_12_gram156_leftRows.map Grid.ofRows
private theorem box30129_12_gram156_left_eq : splitChild? row30129Orientation.signs box30129_12_gram0_right 0 0 4 5 (117166467163331) false = box30129_12_gram156_left := by decide +kernel

private def box30129_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram0_right 0 0 4 5 (117166467163331) true).map Grid.toRows)
private def box30129_12_gram156_right : Option (Grid 12) := box30129_12_gram156_rightRows.map Grid.ofRows
private theorem box30129_12_gram156_right_eq : splitChild? row30129Orientation.signs box30129_12_gram0_right 0 0 4 5 (117166467163331) true = box30129_12_gram156_right := by decide +kernel

private def box30129_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram156_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_12_gram157_run0 : Option (Grid 12) := box30129_12_gram157_run0Rows.map Grid.ofRows
private theorem box30129_12_gram157_run0_eq : (box30129_12_gram156_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_12_gram157_run0 := by decide +kernel

private theorem box30129_12_gram157_run : box30129_12_gram156_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_12_gram157_run0 :=
  box30129_12_gram157_run0_eq

private def box30129_12_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram157_run0 0 0 2 8 (791826108511) false).map Grid.toRows)
private def box30129_12_gram157_left : Option (Grid 12) := box30129_12_gram157_leftRows.map Grid.ofRows
private theorem box30129_12_gram157_left_eq : splitChild? row30129Orientation.signs box30129_12_gram157_run0 0 0 2 8 (791826108511) false = box30129_12_gram157_left := by decide +kernel

private def box30129_12_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram157_run0 0 0 2 8 (791826108511) true).map Grid.toRows)
private def box30129_12_gram157_right : Option (Grid 12) := box30129_12_gram157_rightRows.map Grid.ofRows
private theorem box30129_12_gram157_right_eq : splitChild? row30129Orientation.signs box30129_12_gram157_run0 0 0 2 8 (791826108511) true = box30129_12_gram157_right := by decide +kernel

private def box30129_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram157_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_12_gram158_run0 : Option (Grid 12) := box30129_12_gram158_run0Rows.map Grid.ofRows
private theorem box30129_12_gram158_run0_eq : (box30129_12_gram157_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_12_gram158_run0 := by decide +kernel

private theorem box30129_12_gram158_run : box30129_12_gram157_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_12_gram158_run0 :=
  box30129_12_gram158_run0_eq

private def box30129_12_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram158_run0 0 0 5 8 (-85982480814152) false).map Grid.toRows)
private def box30129_12_gram158_left : Option (Grid 12) := box30129_12_gram158_leftRows.map Grid.ofRows
private theorem box30129_12_gram158_left_eq : splitChild? row30129Orientation.signs box30129_12_gram158_run0 0 0 5 8 (-85982480814152) false = box30129_12_gram158_left := by decide +kernel

private def box30129_12_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram158_run0 0 0 5 8 (-85982480814152) true).map Grid.toRows)
private def box30129_12_gram158_right : Option (Grid 12) := box30129_12_gram158_rightRows.map Grid.ofRows
private theorem box30129_12_gram158_right_eq : splitChild? row30129Orientation.signs box30129_12_gram158_run0 0 0 5 8 (-85982480814152) true = box30129_12_gram158_right := by decide +kernel

private def box30129_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram158_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852))).map Grid.toRows)
private def box30129_12_gram159_run0 : Option (Grid 12) := box30129_12_gram159_run0Rows.map Grid.ofRows
private theorem box30129_12_gram159_run0_eq : (box30129_12_gram158_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852)) = box30129_12_gram159_run0 := by decide +kernel

private theorem box30129_12_gram159_run : box30129_12_gram158_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852) = box30129_12_gram159_run0 :=
  box30129_12_gram159_run0_eq

def box30129_12_gram159 : Tree 12 := .close 20 0x82b5b2844251542142b882b52194b2845492425142b8b2852194549285ba42b8b498ba85b2859852
private theorem box30129_12_gram159_checked : box30129_12_gram159.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram158_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram159_run (by decide +kernel)

private def box30129_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram158_right.bind (run row30129Orientation.signs 3 0x219442b8b285))).map Grid.toRows)
private def box30129_12_gram160_run0 : Option (Grid 12) := box30129_12_gram160_run0Rows.map Grid.ofRows
private theorem box30129_12_gram160_run0_eq : (box30129_12_gram158_right.bind (run row30129Orientation.signs 3 0x219442b8b285)) = box30129_12_gram160_run0 := by decide +kernel

private theorem box30129_12_gram160_run : box30129_12_gram158_right.bind (run row30129Orientation.signs 3 0x219442b8b285) = box30129_12_gram160_run0 :=
  box30129_12_gram160_run0_eq

private def box30129_12_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram160_run0 0 0 4 5 (73909542334549) false).map Grid.toRows)
private def box30129_12_gram160_left : Option (Grid 12) := box30129_12_gram160_leftRows.map Grid.ofRows
private theorem box30129_12_gram160_left_eq : splitChild? row30129Orientation.signs box30129_12_gram160_run0 0 0 4 5 (73909542334549) false = box30129_12_gram160_left := by decide +kernel

private def box30129_12_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram160_run0 0 0 4 5 (73909542334549) true).map Grid.toRows)
private def box30129_12_gram160_right : Option (Grid 12) := box30129_12_gram160_rightRows.map Grid.ofRows
private theorem box30129_12_gram160_right_eq : splitChild? row30129Orientation.signs box30129_12_gram160_run0 0 0 4 5 (73909542334549) true = box30129_12_gram160_right := by decide +kernel

private def box30129_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram160_left.bind (run row30129Orientation.signs 5 0xb984984242b84295b485))).map Grid.toRows)
private def box30129_12_gram161_run0 : Option (Grid 12) := box30129_12_gram161_run0Rows.map Grid.ofRows
private theorem box30129_12_gram161_run0_eq : (box30129_12_gram160_left.bind (run row30129Orientation.signs 5 0xb984984242b84295b485)) = box30129_12_gram161_run0 := by decide +kernel

private theorem box30129_12_gram161_run : box30129_12_gram160_left.bind (run row30129Orientation.signs 5 0xb984984242b84295b485) = box30129_12_gram161_run0 :=
  box30129_12_gram161_run0_eq

def box30129_12_gram161 : Tree 12 := .close 5 0xb984984242b84295b485
private theorem box30129_12_gram161_checked : box30129_12_gram161.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram160_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram161_run (by decide +kernel)

private def box30129_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram160_right.bind (run row30129Orientation.signs 11 0x4251219442b8b4989842425142b8b485219491544251))).map Grid.toRows)
private def box30129_12_gram162_run0 : Option (Grid 12) := box30129_12_gram162_run0Rows.map Grid.ofRows
private theorem box30129_12_gram162_run0_eq : (box30129_12_gram160_right.bind (run row30129Orientation.signs 11 0x4251219442b8b4989842425142b8b485219491544251)) = box30129_12_gram162_run0 := by decide +kernel

private theorem box30129_12_gram162_run : box30129_12_gram160_right.bind (run row30129Orientation.signs 11 0x4251219442b8b4989842425142b8b485219491544251) = box30129_12_gram162_run0 :=
  box30129_12_gram162_run0_eq

private def box30129_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram162_run0 0 0 2 8 (-34105236564348) false).map Grid.toRows)
private def box30129_12_gram162_left : Option (Grid 12) := box30129_12_gram162_leftRows.map Grid.ofRows
private theorem box30129_12_gram162_left_eq : splitChild? row30129Orientation.signs box30129_12_gram162_run0 0 0 2 8 (-34105236564348) false = box30129_12_gram162_left := by decide +kernel

private def box30129_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram162_run0 0 0 2 8 (-34105236564348) true).map Grid.toRows)
private def box30129_12_gram162_right : Option (Grid 12) := box30129_12_gram162_rightRows.map Grid.ofRows
private theorem box30129_12_gram162_right_eq : splitChild? row30129Orientation.signs box30129_12_gram162_run0 0 0 2 8 (-34105236564348) true = box30129_12_gram162_right := by decide +kernel

private def box30129_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram162_left.bind (run row30129Orientation.signs 8 0xb84282b942b8b498b298b284984242b8))).map Grid.toRows)
private def box30129_12_gram163_run0 : Option (Grid 12) := box30129_12_gram163_run0Rows.map Grid.ofRows
private theorem box30129_12_gram163_run0_eq : (box30129_12_gram162_left.bind (run row30129Orientation.signs 8 0xb84282b942b8b498b298b284984242b8)) = box30129_12_gram163_run0 := by decide +kernel

private theorem box30129_12_gram163_run : box30129_12_gram162_left.bind (run row30129Orientation.signs 8 0xb84282b942b8b498b298b284984242b8) = box30129_12_gram163_run0 :=
  box30129_12_gram163_run0_eq

def box30129_12_gram163 : Tree 12 := .close 8 0xb84282b942b8b498b298b284984242b8
private theorem box30129_12_gram163_checked : box30129_12_gram163.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram162_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram163_run (by decide +kernel)

private def box30129_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram162_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284))).map Grid.toRows)
private def box30129_12_gram164_run0 : Option (Grid 12) := box30129_12_gram164_run0Rows.map Grid.ofRows
private theorem box30129_12_gram164_run0_eq : (box30129_12_gram162_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284)) = box30129_12_gram164_run0 := by decide +kernel

private theorem box30129_12_gram164_run : box30129_12_gram162_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284) = box30129_12_gram164_run0 :=
  box30129_12_gram164_run0_eq

def box30129_12_gram164 : Tree 12 := .close 4 0x42b882b5b285b284
private theorem box30129_12_gram164_checked : box30129_12_gram164.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram162_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram164_run (by decide +kernel)

def box30129_12_gram162 : Tree 12 := .split 11 0x4251219442b8b4989842425142b8b485219491544251 2 8 (-34105236564348) box30129_12_gram163 box30129_12_gram164
private theorem box30129_12_gram162_checked : box30129_12_gram162.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram160_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram162_run box30129_12_gram162_left_eq box30129_12_gram162_right_eq box30129_12_gram163_checked box30129_12_gram164_checked

def box30129_12_gram160 : Tree 12 := .split 3 0x219442b8b285 4 5 (73909542334549) box30129_12_gram161 box30129_12_gram162
private theorem box30129_12_gram160_checked : box30129_12_gram160.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram158_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram160_run box30129_12_gram160_left_eq box30129_12_gram160_right_eq box30129_12_gram161_checked box30129_12_gram162_checked

def box30129_12_gram158 : Tree 12 := .split 1 0x9852 5 8 (-85982480814152) box30129_12_gram159 box30129_12_gram160
private theorem box30129_12_gram158_checked : box30129_12_gram158.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram157_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram158_run box30129_12_gram158_left_eq box30129_12_gram158_right_eq box30129_12_gram159_checked box30129_12_gram160_checked

private def box30129_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram157_right.bind (run row30129Orientation.signs 24 0x84b2b4824251542142b882b521b5b294b19421945492425142b9b498b285219485b25492984242b8b498b28585929852))).map Grid.toRows)
private def box30129_12_gram165_run0 : Option (Grid 12) := box30129_12_gram165_run0Rows.map Grid.ofRows
private theorem box30129_12_gram165_run0_eq : (box30129_12_gram157_right.bind (run row30129Orientation.signs 24 0x84b2b4824251542142b882b521b5b294b19421945492425142b9b498b285219485b25492984242b8b498b28585929852)) = box30129_12_gram165_run0 := by decide +kernel

private theorem box30129_12_gram165_run : box30129_12_gram157_right.bind (run row30129Orientation.signs 24 0x84b2b4824251542142b882b521b5b294b19421945492425142b9b498b285219485b25492984242b8b498b28585929852) = box30129_12_gram165_run0 :=
  box30129_12_gram165_run0_eq

def box30129_12_gram165 : Tree 12 := .close 24 0x84b2b4824251542142b882b521b5b294b19421945492425142b9b498b285219485b25492984242b8b498b28585929852
private theorem box30129_12_gram165_checked : box30129_12_gram165.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram157_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram165_run (by decide +kernel)

def box30129_12_gram157 : Tree 12 := .split 3 0xb49542959154 2 8 (791826108511) box30129_12_gram158 box30129_12_gram165
private theorem box30129_12_gram157_checked : box30129_12_gram157.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram156_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram157_run box30129_12_gram157_left_eq box30129_12_gram157_right_eq box30129_12_gram158_checked box30129_12_gram165_checked

private def box30129_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram156_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_12_gram166_run0 : Option (Grid 12) := box30129_12_gram166_run0Rows.map Grid.ofRows
private theorem box30129_12_gram166_run0_eq : (box30129_12_gram156_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_12_gram166_run0 := by decide +kernel

private theorem box30129_12_gram166_run : box30129_12_gram156_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_12_gram166_run0 :=
  box30129_12_gram166_run0_eq

private def box30129_12_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram166_run0 0 0 2 8 (791826108511) false).map Grid.toRows)
private def box30129_12_gram166_left : Option (Grid 12) := box30129_12_gram166_leftRows.map Grid.ofRows
private theorem box30129_12_gram166_left_eq : splitChild? row30129Orientation.signs box30129_12_gram166_run0 0 0 2 8 (791826108511) false = box30129_12_gram166_left := by decide +kernel

private def box30129_12_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram166_run0 0 0 2 8 (791826108511) true).map Grid.toRows)
private def box30129_12_gram166_right : Option (Grid 12) := box30129_12_gram166_rightRows.map Grid.ofRows
private theorem box30129_12_gram166_right_eq : splitChild? row30129Orientation.signs box30129_12_gram166_run0 0 0 2 8 (791826108511) true = box30129_12_gram166_right := by decide +kernel

private theorem box30129_12_gram167_run : box30129_12_gram166_left.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram166_left :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram166_left

private def box30129_12_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram166_left 0 0 5 8 (-85982480814152) false).map Grid.toRows)
private def box30129_12_gram167_left : Option (Grid 12) := box30129_12_gram167_leftRows.map Grid.ofRows
private theorem box30129_12_gram167_left_eq : splitChild? row30129Orientation.signs box30129_12_gram166_left 0 0 5 8 (-85982480814152) false = box30129_12_gram167_left := by decide +kernel

private def box30129_12_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram166_left 0 0 5 8 (-85982480814152) true).map Grid.toRows)
private def box30129_12_gram167_right : Option (Grid 12) := box30129_12_gram167_rightRows.map Grid.ofRows
private theorem box30129_12_gram167_right_eq : splitChild? row30129Orientation.signs box30129_12_gram166_left 0 0 5 8 (-85982480814152) true = box30129_12_gram167_right := by decide +kernel

private def box30129_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram167_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_12_gram168_run0 : Option (Grid 12) := box30129_12_gram168_run0Rows.map Grid.ofRows
private theorem box30129_12_gram168_run0_eq : (box30129_12_gram167_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_12_gram168_run0 := by decide +kernel

private theorem box30129_12_gram168_run : box30129_12_gram167_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_12_gram168_run0 :=
  box30129_12_gram168_run0_eq

def box30129_12_gram168 : Tree 12 := .close 1 0x8054
private theorem box30129_12_gram168_checked : box30129_12_gram168.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram167_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram168_run (by decide +kernel)

private def box30129_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram167_right.bind (run row30129Orientation.signs 2 0xb285a285))).map Grid.toRows)
private def box30129_12_gram169_run0 : Option (Grid 12) := box30129_12_gram169_run0Rows.map Grid.ofRows
private theorem box30129_12_gram169_run0_eq : (box30129_12_gram167_right.bind (run row30129Orientation.signs 2 0xb285a285)) = box30129_12_gram169_run0 := by decide +kernel

private theorem box30129_12_gram169_run : box30129_12_gram167_right.bind (run row30129Orientation.signs 2 0xb285a285) = box30129_12_gram169_run0 :=
  box30129_12_gram169_run0_eq

private def box30129_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram169_run0 0 0 4 5 (160423391992112) false).map Grid.toRows)
private def box30129_12_gram169_left : Option (Grid 12) := box30129_12_gram169_leftRows.map Grid.ofRows
private theorem box30129_12_gram169_left_eq : splitChild? row30129Orientation.signs box30129_12_gram169_run0 0 0 4 5 (160423391992112) false = box30129_12_gram169_left := by decide +kernel

private def box30129_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram169_run0 0 0 4 5 (160423391992112) true).map Grid.toRows)
private def box30129_12_gram169_right : Option (Grid 12) := box30129_12_gram169_rightRows.map Grid.ofRows
private theorem box30129_12_gram169_right_eq : splitChild? row30129Orientation.signs box30129_12_gram169_run0 0 0 4 5 (160423391992112) true = box30129_12_gram169_right := by decide +kernel

private def box30129_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram169_left.bind (run row30129Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box30129_12_gram170_run0 : Option (Grid 12) := box30129_12_gram170_run0Rows.map Grid.ofRows
private theorem box30129_12_gram170_run0_eq : (box30129_12_gram169_left.bind (run row30129Orientation.signs 2 0x91544251)) = box30129_12_gram170_run0 := by decide +kernel

private theorem box30129_12_gram170_run : box30129_12_gram169_left.bind (run row30129Orientation.signs 2 0x91544251) = box30129_12_gram170_run0 :=
  box30129_12_gram170_run0_eq

private def box30129_12_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram170_run0 0 0 2 8 (-34105236564348) false).map Grid.toRows)
private def box30129_12_gram170_left : Option (Grid 12) := box30129_12_gram170_leftRows.map Grid.ofRows
private theorem box30129_12_gram170_left_eq : splitChild? row30129Orientation.signs box30129_12_gram170_run0 0 0 2 8 (-34105236564348) false = box30129_12_gram170_left := by decide +kernel

private def box30129_12_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram170_run0 0 0 2 8 (-34105236564348) true).map Grid.toRows)
private def box30129_12_gram170_right : Option (Grid 12) := box30129_12_gram170_rightRows.map Grid.ofRows
private theorem box30129_12_gram170_right_eq : splitChild? row30129Orientation.signs box30129_12_gram170_run0 0 0 2 8 (-34105236564348) true = box30129_12_gram170_right := by decide +kernel

private def box30129_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram170_left.bind (run row30129Orientation.signs 16 0xb84242b8b498b29898b49842425142b8b498b2982198b28498424251219442b8))).map Grid.toRows)
private def box30129_12_gram171_run0 : Option (Grid 12) := box30129_12_gram171_run0Rows.map Grid.ofRows
private theorem box30129_12_gram171_run0_eq : (box30129_12_gram170_left.bind (run row30129Orientation.signs 16 0xb84242b8b498b29898b49842425142b8b498b2982198b28498424251219442b8)) = box30129_12_gram171_run0 := by decide +kernel

private theorem box30129_12_gram171_run : box30129_12_gram170_left.bind (run row30129Orientation.signs 16 0xb84242b8b498b29898b49842425142b8b498b2982198b28498424251219442b8) = box30129_12_gram171_run0 :=
  box30129_12_gram171_run0_eq

def box30129_12_gram171 : Tree 12 := .close 16 0xb84242b8b498b29898b49842425142b8b498b2982198b28498424251219442b8
private theorem box30129_12_gram171_checked : box30129_12_gram171.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram170_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram171_run (by decide +kernel)

private def box30129_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram170_right.bind (run row30129Orientation.signs 7 0xb9849842425142b82198b2859852))).map Grid.toRows)
private def box30129_12_gram172_run0 : Option (Grid 12) := box30129_12_gram172_run0Rows.map Grid.ofRows
private theorem box30129_12_gram172_run0_eq : (box30129_12_gram170_right.bind (run row30129Orientation.signs 7 0xb9849842425142b82198b2859852)) = box30129_12_gram172_run0 := by decide +kernel

private theorem box30129_12_gram172_run : box30129_12_gram170_right.bind (run row30129Orientation.signs 7 0xb9849842425142b82198b2859852) = box30129_12_gram172_run0 :=
  box30129_12_gram172_run0_eq

def box30129_12_gram172 : Tree 12 := .close 7 0xb9849842425142b82198b2859852
private theorem box30129_12_gram172_checked : box30129_12_gram172.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram170_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram172_run (by decide +kernel)

def box30129_12_gram170 : Tree 12 := .split 2 0x91544251 2 8 (-34105236564348) box30129_12_gram171 box30129_12_gram172
private theorem box30129_12_gram170_checked : box30129_12_gram170.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram169_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram170_run box30129_12_gram170_left_eq box30129_12_gram170_right_eq box30129_12_gram171_checked box30129_12_gram172_checked

private def box30129_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram169_right.bind (run row30129Orientation.signs 15 0x217472854251219872a57295428587a475a491a481a471a498549154a451))).map Grid.toRows)
private def box30129_12_gram173_run0 : Option (Grid 12) := box30129_12_gram173_run0Rows.map Grid.ofRows
private theorem box30129_12_gram173_run0_eq : (box30129_12_gram169_right.bind (run row30129Orientation.signs 15 0x217472854251219872a57295428587a475a491a481a471a498549154a451)) = box30129_12_gram173_run0 := by decide +kernel

private theorem box30129_12_gram173_run : box30129_12_gram169_right.bind (run row30129Orientation.signs 15 0x217472854251219872a57295428587a475a491a481a471a498549154a451) = box30129_12_gram173_run0 :=
  box30129_12_gram173_run0_eq

private def box30129_12_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram173_run0 0 0 2 8 (-34105236564348) false).map Grid.toRows)
private def box30129_12_gram173_left : Option (Grid 12) := box30129_12_gram173_leftRows.map Grid.ofRows
private theorem box30129_12_gram173_left_eq : splitChild? row30129Orientation.signs box30129_12_gram173_run0 0 0 2 8 (-34105236564348) false = box30129_12_gram173_left := by decide +kernel

private def box30129_12_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram173_run0 0 0 2 8 (-34105236564348) true).map Grid.toRows)
private def box30129_12_gram173_right : Option (Grid 12) := box30129_12_gram173_rightRows.map Grid.ofRows
private theorem box30129_12_gram173_right_eq : splitChild? row30129Orientation.signs box30129_12_gram173_run0 0 0 2 8 (-34105236564348) true = box30129_12_gram173_right := by decide +kernel

private theorem box30129_12_gram174_run : box30129_12_gram173_left.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram173_left :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram173_left

private def box30129_12_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram173_left 0 0 5 8 (-56285321149305) false).map Grid.toRows)
private def box30129_12_gram174_left : Option (Grid 12) := box30129_12_gram174_leftRows.map Grid.ofRows
private theorem box30129_12_gram174_left_eq : splitChild? row30129Orientation.signs box30129_12_gram173_left 0 0 5 8 (-56285321149305) false = box30129_12_gram174_left := by decide +kernel

private def box30129_12_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram173_left 0 0 5 8 (-56285321149305) true).map Grid.toRows)
private def box30129_12_gram174_right : Option (Grid 12) := box30129_12_gram174_rightRows.map Grid.ofRows
private theorem box30129_12_gram174_right_eq : splitChild? row30129Orientation.signs box30129_12_gram173_left 0 0 5 8 (-56285321149305) true = box30129_12_gram174_right := by decide +kernel

private def box30129_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram174_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_12_gram175_run0 : Option (Grid 12) := box30129_12_gram175_run0Rows.map Grid.ofRows
private theorem box30129_12_gram175_run0_eq : (box30129_12_gram174_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_12_gram175_run0 := by decide +kernel

private theorem box30129_12_gram175_run : box30129_12_gram174_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_12_gram175_run0 :=
  box30129_12_gram175_run0_eq

def box30129_12_gram175 : Tree 12 := .close 1 0x8054
private theorem box30129_12_gram175_checked : box30129_12_gram175.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram174_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram175_run (by decide +kernel)

private def box30129_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram174_right.bind (run row30129Orientation.signs 32 0x105250b1b581b1852185b184b0628152b052605250b1b581b2518541b285b185b1846582b0628152b05250b1b581b251b1852185b18486b2b0628152b052603285413210b498b284815242515021312032102185218442513120218421748152984242512174425172a5b285a2857285428521744251))).map Grid.toRows)
private def box30129_12_gram176_run0 : Option (Grid 12) := box30129_12_gram176_run0Rows.map Grid.ofRows
private theorem box30129_12_gram176_run0_eq : (box30129_12_gram174_right.bind (run row30129Orientation.signs 32 0x105250b1b581b1852185b184b0628152b052605250b1b581b2518541b285b185b1846582b0628152b05250b1b581b251b1852185b18486b2b0628152b052603285413210b498b284815242515021312032102185218442513120218421748152984242512174425172a5b285a2857285428521744251)) = box30129_12_gram176_run0 := by decide +kernel

private def box30129_12_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram176_run0.bind (run row30129Orientation.signs 27 0x105250b1b581b1852185b184b0628152b052605250b1b581b2518541b285b185b1846582b0628152b05250b1b581b251b1852185b184))).map Grid.toRows)
private def box30129_12_gram176_run32 : Option (Grid 12) := box30129_12_gram176_run32Rows.map Grid.ofRows
private theorem box30129_12_gram176_run32_eq : (box30129_12_gram176_run0.bind (run row30129Orientation.signs 27 0x105250b1b581b1852185b184b0628152b052605250b1b581b2518541b285b185b1846582b0628152b05250b1b581b251b1852185b184)) = box30129_12_gram176_run32 := by decide +kernel

private theorem box30129_12_gram176_run : box30129_12_gram174_right.bind (run row30129Orientation.signs 59 0x105250b1b581b1852185b184b0628152b052605250b1b581b2518541b285b185b1846582b0628152b05250b1b581b251b1852185b18486b2b0628152b052603285413210b498b284815242515021312032102185218442513120218421748152984242512174425172a5b285a2857285428521744251) = box30129_12_gram176_run32 :=
  run_from_eq row30129Orientation.signs 32 27 0x105250b1b581b1852185b184b0628152b052605250b1b581b2518541b285b185b1846582b0628152b05250b1b581b251b1852185b18486b2b0628152b052603285413210b498b284815242515021312032102185218442513120218421748152984242512174425172a5b285a2857285428521744251 box30129_12_gram176_run0_eq (box30129_12_gram176_run32_eq)

def box30129_12_gram176 : Tree 12 := .close 59 0x105250b1b581b1852185b184b0628152b052605250b1b581b2518541b285b185b1846582b0628152b05250b1b581b251b1852185b18486b2b0628152b052603285413210b498b284815242515021312032102185218442513120218421748152984242512174425172a5b285a2857285428521744251
private theorem box30129_12_gram176_checked : box30129_12_gram176.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram174_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram176_run (by decide +kernel)

def box30129_12_gram174 : Tree 12 := .split 0 0x0 5 8 (-56285321149305) box30129_12_gram175 box30129_12_gram176
private theorem box30129_12_gram174_checked : box30129_12_gram174.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram173_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram174_run box30129_12_gram174_left_eq box30129_12_gram174_right_eq box30129_12_gram175_checked box30129_12_gram176_checked

private def box30129_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram173_right.bind (run row30129Orientation.signs 13 0x9821219491545482918298424251219842859185819298424251))).map Grid.toRows)
private def box30129_12_gram177_run0 : Option (Grid 12) := box30129_12_gram177_run0Rows.map Grid.ofRows
private theorem box30129_12_gram177_run0_eq : (box30129_12_gram173_right.bind (run row30129Orientation.signs 13 0x9821219491545482918298424251219842859185819298424251)) = box30129_12_gram177_run0 := by decide +kernel

private theorem box30129_12_gram177_run : box30129_12_gram173_right.bind (run row30129Orientation.signs 13 0x9821219491545482918298424251219842859185819298424251) = box30129_12_gram177_run0 :=
  box30129_12_gram177_run0_eq

def box30129_12_gram177 : Tree 12 := .close 13 0x9821219491545482918298424251219842859185819298424251
private theorem box30129_12_gram177_checked : box30129_12_gram177.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram173_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram177_run (by decide +kernel)

def box30129_12_gram173 : Tree 12 := .split 15 0x217472854251219872a57295428587a475a491a481a471a498549154a451 2 8 (-34105236564348) box30129_12_gram174 box30129_12_gram177
private theorem box30129_12_gram173_checked : box30129_12_gram173.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram169_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram173_run box30129_12_gram173_left_eq box30129_12_gram173_right_eq box30129_12_gram174_checked box30129_12_gram177_checked

def box30129_12_gram169 : Tree 12 := .split 2 0xb285a285 4 5 (160423391992112) box30129_12_gram170 box30129_12_gram173
private theorem box30129_12_gram169_checked : box30129_12_gram169.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram167_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram169_run box30129_12_gram169_left_eq box30129_12_gram169_right_eq box30129_12_gram170_checked box30129_12_gram173_checked

def box30129_12_gram167 : Tree 12 := .split 0 0x0 5 8 (-85982480814152) box30129_12_gram168 box30129_12_gram169
private theorem box30129_12_gram167_checked : box30129_12_gram167.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram166_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram167_run box30129_12_gram167_left_eq box30129_12_gram167_right_eq box30129_12_gram168_checked box30129_12_gram169_checked

private def box30129_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram166_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b294b4829842425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b28598b2859291829852))).map Grid.toRows)
private def box30129_12_gram178_run0 : Option (Grid 12) := box30129_12_gram178_run0Rows.map Grid.ofRows
private theorem box30129_12_gram178_run0_eq : (box30129_12_gram166_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b294b4829842425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b28598b2859291829852)) = box30129_12_gram178_run0 := by decide +kernel

private theorem box30129_12_gram178_run : box30129_12_gram166_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b294b4829842425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b28598b2859291829852) = box30129_12_gram178_run0 :=
  box30129_12_gram178_run0_eq

def box30129_12_gram178 : Tree 12 := .close 27 0x42b8b29882b5b294b4829842425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b28598b2859291829852
private theorem box30129_12_gram178_checked : box30129_12_gram178.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram166_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram178_run (by decide +kernel)

def box30129_12_gram166 : Tree 12 := .split 3 0xb48581a4a451 2 8 (791826108511) box30129_12_gram167 box30129_12_gram178
private theorem box30129_12_gram166_checked : box30129_12_gram166.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram156_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram166_run box30129_12_gram166_left_eq box30129_12_gram166_right_eq box30129_12_gram167_checked box30129_12_gram178_checked

def box30129_12_gram156 : Tree 12 := .split 0 0x0 4 5 (117166467163331) box30129_12_gram157 box30129_12_gram166
theorem box30129_12_gram156_checked : box30129_12_gram156.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram156_run box30129_12_gram156_left_eq box30129_12_gram156_right_eq box30129_12_gram157_checked box30129_12_gram166_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
