module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds

/-! # Gram checks for row 30129 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_2_gram108_run : box30129_2_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram0_right

private def box30129_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram0_right 0 0 4 5 (112690954108126) false).map Grid.toRows)
private def box30129_2_gram108_left : Option (Grid 12) := box30129_2_gram108_leftRows.map Grid.ofRows
private theorem box30129_2_gram108_left_eq : splitChild? row30129Orientation.signs box30129_2_gram0_right 0 0 4 5 (112690954108126) false = box30129_2_gram108_left := by decide +kernel

private def box30129_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram0_right 0 0 4 5 (112690954108126) true).map Grid.toRows)
private def box30129_2_gram108_right : Option (Grid 12) := box30129_2_gram108_rightRows.map Grid.ofRows
private theorem box30129_2_gram108_right_eq : splitChild? row30129Orientation.signs box30129_2_gram0_right 0 0 4 5 (112690954108126) true = box30129_2_gram108_right := by decide +kernel

private def box30129_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram108_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_2_gram109_run0 : Option (Grid 12) := box30129_2_gram109_run0Rows.map Grid.ofRows
private theorem box30129_2_gram109_run0_eq : (box30129_2_gram108_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_2_gram109_run0 := by decide +kernel

private theorem box30129_2_gram109_run : box30129_2_gram108_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_2_gram109_run0 :=
  box30129_2_gram109_run0_eq

private def box30129_2_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram109_run0 0 0 2 8 (27131613128114) false).map Grid.toRows)
private def box30129_2_gram109_left : Option (Grid 12) := box30129_2_gram109_leftRows.map Grid.ofRows
private theorem box30129_2_gram109_left_eq : splitChild? row30129Orientation.signs box30129_2_gram109_run0 0 0 2 8 (27131613128114) false = box30129_2_gram109_left := by decide +kernel

private def box30129_2_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram109_run0 0 0 2 8 (27131613128114) true).map Grid.toRows)
private def box30129_2_gram109_right : Option (Grid 12) := box30129_2_gram109_rightRows.map Grid.ofRows
private theorem box30129_2_gram109_right_eq : splitChild? row30129Orientation.signs box30129_2_gram109_run0 0 0 2 8 (27131613128114) true = box30129_2_gram109_right := by decide +kernel

private def box30129_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram109_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_2_gram110_run0 : Option (Grid 12) := box30129_2_gram110_run0Rows.map Grid.ofRows
private theorem box30129_2_gram110_run0_eq : (box30129_2_gram109_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_2_gram110_run0 := by decide +kernel

private theorem box30129_2_gram110_run : box30129_2_gram109_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_2_gram110_run0 :=
  box30129_2_gram110_run0_eq

private def box30129_2_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram110_run0 0 0 5 8 (-79768569778822) false).map Grid.toRows)
private def box30129_2_gram110_left : Option (Grid 12) := box30129_2_gram110_leftRows.map Grid.ofRows
private theorem box30129_2_gram110_left_eq : splitChild? row30129Orientation.signs box30129_2_gram110_run0 0 0 5 8 (-79768569778822) false = box30129_2_gram110_left := by decide +kernel

private def box30129_2_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram110_run0 0 0 5 8 (-79768569778822) true).map Grid.toRows)
private def box30129_2_gram110_right : Option (Grid 12) := box30129_2_gram110_rightRows.map Grid.ofRows
private theorem box30129_2_gram110_right_eq : splitChild? row30129Orientation.signs box30129_2_gram110_run0 0 0 5 8 (-79768569778822) true = box30129_2_gram110_right := by decide +kernel

private def box30129_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram110_left.bind (run row30129Orientation.signs 22 0x5241542142b882b52194b2845492425142b882b5b285b284549242512194549285ba42b8b498ba85b2859852))).map Grid.toRows)
private def box30129_2_gram111_run0 : Option (Grid 12) := box30129_2_gram111_run0Rows.map Grid.ofRows
private theorem box30129_2_gram111_run0_eq : (box30129_2_gram110_left.bind (run row30129Orientation.signs 22 0x5241542142b882b52194b2845492425142b882b5b285b284549242512194549285ba42b8b498ba85b2859852)) = box30129_2_gram111_run0 := by decide +kernel

private theorem box30129_2_gram111_run : box30129_2_gram110_left.bind (run row30129Orientation.signs 22 0x5241542142b882b52194b2845492425142b882b5b285b284549242512194549285ba42b8b498ba85b2859852) = box30129_2_gram111_run0 :=
  box30129_2_gram111_run0_eq

def box30129_2_gram111 : Tree 12 := .close 22 0x5241542142b882b52194b2845492425142b882b5b285b284549242512194549285ba42b8b498ba85b2859852
private theorem box30129_2_gram111_checked : box30129_2_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram110_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram111_run (by decide +kernel)

private def box30129_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram110_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285))).map Grid.toRows)
private def box30129_2_gram112_run0 : Option (Grid 12) := box30129_2_gram112_run0Rows.map Grid.ofRows
private theorem box30129_2_gram112_run0_eq : (box30129_2_gram110_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285)) = box30129_2_gram112_run0 := by decide +kernel

private theorem box30129_2_gram112_run : box30129_2_gram110_right.bind (run row30129Orientation.signs 5 0x219442b8ba85b285a285) = box30129_2_gram112_run0 :=
  box30129_2_gram112_run0_eq

private def box30129_2_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram112_run0 0 0 4 5 (66588335732533) false).map Grid.toRows)
private def box30129_2_gram112_left : Option (Grid 12) := box30129_2_gram112_leftRows.map Grid.ofRows
private theorem box30129_2_gram112_left_eq : splitChild? row30129Orientation.signs box30129_2_gram112_run0 0 0 4 5 (66588335732533) false = box30129_2_gram112_left := by decide +kernel

private def box30129_2_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram112_run0 0 0 4 5 (66588335732533) true).map Grid.toRows)
private def box30129_2_gram112_right : Option (Grid 12) := box30129_2_gram112_rightRows.map Grid.ofRows
private theorem box30129_2_gram112_right_eq : splitChild? row30129Orientation.signs box30129_2_gram112_run0 0 0 4 5 (66588335732533) true = box30129_2_gram112_right := by decide +kernel

private def box30129_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram112_left.bind (run row30129Orientation.signs 10 0xb874b7548754854254b942b8b4954295b4857594))).map Grid.toRows)
private def box30129_2_gram113_run0 : Option (Grid 12) := box30129_2_gram113_run0Rows.map Grid.ofRows
private theorem box30129_2_gram113_run0_eq : (box30129_2_gram112_left.bind (run row30129Orientation.signs 10 0xb874b7548754854254b942b8b4954295b4857594)) = box30129_2_gram113_run0 := by decide +kernel

private theorem box30129_2_gram113_run : box30129_2_gram112_left.bind (run row30129Orientation.signs 10 0xb874b7548754854254b942b8b4954295b4857594) = box30129_2_gram113_run0 :=
  box30129_2_gram113_run0_eq

def box30129_2_gram113 : Tree 12 := .close 10 0xb874b7548754854254b942b8b4954295b4857594
private theorem box30129_2_gram113_checked : box30129_2_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram112_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram113_run (by decide +kernel)

private def box30129_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram112_right.bind (run row30129Orientation.signs 32 0xb9849842425182b954b842b8b498b2982194b2849842425154b842a8b4982198a2b581a4b284915498424251a4b854b8b49821989842425142b8b498219898424251))).map Grid.toRows)
private def box30129_2_gram114_run0 : Option (Grid 12) := box30129_2_gram114_run0Rows.map Grid.ofRows
private theorem box30129_2_gram114_run0_eq : (box30129_2_gram112_right.bind (run row30129Orientation.signs 32 0xb9849842425182b954b842b8b498b2982194b2849842425154b842a8b4982198a2b581a4b284915498424251a4b854b8b49821989842425142b8b498219898424251)) = box30129_2_gram114_run0 := by decide +kernel

private def box30129_2_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram114_run0.bind (run row30129Orientation.signs 1 0xb984))).map Grid.toRows)
private def box30129_2_gram114_run32 : Option (Grid 12) := box30129_2_gram114_run32Rows.map Grid.ofRows
private theorem box30129_2_gram114_run32_eq : (box30129_2_gram114_run0.bind (run row30129Orientation.signs 1 0xb984)) = box30129_2_gram114_run32 := by decide +kernel

private theorem box30129_2_gram114_run : box30129_2_gram112_right.bind (run row30129Orientation.signs 33 0xb9849842425182b954b842b8b498b2982194b2849842425154b842a8b4982198a2b581a4b284915498424251a4b854b8b49821989842425142b8b498219898424251) = box30129_2_gram114_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0xb9849842425182b954b842b8b498b2982194b2849842425154b842a8b4982198a2b581a4b284915498424251a4b854b8b49821989842425142b8b498219898424251 box30129_2_gram114_run0_eq (box30129_2_gram114_run32_eq)

def box30129_2_gram114 : Tree 12 := .close 33 0xb9849842425182b954b842b8b498b2982194b2849842425154b842a8b4982198a2b581a4b284915498424251a4b854b8b49821989842425142b8b498219898424251
private theorem box30129_2_gram114_checked : box30129_2_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram112_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram114_run (by decide +kernel)

def box30129_2_gram112 : Tree 12 := .split 5 0x219442b8ba85b285a285 4 5 (66588335732533) box30129_2_gram113 box30129_2_gram114
private theorem box30129_2_gram112_checked : box30129_2_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram110_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram112_run box30129_2_gram112_left_eq box30129_2_gram112_right_eq box30129_2_gram113_checked box30129_2_gram114_checked

def box30129_2_gram110 : Tree 12 := .split 1 0x9852 5 8 (-79768569778822) box30129_2_gram111 box30129_2_gram112
private theorem box30129_2_gram110_checked : box30129_2_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram109_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram110_run box30129_2_gram110_left_eq box30129_2_gram110_right_eq box30129_2_gram111_checked box30129_2_gram112_checked

private def box30129_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram109_right.bind (run row30129Orientation.signs 20 0x5241542121b5b285859421945492b152984242b942a8b285a285b1948592a4b8b49898b2ba829852))).map Grid.toRows)
private def box30129_2_gram115_run0 : Option (Grid 12) := box30129_2_gram115_run0Rows.map Grid.ofRows
private theorem box30129_2_gram115_run0_eq : (box30129_2_gram109_right.bind (run row30129Orientation.signs 20 0x5241542121b5b285859421945492b152984242b942a8b285a285b1948592a4b8b49898b2ba829852)) = box30129_2_gram115_run0 := by decide +kernel

private theorem box30129_2_gram115_run : box30129_2_gram109_right.bind (run row30129Orientation.signs 20 0x5241542121b5b285859421945492b152984242b942a8b285a285b1948592a4b8b49898b2ba829852) = box30129_2_gram115_run0 :=
  box30129_2_gram115_run0_eq

def box30129_2_gram115 : Tree 12 := .close 20 0x5241542121b5b285859421945492b152984242b942a8b285a285b1948592a4b8b49898b2ba829852
private theorem box30129_2_gram115_checked : box30129_2_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram109_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram115_run (by decide +kernel)

def box30129_2_gram109 : Tree 12 := .split 3 0xb49542959154 2 8 (27131613128114) box30129_2_gram110 box30129_2_gram115
private theorem box30129_2_gram109_checked : box30129_2_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram108_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram109_run box30129_2_gram109_left_eq box30129_2_gram109_right_eq box30129_2_gram110_checked box30129_2_gram115_checked

private def box30129_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram108_right.bind (run row30129Orientation.signs 3 0x42a881a4a451))).map Grid.toRows)
private def box30129_2_gram116_run0 : Option (Grid 12) := box30129_2_gram116_run0Rows.map Grid.ofRows
private theorem box30129_2_gram116_run0_eq : (box30129_2_gram108_right.bind (run row30129Orientation.signs 3 0x42a881a4a451)) = box30129_2_gram116_run0 := by decide +kernel

private theorem box30129_2_gram116_run : box30129_2_gram108_right.bind (run row30129Orientation.signs 3 0x42a881a4a451) = box30129_2_gram116_run0 :=
  box30129_2_gram116_run0_eq

private def box30129_2_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram116_run0 0 0 2 8 (27131613128114) false).map Grid.toRows)
private def box30129_2_gram116_left : Option (Grid 12) := box30129_2_gram116_leftRows.map Grid.ofRows
private theorem box30129_2_gram116_left_eq : splitChild? row30129Orientation.signs box30129_2_gram116_run0 0 0 2 8 (27131613128114) false = box30129_2_gram116_left := by decide +kernel

private def box30129_2_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram116_run0 0 0 2 8 (27131613128114) true).map Grid.toRows)
private def box30129_2_gram116_right : Option (Grid 12) := box30129_2_gram116_rightRows.map Grid.ofRows
private theorem box30129_2_gram116_right_eq : splitChild? row30129Orientation.signs box30129_2_gram116_run0 0 0 2 8 (27131613128114) true = box30129_2_gram116_right := by decide +kernel

private def box30129_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram116_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_2_gram117_run0 : Option (Grid 12) := box30129_2_gram117_run0Rows.map Grid.ofRows
private theorem box30129_2_gram117_run0_eq : (box30129_2_gram116_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_2_gram117_run0 := by decide +kernel

private theorem box30129_2_gram117_run : box30129_2_gram116_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_2_gram117_run0 :=
  box30129_2_gram117_run0_eq

private def box30129_2_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram117_run0 0 0 5 8 (-79768569778822) false).map Grid.toRows)
private def box30129_2_gram117_left : Option (Grid 12) := box30129_2_gram117_leftRows.map Grid.ofRows
private theorem box30129_2_gram117_left_eq : splitChild? row30129Orientation.signs box30129_2_gram117_run0 0 0 5 8 (-79768569778822) false = box30129_2_gram117_left := by decide +kernel

private def box30129_2_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram117_run0 0 0 5 8 (-79768569778822) true).map Grid.toRows)
private def box30129_2_gram117_right : Option (Grid 12) := box30129_2_gram117_rightRows.map Grid.ofRows
private theorem box30129_2_gram117_right_eq : splitChild? row30129Orientation.signs box30129_2_gram117_run0 0 0 5 8 (-79768569778822) true = box30129_2_gram117_right := by decide +kernel

private def box30129_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram117_left.bind (run row30129Orientation.signs 17 0x425142b8219882b5b285b2848254915454828542425154b82198b485428591859852))).map Grid.toRows)
private def box30129_2_gram118_run0 : Option (Grid 12) := box30129_2_gram118_run0Rows.map Grid.ofRows
private theorem box30129_2_gram118_run0_eq : (box30129_2_gram117_left.bind (run row30129Orientation.signs 17 0x425142b8219882b5b285b2848254915454828542425154b82198b485428591859852)) = box30129_2_gram118_run0 := by decide +kernel

private theorem box30129_2_gram118_run : box30129_2_gram117_left.bind (run row30129Orientation.signs 17 0x425142b8219882b5b285b2848254915454828542425154b82198b485428591859852) = box30129_2_gram118_run0 :=
  box30129_2_gram118_run0_eq

def box30129_2_gram118 : Tree 12 := .close 17 0x425142b8219882b5b285b2848254915454828542425154b82198b485428591859852
private theorem box30129_2_gram118_checked : box30129_2_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram117_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram118_run (by decide +kernel)

private def box30129_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram117_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_2_gram119_run0 : Option (Grid 12) := box30129_2_gram119_run0Rows.map Grid.ofRows
private theorem box30129_2_gram119_run0_eq : (box30129_2_gram117_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_2_gram119_run0 := by decide +kernel

private theorem box30129_2_gram119_run : box30129_2_gram117_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_2_gram119_run0 :=
  box30129_2_gram119_run0_eq

private def box30129_2_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram119_run0 0 0 4 5 (158793572483719) false).map Grid.toRows)
private def box30129_2_gram119_left : Option (Grid 12) := box30129_2_gram119_leftRows.map Grid.ofRows
private theorem box30129_2_gram119_left_eq : splitChild? row30129Orientation.signs box30129_2_gram119_run0 0 0 4 5 (158793572483719) false = box30129_2_gram119_left := by decide +kernel

private def box30129_2_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram119_run0 0 0 4 5 (158793572483719) true).map Grid.toRows)
private def box30129_2_gram119_right : Option (Grid 12) := box30129_2_gram119_rightRows.map Grid.ofRows
private theorem box30129_2_gram119_right_eq : splitChild? row30129Orientation.signs box30129_2_gram119_run0 0 0 4 5 (158793572483719) true = box30129_2_gram119_right := by decide +kernel

private def box30129_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram119_left.bind (run row30129Orientation.signs 3 0x425121989154))).map Grid.toRows)
private def box30129_2_gram120_run0 : Option (Grid 12) := box30129_2_gram120_run0Rows.map Grid.ofRows
private theorem box30129_2_gram120_run0_eq : (box30129_2_gram119_left.bind (run row30129Orientation.signs 3 0x425121989154)) = box30129_2_gram120_run0 := by decide +kernel

private theorem box30129_2_gram120_run : box30129_2_gram119_left.bind (run row30129Orientation.signs 3 0x425121989154) = box30129_2_gram120_run0 :=
  box30129_2_gram120_run0_eq

private def box30129_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram120_run0 0 0 2 8 (-11539687536457) false).map Grid.toRows)
private def box30129_2_gram120_left : Option (Grid 12) := box30129_2_gram120_leftRows.map Grid.ofRows
private theorem box30129_2_gram120_left_eq : splitChild? row30129Orientation.signs box30129_2_gram120_run0 0 0 2 8 (-11539687536457) false = box30129_2_gram120_left := by decide +kernel

private def box30129_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram120_run0 0 0 2 8 (-11539687536457) true).map Grid.toRows)
private def box30129_2_gram120_right : Option (Grid 12) := box30129_2_gram120_rightRows.map Grid.ofRows
private theorem box30129_2_gram120_right_eq : splitChild? row30129Orientation.signs box30129_2_gram120_run0 0 0 2 8 (-11539687536457) true = box30129_2_gram120_right := by decide +kernel

private def box30129_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram120_left.bind (run row30129Orientation.signs 10 0xb9849842425142b8b49821989842425121989852))).map Grid.toRows)
private def box30129_2_gram121_run0 : Option (Grid 12) := box30129_2_gram121_run0Rows.map Grid.ofRows
private theorem box30129_2_gram121_run0_eq : (box30129_2_gram120_left.bind (run row30129Orientation.signs 10 0xb9849842425142b8b49821989842425121989852)) = box30129_2_gram121_run0 := by decide +kernel

private theorem box30129_2_gram121_run : box30129_2_gram120_left.bind (run row30129Orientation.signs 10 0xb9849842425142b8b49821989842425121989852) = box30129_2_gram121_run0 :=
  box30129_2_gram121_run0_eq

def box30129_2_gram121 : Tree 12 := .close 10 0xb9849842425142b8b49821989842425121989852
private theorem box30129_2_gram121_checked : box30129_2_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram120_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram121_run (by decide +kernel)

private def box30129_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram120_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842))).map Grid.toRows)
private def box30129_2_gram122_run0 : Option (Grid 12) := box30129_2_gram122_run0Rows.map Grid.ofRows
private theorem box30129_2_gram122_run0_eq : (box30129_2_gram120_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842)) = box30129_2_gram122_run0 := by decide +kernel

private theorem box30129_2_gram122_run : box30129_2_gram120_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842) = box30129_2_gram122_run0 :=
  box30129_2_gram122_run0_eq

def box30129_2_gram122 : Tree 12 := .close 7 0xb284425142b8b4982198b2859842
private theorem box30129_2_gram122_checked : box30129_2_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram120_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram122_run (by decide +kernel)

def box30129_2_gram120 : Tree 12 := .split 3 0x425121989154 2 8 (-11539687536457) box30129_2_gram121 box30129_2_gram122
private theorem box30129_2_gram120_checked : box30129_2_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram119_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram120_run box30129_2_gram120_left_eq box30129_2_gram120_right_eq box30129_2_gram121_checked box30129_2_gram122_checked

private def box30129_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram119_right.bind (run row30129Orientation.signs 9 0x215050414051504181a49154a45140515041))).map Grid.toRows)
private def box30129_2_gram123_run0 : Option (Grid 12) := box30129_2_gram123_run0Rows.map Grid.ofRows
private theorem box30129_2_gram123_run0_eq : (box30129_2_gram119_right.bind (run row30129Orientation.signs 9 0x215050414051504181a49154a45140515041)) = box30129_2_gram123_run0 := by decide +kernel

private theorem box30129_2_gram123_run : box30129_2_gram119_right.bind (run row30129Orientation.signs 9 0x215050414051504181a49154a45140515041) = box30129_2_gram123_run0 :=
  box30129_2_gram123_run0_eq

private def box30129_2_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram123_run0 0 0 2 8 (-11539687536457) false).map Grid.toRows)
private def box30129_2_gram123_left : Option (Grid 12) := box30129_2_gram123_leftRows.map Grid.ofRows
private theorem box30129_2_gram123_left_eq : splitChild? row30129Orientation.signs box30129_2_gram123_run0 0 0 2 8 (-11539687536457) false = box30129_2_gram123_left := by decide +kernel

private def box30129_2_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram123_run0 0 0 2 8 (-11539687536457) true).map Grid.toRows)
private def box30129_2_gram123_right : Option (Grid 12) := box30129_2_gram123_rightRows.map Grid.ofRows
private theorem box30129_2_gram123_right_eq : splitChild? row30129Orientation.signs box30129_2_gram123_run0 0 0 2 8 (-11539687536457) true = box30129_2_gram123_right := by decide +kernel

private theorem box30129_2_gram124_run : box30129_2_gram123_left.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram123_left :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram123_left

private def box30129_2_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram123_left 0 0 5 8 (-47761049851354) false).map Grid.toRows)
private def box30129_2_gram124_left : Option (Grid 12) := box30129_2_gram124_leftRows.map Grid.ofRows
private theorem box30129_2_gram124_left_eq : splitChild? row30129Orientation.signs box30129_2_gram123_left 0 0 5 8 (-47761049851354) false = box30129_2_gram124_left := by decide +kernel

private def box30129_2_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram123_left 0 0 5 8 (-47761049851354) true).map Grid.toRows)
private def box30129_2_gram124_right : Option (Grid 12) := box30129_2_gram124_rightRows.map Grid.ofRows
private theorem box30129_2_gram124_right_eq : splitChild? row30129Orientation.signs box30129_2_gram123_left 0 0 5 8 (-47761049851354) true = box30129_2_gram124_right := by decide +kernel

private def box30129_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram124_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram125_run0 : Option (Grid 12) := box30129_2_gram125_run0Rows.map Grid.ofRows
private theorem box30129_2_gram125_run0_eq : (box30129_2_gram124_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram125_run0 := by decide +kernel

private theorem box30129_2_gram125_run : box30129_2_gram124_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram125_run0 :=
  box30129_2_gram125_run0_eq

def box30129_2_gram125 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram125_checked : box30129_2_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram124_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram125_run (by decide +kernel)

private def box30129_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram124_right.bind (run row30129Orientation.signs 16 0x86b5658286b5658286b5658286b5658286b5658286b565b2b285428591858152))).map Grid.toRows)
private def box30129_2_gram126_run0 : Option (Grid 12) := box30129_2_gram126_run0Rows.map Grid.ofRows
private theorem box30129_2_gram126_run0_eq : (box30129_2_gram124_right.bind (run row30129Orientation.signs 16 0x86b5658286b5658286b5658286b5658286b5658286b565b2b285428591858152)) = box30129_2_gram126_run0 := by decide +kernel

private theorem box30129_2_gram126_run : box30129_2_gram124_right.bind (run row30129Orientation.signs 16 0x86b5658286b5658286b5658286b5658286b5658286b565b2b285428591858152) = box30129_2_gram126_run0 :=
  box30129_2_gram126_run0_eq

private def box30129_2_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram126_run0 0 0 4 5 (181844881671515) false).map Grid.toRows)
private def box30129_2_gram126_left : Option (Grid 12) := box30129_2_gram126_leftRows.map Grid.ofRows
private theorem box30129_2_gram126_left_eq : splitChild? row30129Orientation.signs box30129_2_gram126_run0 0 0 4 5 (181844881671515) false = box30129_2_gram126_left := by decide +kernel

private def box30129_2_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram126_run0 0 0 4 5 (181844881671515) true).map Grid.toRows)
private def box30129_2_gram126_right : Option (Grid 12) := box30129_2_gram126_rightRows.map Grid.ofRows
private theorem box30129_2_gram126_right_eq : splitChild? row30129Orientation.signs box30129_2_gram126_run0 0 0 4 5 (181844881671515) true = box30129_2_gram126_right := by decide +kernel

private def box30129_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram126_left.bind (run row30129Orientation.signs 16 0x4062605242514051502164b942b8b4982185b265218481929682658298424251))).map Grid.toRows)
private def box30129_2_gram127_run0 : Option (Grid 12) := box30129_2_gram127_run0Rows.map Grid.ofRows
private theorem box30129_2_gram127_run0_eq : (box30129_2_gram126_left.bind (run row30129Orientation.signs 16 0x4062605242514051502164b942b8b4982185b265218481929682658298424251)) = box30129_2_gram127_run0 := by decide +kernel

private theorem box30129_2_gram127_run : box30129_2_gram126_left.bind (run row30129Orientation.signs 16 0x4062605242514051502164b942b8b4982185b265218481929682658298424251) = box30129_2_gram127_run0 :=
  box30129_2_gram127_run0_eq

def box30129_2_gram127 : Tree 12 := .close 16 0x4062605242514051502164b942b8b4982185b265218481929682658298424251
private theorem box30129_2_gram127_checked : box30129_2_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram126_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram127_run (by decide +kernel)

private def box30129_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram126_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_2_gram128_run0 : Option (Grid 12) := box30129_2_gram128_run0Rows.map Grid.ofRows
private theorem box30129_2_gram128_run0_eq : (box30129_2_gram126_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_2_gram128_run0 := by decide +kernel

private theorem box30129_2_gram128_run : box30129_2_gram126_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_2_gram128_run0 :=
  box30129_2_gram128_run0_eq

def box30129_2_gram128 : Tree 12 := .close 1 0x8054
private theorem box30129_2_gram128_checked : box30129_2_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram126_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram128_run (by decide +kernel)

def box30129_2_gram126 : Tree 12 := .split 16 0x86b5658286b5658286b5658286b5658286b5658286b565b2b285428591858152 4 5 (181844881671515) box30129_2_gram127 box30129_2_gram128
private theorem box30129_2_gram126_checked : box30129_2_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram124_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram126_run box30129_2_gram126_left_eq box30129_2_gram126_right_eq box30129_2_gram127_checked box30129_2_gram128_checked

def box30129_2_gram124 : Tree 12 := .split 0 0x0 5 8 (-47761049851354) box30129_2_gram125 box30129_2_gram126
private theorem box30129_2_gram124_checked : box30129_2_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram123_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram124_run box30129_2_gram124_left_eq box30129_2_gram124_right_eq box30129_2_gram125_checked box30129_2_gram126_checked

private def box30129_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram123_right.bind (run row30129Orientation.signs 11 0x81428291429192814251984121984285819291829852))).map Grid.toRows)
private def box30129_2_gram129_run0 : Option (Grid 12) := box30129_2_gram129_run0Rows.map Grid.ofRows
private theorem box30129_2_gram129_run0_eq : (box30129_2_gram123_right.bind (run row30129Orientation.signs 11 0x81428291429192814251984121984285819291829852)) = box30129_2_gram129_run0 := by decide +kernel

private theorem box30129_2_gram129_run : box30129_2_gram123_right.bind (run row30129Orientation.signs 11 0x81428291429192814251984121984285819291829852) = box30129_2_gram129_run0 :=
  box30129_2_gram129_run0_eq

def box30129_2_gram129 : Tree 12 := .close 11 0x81428291429192814251984121984285819291829852
private theorem box30129_2_gram129_checked : box30129_2_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram123_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram129_run (by decide +kernel)

def box30129_2_gram123 : Tree 12 := .split 9 0x215050414051504181a49154a45140515041 2 8 (-11539687536457) box30129_2_gram124 box30129_2_gram129
private theorem box30129_2_gram123_checked : box30129_2_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram119_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram123_run box30129_2_gram123_left_eq box30129_2_gram123_right_eq box30129_2_gram124_checked box30129_2_gram129_checked

def box30129_2_gram119 : Tree 12 := .split 1 0xb285 4 5 (158793572483719) box30129_2_gram120 box30129_2_gram123
private theorem box30129_2_gram119_checked : box30129_2_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram117_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram119_run box30129_2_gram119_left_eq box30129_2_gram119_right_eq box30129_2_gram120_checked box30129_2_gram123_checked

def box30129_2_gram117 : Tree 12 := .split 1 0x9852 5 8 (-79768569778822) box30129_2_gram118 box30129_2_gram119
private theorem box30129_2_gram117_checked : box30129_2_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram116_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram117_run box30129_2_gram117_left_eq box30129_2_gram117_right_eq box30129_2_gram118_checked box30129_2_gram119_checked

private def box30129_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram116_right.bind (run row30129Orientation.signs 25 0x9154548291828152984285424251542142b921b5b285b194219485929182b1529842425142a8b4982198b28598b291829852))).map Grid.toRows)
private def box30129_2_gram130_run0 : Option (Grid 12) := box30129_2_gram130_run0Rows.map Grid.ofRows
private theorem box30129_2_gram130_run0_eq : (box30129_2_gram116_right.bind (run row30129Orientation.signs 25 0x9154548291828152984285424251542142b921b5b285b194219485929182b1529842425142a8b4982198b28598b291829852)) = box30129_2_gram130_run0 := by decide +kernel

private theorem box30129_2_gram130_run : box30129_2_gram116_right.bind (run row30129Orientation.signs 25 0x9154548291828152984285424251542142b921b5b285b194219485929182b1529842425142a8b4982198b28598b291829852) = box30129_2_gram130_run0 :=
  box30129_2_gram130_run0_eq

def box30129_2_gram130 : Tree 12 := .close 25 0x9154548291828152984285424251542142b921b5b285b194219485929182b1529842425142a8b4982198b28598b291829852
private theorem box30129_2_gram130_checked : box30129_2_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram116_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram130_run (by decide +kernel)

def box30129_2_gram116 : Tree 12 := .split 3 0x42a881a4a451 2 8 (27131613128114) box30129_2_gram117 box30129_2_gram130
private theorem box30129_2_gram116_checked : box30129_2_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram108_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram116_run box30129_2_gram116_left_eq box30129_2_gram116_right_eq box30129_2_gram117_checked box30129_2_gram130_checked

def box30129_2_gram108 : Tree 12 := .split 0 0x0 4 5 (112690954108126) box30129_2_gram109 box30129_2_gram116
theorem box30129_2_gram108_checked : box30129_2_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram108_run box30129_2_gram108_left_eq box30129_2_gram108_right_eq box30129_2_gram109_checked box30129_2_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
