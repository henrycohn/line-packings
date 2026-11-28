module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.Bounds

/-! # Gram checks for row 30493 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram0_right.bind (run row30493Orientation.signs 2 0x98322130))).map Grid.toRows)
private def box30493_3_gram108_run0 : Option (Grid 12) := box30493_3_gram108_run0Rows.map Grid.ofRows
private theorem box30493_3_gram108_run0_eq : (box30493_3_gram0_right.bind (run row30493Orientation.signs 2 0x98322130)) = box30493_3_gram108_run0 := by decide +kernel

private theorem box30493_3_gram108_run : box30493_3_gram0_right.bind (run row30493Orientation.signs 2 0x98322130) = box30493_3_gram108_run0 :=
  box30493_3_gram108_run0_eq

private def box30493_3_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram108_run0 0 0 3 5 (-81895707081689) false).map Grid.toRows)
private def box30493_3_gram108_left : Option (Grid 12) := box30493_3_gram108_leftRows.map Grid.ofRows
private theorem box30493_3_gram108_left_eq : splitChild? row30493Orientation.signs box30493_3_gram108_run0 0 0 3 5 (-81895707081689) false = box30493_3_gram108_left := by decide +kernel

private def box30493_3_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram108_run0 0 0 3 5 (-81895707081689) true).map Grid.toRows)
private def box30493_3_gram108_right : Option (Grid 12) := box30493_3_gram108_rightRows.map Grid.ofRows
private theorem box30493_3_gram108_right_eq : splitChild? row30493Orientation.signs box30493_3_gram108_run0 0 0 3 5 (-81895707081689) true = box30493_3_gram108_right := by decide +kernel

private def box30493_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram108_left.bind (run row30493Orientation.signs 21 0x54964031b3607130312064104310b0754392b07261527032325142315031403181203120326521539532))).map Grid.toRows)
private def box30493_3_gram109_run0 : Option (Grid 12) := box30493_3_gram109_run0Rows.map Grid.ofRows
private theorem box30493_3_gram109_run0_eq : (box30493_3_gram108_left.bind (run row30493Orientation.signs 21 0x54964031b3607130312064104310b0754392b07261527032325142315031403181203120326521539532)) = box30493_3_gram109_run0 := by decide +kernel

private theorem box30493_3_gram109_run : box30493_3_gram108_left.bind (run row30493Orientation.signs 21 0x54964031b3607130312064104310b0754392b07261527032325142315031403181203120326521539532) = box30493_3_gram109_run0 :=
  box30493_3_gram109_run0_eq

private def box30493_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram109_run0 0 0 3 5 (-107764661759639) false).map Grid.toRows)
private def box30493_3_gram109_left : Option (Grid 12) := box30493_3_gram109_leftRows.map Grid.ofRows
private theorem box30493_3_gram109_left_eq : splitChild? row30493Orientation.signs box30493_3_gram109_run0 0 0 3 5 (-107764661759639) false = box30493_3_gram109_left := by decide +kernel

private def box30493_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram109_run0 0 0 3 5 (-107764661759639) true).map Grid.toRows)
private def box30493_3_gram109_right : Option (Grid 12) := box30493_3_gram109_rightRows.map Grid.ofRows
private theorem box30493_3_gram109_right_eq : splitChild? row30493Orientation.signs box30493_3_gram109_run0 0 0 3 5 (-107764661759639) true = box30493_3_gram109_right := by decide +kernel

private def box30493_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram109_left.bind (run row30493Orientation.signs 1 0x3251))).map Grid.toRows)
private def box30493_3_gram110_run0 : Option (Grid 12) := box30493_3_gram110_run0Rows.map Grid.ofRows
private theorem box30493_3_gram110_run0_eq : (box30493_3_gram109_left.bind (run row30493Orientation.signs 1 0x3251)) = box30493_3_gram110_run0 := by decide +kernel

private theorem box30493_3_gram110_run : box30493_3_gram109_left.bind (run row30493Orientation.signs 1 0x3251) = box30493_3_gram110_run0 :=
  box30493_3_gram110_run0_eq

def box30493_3_gram110 : Tree 12 := .close 1 0x3251
private theorem box30493_3_gram110_checked : box30493_3_gram110.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram109_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram110_run (by decide +kernel)

private def box30493_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram109_right.bind (run row30493Orientation.signs 32 0xb371b36161b771b5b1a4a184b163b37184bab475b1a4a184b163b8535471b86084ba74b5b475b375b0758073b8538753756276315431745071204310b37574924392607287627562635270325032763154314231403131203265865381537153635274214210))).map Grid.toRows)
private def box30493_3_gram111_run0 : Option (Grid 12) := box30493_3_gram111_run0Rows.map Grid.ofRows
private theorem box30493_3_gram111_run0_eq : (box30493_3_gram109_right.bind (run row30493Orientation.signs 32 0xb371b36161b771b5b1a4a184b163b37184bab475b1a4a184b163b8535471b86084ba74b5b475b375b0758073b8538753756276315431745071204310b37574924392607287627562635270325032763154314231403131203265865381537153635274214210)) = box30493_3_gram111_run0 := by decide +kernel

private def box30493_3_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram111_run0.bind (run row30493Orientation.signs 19 0xb371b36161b771b5b1a4a184b163b37184bab475b1a4a184b163b8535471b86084ba74b5b475))).map Grid.toRows)
private def box30493_3_gram111_run32 : Option (Grid 12) := box30493_3_gram111_run32Rows.map Grid.ofRows
private theorem box30493_3_gram111_run32_eq : (box30493_3_gram111_run0.bind (run row30493Orientation.signs 19 0xb371b36161b771b5b1a4a184b163b37184bab475b1a4a184b163b8535471b86084ba74b5b475)) = box30493_3_gram111_run32 := by decide +kernel

private theorem box30493_3_gram111_run : box30493_3_gram109_right.bind (run row30493Orientation.signs 51 0xb371b36161b771b5b1a4a184b163b37184bab475b1a4a184b163b8535471b86084ba74b5b475b375b0758073b8538753756276315431745071204310b37574924392607287627562635270325032763154314231403131203265865381537153635274214210) = box30493_3_gram111_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0xb371b36161b771b5b1a4a184b163b37184bab475b1a4a184b163b8535471b86084ba74b5b475b375b0758073b8538753756276315431745071204310b37574924392607287627562635270325032763154314231403131203265865381537153635274214210 box30493_3_gram111_run0_eq (box30493_3_gram111_run32_eq)

def box30493_3_gram111 : Tree 12 := .close 51 0xb371b36161b771b5b1a4a184b163b37184bab475b1a4a184b163b8535471b86084ba74b5b475b375b0758073b8538753756276315431745071204310b37574924392607287627562635270325032763154314231403131203265865381537153635274214210
private theorem box30493_3_gram111_checked : box30493_3_gram111.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram109_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram111_run (by decide +kernel)

def box30493_3_gram109 : Tree 12 := .split 21 0x54964031b3607130312064104310b0754392b07261527032325142315031403181203120326521539532 3 5 (-107764661759639) box30493_3_gram110 box30493_3_gram111
private theorem box30493_3_gram109_checked : box30493_3_gram109.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram108_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram109_run box30493_3_gram109_left_eq box30493_3_gram109_right_eq box30493_3_gram110_checked box30493_3_gram111_checked

private def box30493_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram108_right.bind (run row30493Orientation.signs 3 0xb37532657153))).map Grid.toRows)
private def box30493_3_gram112_run0 : Option (Grid 12) := box30493_3_gram112_run0Rows.map Grid.ofRows
private theorem box30493_3_gram112_run0_eq : (box30493_3_gram108_right.bind (run row30493Orientation.signs 3 0xb37532657153)) = box30493_3_gram112_run0 := by decide +kernel

private theorem box30493_3_gram112_run : box30493_3_gram108_right.bind (run row30493Orientation.signs 3 0xb37532657153) = box30493_3_gram112_run0 :=
  box30493_3_gram112_run0_eq

private def box30493_3_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram112_run0 0 0 2 3 (146427837172458) false).map Grid.toRows)
private def box30493_3_gram112_left : Option (Grid 12) := box30493_3_gram112_leftRows.map Grid.ofRows
private theorem box30493_3_gram112_left_eq : splitChild? row30493Orientation.signs box30493_3_gram112_run0 0 0 2 3 (146427837172458) false = box30493_3_gram112_left := by decide +kernel

private def box30493_3_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram112_run0 0 0 2 3 (146427837172458) true).map Grid.toRows)
private def box30493_3_gram112_right : Option (Grid 12) := box30493_3_gram112_rightRows.map Grid.ofRows
private theorem box30493_3_gram112_right_eq : splitChild? row30493Orientation.signs box30493_3_gram112_run0 0 0 2 3 (146427837172458) true = box30493_3_gram112_right := by decide +kernel

private theorem box30493_3_gram113_run : box30493_3_gram112_left.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram112_left :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram112_left

private def box30493_3_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram112_left 0 0 3 5 (-49361986119166) false).map Grid.toRows)
private def box30493_3_gram113_left : Option (Grid 12) := box30493_3_gram113_leftRows.map Grid.ofRows
private theorem box30493_3_gram113_left_eq : splitChild? row30493Orientation.signs box30493_3_gram112_left 0 0 3 5 (-49361986119166) false = box30493_3_gram113_left := by decide +kernel

private def box30493_3_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram112_left 0 0 3 5 (-49361986119166) true).map Grid.toRows)
private def box30493_3_gram113_right : Option (Grid 12) := box30493_3_gram113_rightRows.map Grid.ofRows
private theorem box30493_3_gram113_right_eq : splitChild? row30493Orientation.signs box30493_3_gram112_left 0 0 3 5 (-49361986119166) true = box30493_3_gram113_right := by decide +kernel

private def box30493_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram113_left.bind (run row30493Orientation.signs 4 0x4031312071532153))).map Grid.toRows)
private def box30493_3_gram114_run0 : Option (Grid 12) := box30493_3_gram114_run0Rows.map Grid.ofRows
private theorem box30493_3_gram114_run0_eq : (box30493_3_gram113_left.bind (run row30493Orientation.signs 4 0x4031312071532153)) = box30493_3_gram114_run0 := by decide +kernel

private theorem box30493_3_gram114_run : box30493_3_gram113_left.bind (run row30493Orientation.signs 4 0x4031312071532153) = box30493_3_gram114_run0 :=
  box30493_3_gram114_run0_eq

private def box30493_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram114_run0 0 0 2 3 (128737391566950) false).map Grid.toRows)
private def box30493_3_gram114_left : Option (Grid 12) := box30493_3_gram114_leftRows.map Grid.ofRows
private theorem box30493_3_gram114_left_eq : splitChild? row30493Orientation.signs box30493_3_gram114_run0 0 0 2 3 (128737391566950) false = box30493_3_gram114_left := by decide +kernel

private def box30493_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram114_run0 0 0 2 3 (128737391566950) true).map Grid.toRows)
private def box30493_3_gram114_right : Option (Grid 12) := box30493_3_gram114_rightRows.map Grid.ofRows
private theorem box30493_3_gram114_right_eq : splitChild? row30493Orientation.signs box30493_3_gram114_run0 0 0 2 3 (128737391566950) true = box30493_3_gram114_right := by decide +kernel

private def box30493_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram114_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_3_gram115_run0 : Option (Grid 12) := box30493_3_gram115_run0Rows.map Grid.ofRows
private theorem box30493_3_gram115_run0_eq : (box30493_3_gram114_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_3_gram115_run0 := by decide +kernel

private theorem box30493_3_gram115_run : box30493_3_gram114_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_3_gram115_run0 :=
  box30493_3_gram115_run0_eq

private def box30493_3_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram115_run0 0 0 3 5 (-65628846600428) false).map Grid.toRows)
private def box30493_3_gram115_left : Option (Grid 12) := box30493_3_gram115_leftRows.map Grid.ofRows
private theorem box30493_3_gram115_left_eq : splitChild? row30493Orientation.signs box30493_3_gram115_run0 0 0 3 5 (-65628846600428) false = box30493_3_gram115_left := by decide +kernel

private def box30493_3_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram115_run0 0 0 3 5 (-65628846600428) true).map Grid.toRows)
private def box30493_3_gram115_right : Option (Grid 12) := box30493_3_gram115_rightRows.map Grid.ofRows
private theorem box30493_3_gram115_right_eq : splitChild? row30493Orientation.signs box30493_3_gram115_run0 0 0 3 5 (-65628846600428) true = box30493_3_gram115_right := by decide +kernel

private def box30493_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram115_left.bind (run row30493Orientation.signs 13 0x8792431098536153957140317120312081638653715321536352))).map Grid.toRows)
private def box30493_3_gram116_run0 : Option (Grid 12) := box30493_3_gram116_run0Rows.map Grid.ofRows
private theorem box30493_3_gram116_run0_eq : (box30493_3_gram115_left.bind (run row30493Orientation.signs 13 0x8792431098536153957140317120312081638653715321536352)) = box30493_3_gram116_run0 := by decide +kernel

private theorem box30493_3_gram116_run : box30493_3_gram115_left.bind (run row30493Orientation.signs 13 0x8792431098536153957140317120312081638653715321536352) = box30493_3_gram116_run0 :=
  box30493_3_gram116_run0_eq

private def box30493_3_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram116_run0 0 0 2 3 (119892168764196) false).map Grid.toRows)
private def box30493_3_gram116_left : Option (Grid 12) := box30493_3_gram116_leftRows.map Grid.ofRows
private theorem box30493_3_gram116_left_eq : splitChild? row30493Orientation.signs box30493_3_gram116_run0 0 0 2 3 (119892168764196) false = box30493_3_gram116_left := by decide +kernel

private def box30493_3_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram116_run0 0 0 2 3 (119892168764196) true).map Grid.toRows)
private def box30493_3_gram116_right : Option (Grid 12) := box30493_3_gram116_rightRows.map Grid.ofRows
private theorem box30493_3_gram116_right_eq : splitChild? row30493Orientation.signs box30493_3_gram116_run0 0 0 2 3 (119892168764196) true = box30493_3_gram116_right := by decide +kernel

private def box30493_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram116_left.bind (run row30493Orientation.signs 16 0x957187206410a3b88073b8536052503287207120b37580735073875375327032))).map Grid.toRows)
private def box30493_3_gram117_run0 : Option (Grid 12) := box30493_3_gram117_run0Rows.map Grid.ofRows
private theorem box30493_3_gram117_run0_eq : (box30493_3_gram116_left.bind (run row30493Orientation.signs 16 0x957187206410a3b88073b8536052503287207120b37580735073875375327032)) = box30493_3_gram117_run0 := by decide +kernel

private theorem box30493_3_gram117_run : box30493_3_gram116_left.bind (run row30493Orientation.signs 16 0x957187206410a3b88073b8536052503287207120b37580735073875375327032) = box30493_3_gram117_run0 :=
  box30493_3_gram117_run0_eq

private def box30493_3_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram117_run0 0 0 3 5 (-73762276841059) false).map Grid.toRows)
private def box30493_3_gram117_left : Option (Grid 12) := box30493_3_gram117_leftRows.map Grid.ofRows
private theorem box30493_3_gram117_left_eq : splitChild? row30493Orientation.signs box30493_3_gram117_run0 0 0 3 5 (-73762276841059) false = box30493_3_gram117_left := by decide +kernel

private def box30493_3_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram117_run0 0 0 3 5 (-73762276841059) true).map Grid.toRows)
private def box30493_3_gram117_right : Option (Grid 12) := box30493_3_gram117_rightRows.map Grid.ofRows
private theorem box30493_3_gram117_right_eq : splitChild? row30493Orientation.signs box30493_3_gram117_run0 0 0 3 5 (-73762276841059) true = box30493_3_gram117_right := by decide +kernel

private def box30493_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram117_left.bind (run row30493Orientation.signs 32 0x653263b1b37171b6b1a4a1b3b163b15361537632b480312084baa3b8b496a185b975b375b075a5b397838073b853985387537653815321536352953275325032))).map Grid.toRows)
private def box30493_3_gram118_run0 : Option (Grid 12) := box30493_3_gram118_run0Rows.map Grid.ofRows
private theorem box30493_3_gram118_run0_eq : (box30493_3_gram117_left.bind (run row30493Orientation.signs 32 0x653263b1b37171b6b1a4a1b3b163b15361537632b480312084baa3b8b496a185b975b375b075a5b397838073b853985387537653815321536352953275325032)) = box30493_3_gram118_run0 := by decide +kernel

private theorem box30493_3_gram118_run : box30493_3_gram117_left.bind (run row30493Orientation.signs 32 0x653263b1b37171b6b1a4a1b3b163b15361537632b480312084baa3b8b496a185b975b375b075a5b397838073b853985387537653815321536352953275325032) = box30493_3_gram118_run0 :=
  box30493_3_gram118_run0_eq

def box30493_3_gram118 : Tree 12 := .close 32 0x653263b1b37171b6b1a4a1b3b163b15361537632b480312084baa3b8b496a185b975b375b075a5b397838073b853985387537653815321536352953275325032
private theorem box30493_3_gram118_checked : box30493_3_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram117_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram118_run (by decide +kernel)

private def box30493_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram117_right.bind (run row30493Orientation.signs 26 0x31b6b375b1a4a1b3b5636153b480312084baa3b8b496a185b975b375b075a5b397838073986395638653b1538153215363527532))).map Grid.toRows)
private def box30493_3_gram119_run0 : Option (Grid 12) := box30493_3_gram119_run0Rows.map Grid.ofRows
private theorem box30493_3_gram119_run0_eq : (box30493_3_gram117_right.bind (run row30493Orientation.signs 26 0x31b6b375b1a4a1b3b5636153b480312084baa3b8b496a185b975b375b075a5b397838073986395638653b1538153215363527532)) = box30493_3_gram119_run0 := by decide +kernel

private theorem box30493_3_gram119_run : box30493_3_gram117_right.bind (run row30493Orientation.signs 26 0x31b6b375b1a4a1b3b5636153b480312084baa3b8b496a185b975b375b075a5b397838073986395638653b1538153215363527532) = box30493_3_gram119_run0 :=
  box30493_3_gram119_run0_eq

def box30493_3_gram119 : Tree 12 := .close 26 0x31b6b375b1a4a1b3b5636153b480312084baa3b8b496a185b975b375b075a5b397838073986395638653b1538153215363527532
private theorem box30493_3_gram119_checked : box30493_3_gram119.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram117_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram119_run (by decide +kernel)

def box30493_3_gram117 : Tree 12 := .split 16 0x957187206410a3b88073b8536052503287207120b37580735073875375327032 3 5 (-73762276841059) box30493_3_gram118 box30493_3_gram119
private theorem box30493_3_gram117_checked : box30493_3_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram116_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram117_run box30493_3_gram117_left_eq box30493_3_gram117_right_eq box30493_3_gram118_checked box30493_3_gram119_checked

private def box30493_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram116_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b1636153b410a3b8b375b075b1a4a184b563b163b85384925061b4314310b37582738753b453756276315431423171203120431042105493b15381536153215363529832953270325032403121303120))).map Grid.toRows)
private def box30493_3_gram120_run0 : Option (Grid 12) := box30493_3_gram120_run0Rows.map Grid.ofRows
private theorem box30493_3_gram120_run0_eq : (box30493_3_gram116_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b1636153b410a3b8b375b075b1a4a184b563b163b85384925061b4314310b37582738753b453756276315431423171203120431042105493b15381536153215363529832953270325032403121303120)) = box30493_3_gram120_run0 := by decide +kernel

private def box30493_3_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram120_run0.bind (run row30493Orientation.signs 10 0xb1a4a1b3b1636153b410a3b8b375b075b1a4a184))).map Grid.toRows)
private def box30493_3_gram120_run32 : Option (Grid 12) := box30493_3_gram120_run32Rows.map Grid.ofRows
private theorem box30493_3_gram120_run32_eq : (box30493_3_gram120_run0.bind (run row30493Orientation.signs 10 0xb1a4a1b3b1636153b410a3b8b375b075b1a4a184)) = box30493_3_gram120_run32 := by decide +kernel

private theorem box30493_3_gram120_run : box30493_3_gram116_right.bind (run row30493Orientation.signs 42 0xb1a4a1b3b1636153b410a3b8b375b075b1a4a184b563b163b85384925061b4314310b37582738753b453756276315431423171203120431042105493b15381536153215363529832953270325032403121303120) = box30493_3_gram120_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0xb1a4a1b3b1636153b410a3b8b375b075b1a4a184b563b163b85384925061b4314310b37582738753b453756276315431423171203120431042105493b15381536153215363529832953270325032403121303120 box30493_3_gram120_run0_eq (box30493_3_gram120_run32_eq)

def box30493_3_gram120 : Tree 12 := .close 42 0xb1a4a1b3b1636153b410a3b8b375b075b1a4a184b563b163b85384925061b4314310b37582738753b453756276315431423171203120431042105493b15381536153215363529832953270325032403121303120
private theorem box30493_3_gram120_checked : box30493_3_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram116_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram120_run (by decide +kernel)

def box30493_3_gram116 : Tree 12 := .split 13 0x8792431098536153957140317120312081638653715321536352 2 3 (119892168764196) box30493_3_gram117 box30493_3_gram120
private theorem box30493_3_gram116_checked : box30493_3_gram116.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram115_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram116_run box30493_3_gram116_left_eq box30493_3_gram116_right_eq box30493_3_gram117_checked box30493_3_gram120_checked

private def box30493_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram115_right.bind (run row30493Orientation.signs 7 0x8153816060525073b85386536352))).map Grid.toRows)
private def box30493_3_gram121_run0 : Option (Grid 12) := box30493_3_gram121_run0Rows.map Grid.ofRows
private theorem box30493_3_gram121_run0_eq : (box30493_3_gram115_right.bind (run row30493Orientation.signs 7 0x8153816060525073b85386536352)) = box30493_3_gram121_run0 := by decide +kernel

private theorem box30493_3_gram121_run : box30493_3_gram115_right.bind (run row30493Orientation.signs 7 0x8153816060525073b85386536352) = box30493_3_gram121_run0 :=
  box30493_3_gram121_run0_eq

private def box30493_3_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram121_run0 0 0 2 3 (119892168764196) false).map Grid.toRows)
private def box30493_3_gram121_left : Option (Grid 12) := box30493_3_gram121_leftRows.map Grid.ofRows
private theorem box30493_3_gram121_left_eq : splitChild? row30493Orientation.signs box30493_3_gram121_run0 0 0 2 3 (119892168764196) false = box30493_3_gram121_left := by decide +kernel

private def box30493_3_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram121_run0 0 0 2 3 (119892168764196) true).map Grid.toRows)
private def box30493_3_gram121_right : Option (Grid 12) := box30493_3_gram121_rightRows.map Grid.ofRows
private theorem box30493_3_gram121_right_eq : splitChild? row30493Orientation.signs box30493_3_gram121_run0 0 0 2 3 (119892168764196) true = box30493_3_gram121_right := by decide +kernel

private def box30493_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram121_left.bind (run row30493Orientation.signs 32 0x731071b531b5b1a4a1b3b48084bab496a185a5b38073b953b853b1534051872071206410a3b8b375b07550739563825361532153b07263526052753270325032))).map Grid.toRows)
private def box30493_3_gram122_run0 : Option (Grid 12) := box30493_3_gram122_run0Rows.map Grid.ofRows
private theorem box30493_3_gram122_run0_eq : (box30493_3_gram121_left.bind (run row30493Orientation.signs 32 0x731071b531b5b1a4a1b3b48084bab496a185a5b38073b953b853b1534051872071206410a3b8b375b07550739563825361532153b07263526052753270325032)) = box30493_3_gram122_run0 := by decide +kernel

private theorem box30493_3_gram122_run : box30493_3_gram121_left.bind (run row30493Orientation.signs 32 0x731071b531b5b1a4a1b3b48084bab496a185a5b38073b953b853b1534051872071206410a3b8b375b07550739563825361532153b07263526052753270325032) = box30493_3_gram122_run0 :=
  box30493_3_gram122_run0_eq

def box30493_3_gram122 : Tree 12 := .close 32 0x731071b531b5b1a4a1b3b48084bab496a185a5b38073b953b853b1534051872071206410a3b8b375b07550739563825361532153b07263526052753270325032
private theorem box30493_3_gram122_checked : box30493_3_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram121_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram122_run (by decide +kernel)

private def box30493_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram121_right.bind (run row30493Orientation.signs 30 0x713071b531b5b1a4a1b3a3b1b4314310a3b8b496a185a5b3b953b853b1534051953131206410a3b8b375615321536352605275327032503240313120))).map Grid.toRows)
private def box30493_3_gram123_run0 : Option (Grid 12) := box30493_3_gram123_run0Rows.map Grid.ofRows
private theorem box30493_3_gram123_run0_eq : (box30493_3_gram121_right.bind (run row30493Orientation.signs 30 0x713071b531b5b1a4a1b3a3b1b4314310a3b8b496a185a5b3b953b853b1534051953131206410a3b8b375615321536352605275327032503240313120)) = box30493_3_gram123_run0 := by decide +kernel

private theorem box30493_3_gram123_run : box30493_3_gram121_right.bind (run row30493Orientation.signs 30 0x713071b531b5b1a4a1b3a3b1b4314310a3b8b496a185a5b3b953b853b1534051953131206410a3b8b375615321536352605275327032503240313120) = box30493_3_gram123_run0 :=
  box30493_3_gram123_run0_eq

def box30493_3_gram123 : Tree 12 := .close 30 0x713071b531b5b1a4a1b3a3b1b4314310a3b8b496a185a5b3b953b853b1534051953131206410a3b8b375615321536352605275327032503240313120
private theorem box30493_3_gram123_checked : box30493_3_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram121_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram123_run (by decide +kernel)

def box30493_3_gram121 : Tree 12 := .split 7 0x8153816060525073b85386536352 2 3 (119892168764196) box30493_3_gram122 box30493_3_gram123
private theorem box30493_3_gram121_checked : box30493_3_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram115_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram121_run box30493_3_gram121_left_eq box30493_3_gram121_right_eq box30493_3_gram122_checked box30493_3_gram123_checked

def box30493_3_gram115 : Tree 12 := .split 1 0x7032 3 5 (-65628846600428) box30493_3_gram116 box30493_3_gram121
private theorem box30493_3_gram115_checked : box30493_3_gram115.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram114_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram115_run box30493_3_gram115_left_eq box30493_3_gram115_right_eq box30493_3_gram116_checked box30493_3_gram121_checked

private def box30493_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram114_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075b1a4a184b453b1538492756250617631543143104210b37581536153549242314031712031204210b07350738163b06386532153635298329532703221303120))).map Grid.toRows)
private def box30493_3_gram124_run0 : Option (Grid 12) := box30493_3_gram124_run0Rows.map Grid.ofRows
private theorem box30493_3_gram124_run0_eq : (box30493_3_gram114_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075b1a4a184b453b1538492756250617631543143104210b37581536153549242314031712031204210b07350738163b06386532153635298329532703221303120)) = box30493_3_gram124_run0 := by decide +kernel

private def box30493_3_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram124_run0.bind (run row30493Orientation.signs 12 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075))).map Grid.toRows)
private def box30493_3_gram124_run32 : Option (Grid 12) := box30493_3_gram124_run32Rows.map Grid.ofRows
private theorem box30493_3_gram124_run32_eq : (box30493_3_gram124_run0.bind (run row30493Orientation.signs 12 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075)) = box30493_3_gram124_run32 := by decide +kernel

private theorem box30493_3_gram124_run : box30493_3_gram114_right.bind (run row30493Orientation.signs 44 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075b1a4a184b453b1538492756250617631543143104210b37581536153549242314031712031204210b07350738163b06386532153635298329532703221303120) = box30493_3_gram124_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075b1a4a184b453b1538492756250617631543143104210b37581536153549242314031712031204210b07350738163b06386532153635298329532703221303120 box30493_3_gram124_run0_eq (box30493_3_gram124_run32_eq)

def box30493_3_gram124 : Tree 12 := .close 44 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075b1a4a184b453b1538492756250617631543143104210b37581536153549242314031712031204210b07350738163b06386532153635298329532703221303120
private theorem box30493_3_gram124_checked : box30493_3_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram114_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram124_run (by decide +kernel)

def box30493_3_gram114 : Tree 12 := .split 4 0x4031312071532153 2 3 (128737391566950) box30493_3_gram115 box30493_3_gram124
private theorem box30493_3_gram114_checked : box30493_3_gram114.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram113_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram114_run box30493_3_gram114_left_eq box30493_3_gram114_right_eq box30493_3_gram115_checked box30493_3_gram124_checked

private def box30493_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram113_right.bind (run row30493Orientation.signs 1 0xb375))).map Grid.toRows)
private def box30493_3_gram125_run0 : Option (Grid 12) := box30493_3_gram125_run0Rows.map Grid.ofRows
private theorem box30493_3_gram125_run0_eq : (box30493_3_gram113_right.bind (run row30493Orientation.signs 1 0xb375)) = box30493_3_gram125_run0 := by decide +kernel

private theorem box30493_3_gram125_run : box30493_3_gram113_right.bind (run row30493Orientation.signs 1 0xb375) = box30493_3_gram125_run0 :=
  box30493_3_gram125_run0_eq

private def box30493_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram125_run0 0 0 2 3 (128737391566950) false).map Grid.toRows)
private def box30493_3_gram125_left : Option (Grid 12) := box30493_3_gram125_leftRows.map Grid.ofRows
private theorem box30493_3_gram125_left_eq : splitChild? row30493Orientation.signs box30493_3_gram125_run0 0 0 2 3 (128737391566950) false = box30493_3_gram125_left := by decide +kernel

private def box30493_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram125_run0 0 0 2 3 (128737391566950) true).map Grid.toRows)
private def box30493_3_gram125_right : Option (Grid 12) := box30493_3_gram125_rightRows.map Grid.ofRows
private theorem box30493_3_gram125_right_eq : splitChild? row30493Orientation.signs box30493_3_gram125_run0 0 0 2 3 (128737391566950) true = box30493_3_gram125_right := by decide +kernel

private def box30493_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram125_left.bind (run row30493Orientation.signs 10 0x40313120a7b3b07240515073b253215375327032))).map Grid.toRows)
private def box30493_3_gram126_run0 : Option (Grid 12) := box30493_3_gram126_run0Rows.map Grid.ofRows
private theorem box30493_3_gram126_run0_eq : (box30493_3_gram125_left.bind (run row30493Orientation.signs 10 0x40313120a7b3b07240515073b253215375327032)) = box30493_3_gram126_run0 := by decide +kernel

private theorem box30493_3_gram126_run : box30493_3_gram125_left.bind (run row30493Orientation.signs 10 0x40313120a7b3b07240515073b253215375327032) = box30493_3_gram126_run0 :=
  box30493_3_gram126_run0_eq

private def box30493_3_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram126_run0 0 0 3 5 (-33095125637904) false).map Grid.toRows)
private def box30493_3_gram126_left : Option (Grid 12) := box30493_3_gram126_leftRows.map Grid.ofRows
private theorem box30493_3_gram126_left_eq : splitChild? row30493Orientation.signs box30493_3_gram126_run0 0 0 3 5 (-33095125637904) false = box30493_3_gram126_left := by decide +kernel

private def box30493_3_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram126_run0 0 0 3 5 (-33095125637904) true).map Grid.toRows)
private def box30493_3_gram126_right : Option (Grid 12) := box30493_3_gram126_rightRows.map Grid.ofRows
private theorem box30493_3_gram126_right_eq : splitChild? row30493Orientation.signs box30493_3_gram126_run0 0 0 3 5 (-33095125637904) true = box30493_3_gram126_right := by decide +kernel

private def box30493_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram126_left.bind (run row30493Orientation.signs 8 0x87b3b3758265b8538653215363527532))).map Grid.toRows)
private def box30493_3_gram127_run0 : Option (Grid 12) := box30493_3_gram127_run0Rows.map Grid.ofRows
private theorem box30493_3_gram127_run0_eq : (box30493_3_gram126_left.bind (run row30493Orientation.signs 8 0x87b3b3758265b8538653215363527532)) = box30493_3_gram127_run0 := by decide +kernel

private theorem box30493_3_gram127_run : box30493_3_gram126_left.bind (run row30493Orientation.signs 8 0x87b3b3758265b8538653215363527532) = box30493_3_gram127_run0 :=
  box30493_3_gram127_run0_eq

private def box30493_3_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram127_run0 0 0 2 3 (119892168764196) false).map Grid.toRows)
private def box30493_3_gram127_left : Option (Grid 12) := box30493_3_gram127_leftRows.map Grid.ofRows
private theorem box30493_3_gram127_left_eq : splitChild? row30493Orientation.signs box30493_3_gram127_run0 0 0 2 3 (119892168764196) false = box30493_3_gram127_left := by decide +kernel

private def box30493_3_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram127_run0 0 0 2 3 (119892168764196) true).map Grid.toRows)
private def box30493_3_gram127_right : Option (Grid 12) := box30493_3_gram127_rightRows.map Grid.ofRows
private theorem box30493_3_gram127_right_eq : splitChild? row30493Orientation.signs box30493_3_gram127_run0 0 0 2 3 (119892168764196) true = box30493_3_gram127_right := by decide +kernel

private def box30493_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram127_left.bind (run row30493Orientation.signs 24 0xb1a4a1b3b453b1535431438031205410a185a5b3405181602160a3b8b375807387536052873275327032503240313120))).map Grid.toRows)
private def box30493_3_gram128_run0 : Option (Grid 12) := box30493_3_gram128_run0Rows.map Grid.ofRows
private theorem box30493_3_gram128_run0_eq : (box30493_3_gram127_left.bind (run row30493Orientation.signs 24 0xb1a4a1b3b453b1535431438031205410a185a5b3405181602160a3b8b375807387536052873275327032503240313120)) = box30493_3_gram128_run0 := by decide +kernel

private theorem box30493_3_gram128_run : box30493_3_gram127_left.bind (run row30493Orientation.signs 24 0xb1a4a1b3b453b1535431438031205410a185a5b3405181602160a3b8b375807387536052873275327032503240313120) = box30493_3_gram128_run0 :=
  box30493_3_gram128_run0_eq

def box30493_3_gram128 : Tree 12 := .close 24 0xb1a4a1b3b453b1535431438031205410a185a5b3405181602160a3b8b375807387536052873275327032503240313120
private theorem box30493_3_gram128_checked : box30493_3_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram127_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram128_run (by decide +kernel)

private def box30493_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram127_right.bind (run row30493Orientation.signs 27 0xb1a4a1b3b153b4803120a185b075a5b384924051816021604210a3b8b375807387538653635260529832873275327032503240313120))).map Grid.toRows)
private def box30493_3_gram129_run0 : Option (Grid 12) := box30493_3_gram129_run0Rows.map Grid.ofRows
private theorem box30493_3_gram129_run0_eq : (box30493_3_gram127_right.bind (run row30493Orientation.signs 27 0xb1a4a1b3b153b4803120a185b075a5b384924051816021604210a3b8b375807387538653635260529832873275327032503240313120)) = box30493_3_gram129_run0 := by decide +kernel

private theorem box30493_3_gram129_run : box30493_3_gram127_right.bind (run row30493Orientation.signs 27 0xb1a4a1b3b153b4803120a185b075a5b384924051816021604210a3b8b375807387538653635260529832873275327032503240313120) = box30493_3_gram129_run0 :=
  box30493_3_gram129_run0_eq

def box30493_3_gram129 : Tree 12 := .close 27 0xb1a4a1b3b153b4803120a185b075a5b384924051816021604210a3b8b375807387538653635260529832873275327032503240313120
private theorem box30493_3_gram129_checked : box30493_3_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram127_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram129_run (by decide +kernel)

def box30493_3_gram127 : Tree 12 := .split 8 0x87b3b3758265b8538653215363527532 2 3 (119892168764196) box30493_3_gram128 box30493_3_gram129
private theorem box30493_3_gram127_checked : box30493_3_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram126_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram127_run box30493_3_gram127_left_eq box30493_3_gram127_right_eq box30493_3_gram128_checked box30493_3_gram129_checked

private def box30493_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram126_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b153b4803120a176a7b380737153615321538492b0728732a6802160712031204210a3b840b892b6826587b380b3b273b073a073b953b8538492b0726052405186b021604210a3b8b375549350739563b063b853985386537653b253425321536352605275325032))).map Grid.toRows)
private def box30493_3_gram130_run0 : Option (Grid 12) := box30493_3_gram130_run0Rows.map Grid.ofRows
private theorem box30493_3_gram130_run0_eq : (box30493_3_gram126_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b153b4803120a176a7b380737153615321538492b0728732a6802160712031204210a3b840b892b6826587b380b3b273b073a073b953b8538492b0726052405186b021604210a3b8b375549350739563b063b853985386537653b253425321536352605275325032)) = box30493_3_gram130_run0 := by decide +kernel

private def box30493_3_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram130_run0.bind (run row30493Orientation.signs 22 0xb1a4a1b3b153b4803120a176a7b380737153615321538492b0728732a6802160712031204210a3b840b892b6))).map Grid.toRows)
private def box30493_3_gram130_run32 : Option (Grid 12) := box30493_3_gram130_run32Rows.map Grid.ofRows
private theorem box30493_3_gram130_run32_eq : (box30493_3_gram130_run0.bind (run row30493Orientation.signs 22 0xb1a4a1b3b153b4803120a176a7b380737153615321538492b0728732a6802160712031204210a3b840b892b6)) = box30493_3_gram130_run32 := by decide +kernel

private theorem box30493_3_gram130_run : box30493_3_gram126_right.bind (run row30493Orientation.signs 54 0xb1a4a1b3b153b4803120a176a7b380737153615321538492b0728732a6802160712031204210a3b840b892b6826587b380b3b273b073a073b953b8538492b0726052405186b021604210a3b8b375549350739563b063b853985386537653b253425321536352605275325032) = box30493_3_gram130_run32 :=
  run_from_eq row30493Orientation.signs 32 22 0xb1a4a1b3b153b4803120a176a7b380737153615321538492b0728732a6802160712031204210a3b840b892b6826587b380b3b273b073a073b953b8538492b0726052405186b021604210a3b8b375549350739563b063b853985386537653b253425321536352605275325032 box30493_3_gram130_run0_eq (box30493_3_gram130_run32_eq)

def box30493_3_gram130 : Tree 12 := .close 54 0xb1a4a1b3b153b4803120a176a7b380737153615321538492b0728732a6802160712031204210a3b840b892b6826587b380b3b273b073a073b953b8538492b0726052405186b021604210a3b8b375549350739563b063b853985386537653b253425321536352605275325032
private theorem box30493_3_gram130_checked : box30493_3_gram130.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram126_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram130_run (by decide +kernel)

def box30493_3_gram126 : Tree 12 := .split 10 0x40313120a7b3b07240515073b253215375327032 3 5 (-33095125637904) box30493_3_gram127 box30493_3_gram130
private theorem box30493_3_gram126_checked : box30493_3_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram125_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram126_run box30493_3_gram126_left_eq box30493_3_gram126_right_eq box30493_3_gram127_checked box30493_3_gram130_checked

private def box30493_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram125_right.bind (run row30493Orientation.signs 6 0x403171203120507321537032))).map Grid.toRows)
private def box30493_3_gram131_run0 : Option (Grid 12) := box30493_3_gram131_run0Rows.map Grid.ofRows
private theorem box30493_3_gram131_run0_eq : (box30493_3_gram125_right.bind (run row30493Orientation.signs 6 0x403171203120507321537032)) = box30493_3_gram131_run0 := by decide +kernel

private theorem box30493_3_gram131_run : box30493_3_gram125_right.bind (run row30493Orientation.signs 6 0x403171203120507321537032) = box30493_3_gram131_run0 :=
  box30493_3_gram131_run0_eq

private def box30493_3_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram131_run0 0 0 3 5 (-33095125637904) false).map Grid.toRows)
private def box30493_3_gram131_left : Option (Grid 12) := box30493_3_gram131_leftRows.map Grid.ofRows
private theorem box30493_3_gram131_left_eq : splitChild? row30493Orientation.signs box30493_3_gram131_run0 0 0 3 5 (-33095125637904) false = box30493_3_gram131_left := by decide +kernel

private def box30493_3_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram131_run0 0 0 3 5 (-33095125637904) true).map Grid.toRows)
private def box30493_3_gram131_right : Option (Grid 12) := box30493_3_gram131_rightRows.map Grid.ofRows
private theorem box30493_3_gram131_right_eq : splitChild? row30493Orientation.signs box30493_3_gram131_run0 0 0 3 5 (-33095125637904) true = box30493_3_gram131_right := by decide +kernel

private def box30493_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram131_left.bind (run row30493Orientation.signs 30 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a3b1a341543143b55431438243b14210b153215354614031312064108265865361532153635260525032))).map Grid.toRows)
private def box30493_3_gram132_run0 : Option (Grid 12) := box30493_3_gram132_run0Rows.map Grid.ofRows
private theorem box30493_3_gram132_run0_eq : (box30493_3_gram131_left.bind (run row30493Orientation.signs 30 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a3b1a341543143b55431438243b14210b153215354614031312064108265865361532153635260525032)) = box30493_3_gram132_run0 := by decide +kernel

private theorem box30493_3_gram132_run : box30493_3_gram131_left.bind (run row30493Orientation.signs 30 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a3b1a341543143b55431438243b14210b153215354614031312064108265865361532153635260525032) = box30493_3_gram132_run0 :=
  box30493_3_gram132_run0_eq

def box30493_3_gram132 : Tree 12 := .close 30 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453a3b1a341543143b55431438243b14210b153215354614031312064108265865361532153635260525032
private theorem box30493_3_gram132_checked : box30493_3_gram132.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram131_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram132_run (by decide +kernel)

private def box30493_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram131_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a154a7b3a5b3b4534382a3b154313120541043104210a3b8b853b15343b1b461405121606410b375b1537153615321536352605275325032))).map Grid.toRows)
private def box30493_3_gram133_run0 : Option (Grid 12) := box30493_3_gram133_run0Rows.map Grid.ofRows
private theorem box30493_3_gram133_run0_eq : (box30493_3_gram131_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a154a7b3a5b3b4534382a3b154313120541043104210a3b8b853b15343b1b461405121606410b375b1537153615321536352605275325032)) = box30493_3_gram133_run0 := by decide +kernel

private theorem box30493_3_gram133_run : box30493_3_gram131_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a154a7b3a5b3b4534382a3b154313120541043104210a3b8b853b15343b1b461405121606410b375b1537153615321536352605275325032) = box30493_3_gram133_run0 :=
  box30493_3_gram133_run0_eq

def box30493_3_gram133 : Tree 12 := .close 32 0x41baa1b771b5b1a4a154a7b3a5b3b4534382a3b154313120541043104210a3b8b853b15343b1b461405121606410b375b1537153615321536352605275325032
private theorem box30493_3_gram133_checked : box30493_3_gram133.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram131_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram133_run (by decide +kernel)

def box30493_3_gram131 : Tree 12 := .split 6 0x403171203120507321537032 3 5 (-33095125637904) box30493_3_gram132 box30493_3_gram133
private theorem box30493_3_gram131_checked : box30493_3_gram131.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram125_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram131_run box30493_3_gram131_left_eq box30493_3_gram131_right_eq box30493_3_gram132_checked box30493_3_gram133_checked

def box30493_3_gram125 : Tree 12 := .split 1 0xb375 2 3 (128737391566950) box30493_3_gram126 box30493_3_gram131
private theorem box30493_3_gram125_checked : box30493_3_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram113_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram125_run box30493_3_gram125_left_eq box30493_3_gram125_right_eq box30493_3_gram126_checked box30493_3_gram131_checked

def box30493_3_gram113 : Tree 12 := .split 0 0x0 3 5 (-49361986119166) box30493_3_gram114 box30493_3_gram125
private theorem box30493_3_gram113_checked : box30493_3_gram113.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram112_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram113_run box30493_3_gram113_left_eq box30493_3_gram113_right_eq box30493_3_gram114_checked box30493_3_gram125_checked

private def box30493_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram112_right.bind (run row30493Orientation.signs 31 0x653263b153b1b375b1a4b531b431b1a4b4535431a197a984a18484925492438242108193b153615291324031713031204253215398329532703221303120))).map Grid.toRows)
private def box30493_3_gram134_run0 : Option (Grid 12) := box30493_3_gram134_run0Rows.map Grid.ofRows
private theorem box30493_3_gram134_run0_eq : (box30493_3_gram112_right.bind (run row30493Orientation.signs 31 0x653263b153b1b375b1a4b531b431b1a4b4535431a197a984a18484925492438242108193b153615291324031713031204253215398329532703221303120)) = box30493_3_gram134_run0 := by decide +kernel

private theorem box30493_3_gram134_run : box30493_3_gram112_right.bind (run row30493Orientation.signs 31 0x653263b153b1b375b1a4b531b431b1a4b4535431a197a984a18484925492438242108193b153615291324031713031204253215398329532703221303120) = box30493_3_gram134_run0 :=
  box30493_3_gram134_run0_eq

def box30493_3_gram134 : Tree 12 := .close 31 0x653263b153b1b375b1a4b531b431b1a4b4535431a197a984a18484925492438242108193b153615291324031713031204253215398329532703221303120
private theorem box30493_3_gram134_checked : box30493_3_gram134.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram112_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram134_run (by decide +kernel)

def box30493_3_gram112 : Tree 12 := .split 3 0xb37532657153 2 3 (146427837172458) box30493_3_gram113 box30493_3_gram134
private theorem box30493_3_gram112_checked : box30493_3_gram112.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram108_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram112_run box30493_3_gram112_left_eq box30493_3_gram112_right_eq box30493_3_gram113_checked box30493_3_gram134_checked

def box30493_3_gram108 : Tree 12 := .split 2 0x98322130 3 5 (-81895707081689) box30493_3_gram109 box30493_3_gram112
theorem box30493_3_gram108_checked : box30493_3_gram108.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram108_run box30493_3_gram108_left_eq box30493_3_gram108_right_eq box30493_3_gram109_checked box30493_3_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
