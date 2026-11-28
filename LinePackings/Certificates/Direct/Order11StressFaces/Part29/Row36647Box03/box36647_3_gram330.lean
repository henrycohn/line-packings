module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_3_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram284_right.bind (run row36647Orientation.signs 8 0x2150915471545041a451745140519541))).map Grid.toRows)
private def box36647_3_gram330_run0 : Option (Grid 11) := box36647_3_gram330_run0Rows.map Grid.ofRows
private theorem box36647_3_gram330_run0_eq : (box36647_3_gram284_right.bind (run row36647Orientation.signs 8 0x2150915471545041a451745140519541)) = box36647_3_gram330_run0 := by decide +kernel

private theorem box36647_3_gram330_run : box36647_3_gram284_right.bind (run row36647Orientation.signs 8 0x2150915471545041a451745140519541) = box36647_3_gram330_run0 :=
  box36647_3_gram330_run0_eq

private def box36647_3_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram330_run0 0 0 4 6 (-144482044541166) false).map Grid.toRows)
private def box36647_3_gram330_left : Option (Grid 11) := box36647_3_gram330_leftRows.map Grid.ofRows
private theorem box36647_3_gram330_left_eq : splitChild? row36647Orientation.signs box36647_3_gram330_run0 0 0 4 6 (-144482044541166) false = box36647_3_gram330_left := by decide +kernel

private def box36647_3_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram330_run0 0 0 4 6 (-144482044541166) true).map Grid.toRows)
private def box36647_3_gram330_right : Option (Grid 11) := box36647_3_gram330_rightRows.map Grid.ofRows
private theorem box36647_3_gram330_right_eq : splitChild? row36647Orientation.signs box36647_3_gram330_run0 0 0 4 6 (-144482044541166) true = box36647_3_gram330_right := by decide +kernel

private def box36647_3_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram330_left.bind (run row36647Orientation.signs 2 0xa49686a4))).map Grid.toRows)
private def box36647_3_gram331_run0 : Option (Grid 11) := box36647_3_gram331_run0Rows.map Grid.ofRows
private theorem box36647_3_gram331_run0_eq : (box36647_3_gram330_left.bind (run row36647Orientation.signs 2 0xa49686a4)) = box36647_3_gram331_run0 := by decide +kernel

private theorem box36647_3_gram331_run : box36647_3_gram330_left.bind (run row36647Orientation.signs 2 0xa49686a4) = box36647_3_gram331_run0 :=
  box36647_3_gram331_run0_eq

private def box36647_3_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram331_run0 0 0 5 6 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram331_left : Option (Grid 11) := box36647_3_gram331_leftRows.map Grid.ofRows
private theorem box36647_3_gram331_left_eq : splitChild? row36647Orientation.signs box36647_3_gram331_run0 0 0 5 6 (41571745234831) false = box36647_3_gram331_left := by decide +kernel

private def box36647_3_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram331_run0 0 0 5 6 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram331_right : Option (Grid 11) := box36647_3_gram331_rightRows.map Grid.ofRows
private theorem box36647_3_gram331_right_eq : splitChild? row36647Orientation.signs box36647_3_gram331_run0 0 0 5 6 (41571745234831) true = box36647_3_gram331_right := by decide +kernel

private def box36647_3_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram331_left.bind (run row36647Orientation.signs 8 0x65a2a06260525041a26565a240a1a26565a2a06261a5a26576526052))).map Grid.toRows)
private def box36647_3_gram332_run0 : Option (Grid 11) := box36647_3_gram332_run0Rows.map Grid.ofRows
private theorem box36647_3_gram332_run0_eq : (box36647_3_gram331_left.bind (run row36647Orientation.signs 8 0x65a2a06260525041a26565a240a1a26565a2a06261a5a26576526052)) = box36647_3_gram332_run0 := by decide +kernel

private def box36647_3_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram332_run0.bind (run row36647Orientation.signs 6 0x65a2a06260525041a26565a2))).map Grid.toRows)
private def box36647_3_gram332_run8 : Option (Grid 11) := box36647_3_gram332_run8Rows.map Grid.ofRows
private theorem box36647_3_gram332_run8_eq : (box36647_3_gram332_run0.bind (run row36647Orientation.signs 6 0x65a2a06260525041a26565a2)) = box36647_3_gram332_run8 := by decide +kernel

private theorem box36647_3_gram332_run : box36647_3_gram331_left.bind (run row36647Orientation.signs 14 0x65a2a06260525041a26565a240a1a26565a2a06261a5a26576526052) = box36647_3_gram332_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x65a2a06260525041a26565a240a1a26565a2a06261a5a26576526052 box36647_3_gram332_run0_eq (box36647_3_gram332_run8_eq)

private def box36647_3_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram332_run8 0 0 4 5 (170209619367749) false).map Grid.toRows)
private def box36647_3_gram332_left : Option (Grid 11) := box36647_3_gram332_leftRows.map Grid.ofRows
private theorem box36647_3_gram332_left_eq : splitChild? row36647Orientation.signs box36647_3_gram332_run8 0 0 4 5 (170209619367749) false = box36647_3_gram332_left := by decide +kernel

private def box36647_3_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram332_run8 0 0 4 5 (170209619367749) true).map Grid.toRows)
private def box36647_3_gram332_right : Option (Grid 11) := box36647_3_gram332_rightRows.map Grid.ofRows
private theorem box36647_3_gram332_right_eq : splitChild? row36647Orientation.signs box36647_3_gram332_run8 0 0 4 5 (170209619367749) true = box36647_3_gram332_right := by decide +kernel

private def box36647_3_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram332_left.bind (run row36647Orientation.signs 4 0x6194915474517154))).map Grid.toRows)
private def box36647_3_gram333_run0 : Option (Grid 11) := box36647_3_gram333_run0Rows.map Grid.ofRows
private theorem box36647_3_gram333_run0_eq : (box36647_3_gram332_left.bind (run row36647Orientation.signs 4 0x6194915474517154)) = box36647_3_gram333_run0 := by decide +kernel

private theorem box36647_3_gram333_run : box36647_3_gram332_left.bind (run row36647Orientation.signs 4 0x6194915474517154) = box36647_3_gram333_run0 :=
  box36647_3_gram333_run0_eq

private def box36647_3_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram333_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram333_left : Option (Grid 11) := box36647_3_gram333_leftRows.map Grid.ofRows
private theorem box36647_3_gram333_left_eq : splitChild? row36647Orientation.signs box36647_3_gram333_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram333_left := by decide +kernel

private def box36647_3_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram333_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram333_right : Option (Grid 11) := box36647_3_gram333_rightRows.map Grid.ofRows
private theorem box36647_3_gram333_right_eq : splitChild? row36647Orientation.signs box36647_3_gram333_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram333_right := by decide +kernel

private def box36647_3_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram333_left.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a461a476946184a964986440a181a942a6a4967496a46586a491a47694a9649864))).map Grid.toRows)
private def box36647_3_gram334_run0 : Option (Grid 11) := box36647_3_gram334_run0Rows.map Grid.ofRows
private theorem box36647_3_gram334_run0_eq : (box36647_3_gram333_left.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a461a476946184a964986440a181a942a6a4967496a46586a491a47694a9649864)) = box36647_3_gram334_run0 := by decide +kernel

private def box36647_3_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram334_run0.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a461a476946184a964986440a181a942a6))).map Grid.toRows)
private def box36647_3_gram334_run8 : Option (Grid 11) := box36647_3_gram334_run8Rows.map Grid.ofRows
private theorem box36647_3_gram334_run8_eq : (box36647_3_gram334_run0.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a461a476946184a964986440a181a942a6)) = box36647_3_gram334_run8 := by decide +kernel

private def box36647_3_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram334_run8.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a4))).map Grid.toRows)
private def box36647_3_gram334_run16 : Option (Grid 11) := box36647_3_gram334_run16Rows.map Grid.ofRows
private theorem box36647_3_gram334_run16_eq : (box36647_3_gram334_run8.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a4)) = box36647_3_gram334_run16 := by decide +kernel

private def box36647_3_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram334_run16.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a96174514251))).map Grid.toRows)
private def box36647_3_gram334_run24 : Option (Grid 11) := box36647_3_gram334_run24Rows.map Grid.ofRows
private theorem box36647_3_gram334_run24_eq : (box36647_3_gram334_run16.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a96174514251)) = box36647_3_gram334_run24 := by decide +kernel

private def box36647_3_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram334_run24.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a084617498648073))).map Grid.toRows)
private def box36647_3_gram334_run32 : Option (Grid 11) := box36647_3_gram334_run32Rows.map Grid.ofRows
private theorem box36647_3_gram334_run32_eq : (box36647_3_gram334_run24.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a084617498648073)) = box36647_3_gram334_run32 := by decide +kernel

private def box36647_3_gram334_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram334_run32.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765))).map Grid.toRows)
private def box36647_3_gram334_run40 : Option (Grid 11) := box36647_3_gram334_run40Rows.map Grid.ofRows
private theorem box36647_3_gram334_run40_eq : (box36647_3_gram334_run32.bind (run row36647Orientation.signs 8 0x8073874280427042703240a1a45174514251327082a992a672a5a765)) = box36647_3_gram334_run40 := by decide +kernel

private def box36647_3_gram334_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram334_run40.bind (run row36647Orientation.signs 6 0x8073874280427042703240a1))).map Grid.toRows)
private def box36647_3_gram334_run48 : Option (Grid 11) := box36647_3_gram334_run48Rows.map Grid.ofRows
private theorem box36647_3_gram334_run48_eq : (box36647_3_gram334_run40.bind (run row36647Orientation.signs 6 0x8073874280427042703240a1)) = box36647_3_gram334_run48 := by decide +kernel

private theorem box36647_3_gram334_run : box36647_3_gram333_left.bind (run row36647Orientation.signs 54 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a461a476946184a964986440a181a942a6a4967496a46586a491a47694a9649864) = box36647_3_gram334_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a461a476946184a964986440a181a942a6a4967496a46586a491a47694a9649864 box36647_3_gram334_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a461a476946184a964986440a181a942a6 box36647_3_gram334_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a4 box36647_3_gram334_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a96174514251 box36647_3_gram334_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a084617498648073 box36647_3_gram334_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x8073874280427042703240a1a45174514251327082a992a672a5a765 box36647_3_gram334_run40_eq (box36647_3_gram334_run48_eq))))))

def box36647_3_gram334 : Tree 11 := .close 54 0x8073874280427042703240a1a45174514251327082a992a672a5a765a165716521657694a08461749864807374928742a0427042a791a9617451425182a921a992a682a67496716586a491a461a476946184a964986440a181a942a6a4967496a46586a491a47694a9649864
private theorem box36647_3_gram334_checked : box36647_3_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram333_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram334_run (by decide +kernel)

private def box36647_3_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram333_right.bind (run row36647Orientation.signs 4 0x5164615461949164))).map Grid.toRows)
private def box36647_3_gram335_run0 : Option (Grid 11) := box36647_3_gram335_run0Rows.map Grid.ofRows
private theorem box36647_3_gram335_run0_eq : (box36647_3_gram333_right.bind (run row36647Orientation.signs 4 0x5164615461949164)) = box36647_3_gram335_run0 := by decide +kernel

private theorem box36647_3_gram335_run : box36647_3_gram333_right.bind (run row36647Orientation.signs 4 0x5164615461949164) = box36647_3_gram335_run0 :=
  box36647_3_gram335_run0_eq

def box36647_3_gram335 : Tree 11 := .close 4 0x5164615461949164
private theorem box36647_3_gram335_checked : box36647_3_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram333_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram335_run (by decide +kernel)

def box36647_3_gram333 : Tree 11 := .split 4 0x6194915474517154 4 6 (-170209619367750) box36647_3_gram334 box36647_3_gram335
private theorem box36647_3_gram333_checked : box36647_3_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram332_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram333_run box36647_3_gram333_left_eq box36647_3_gram333_right_eq box36647_3_gram334_checked box36647_3_gram335_checked

private def box36647_3_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram332_right.bind (run row36647Orientation.signs 8 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a476947154a961745131406197749686a491a47694a9649864715440a1a4517451))).map Grid.toRows)
private def box36647_3_gram336_run0 : Option (Grid 11) := box36647_3_gram336_run0Rows.map Grid.ofRows
private theorem box36647_3_gram336_run0_eq : (box36647_3_gram332_right.bind (run row36647Orientation.signs 8 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a476947154a961745131406197749686a491a47694a9649864715440a1a4517451)) = box36647_3_gram336_run0 := by decide +kernel

private def box36647_3_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram336_run0.bind (run row36647Orientation.signs 8 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a476947154a961745131406197749686a4))).map Grid.toRows)
private def box36647_3_gram336_run8 : Option (Grid 11) := box36647_3_gram336_run8Rows.map Grid.ofRows
private theorem box36647_3_gram336_run8_eq : (box36647_3_gram336_run0.bind (run row36647Orientation.signs 8 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a476947154a961745131406197749686a4)) = box36647_3_gram336_run8 := by decide +kernel

private def box36647_3_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram336_run8.bind (run row36647Orientation.signs 8 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a4))).map Grid.toRows)
private def box36647_3_gram336_run16 : Option (Grid 11) := box36647_3_gram336_run16Rows.map Grid.ofRows
private theorem box36647_3_gram336_run16_eq : (box36647_3_gram336_run8.bind (run row36647Orientation.signs 8 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a4)) = box36647_3_gram336_run16 := by decide +kernel

private def box36647_3_gram336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram336_run16.bind (run row36647Orientation.signs 8 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a791))).map Grid.toRows)
private def box36647_3_gram336_run24 : Option (Grid 11) := box36647_3_gram336_run24Rows.map Grid.ofRows
private theorem box36647_3_gram336_run24_eq : (box36647_3_gram336_run16.bind (run row36647Orientation.signs 8 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a791)) = box36647_3_gram336_run24 := by decide +kernel

private def box36647_3_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram336_run24.bind (run row36647Orientation.signs 8 0x61737192637263a17691a3919271a96163203120321061972197))).map Grid.toRows)
private def box36647_3_gram336_run32 : Option (Grid 11) := box36647_3_gram336_run32Rows.map Grid.ofRows
private theorem box36647_3_gram336_run32_eq : (box36647_3_gram336_run24.bind (run row36647Orientation.signs 8 0x61737192637263a17691a3919271a96163203120321061972197)) = box36647_3_gram336_run32 := by decide +kernel

private def box36647_3_gram336_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram336_run32.bind (run row36647Orientation.signs 5 0x61737192637263a17691))).map Grid.toRows)
private def box36647_3_gram336_run40 : Option (Grid 11) := box36647_3_gram336_run40Rows.map Grid.ofRows
private theorem box36647_3_gram336_run40_eq : (box36647_3_gram336_run32.bind (run row36647Orientation.signs 5 0x61737192637263a17691)) = box36647_3_gram336_run40 := by decide +kernel

private theorem box36647_3_gram336_run : box36647_3_gram332_right.bind (run row36647Orientation.signs 45 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a476947154a961745131406197749686a491a47694a9649864715440a1a4517451) = box36647_3_gram336_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a476947154a961745131406197749686a491a47694a9649864715440a1a4517451 box36647_3_gram336_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a476947154a961745131406197749686a4 box36647_3_gram336_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a4 box36647_3_gram336_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a791 box36647_3_gram336_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x61737192637263a17691a3919271a96163203120321061972197 box36647_3_gram336_run32_eq (box36647_3_gram336_run40_eq)))))

def box36647_3_gram336 : Tree 11 := .close 45 0x61737192637263a17691a3919271a9616320312032106197219792a672a5a765716591a461849372a7917691a961321081a921a9619792a691a476947154a961745131406197749686a491a47694a9649864715440a1a4517451
private theorem box36647_3_gram336_checked : box36647_3_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram332_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram336_run (by decide +kernel)

def box36647_3_gram332 : Tree 11 := .split 14 0x65a2a06260525041a26565a240a1a26565a2a06261a5a26576526052 4 5 (170209619367749) box36647_3_gram333 box36647_3_gram336
private theorem box36647_3_gram332_checked : box36647_3_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram331_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram332_run box36647_3_gram332_left_eq box36647_3_gram332_right_eq box36647_3_gram333_checked box36647_3_gram336_checked

private def box36647_3_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram331_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_3_gram337_run0 : Option (Grid 11) := box36647_3_gram337_run0Rows.map Grid.ofRows
private theorem box36647_3_gram337_run0_eq : (box36647_3_gram331_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_3_gram337_run0 := by decide +kernel

private theorem box36647_3_gram337_run : box36647_3_gram331_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_3_gram337_run0 :=
  box36647_3_gram337_run0_eq

private def box36647_3_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram337_run0 0 0 4 5 (170209619367749) false).map Grid.toRows)
private def box36647_3_gram337_left : Option (Grid 11) := box36647_3_gram337_leftRows.map Grid.ofRows
private theorem box36647_3_gram337_left_eq : splitChild? row36647Orientation.signs box36647_3_gram337_run0 0 0 4 5 (170209619367749) false = box36647_3_gram337_left := by decide +kernel

private def box36647_3_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram337_run0 0 0 4 5 (170209619367749) true).map Grid.toRows)
private def box36647_3_gram337_right : Option (Grid 11) := box36647_3_gram337_rightRows.map Grid.ofRows
private theorem box36647_3_gram337_right_eq : splitChild? row36647Orientation.signs box36647_3_gram337_run0 0 0 4 5 (170209619367749) true = box36647_3_gram337_right := by decide +kernel

private def box36647_3_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram337_left.bind (run row36647Orientation.signs 2 0x91547154))).map Grid.toRows)
private def box36647_3_gram338_run0 : Option (Grid 11) := box36647_3_gram338_run0Rows.map Grid.ofRows
private theorem box36647_3_gram338_run0_eq : (box36647_3_gram337_left.bind (run row36647Orientation.signs 2 0x91547154)) = box36647_3_gram338_run0 := by decide +kernel

private theorem box36647_3_gram338_run : box36647_3_gram337_left.bind (run row36647Orientation.signs 2 0x91547154) = box36647_3_gram338_run0 :=
  box36647_3_gram338_run0_eq

private def box36647_3_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram338_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram338_left : Option (Grid 11) := box36647_3_gram338_leftRows.map Grid.ofRows
private theorem box36647_3_gram338_left_eq : splitChild? row36647Orientation.signs box36647_3_gram338_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram338_left := by decide +kernel

private def box36647_3_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram338_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram338_right : Option (Grid 11) := box36647_3_gram338_rightRows.map Grid.ofRows
private theorem box36647_3_gram338_right_eq : splitChild? row36647Orientation.signs box36647_3_gram338_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram338_right := by decide +kernel

private def box36647_3_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram338_left.bind (run row36647Orientation.signs 8 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691a9616184615281a921a691a46184a96481a982a6a49691a47694a96498648654))).map Grid.toRows)
private def box36647_3_gram339_run0 : Option (Grid 11) := box36647_3_gram339_run0Rows.map Grid.ofRows
private theorem box36647_3_gram339_run0_eq : (box36647_3_gram338_left.bind (run row36647Orientation.signs 8 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691a9616184615281a921a691a46184a96481a982a6a49691a47694a96498648654)) = box36647_3_gram339_run0 := by decide +kernel

private def box36647_3_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram339_run0.bind (run row36647Orientation.signs 8 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691a9616184615281a921a691a46184a964))).map Grid.toRows)
private def box36647_3_gram339_run8 : Option (Grid 11) := box36647_3_gram339_run8Rows.map Grid.ofRows
private theorem box36647_3_gram339_run8_eq : (box36647_3_gram339_run0.bind (run row36647Orientation.signs 8 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691a9616184615281a921a691a46184a964)) = box36647_3_gram339_run8 := by decide +kernel

private def box36647_3_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram339_run8.bind (run row36647Orientation.signs 8 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691))).map Grid.toRows)
private def box36647_3_gram339_run16 : Option (Grid 11) := box36647_3_gram339_run16Rows.map Grid.ofRows
private theorem box36647_3_gram339_run16_eq : (box36647_3_gram339_run8.bind (run row36647Orientation.signs 8 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691)) = box36647_3_gram339_run16 := by decide +kernel

private def box36647_3_gram339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram339_run16.bind (run row36647Orientation.signs 8 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496))).map Grid.toRows)
private def box36647_3_gram339_run24 : Option (Grid 11) := box36647_3_gram339_run24Rows.map Grid.ofRows
private theorem box36647_3_gram339_run24_eq : (box36647_3_gram339_run16.bind (run row36647Orientation.signs 8 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496)) = box36647_3_gram339_run24 := by decide +kernel

private def box36647_3_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram339_run24.bind (run row36647Orientation.signs 8 0x7496217691a4769171547496a47591a476917451))).map Grid.toRows)
private def box36647_3_gram339_run32 : Option (Grid 11) := box36647_3_gram339_run32Rows.map Grid.ofRows
private theorem box36647_3_gram339_run32_eq : (box36647_3_gram339_run24.bind (run row36647Orientation.signs 8 0x7496217691a4769171547496a47591a476917451)) = box36647_3_gram339_run32 := by decide +kernel

private def box36647_3_gram339_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram339_run32.bind (run row36647Orientation.signs 2 0x74962176))).map Grid.toRows)
private def box36647_3_gram339_run40 : Option (Grid 11) := box36647_3_gram339_run40Rows.map Grid.ofRows
private theorem box36647_3_gram339_run40_eq : (box36647_3_gram339_run32.bind (run row36647Orientation.signs 2 0x74962176)) = box36647_3_gram339_run40 := by decide +kernel

private theorem box36647_3_gram339_run : box36647_3_gram338_left.bind (run row36647Orientation.signs 42 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691a9616184615281a921a691a46184a96481a982a6a49691a47694a96498648654) = box36647_3_gram339_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691a9616184615281a921a691a46184a96481a982a6a49691a47694a96498648654 box36647_3_gram339_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691a9616184615281a921a691a46184a964 box36647_3_gram339_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691 box36647_3_gram339_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496 box36647_3_gram339_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x7496217691a4769171547496a47591a476917451 box36647_3_gram339_run32_eq (box36647_3_gram339_run40_eq)))))

private def box36647_3_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram339_run40 0 0 5 6 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram339_left : Option (Grid 11) := box36647_3_gram339_leftRows.map Grid.ofRows
private theorem box36647_3_gram339_left_eq : splitChild? row36647Orientation.signs box36647_3_gram339_run40 0 0 5 6 (67299320061414) false = box36647_3_gram339_left := by decide +kernel

private def box36647_3_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram339_run40 0 0 5 6 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram339_right : Option (Grid 11) := box36647_3_gram339_rightRows.map Grid.ofRows
private theorem box36647_3_gram339_right_eq : splitChild? row36647Orientation.signs box36647_3_gram339_run40 0 0 5 6 (67299320061414) true = box36647_3_gram339_right := by decide +kernel

private def box36647_3_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram339_left.bind (run row36647Orientation.signs 8 0x98739843438293724372873293a131203210319792a642a6876571658254749293a17691a961425185413120321092a6a2657165216561523120))).map Grid.toRows)
private def box36647_3_gram340_run0 : Option (Grid 11) := box36647_3_gram340_run0Rows.map Grid.ofRows
private theorem box36647_3_gram340_run0_eq : (box36647_3_gram339_left.bind (run row36647Orientation.signs 8 0x98739843438293724372873293a131203210319792a642a6876571658254749293a17691a961425185413120321092a6a2657165216561523120)) = box36647_3_gram340_run0 := by decide +kernel

private def box36647_3_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram340_run0.bind (run row36647Orientation.signs 8 0x98739843438293724372873293a131203210319792a642a6876571658254749293a17691a96142518541))).map Grid.toRows)
private def box36647_3_gram340_run8 : Option (Grid 11) := box36647_3_gram340_run8Rows.map Grid.ofRows
private theorem box36647_3_gram340_run8_eq : (box36647_3_gram340_run0.bind (run row36647Orientation.signs 8 0x98739843438293724372873293a131203210319792a642a6876571658254749293a17691a96142518541)) = box36647_3_gram340_run8 := by decide +kernel

private def box36647_3_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram340_run8.bind (run row36647Orientation.signs 8 0x98739843438293724372873293a131203210319792a642a68765))).map Grid.toRows)
private def box36647_3_gram340_run16 : Option (Grid 11) := box36647_3_gram340_run16Rows.map Grid.ofRows
private theorem box36647_3_gram340_run16_eq : (box36647_3_gram340_run8.bind (run row36647Orientation.signs 8 0x98739843438293724372873293a131203210319792a642a68765)) = box36647_3_gram340_run16 := by decide +kernel

private def box36647_3_gram340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram340_run16.bind (run row36647Orientation.signs 5 0x98739843438293724372))).map Grid.toRows)
private def box36647_3_gram340_run24 : Option (Grid 11) := box36647_3_gram340_run24Rows.map Grid.ofRows
private theorem box36647_3_gram340_run24_eq : (box36647_3_gram340_run16.bind (run row36647Orientation.signs 5 0x98739843438293724372)) = box36647_3_gram340_run24 := by decide +kernel

private theorem box36647_3_gram340_run : box36647_3_gram339_left.bind (run row36647Orientation.signs 29 0x98739843438293724372873293a131203210319792a642a6876571658254749293a17691a961425185413120321092a6a2657165216561523120) = box36647_3_gram340_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x98739843438293724372873293a131203210319792a642a6876571658254749293a17691a961425185413120321092a6a2657165216561523120 box36647_3_gram340_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x98739843438293724372873293a131203210319792a642a6876571658254749293a17691a96142518541 box36647_3_gram340_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x98739843438293724372873293a131203210319792a642a68765 box36647_3_gram340_run16_eq (box36647_3_gram340_run24_eq)))

def box36647_3_gram340 : Tree 11 := .close 29 0x98739843438293724372873293a131203210319792a642a6876571658254749293a17691a961425185413120321092a6a2657165216561523120
private theorem box36647_3_gram340_checked : box36647_3_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram339_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram340_run (by decide +kernel)

private def box36647_3_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram339_right.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a482547154937274528742769142513120321082a642a6927672a5a475a2652165865471546152769174513120))).map Grid.toRows)
private def box36647_3_gram341_run0 : Option (Grid 11) := box36647_3_gram341_run0Rows.map Grid.ofRows
private theorem box36647_3_gram341_run0_eq : (box36647_3_gram339_right.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a482547154937274528742769142513120321082a642a6927672a5a475a2652165865471546152769174513120)) = box36647_3_gram341_run0 := by decide +kernel

private def box36647_3_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram341_run0.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a482547154937274528742769142513120321082a642a6927672a5a475))).map Grid.toRows)
private def box36647_3_gram341_run8 : Option (Grid 11) := box36647_3_gram341_run8Rows.map Grid.ofRows
private theorem box36647_3_gram341_run8_eq : (box36647_3_gram341_run0.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a482547154937274528742769142513120321082a642a6927672a5a475)) = box36647_3_gram341_run8 := by decide +kernel

private def box36647_3_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram341_run8.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a4825471549372745287427691))).map Grid.toRows)
private def box36647_3_gram341_run16 : Option (Grid 11) := box36647_3_gram341_run16Rows.map Grid.ofRows
private theorem box36647_3_gram341_run16_eq : (box36647_3_gram341_run8.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a4825471549372745287427691)) = box36647_3_gram341_run16 := by decide +kernel

private def box36647_3_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram341_run16.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496))).map Grid.toRows)
private def box36647_3_gram341_run24 : Option (Grid 11) := box36647_3_gram341_run24Rows.map Grid.ofRows
private theorem box36647_3_gram341_run24_eq : (box36647_3_gram341_run16.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496)) = box36647_3_gram341_run24 := by decide +kernel

private def box36647_3_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram341_run24.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4))).map Grid.toRows)
private def box36647_3_gram341_run32 : Option (Grid 11) := box36647_3_gram341_run32Rows.map Grid.ofRows
private theorem box36647_3_gram341_run32_eq : (box36647_3_gram341_run24.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4)) = box36647_3_gram341_run32 := by decide +kernel

private def box36647_3_gram341_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram341_run32.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742))).map Grid.toRows)
private def box36647_3_gram341_run40 : Option (Grid 11) := box36647_3_gram341_run40Rows.map Grid.ofRows
private theorem box36647_3_gram341_run40_eq : (box36647_3_gram341_run32.bind (run row36647Orientation.signs 8 0x3120328782a631768675769471548273748263728742)) = box36647_3_gram341_run40 := by decide +kernel

private def box36647_3_gram341_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram341_run40.bind (run row36647Orientation.signs 3 0x3120328782a6))).map Grid.toRows)
private def box36647_3_gram341_run48 : Option (Grid 11) := box36647_3_gram341_run48Rows.map Grid.ofRows
private theorem box36647_3_gram341_run48_eq : (box36647_3_gram341_run40.bind (run row36647Orientation.signs 3 0x3120328782a6)) = box36647_3_gram341_run48 := by decide +kernel

private theorem box36647_3_gram341_run : box36647_3_gram339_right.bind (run row36647Orientation.signs 51 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a482547154937274528742769142513120321082a642a6927672a5a475a2652165865471546152769174513120) = box36647_3_gram341_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a482547154937274528742769142513120321082a642a6927672a5a475a2652165865471546152769174513120 box36647_3_gram341_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a482547154937274528742769142513120321082a642a6927672a5a475 box36647_3_gram341_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a4825471549372745287427691 box36647_3_gram341_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496 box36647_3_gram341_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4 box36647_3_gram341_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x3120328782a631768675769471548273748263728742 box36647_3_gram341_run40_eq (box36647_3_gram341_run48_eq))))))

def box36647_3_gram341 : Tree 11 := .close 51 0x3120328782a631768675769471548273748263728742873276918541321063a83197749691a4715493a17691a391a961312032107496a47591a482547154937274528742769142513120321082a642a6927672a5a475a2652165865471546152769174513120
private theorem box36647_3_gram341_checked : box36647_3_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram339_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram341_run (by decide +kernel)

def box36647_3_gram339 : Tree 11 := .split 42 0x7496217691a4769171547496a47591a476917451a475715474517496769191a471547496a475a791769174517154745174967691a9616184615281a921a691a46184a96481a982a6a49691a47694a96498648654 5 6 (67299320061414) box36647_3_gram340 box36647_3_gram341
private theorem box36647_3_gram339_checked : box36647_3_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram338_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram339_run box36647_3_gram339_left_eq box36647_3_gram339_right_eq box36647_3_gram340_checked box36647_3_gram341_checked

private def box36647_3_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram338_right.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691a96142513120321021a691646152312021a6618481a942a691a47694a9649864))).map Grid.toRows)
private def box36647_3_gram342_run0 : Option (Grid 11) := box36647_3_gram342_run0Rows.map Grid.ofRows
private theorem box36647_3_gram342_run0_eq : (box36647_3_gram338_right.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691a96142513120321021a691646152312021a6618481a942a691a47694a9649864)) = box36647_3_gram342_run0 := by decide +kernel

private def box36647_3_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram342_run0.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691a96142513120321021a6916461523120))).map Grid.toRows)
private def box36647_3_gram342_run8 : Option (Grid 11) := box36647_3_gram342_run8Rows.map Grid.ofRows
private theorem box36647_3_gram342_run8_eq : (box36647_3_gram342_run0.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691a96142513120321021a6916461523120)) = box36647_3_gram342_run8 := by decide +kernel

private def box36647_3_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram342_run8.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691))).map Grid.toRows)
private def box36647_3_gram342_run16 : Option (Grid 11) := box36647_3_gram342_run16Rows.map Grid.ofRows
private theorem box36647_3_gram342_run16_eq : (box36647_3_gram342_run8.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691)) = box36647_3_gram342_run16 := by decide +kernel

private def box36647_3_gram342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram342_run16.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397))).map Grid.toRows)
private def box36647_3_gram342_run24 : Option (Grid 11) := box36647_3_gram342_run24Rows.map Grid.ofRows
private theorem box36647_3_gram342_run24_eq : (box36647_3_gram342_run16.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397)) = box36647_3_gram342_run24 := by decide +kernel

private def box36647_3_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram342_run24.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691321082a67496317663858675716563728732))).map Grid.toRows)
private def box36647_3_gram342_run32 : Option (Grid 11) := box36647_3_gram342_run32Rows.map Grid.ofRows
private theorem box36647_3_gram342_run32_eq : (box36647_3_gram342_run24.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691321082a67496317663858675716563728732)) = box36647_3_gram342_run32 := by decide +kernel

private def box36647_3_gram342_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram342_run32.bind (run row36647Orientation.signs 8 0x764374824382637243728732763276913210))).map Grid.toRows)
private def box36647_3_gram342_run40 : Option (Grid 11) := box36647_3_gram342_run40Rows.map Grid.ofRows
private theorem box36647_3_gram342_run40_eq : (box36647_3_gram342_run32.bind (run row36647Orientation.signs 8 0x764374824382637243728732763276913210)) = box36647_3_gram342_run40 := by decide +kernel

private def box36647_3_gram342_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram342_run40.bind (run row36647Orientation.signs 1 0x7643))).map Grid.toRows)
private def box36647_3_gram342_run48 : Option (Grid 11) := box36647_3_gram342_run48Rows.map Grid.ofRows
private theorem box36647_3_gram342_run48_eq : (box36647_3_gram342_run40.bind (run row36647Orientation.signs 1 0x7643)) = box36647_3_gram342_run48 := by decide +kernel

private theorem box36647_3_gram342_run : box36647_3_gram338_right.bind (run row36647Orientation.signs 49 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691a96142513120321021a691646152312021a6618481a942a691a47694a9649864) = box36647_3_gram342_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691a96142513120321021a691646152312021a6618481a942a691a47694a9649864 box36647_3_gram342_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691a96142513120321021a6916461523120 box36647_3_gram342_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691 box36647_3_gram342_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397 box36647_3_gram342_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x76437482438263724372873276327691321082a67496317663858675716563728732 box36647_3_gram342_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x764374824382637243728732763276913210 box36647_3_gram342_run40_eq (box36647_3_gram342_run48_eq))))))

def box36647_3_gram342 : Tree 11 := .close 49 0x76437482438263724372873276327691321082a6749631766385867571656372873276913210319771657691854181a96397539795a682a67165825493a186917691a96142513120321021a691646152312021a6618481a942a691a47694a9649864
private theorem box36647_3_gram342_checked : box36647_3_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram338_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram342_run (by decide +kernel)

def box36647_3_gram338 : Tree 11 := .split 2 0x91547154 4 6 (-170209619367750) box36647_3_gram339 box36647_3_gram342
private theorem box36647_3_gram338_checked : box36647_3_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram337_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram338_run box36647_3_gram338_left_eq box36647_3_gram338_right_eq box36647_3_gram339_checked box36647_3_gram342_checked

private def box36647_3_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram337_right.bind (run row36647Orientation.signs 8 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4769461847154a961745181a991a46194a9649864865491547154a45174519541))).map Grid.toRows)
private def box36647_3_gram343_run0 : Option (Grid 11) := box36647_3_gram343_run0Rows.map Grid.ofRows
private theorem box36647_3_gram343_run0_eq : (box36647_3_gram337_right.bind (run row36647Orientation.signs 8 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4769461847154a961745181a991a46194a9649864865491547154a45174519541)) = box36647_3_gram343_run0 := by decide +kernel

private def box36647_3_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram343_run0.bind (run row36647Orientation.signs 8 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4769461847154a961745181a991a46194))).map Grid.toRows)
private def box36647_3_gram343_run8 : Option (Grid 11) := box36647_3_gram343_run8Rows.map Grid.ofRows
private theorem box36647_3_gram343_run8_eq : (box36647_3_gram343_run0.bind (run row36647Orientation.signs 8 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4769461847154a961745181a991a46194)) = box36647_3_gram343_run8 := by decide +kernel

private def box36647_3_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram343_run8.bind (run row36647Orientation.signs 8 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4))).map Grid.toRows)
private def box36647_3_gram343_run16 : Option (Grid 11) := box36647_3_gram343_run16Rows.map Grid.ofRows
private theorem box36647_3_gram343_run16_eq : (box36647_3_gram343_run8.bind (run row36647Orientation.signs 8 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4)) = box36647_3_gram343_run16 := by decide +kernel

private def box36647_3_gram343_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram343_run16.bind (run row36647Orientation.signs 8 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184))).map Grid.toRows)
private def box36647_3_gram343_run24 : Option (Grid 11) := box36647_3_gram343_run24Rows.map Grid.ofRows
private theorem box36647_3_gram343_run24_eq : (box36647_3_gram343_run16.bind (run row36647Orientation.signs 8 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184)) = box36647_3_gram343_run24 := by decide +kernel

private def box36647_3_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram343_run24.bind (run row36647Orientation.signs 8 0x21a97154a96174517496927676917154749691a46184))).map Grid.toRows)
private def box36647_3_gram343_run32 : Option (Grid 11) := box36647_3_gram343_run32Rows.map Grid.ofRows
private theorem box36647_3_gram343_run32_eq : (box36647_3_gram343_run24.bind (run row36647Orientation.signs 8 0x21a97154a96174517496927676917154749691a46184)) = box36647_3_gram343_run32 := by decide +kernel

private def box36647_3_gram343_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram343_run32.bind (run row36647Orientation.signs 3 0x21a97154a961))).map Grid.toRows)
private def box36647_3_gram343_run40 : Option (Grid 11) := box36647_3_gram343_run40Rows.map Grid.ofRows
private theorem box36647_3_gram343_run40_eq : (box36647_3_gram343_run32.bind (run row36647Orientation.signs 3 0x21a97154a961)) = box36647_3_gram343_run40 := by decide +kernel

private theorem box36647_3_gram343_run : box36647_3_gram337_right.bind (run row36647Orientation.signs 43 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4769461847154a961745181a991a46194a9649864865491547154a45174519541) = box36647_3_gram343_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4769461847154a961745181a991a46194a9649864865491547154a45174519541 box36647_3_gram343_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4769461847154a961745181a991a46194 box36647_3_gram343_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4 box36647_3_gram343_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184 box36647_3_gram343_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x21a97154a96174517496927676917154749691a46184 box36647_3_gram343_run32_eq (box36647_3_gram343_run40_eq)))))

private def box36647_3_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram343_run40 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram343_left : Option (Grid 11) := box36647_3_gram343_leftRows.map Grid.ofRows
private theorem box36647_3_gram343_left_eq : splitChild? row36647Orientation.signs box36647_3_gram343_run40 0 0 4 6 (-170209619367750) false = box36647_3_gram343_left := by decide +kernel

private def box36647_3_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram343_run40 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram343_right : Option (Grid 11) := box36647_3_gram343_rightRows.map Grid.ofRows
private theorem box36647_3_gram343_right_eq : splitChild? row36647Orientation.signs box36647_3_gram343_run40 0 0 4 6 (-170209619367750) true = box36647_3_gram343_right := by decide +kernel

private def box36647_3_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram343_left.bind (run row36647Orientation.signs 2 0x41a5a496))).map Grid.toRows)
private def box36647_3_gram344_run0 : Option (Grid 11) := box36647_3_gram344_run0Rows.map Grid.ofRows
private theorem box36647_3_gram344_run0_eq : (box36647_3_gram343_left.bind (run row36647Orientation.signs 2 0x41a5a496)) = box36647_3_gram344_run0 := by decide +kernel

private theorem box36647_3_gram344_run : box36647_3_gram343_left.bind (run row36647Orientation.signs 2 0x41a5a496) = box36647_3_gram344_run0 :=
  box36647_3_gram344_run0_eq

def box36647_3_gram344 : Tree 11 := .close 2 0x41a5a496
private theorem box36647_3_gram344_checked : box36647_3_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram343_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram344_run (by decide +kernel)

private def box36647_3_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram343_right.bind (run row36647Orientation.signs 8 0x648386434382867263724372873276914251321063a8319782a67496429692762176716586a4825493a17691a3919271a96142513120321021a67165618476913120))).map Grid.toRows)
private def box36647_3_gram345_run0 : Option (Grid 11) := box36647_3_gram345_run0Rows.map Grid.ofRows
private theorem box36647_3_gram345_run0_eq : (box36647_3_gram343_right.bind (run row36647Orientation.signs 8 0x648386434382867263724372873276914251321063a8319782a67496429692762176716586a4825493a17691a3919271a96142513120321021a67165618476913120)) = box36647_3_gram345_run0 := by decide +kernel

private def box36647_3_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram345_run0.bind (run row36647Orientation.signs 8 0x648386434382867263724372873276914251321063a8319782a67496429692762176716586a4825493a17691a3919271a961))).map Grid.toRows)
private def box36647_3_gram345_run8 : Option (Grid 11) := box36647_3_gram345_run8Rows.map Grid.ofRows
private theorem box36647_3_gram345_run8_eq : (box36647_3_gram345_run0.bind (run row36647Orientation.signs 8 0x648386434382867263724372873276914251321063a8319782a67496429692762176716586a4825493a17691a3919271a961)) = box36647_3_gram345_run8 := by decide +kernel

private def box36647_3_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram345_run8.bind (run row36647Orientation.signs 8 0x648386434382867263724372873276914251321063a8319782a67496429692762176))).map Grid.toRows)
private def box36647_3_gram345_run16 : Option (Grid 11) := box36647_3_gram345_run16Rows.map Grid.ofRows
private theorem box36647_3_gram345_run16_eq : (box36647_3_gram345_run8.bind (run row36647Orientation.signs 8 0x648386434382867263724372873276914251321063a8319782a67496429692762176)) = box36647_3_gram345_run16 := by decide +kernel

private def box36647_3_gram345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram345_run16.bind (run row36647Orientation.signs 8 0x648386434382867263724372873276914251))).map Grid.toRows)
private def box36647_3_gram345_run24 : Option (Grid 11) := box36647_3_gram345_run24Rows.map Grid.ofRows
private theorem box36647_3_gram345_run24_eq : (box36647_3_gram345_run16.bind (run row36647Orientation.signs 8 0x648386434382867263724372873276914251)) = box36647_3_gram345_run24 := by decide +kernel

private def box36647_3_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram345_run24.bind (run row36647Orientation.signs 1 0x6483))).map Grid.toRows)
private def box36647_3_gram345_run32 : Option (Grid 11) := box36647_3_gram345_run32Rows.map Grid.ofRows
private theorem box36647_3_gram345_run32_eq : (box36647_3_gram345_run24.bind (run row36647Orientation.signs 1 0x6483)) = box36647_3_gram345_run32 := by decide +kernel

private theorem box36647_3_gram345_run : box36647_3_gram343_right.bind (run row36647Orientation.signs 33 0x648386434382867263724372873276914251321063a8319782a67496429692762176716586a4825493a17691a3919271a96142513120321021a67165618476913120) = box36647_3_gram345_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x648386434382867263724372873276914251321063a8319782a67496429692762176716586a4825493a17691a3919271a96142513120321021a67165618476913120 box36647_3_gram345_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x648386434382867263724372873276914251321063a8319782a67496429692762176716586a4825493a17691a3919271a961 box36647_3_gram345_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x648386434382867263724372873276914251321063a8319782a67496429692762176 box36647_3_gram345_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x648386434382867263724372873276914251 box36647_3_gram345_run24_eq (box36647_3_gram345_run32_eq))))

def box36647_3_gram345 : Tree 11 := .close 33 0x648386434382867263724372873276914251321063a8319782a67496429692762176716586a4825493a17691a3919271a96142513120321021a67165618476913120
private theorem box36647_3_gram345_checked : box36647_3_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram343_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram345_run (by decide +kernel)

def box36647_3_gram343 : Tree 11 := .split 43 0x21a97154a96174517496927676917154749691a4618461527691a96181a921a9927691a46184715461527691a961745181a921a691a4769461847154a961745181a991a46194a9649864865491547154a45174519541 4 6 (-170209619367750) box36647_3_gram344 box36647_3_gram345
private theorem box36647_3_gram343_checked : box36647_3_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram337_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram343_run box36647_3_gram343_left_eq box36647_3_gram343_right_eq box36647_3_gram344_checked box36647_3_gram345_checked

def box36647_3_gram337 : Tree 11 := .split 2 0xa2656152 4 5 (170209619367749) box36647_3_gram338 box36647_3_gram343
private theorem box36647_3_gram337_checked : box36647_3_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram331_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram337_run box36647_3_gram337_left_eq box36647_3_gram337_right_eq box36647_3_gram338_checked box36647_3_gram343_checked

def box36647_3_gram331 : Tree 11 := .split 2 0xa49686a4 5 6 (41571745234831) box36647_3_gram332 box36647_3_gram337
private theorem box36647_3_gram331_checked : box36647_3_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram330_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram331_run box36647_3_gram331_left_eq box36647_3_gram331_right_eq box36647_3_gram332_checked box36647_3_gram337_checked

private def box36647_3_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram330_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_3_gram346_run0 : Option (Grid 11) := box36647_3_gram346_run0Rows.map Grid.ofRows
private theorem box36647_3_gram346_run0_eq : (box36647_3_gram330_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_3_gram346_run0 := by decide +kernel

private theorem box36647_3_gram346_run : box36647_3_gram330_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_3_gram346_run0 :=
  box36647_3_gram346_run0_eq

private def box36647_3_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram346_run0 0 0 5 6 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram346_left : Option (Grid 11) := box36647_3_gram346_leftRows.map Grid.ofRows
private theorem box36647_3_gram346_left_eq : splitChild? row36647Orientation.signs box36647_3_gram346_run0 0 0 5 6 (41571745234831) false = box36647_3_gram346_left := by decide +kernel

private def box36647_3_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram346_run0 0 0 5 6 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram346_right : Option (Grid 11) := box36647_3_gram346_rightRows.map Grid.ofRows
private theorem box36647_3_gram346_right_eq : splitChild? row36647Orientation.signs box36647_3_gram346_run0 0 0 5 6 (41571745234831) true = box36647_3_gram346_right := by decide +kernel

private def box36647_3_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram346_left.bind (run row36647Orientation.signs 4 0x65a261a5a2657652))).map Grid.toRows)
private def box36647_3_gram347_run0 : Option (Grid 11) := box36647_3_gram347_run0Rows.map Grid.ofRows
private theorem box36647_3_gram347_run0_eq : (box36647_3_gram346_left.bind (run row36647Orientation.signs 4 0x65a261a5a2657652)) = box36647_3_gram347_run0 := by decide +kernel

private theorem box36647_3_gram347_run : box36647_3_gram346_left.bind (run row36647Orientation.signs 4 0x65a261a5a2657652) = box36647_3_gram347_run0 :=
  box36647_3_gram347_run0_eq

private def box36647_3_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram347_run0 0 0 4 5 (170209619367749) false).map Grid.toRows)
private def box36647_3_gram347_left : Option (Grid 11) := box36647_3_gram347_leftRows.map Grid.ofRows
private theorem box36647_3_gram347_left_eq : splitChild? row36647Orientation.signs box36647_3_gram347_run0 0 0 4 5 (170209619367749) false = box36647_3_gram347_left := by decide +kernel

private def box36647_3_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram347_run0 0 0 4 5 (170209619367749) true).map Grid.toRows)
private def box36647_3_gram347_right : Option (Grid 11) := box36647_3_gram347_rightRows.map Grid.ofRows
private theorem box36647_3_gram347_right_eq : splitChild? row36647Orientation.signs box36647_3_gram347_run0 0 0 4 5 (170209619367749) true = box36647_3_gram347_right := by decide +kernel

private def box36647_3_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram347_left.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_3_gram348_run0 : Option (Grid 11) := box36647_3_gram348_run0Rows.map Grid.ofRows
private theorem box36647_3_gram348_run0_eq : (box36647_3_gram347_left.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_3_gram348_run0 := by decide +kernel

private theorem box36647_3_gram348_run : box36647_3_gram347_left.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_3_gram348_run0 :=
  box36647_3_gram348_run0_eq

def box36647_3_gram348 : Tree 11 := .close 3 0x619491646154
private theorem box36647_3_gram348_checked : box36647_3_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram347_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram348_run (by decide +kernel)

private def box36647_3_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram347_right.bind (run row36647Orientation.signs 8 0x61977196716591a461a47691a961a461645191a476946194a964916491547154a4519541))).map Grid.toRows)
private def box36647_3_gram349_run0 : Option (Grid 11) := box36647_3_gram349_run0Rows.map Grid.ofRows
private theorem box36647_3_gram349_run0_eq : (box36647_3_gram347_right.bind (run row36647Orientation.signs 8 0x61977196716591a461a47691a961a461645191a476946194a964916491547154a4519541)) = box36647_3_gram349_run0 := by decide +kernel

private def box36647_3_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram349_run0.bind (run row36647Orientation.signs 8 0x61977196716591a461a47691a961a461645191a4))).map Grid.toRows)
private def box36647_3_gram349_run8 : Option (Grid 11) := box36647_3_gram349_run8Rows.map Grid.ofRows
private theorem box36647_3_gram349_run8_eq : (box36647_3_gram349_run0.bind (run row36647Orientation.signs 8 0x61977196716591a461a47691a961a461645191a4)) = box36647_3_gram349_run8 := by decide +kernel

private def box36647_3_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram349_run8.bind (run row36647Orientation.signs 2 0x61977196))).map Grid.toRows)
private def box36647_3_gram349_run16 : Option (Grid 11) := box36647_3_gram349_run16Rows.map Grid.ofRows
private theorem box36647_3_gram349_run16_eq : (box36647_3_gram349_run8.bind (run row36647Orientation.signs 2 0x61977196)) = box36647_3_gram349_run16 := by decide +kernel

private theorem box36647_3_gram349_run : box36647_3_gram347_right.bind (run row36647Orientation.signs 18 0x61977196716591a461a47691a961a461645191a476946194a964916491547154a4519541) = box36647_3_gram349_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x61977196716591a461a47691a961a461645191a476946194a964916491547154a4519541 box36647_3_gram349_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x61977196716591a461a47691a961a461645191a4 box36647_3_gram349_run8_eq (box36647_3_gram349_run16_eq))

def box36647_3_gram349 : Tree 11 := .close 18 0x61977196716591a461a47691a961a461645191a476946194a964916491547154a4519541
private theorem box36647_3_gram349_checked : box36647_3_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram347_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram349_run (by decide +kernel)

def box36647_3_gram347 : Tree 11 := .split 4 0x65a261a5a2657652 4 5 (170209619367749) box36647_3_gram348 box36647_3_gram349
private theorem box36647_3_gram347_checked : box36647_3_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram346_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram347_run box36647_3_gram347_left_eq box36647_3_gram347_right_eq box36647_3_gram348_checked box36647_3_gram349_checked

private def box36647_3_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram346_right.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_3_gram350_run0 : Option (Grid 11) := box36647_3_gram350_run0Rows.map Grid.ofRows
private theorem box36647_3_gram350_run0_eq : (box36647_3_gram346_right.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_3_gram350_run0 := by decide +kernel

private theorem box36647_3_gram350_run : box36647_3_gram346_right.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_3_gram350_run0 :=
  box36647_3_gram350_run0_eq

private def box36647_3_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram350_run0 0 0 4 5 (170209619367749) false).map Grid.toRows)
private def box36647_3_gram350_left : Option (Grid 11) := box36647_3_gram350_leftRows.map Grid.ofRows
private theorem box36647_3_gram350_left_eq : splitChild? row36647Orientation.signs box36647_3_gram350_run0 0 0 4 5 (170209619367749) false = box36647_3_gram350_left := by decide +kernel

private def box36647_3_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram350_run0 0 0 4 5 (170209619367749) true).map Grid.toRows)
private def box36647_3_gram350_right : Option (Grid 11) := box36647_3_gram350_rightRows.map Grid.ofRows
private theorem box36647_3_gram350_right_eq : splitChild? row36647Orientation.signs box36647_3_gram350_run0 0 0 4 5 (170209619367749) true = box36647_3_gram350_right := by decide +kernel

private def box36647_3_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram350_left.bind (run row36647Orientation.signs 8 0x96426451425142962196927692a491a461a4a46261527691a9614251769461949164715421546152425121a661949154))).map Grid.toRows)
private def box36647_3_gram351_run0 : Option (Grid 11) := box36647_3_gram351_run0Rows.map Grid.ofRows
private theorem box36647_3_gram351_run0_eq : (box36647_3_gram350_left.bind (run row36647Orientation.signs 8 0x96426451425142962196927692a491a461a4a46261527691a9614251769461949164715421546152425121a661949154)) = box36647_3_gram351_run0 := by decide +kernel

private def box36647_3_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram351_run0.bind (run row36647Orientation.signs 8 0x96426451425142962196927692a491a461a4a46261527691a961425176946194))).map Grid.toRows)
private def box36647_3_gram351_run8 : Option (Grid 11) := box36647_3_gram351_run8Rows.map Grid.ofRows
private theorem box36647_3_gram351_run8_eq : (box36647_3_gram351_run0.bind (run row36647Orientation.signs 8 0x96426451425142962196927692a491a461a4a46261527691a961425176946194)) = box36647_3_gram351_run8 := by decide +kernel

private def box36647_3_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram351_run8.bind (run row36647Orientation.signs 8 0x96426451425142962196927692a491a4))).map Grid.toRows)
private def box36647_3_gram351_run16 : Option (Grid 11) := box36647_3_gram351_run16Rows.map Grid.ofRows
private theorem box36647_3_gram351_run16_eq : (box36647_3_gram351_run8.bind (run row36647Orientation.signs 8 0x96426451425142962196927692a491a4)) = box36647_3_gram351_run16 := by decide +kernel

private theorem box36647_3_gram351_run : box36647_3_gram350_left.bind (run row36647Orientation.signs 24 0x96426451425142962196927692a491a461a4a46261527691a9614251769461949164715421546152425121a661949154) = box36647_3_gram351_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x96426451425142962196927692a491a461a4a46261527691a9614251769461949164715421546152425121a661949154 box36647_3_gram351_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x96426451425142962196927692a491a461a4a46261527691a961425176946194 box36647_3_gram351_run8_eq (box36647_3_gram351_run16_eq))

def box36647_3_gram351 : Tree 11 := .close 24 0x96426451425142962196927692a491a461a4a46261527691a9614251769461949164715421546152425121a661949154
private theorem box36647_3_gram351_checked : box36647_3_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram350_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram351_run (by decide +kernel)

private def box36647_3_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram350_right.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541))).map Grid.toRows)
private def box36647_3_gram352_run0 : Option (Grid 11) := box36647_3_gram352_run0Rows.map Grid.ofRows
private theorem box36647_3_gram352_run0_eq : (box36647_3_gram350_right.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541)) = box36647_3_gram352_run0 := by decide +kernel

private def box36647_3_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram352_run0.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a691a461a4619471546152a961745121a6))).map Grid.toRows)
private def box36647_3_gram352_run8 : Option (Grid 11) := box36647_3_gram352_run8Rows.map Grid.ofRows
private theorem box36647_3_gram352_run8_eq : (box36647_3_gram352_run0.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a691a461a4619471546152a961745121a6)) = box36647_3_gram352_run8 := by decide +kernel

private def box36647_3_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram352_run8.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a6))).map Grid.toRows)
private def box36647_3_gram352_run16 : Option (Grid 11) := box36647_3_gram352_run16Rows.map Grid.ofRows
private theorem box36647_3_gram352_run16_eq : (box36647_3_gram352_run8.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a6)) = box36647_3_gram352_run16 := by decide +kernel

private def box36647_3_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram352_run16.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4))).map Grid.toRows)
private def box36647_3_gram352_run24 : Option (Grid 11) := box36647_3_gram352_run24Rows.map Grid.ofRows
private theorem box36647_3_gram352_run24_eq : (box36647_3_gram352_run16.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4)) = box36647_3_gram352_run24 := by decide +kernel

private def box36647_3_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram352_run24.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397))).map Grid.toRows)
private def box36647_3_gram352_run32 : Option (Grid 11) := box36647_3_gram352_run32Rows.map Grid.ofRows
private theorem box36647_3_gram352_run32_eq : (box36647_3_gram352_run24.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397)) = box36647_3_gram352_run32 := by decide +kernel

private def box36647_3_gram352_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram352_run32.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961))).map Grid.toRows)
private def box36647_3_gram352_run40 : Option (Grid 11) := box36647_3_gram352_run40Rows.map Grid.ofRows
private theorem box36647_3_gram352_run40_eq : (box36647_3_gram352_run32.bind (run row36647Orientation.signs 8 0xa863865363725362a34263a17691a3914391a961)) = box36647_3_gram352_run40 := by decide +kernel

private def box36647_3_gram352_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram352_run40.bind (run row36647Orientation.signs 2 0xa8638653))).map Grid.toRows)
private def box36647_3_gram352_run48 : Option (Grid 11) := box36647_3_gram352_run48Rows.map Grid.ofRows
private theorem box36647_3_gram352_run48_eq : (box36647_3_gram352_run40.bind (run row36647Orientation.signs 2 0xa8638653)) = box36647_3_gram352_run48 := by decide +kernel

private theorem box36647_3_gram352_run : box36647_3_gram350_right.bind (run row36647Orientation.signs 50 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541) = box36647_3_gram352_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541 box36647_3_gram352_run0_eq (run_from_eq row36647Orientation.signs 8 34 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a691a461a4619471546152a961745121a6 box36647_3_gram352_run8_eq (run_from_eq row36647Orientation.signs 8 26 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a6 box36647_3_gram352_run16_eq (run_from_eq row36647Orientation.signs 8 18 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4 box36647_3_gram352_run24_eq (run_from_eq row36647Orientation.signs 8 10 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397 box36647_3_gram352_run32_eq (run_from_eq row36647Orientation.signs 8 2 0xa863865363725362a34263a17691a3914391a961 box36647_3_gram352_run40_eq (box36647_3_gram352_run48_eq))))))

def box36647_3_gram352 : Tree 11 := .close 50 0xa863865363725362a34263a17691a3914391a961a4619361425185413120321063a85397319795a681a621a6716586a491a461a4637293a17691a391a961a461312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541
private theorem box36647_3_gram352_checked : box36647_3_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram350_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram352_run (by decide +kernel)

def box36647_3_gram350 : Tree 11 := .split 3 0x42a6a2656152 4 5 (170209619367749) box36647_3_gram351 box36647_3_gram352
private theorem box36647_3_gram350_checked : box36647_3_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram346_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram350_run box36647_3_gram350_left_eq box36647_3_gram350_right_eq box36647_3_gram351_checked box36647_3_gram352_checked

def box36647_3_gram346 : Tree 11 := .split 1 0x6194 5 6 (41571745234831) box36647_3_gram347 box36647_3_gram350
private theorem box36647_3_gram346_checked : box36647_3_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram330_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram346_run box36647_3_gram346_left_eq box36647_3_gram346_right_eq box36647_3_gram347_checked box36647_3_gram350_checked

def box36647_3_gram330 : Tree 11 := .split 8 0x2150915471545041a451745140519541 4 6 (-144482044541166) box36647_3_gram331 box36647_3_gram346
theorem box36647_3_gram330_checked : box36647_3_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram284_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram330_run box36647_3_gram330_left_eq box36647_3_gram330_right_eq box36647_3_gram331_checked box36647_3_gram346_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
