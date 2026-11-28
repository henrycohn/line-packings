module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram101_run : box17503_10_gram43_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram43_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram43_right

private def box17503_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram43_right 0 0 1 8 (150338341237739) false).map Grid.toRows)
private def box17503_10_gram101_left : Option (Grid 11) := box17503_10_gram101_leftRows.map Grid.ofRows
private theorem box17503_10_gram101_left_eq : splitChild? row17503Orientation.signs box17503_10_gram43_right 0 0 1 8 (150338341237739) false = box17503_10_gram101_left := by decide +kernel

private def box17503_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram43_right 0 0 1 8 (150338341237739) true).map Grid.toRows)
private def box17503_10_gram101_right : Option (Grid 11) := box17503_10_gram101_rightRows.map Grid.ofRows
private theorem box17503_10_gram101_right_eq : splitChild? row17503Orientation.signs box17503_10_gram43_right 0 0 1 8 (150338341237739) true = box17503_10_gram101_right := by decide +kernel

private def box17503_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram101_left.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_10_gram102_run0 : Option (Grid 11) := box17503_10_gram102_run0Rows.map Grid.ofRows
private theorem box17503_10_gram102_run0_eq : (box17503_10_gram101_left.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_10_gram102_run0 := by decide +kernel

private theorem box17503_10_gram102_run : box17503_10_gram101_left.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_10_gram102_run0 :=
  box17503_10_gram102_run0_eq

private def box17503_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram102_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram102_left : Option (Grid 11) := box17503_10_gram102_leftRows.map Grid.ofRows
private theorem box17503_10_gram102_left_eq : splitChild? row17503Orientation.signs box17503_10_gram102_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram102_left := by decide +kernel

private def box17503_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram102_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram102_right : Option (Grid 11) := box17503_10_gram102_rightRows.map Grid.ofRows
private theorem box17503_10_gram102_right_eq : splitChild? row17503Orientation.signs box17503_10_gram102_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram102_right := by decide +kernel

private def box17503_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram102_left.bind (run row17503Orientation.signs 5 0x438153a882a5a28584a1))).map Grid.toRows)
private def box17503_10_gram103_run0 : Option (Grid 11) := box17503_10_gram103_run0Rows.map Grid.ofRows
private theorem box17503_10_gram103_run0_eq : (box17503_10_gram102_left.bind (run row17503Orientation.signs 5 0x438153a882a5a28584a1)) = box17503_10_gram103_run0 := by decide +kernel

private theorem box17503_10_gram103_run : box17503_10_gram102_left.bind (run row17503Orientation.signs 5 0x438153a882a5a28584a1) = box17503_10_gram103_run0 :=
  box17503_10_gram103_run0_eq

private def box17503_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram103_run0 0 0 1 10 (23591716447107) false).map Grid.toRows)
private def box17503_10_gram103_left : Option (Grid 11) := box17503_10_gram103_leftRows.map Grid.ofRows
private theorem box17503_10_gram103_left_eq : splitChild? row17503Orientation.signs box17503_10_gram103_run0 0 0 1 10 (23591716447107) false = box17503_10_gram103_left := by decide +kernel

private def box17503_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram103_run0 0 0 1 10 (23591716447107) true).map Grid.toRows)
private def box17503_10_gram103_right : Option (Grid 11) := box17503_10_gram103_rightRows.map Grid.ofRows
private theorem box17503_10_gram103_right_eq : splitChild? row17503Orientation.signs box17503_10_gram103_run0 0 0 1 10 (23591716447107) true = box17503_10_gram103_right := by decide +kernel

private def box17503_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram103_left.bind (run row17503Orientation.signs 8 0x805282a150a1a071803121a05187a087a2857583718370838173a07350a287a182a1a381a081a341a041))).map Grid.toRows)
private def box17503_10_gram104_run0 : Option (Grid 11) := box17503_10_gram104_run0Rows.map Grid.ofRows
private theorem box17503_10_gram104_run0_eq : (box17503_10_gram103_left.bind (run row17503Orientation.signs 8 0x805282a150a1a071803121a05187a087a2857583718370838173a07350a287a182a1a381a081a341a041)) = box17503_10_gram104_run0 := by decide +kernel

private def box17503_10_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram104_run0.bind (run row17503Orientation.signs 8 0x805282a150a1a071803121a05187a087a2857583718370838173))).map Grid.toRows)
private def box17503_10_gram104_run8 : Option (Grid 11) := box17503_10_gram104_run8Rows.map Grid.ofRows
private theorem box17503_10_gram104_run8_eq : (box17503_10_gram104_run0.bind (run row17503Orientation.signs 8 0x805282a150a1a071803121a05187a087a2857583718370838173)) = box17503_10_gram104_run8 := by decide +kernel

private def box17503_10_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram104_run8.bind (run row17503Orientation.signs 5 0x805282a150a1a0718031))).map Grid.toRows)
private def box17503_10_gram104_run16 : Option (Grid 11) := box17503_10_gram104_run16Rows.map Grid.ofRows
private theorem box17503_10_gram104_run16_eq : (box17503_10_gram104_run8.bind (run row17503Orientation.signs 5 0x805282a150a1a0718031)) = box17503_10_gram104_run16 := by decide +kernel

private theorem box17503_10_gram104_run : box17503_10_gram103_left.bind (run row17503Orientation.signs 21 0x805282a150a1a071803121a05187a087a2857583718370838173a07350a287a182a1a381a081a341a041) = box17503_10_gram104_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x805282a150a1a071803121a05187a087a2857583718370838173a07350a287a182a1a381a081a341a041 box17503_10_gram104_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x805282a150a1a071803121a05187a087a2857583718370838173 box17503_10_gram104_run8_eq (box17503_10_gram104_run16_eq))

def box17503_10_gram104 : Tree 11 := .close 21 0x805282a150a1a071803121a05187a087a2857583718370838173a07350a287a182a1a381a081a341a041
private theorem box17503_10_gram104_checked : box17503_10_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram103_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram104_run (by decide +kernel)

private def box17503_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram103_right.bind (run row17503Orientation.signs 7 0xa28582a1a28582a1a28582a1a041))).map Grid.toRows)
private def box17503_10_gram105_run0 : Option (Grid 11) := box17503_10_gram105_run0Rows.map Grid.ofRows
private theorem box17503_10_gram105_run0_eq : (box17503_10_gram103_right.bind (run row17503Orientation.signs 7 0xa28582a1a28582a1a28582a1a041)) = box17503_10_gram105_run0 := by decide +kernel

private theorem box17503_10_gram105_run : box17503_10_gram103_right.bind (run row17503Orientation.signs 7 0xa28582a1a28582a1a28582a1a041) = box17503_10_gram105_run0 :=
  box17503_10_gram105_run0_eq

private def box17503_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram105_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram105_left : Option (Grid 11) := box17503_10_gram105_leftRows.map Grid.ofRows
private theorem box17503_10_gram105_left_eq : splitChild? row17503Orientation.signs box17503_10_gram105_run0 0 0 1 8 (126034387028458) false = box17503_10_gram105_left := by decide +kernel

private def box17503_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram105_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram105_right : Option (Grid 11) := box17503_10_gram105_rightRows.map Grid.ofRows
private theorem box17503_10_gram105_right_eq : splitChild? row17503Orientation.signs box17503_10_gram105_run0 0 0 1 8 (126034387028458) true = box17503_10_gram105_right := by decide +kernel

private def box17503_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram105_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_10_gram106_run0 : Option (Grid 11) := box17503_10_gram106_run0Rows.map Grid.ofRows
private theorem box17503_10_gram106_run0_eq : (box17503_10_gram105_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_10_gram106_run0 := by decide +kernel

private theorem box17503_10_gram106_run : box17503_10_gram105_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_10_gram106_run0 :=
  box17503_10_gram106_run0_eq

def box17503_10_gram106 : Tree 11 := .close 2 0x817387a1
private theorem box17503_10_gram106_checked : box17503_10_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram106_run (by decide +kernel)

private def box17503_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram105_right.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a087a2857183708387a182a087a3a381a0818031))).map Grid.toRows)
private def box17503_10_gram107_run0 : Option (Grid 11) := box17503_10_gram107_run0Rows.map Grid.ofRows
private theorem box17503_10_gram107_run0_eq : (box17503_10_gram105_right.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a087a2857183708387a182a087a3a381a0818031)) = box17503_10_gram107_run0 := by decide +kernel

private def box17503_10_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram107_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a087a285))).map Grid.toRows)
private def box17503_10_gram107_run8 : Option (Grid 11) := box17503_10_gram107_run8Rows.map Grid.ofRows
private theorem box17503_10_gram107_run8_eq : (box17503_10_gram107_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a087a285)) = box17503_10_gram107_run8 := by decide +kernel

private def box17503_10_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram107_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_10_gram107_run16 : Option (Grid 11) := box17503_10_gram107_run16Rows.map Grid.ofRows
private theorem box17503_10_gram107_run16_eq : (box17503_10_gram107_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_10_gram107_run16 := by decide +kernel

private theorem box17503_10_gram107_run : box17503_10_gram105_right.bind (run row17503Orientation.signs 17 0x9276976292a172a1978121a0a980a087a2857183708387a182a087a3a381a0818031) = box17503_10_gram107_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9276976292a172a1978121a0a980a087a2857183708387a182a087a3a381a0818031 box17503_10_gram107_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9276976292a172a1978121a0a980a087a285 box17503_10_gram107_run8_eq (box17503_10_gram107_run16_eq))

def box17503_10_gram107 : Tree 11 := .close 17 0x9276976292a172a1978121a0a980a087a2857183708387a182a087a3a381a0818031
private theorem box17503_10_gram107_checked : box17503_10_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram107_run (by decide +kernel)

def box17503_10_gram105 : Tree 11 := .split 7 0xa28582a1a28582a1a28582a1a041 1 8 (126034387028458) box17503_10_gram106 box17503_10_gram107
private theorem box17503_10_gram105_checked : box17503_10_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram103_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram105_run box17503_10_gram105_left_eq box17503_10_gram105_right_eq box17503_10_gram106_checked box17503_10_gram107_checked

def box17503_10_gram103 : Tree 11 := .split 5 0x438153a882a5a28584a1 1 10 (23591716447107) box17503_10_gram104 box17503_10_gram105
private theorem box17503_10_gram103_checked : box17503_10_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram102_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram103_run box17503_10_gram103_left_eq box17503_10_gram103_right_eq box17503_10_gram104_checked box17503_10_gram105_checked

private def box17503_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram102_right.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_10_gram108_run0 : Option (Grid 11) := box17503_10_gram108_run0Rows.map Grid.ofRows
private theorem box17503_10_gram108_run0_eq : (box17503_10_gram102_right.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_10_gram108_run0 := by decide +kernel

private theorem box17503_10_gram108_run : box17503_10_gram102_right.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_10_gram108_run0 :=
  box17503_10_gram108_run0_eq

private def box17503_10_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram108_run0 0 0 1 10 (23591716447107) false).map Grid.toRows)
private def box17503_10_gram108_left : Option (Grid 11) := box17503_10_gram108_leftRows.map Grid.ofRows
private theorem box17503_10_gram108_left_eq : splitChild? row17503Orientation.signs box17503_10_gram108_run0 0 0 1 10 (23591716447107) false = box17503_10_gram108_left := by decide +kernel

private def box17503_10_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram108_run0 0 0 1 10 (23591716447107) true).map Grid.toRows)
private def box17503_10_gram108_right : Option (Grid 11) := box17503_10_gram108_rightRows.map Grid.ofRows
private theorem box17503_10_gram108_right_eq : splitChild? row17503Orientation.signs box17503_10_gram108_run0 0 0 1 10 (23591716447107) true = box17503_10_gram108_right := by decide +kernel

private def box17503_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram108_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_10_gram109_run0 : Option (Grid 11) := box17503_10_gram109_run0Rows.map Grid.ofRows
private theorem box17503_10_gram109_run0_eq : (box17503_10_gram108_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_10_gram109_run0 := by decide +kernel

private theorem box17503_10_gram109_run : box17503_10_gram108_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_10_gram109_run0 :=
  box17503_10_gram109_run0_eq

def box17503_10_gram109 : Tree 11 := .close 1 0x87a1
private theorem box17503_10_gram109_checked : box17503_10_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram108_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram109_run (by decide +kernel)

private def box17503_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram108_right.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_10_gram110_run0 : Option (Grid 11) := box17503_10_gram110_run0Rows.map Grid.ofRows
private theorem box17503_10_gram110_run0_eq : (box17503_10_gram108_right.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_10_gram110_run0 := by decide +kernel

private theorem box17503_10_gram110_run : box17503_10_gram108_right.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_10_gram110_run0 :=
  box17503_10_gram110_run0_eq

def box17503_10_gram110 : Tree 11 := .close 2 0x817387a1
private theorem box17503_10_gram110_checked : box17503_10_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram108_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram110_run (by decide +kernel)

def box17503_10_gram108 : Tree 11 := .split 2 0x87a3a381 1 10 (23591716447107) box17503_10_gram109 box17503_10_gram110
private theorem box17503_10_gram108_checked : box17503_10_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram102_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram108_run box17503_10_gram108_left_eq box17503_10_gram108_right_eq box17503_10_gram109_checked box17503_10_gram110_checked

def box17503_10_gram102 : Tree 11 := .split 2 0x408184a1 8 10 (-123794306852361) box17503_10_gram103 box17503_10_gram108
private theorem box17503_10_gram102_checked : box17503_10_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram101_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram102_run box17503_10_gram102_left_eq box17503_10_gram102_right_eq box17503_10_gram103_checked box17503_10_gram108_checked

private def box17503_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram101_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_10_gram111_run0 : Option (Grid 11) := box17503_10_gram111_run0Rows.map Grid.ofRows
private theorem box17503_10_gram111_run0_eq : (box17503_10_gram101_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram111_run0 := by decide +kernel

private theorem box17503_10_gram111_run : box17503_10_gram101_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram111_run0 :=
  box17503_10_gram111_run0_eq

private def box17503_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram111_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram111_left : Option (Grid 11) := box17503_10_gram111_leftRows.map Grid.ofRows
private theorem box17503_10_gram111_left_eq : splitChild? row17503Orientation.signs box17503_10_gram111_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram111_left := by decide +kernel

private def box17503_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram111_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram111_right : Option (Grid 11) := box17503_10_gram111_rightRows.map Grid.ofRows
private theorem box17503_10_gram111_right_eq : splitChild? row17503Orientation.signs box17503_10_gram111_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram111_right := by decide +kernel

private def box17503_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram111_left.bind (run row17503Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box17503_10_gram112_run0 : Option (Grid 11) := box17503_10_gram112_run0Rows.map Grid.ofRows
private theorem box17503_10_gram112_run0_eq : (box17503_10_gram111_left.bind (run row17503Orientation.signs 2 0x53a8a285)) = box17503_10_gram112_run0 := by decide +kernel

private theorem box17503_10_gram112_run : box17503_10_gram111_left.bind (run row17503Orientation.signs 2 0x53a8a285) = box17503_10_gram112_run0 :=
  box17503_10_gram112_run0_eq

private def box17503_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram112_run0 0 0 1 10 (23591716447107) false).map Grid.toRows)
private def box17503_10_gram112_left : Option (Grid 11) := box17503_10_gram112_leftRows.map Grid.ofRows
private theorem box17503_10_gram112_left_eq : splitChild? row17503Orientation.signs box17503_10_gram112_run0 0 0 1 10 (23591716447107) false = box17503_10_gram112_left := by decide +kernel

private def box17503_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram112_run0 0 0 1 10 (23591716447107) true).map Grid.toRows)
private def box17503_10_gram112_right : Option (Grid 11) := box17503_10_gram112_rightRows.map Grid.ofRows
private theorem box17503_10_gram112_right_eq : splitChild? row17503Orientation.signs box17503_10_gram112_run0 0 0 1 10 (23591716447107) true = box17503_10_gram112_right := by decide +kernel

private theorem box17503_10_gram113_run : box17503_10_gram112_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram112_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram112_left

private def box17503_10_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram112_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram113_left : Option (Grid 11) := box17503_10_gram113_leftRows.map Grid.ofRows
private theorem box17503_10_gram113_left_eq : splitChild? row17503Orientation.signs box17503_10_gram112_left 0 0 1 8 (174642295447019) false = box17503_10_gram113_left := by decide +kernel

private def box17503_10_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram112_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram113_right : Option (Grid 11) := box17503_10_gram113_rightRows.map Grid.ofRows
private theorem box17503_10_gram113_right_eq : splitChild? row17503Orientation.signs box17503_10_gram112_left 0 0 1 8 (174642295447019) true = box17503_10_gram113_right := by decide +kernel

private def box17503_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram113_left.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087a2859083708387a182a19381438175a8a285918487a384a182a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram114_run0 : Option (Grid 11) := box17503_10_gram114_run0Rows.map Grid.ofRows
private theorem box17503_10_gram114_run0_eq : (box17503_10_gram113_left.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087a2859083708387a182a19381438175a8a285918487a384a182a1a381a0818031)) = box17503_10_gram114_run0 := by decide +kernel

private def box17503_10_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram114_run0.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087a2859083708387a182a19381438175a8))).map Grid.toRows)
private def box17503_10_gram114_run8 : Option (Grid 11) := box17503_10_gram114_run8Rows.map Grid.ofRows
private theorem box17503_10_gram114_run8_eq : (box17503_10_gram114_run0.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087a2859083708387a182a19381438175a8)) = box17503_10_gram114_run8 := by decide +kernel

private def box17503_10_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram114_run8.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087))).map Grid.toRows)
private def box17503_10_gram114_run16 : Option (Grid 11) := box17503_10_gram114_run16Rows.map Grid.ofRows
private theorem box17503_10_gram114_run16_eq : (box17503_10_gram114_run8.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087)) = box17503_10_gram114_run16 := by decide +kernel

private def box17503_10_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram114_run16.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a28572859043))).map Grid.toRows)
private def box17503_10_gram114_run24 : Option (Grid 11) := box17503_10_gram114_run24Rows.map Grid.ofRows
private theorem box17503_10_gram114_run24_eq : (box17503_10_gram114_run16.bind (run row17503Orientation.signs 8 0x92a1a25121a0a98051879276a28572859043)) = box17503_10_gram114_run24 := by decide +kernel

private def box17503_10_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram114_run24.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_10_gram114_run32 : Option (Grid 11) := box17503_10_gram114_run32Rows.map Grid.ofRows
private theorem box17503_10_gram114_run32_eq : (box17503_10_gram114_run24.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_10_gram114_run32 := by decide +kernel

private theorem box17503_10_gram114_run : box17503_10_gram113_left.bind (run row17503Orientation.signs 33 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087a2859083708387a182a19381438175a8a285918487a384a182a1a381a0818031) = box17503_10_gram114_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087a2859083708387a182a19381438175a8a285918487a384a182a1a381a0818031 box17503_10_gram114_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087a2859083708387a182a19381438175a8 box17503_10_gram114_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087 box17503_10_gram114_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x92a1a25121a0a98051879276a28572859043 box17503_10_gram114_run24_eq (box17503_10_gram114_run32_eq))))

def box17503_10_gram114 : Tree 11 := .close 33 0x92a1a25121a0a98051879276a2857285904375a182a140a19781a25121a05187a087a2859083708387a182a19381438175a8a285918487a384a182a1a381a0818031
private theorem box17503_10_gram114_checked : box17503_10_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram113_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram114_run (by decide +kernel)

private def box17503_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram113_right.bind (run row17503Orientation.signs 8 0x50a8a07370a1a07370a8a0414031438187a3518384a1a381a08184318031))).map Grid.toRows)
private def box17503_10_gram115_run0 : Option (Grid 11) := box17503_10_gram115_run0Rows.map Grid.ofRows
private theorem box17503_10_gram115_run0_eq : (box17503_10_gram113_right.bind (run row17503Orientation.signs 8 0x50a8a07370a1a07370a8a0414031438187a3518384a1a381a08184318031)) = box17503_10_gram115_run0 := by decide +kernel

private def box17503_10_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram115_run0.bind (run row17503Orientation.signs 7 0x50a8a07370a1a07370a8a0414031))).map Grid.toRows)
private def box17503_10_gram115_run8 : Option (Grid 11) := box17503_10_gram115_run8Rows.map Grid.ofRows
private theorem box17503_10_gram115_run8_eq : (box17503_10_gram115_run0.bind (run row17503Orientation.signs 7 0x50a8a07370a1a07370a8a0414031)) = box17503_10_gram115_run8 := by decide +kernel

private theorem box17503_10_gram115_run : box17503_10_gram113_right.bind (run row17503Orientation.signs 15 0x50a8a07370a1a07370a8a0414031438187a3518384a1a381a08184318031) = box17503_10_gram115_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x50a8a07370a1a07370a8a0414031438187a3518384a1a381a08184318031 box17503_10_gram115_run0_eq (box17503_10_gram115_run8_eq)

private def box17503_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram115_run8 0 0 1 10 (11066392646450) false).map Grid.toRows)
private def box17503_10_gram115_left : Option (Grid 11) := box17503_10_gram115_leftRows.map Grid.ofRows
private theorem box17503_10_gram115_left_eq : splitChild? row17503Orientation.signs box17503_10_gram115_run8 0 0 1 10 (11066392646450) false = box17503_10_gram115_left := by decide +kernel

private def box17503_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram115_run8 0 0 1 10 (11066392646450) true).map Grid.toRows)
private def box17503_10_gram115_right : Option (Grid 11) := box17503_10_gram115_rightRows.map Grid.ofRows
private theorem box17503_10_gram115_right_eq : splitChild? row17503Orientation.signs box17503_10_gram115_run8 0 0 1 10 (11066392646450) true = box17503_10_gram115_right := by decide +kernel

private def box17503_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram115_left.bind (run row17503Orientation.signs 8 0x512021a951875087927697a175a172a1a2515187a98487a175a184a1a9415120))).map Grid.toRows)
private def box17503_10_gram116_run0 : Option (Grid 11) := box17503_10_gram116_run0Rows.map Grid.ofRows
private theorem box17503_10_gram116_run0_eq : (box17503_10_gram115_left.bind (run row17503Orientation.signs 8 0x512021a951875087927697a175a172a1a2515187a98487a175a184a1a9415120)) = box17503_10_gram116_run0 := by decide +kernel

private def box17503_10_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram116_run0.bind (run row17503Orientation.signs 8 0x512021a951875087927697a175a172a1))).map Grid.toRows)
private def box17503_10_gram116_run8 : Option (Grid 11) := box17503_10_gram116_run8Rows.map Grid.ofRows
private theorem box17503_10_gram116_run8_eq : (box17503_10_gram116_run0.bind (run row17503Orientation.signs 8 0x512021a951875087927697a175a172a1)) = box17503_10_gram116_run8 := by decide +kernel

private theorem box17503_10_gram116_run : box17503_10_gram115_left.bind (run row17503Orientation.signs 16 0x512021a951875087927697a175a172a1a2515187a98487a175a184a1a9415120) = box17503_10_gram116_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a951875087927697a175a172a1a2515187a98487a175a184a1a9415120 box17503_10_gram116_run0_eq (box17503_10_gram116_run8_eq)

def box17503_10_gram116 : Tree 11 := .close 16 0x512021a951875087927697a175a172a1a2515187a98487a175a184a1a9415120
private theorem box17503_10_gram116_checked : box17503_10_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram115_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram116_run (by decide +kernel)

private def box17503_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram115_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187708387a175a1938143819041512050a8a984918487a3a07384a170a140a1a381))).map Grid.toRows)
private def box17503_10_gram117_run0 : Option (Grid 11) := box17503_10_gram117_run0Rows.map Grid.ofRows
private theorem box17503_10_gram117_run0_eq : (box17503_10_gram115_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187708387a175a1938143819041512050a8a984918487a3a07384a170a140a1a381)) = box17503_10_gram117_run0 := by decide +kernel

private def box17503_10_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram117_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187708387a175a1938143819041512050a8))).map Grid.toRows)
private def box17503_10_gram117_run8 : Option (Grid 11) := box17503_10_gram117_run8Rows.map Grid.ofRows
private theorem box17503_10_gram117_run8_eq : (box17503_10_gram117_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187708387a175a1938143819041512050a8)) = box17503_10_gram117_run8 := by decide +kernel

private def box17503_10_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram117_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187))).map Grid.toRows)
private def box17503_10_gram117_run16 : Option (Grid 11) := box17503_10_gram117_run16Rows.map Grid.ofRows
private theorem box17503_10_gram117_run16_eq : (box17503_10_gram117_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187)) = box17503_10_gram117_run16 := by decide +kernel

private def box17503_10_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram117_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187))).map Grid.toRows)
private def box17503_10_gram117_run24 : Option (Grid 11) := box17503_10_gram117_run24Rows.map Grid.ofRows
private theorem box17503_10_gram117_run24_eq : (box17503_10_gram117_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187)) = box17503_10_gram117_run24 := by decide +kernel

private def box17503_10_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram117_run24.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0512021a95187))).map Grid.toRows)
private def box17503_10_gram117_run32 : Option (Grid 11) := box17503_10_gram117_run32Rows.map Grid.ofRows
private theorem box17503_10_gram117_run32_eq : (box17503_10_gram117_run24.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0512021a95187)) = box17503_10_gram117_run32 := by decide +kernel

private def box17503_10_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram117_run32.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_10_gram117_run40 : Option (Grid 11) := box17503_10_gram117_run40Rows.map Grid.ofRows
private theorem box17503_10_gram117_run40_eq : (box17503_10_gram117_run32.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_10_gram117_run40 := by decide +kernel

private theorem box17503_10_gram117_run : box17503_10_gram115_right.bind (run row17503Orientation.signs 42 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187708387a175a1938143819041512050a8a984918487a3a07384a170a140a1a381) = box17503_10_gram117_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187708387a175a1938143819041512050a8a984918487a3a07384a170a140a1a381 box17503_10_gram117_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187708387a175a1938143819041512050a8 box17503_10_gram117_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187 box17503_10_gram117_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187 box17503_10_gram117_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8094409390a2905292a1a25121a0512021a95187 box17503_10_gram117_run32_eq (box17503_10_gram117_run40_eq)))))

def box17503_10_gram117 : Tree 11 := .close 42 0x8094409390a2905292a1a25121a0512021a951875087927675a172a140a1a25121a05187a07397a175a19781a251403151a85187708387a175a1938143819041512050a8a984918487a3a07384a170a140a1a381
private theorem box17503_10_gram117_checked : box17503_10_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram115_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram117_run (by decide +kernel)

def box17503_10_gram115 : Tree 11 := .split 15 0x50a8a07370a1a07370a8a0414031438187a3518384a1a381a08184318031 1 10 (11066392646450) box17503_10_gram116 box17503_10_gram117
private theorem box17503_10_gram115_checked : box17503_10_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram113_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram115_run box17503_10_gram115_left_eq box17503_10_gram115_right_eq box17503_10_gram116_checked box17503_10_gram117_checked

def box17503_10_gram113 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram114 box17503_10_gram115
private theorem box17503_10_gram113_checked : box17503_10_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram112_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram113_run box17503_10_gram113_left_eq box17503_10_gram113_right_eq box17503_10_gram114_checked box17503_10_gram115_checked

private theorem box17503_10_gram118_run : box17503_10_gram112_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram112_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram112_right

private def box17503_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram112_right 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram118_left : Option (Grid 11) := box17503_10_gram118_leftRows.map Grid.ofRows
private theorem box17503_10_gram118_left_eq : splitChild? row17503Orientation.signs box17503_10_gram112_right 0 0 1 8 (174642295447019) false = box17503_10_gram118_left := by decide +kernel

private def box17503_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram112_right 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram118_right : Option (Grid 11) := box17503_10_gram118_rightRows.map Grid.ofRows
private theorem box17503_10_gram118_right_eq : splitChild? row17503Orientation.signs box17503_10_gram112_right 0 0 1 8 (174642295447019) true = box17503_10_gram118_right := by decide +kernel

private def box17503_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram118_left.bind (run row17503Orientation.signs 8 0xa041403175a887a35183a38143818031))).map Grid.toRows)
private def box17503_10_gram119_run0 : Option (Grid 11) := box17503_10_gram119_run0Rows.map Grid.ofRows
private theorem box17503_10_gram119_run0_eq : (box17503_10_gram118_left.bind (run row17503Orientation.signs 8 0xa041403175a887a35183a38143818031)) = box17503_10_gram119_run0 := by decide +kernel

private theorem box17503_10_gram119_run : box17503_10_gram118_left.bind (run row17503Orientation.signs 8 0xa041403175a887a35183a38143818031) = box17503_10_gram119_run0 :=
  box17503_10_gram119_run0_eq

private def box17503_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram119_run0 0 0 1 10 (36117040247763) false).map Grid.toRows)
private def box17503_10_gram119_left : Option (Grid 11) := box17503_10_gram119_leftRows.map Grid.ofRows
private theorem box17503_10_gram119_left_eq : splitChild? row17503Orientation.signs box17503_10_gram119_run0 0 0 1 10 (36117040247763) false = box17503_10_gram119_left := by decide +kernel

private def box17503_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram119_run0 0 0 1 10 (36117040247763) true).map Grid.toRows)
private def box17503_10_gram119_right : Option (Grid 11) := box17503_10_gram119_rightRows.map Grid.ofRows
private theorem box17503_10_gram119_right_eq : splitChild? row17503Orientation.signs box17503_10_gram119_run0 0 0 1 10 (36117040247763) true = box17503_10_gram119_right := by decide +kernel

private def box17503_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram119_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a172a17451a25121a05187927675a154a172a19781a25151a85187a087a9849184708387a175a184a1a081))).map Grid.toRows)
private def box17503_10_gram120_run0 : Option (Grid 11) := box17503_10_gram120_run0Rows.map Grid.ofRows
private theorem box17503_10_gram120_run0_eq : (box17503_10_gram119_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a172a17451a25121a05187927675a154a172a19781a25151a85187a087a9849184708387a175a184a1a081)) = box17503_10_gram120_run0 := by decide +kernel

private def box17503_10_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram120_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a172a17451a25121a05187927675a154a172a19781a25151a85187))).map Grid.toRows)
private def box17503_10_gram120_run8 : Option (Grid 11) := box17503_10_gram120_run8Rows.map Grid.ofRows
private theorem box17503_10_gram120_run8_eq : (box17503_10_gram120_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a172a17451a25121a05187927675a154a172a19781a25151a85187)) = box17503_10_gram120_run8 := by decide +kernel

private def box17503_10_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram120_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a172a17451a25121a05187))).map Grid.toRows)
private def box17503_10_gram120_run16 : Option (Grid 11) := box17503_10_gram120_run16Rows.map Grid.ofRows
private theorem box17503_10_gram120_run16_eq : (box17503_10_gram120_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a172a17451a25121a05187)) = box17503_10_gram120_run16 := by decide +kernel

private def box17503_10_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram120_run16.bind (run row17503Orientation.signs 4 0xa21021a99276a974))).map Grid.toRows)
private def box17503_10_gram120_run24 : Option (Grid 11) := box17503_10_gram120_run24Rows.map Grid.ofRows
private theorem box17503_10_gram120_run24_eq : (box17503_10_gram120_run16.bind (run row17503Orientation.signs 4 0xa21021a99276a974)) = box17503_10_gram120_run24 := by decide +kernel

private theorem box17503_10_gram120_run : box17503_10_gram119_left.bind (run row17503Orientation.signs 28 0xa21021a99276a974976274a192a172a17451a25121a05187927675a154a172a19781a25151a85187a087a9849184708387a175a184a1a081) = box17503_10_gram120_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa21021a99276a974976274a192a172a17451a25121a05187927675a154a172a19781a25151a85187a087a9849184708387a175a184a1a081 box17503_10_gram120_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a974976274a192a172a17451a25121a05187927675a154a172a19781a25151a85187 box17503_10_gram120_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a974976274a192a172a17451a25121a05187 box17503_10_gram120_run16_eq (box17503_10_gram120_run24_eq)))

def box17503_10_gram120 : Tree 11 := .close 28 0xa21021a99276a974976274a192a172a17451a25121a05187927675a154a172a19781a25151a85187a087a9849184708387a175a184a1a081
private theorem box17503_10_gram120_checked : box17503_10_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram119_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram120_run (by decide +kernel)

private def box17503_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram119_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187a07375a174a19781748151a85187708387a175a1918487a384a1a981a381a081))).map Grid.toRows)
private def box17503_10_gram121_run0 : Option (Grid 11) := box17503_10_gram121_run0Rows.map Grid.ofRows
private theorem box17503_10_gram121_run0_eq : (box17503_10_gram119_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187a07375a174a19781748151a85187708387a175a1918487a384a1a981a381a081)) = box17503_10_gram121_run0 := by decide +kernel

private def box17503_10_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram121_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187a07375a174a19781748151a851877083))).map Grid.toRows)
private def box17503_10_gram121_run8 : Option (Grid 11) := box17503_10_gram121_run8Rows.map Grid.ofRows
private theorem box17503_10_gram121_run8_eq : (box17503_10_gram121_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187a07375a174a19781748151a851877083)) = box17503_10_gram121_run8 := by decide +kernel

private def box17503_10_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram121_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187))).map Grid.toRows)
private def box17503_10_gram121_run16 : Option (Grid 11) := box17503_10_gram121_run16Rows.map Grid.ofRows
private theorem box17503_10_gram121_run16_eq : (box17503_10_gram121_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187)) = box17503_10_gram121_run16 := by decide +kernel

private def box17503_10_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram121_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a2517251))).map Grid.toRows)
private def box17503_10_gram121_run24 : Option (Grid 11) := box17503_10_gram121_run24Rows.map Grid.ofRows
private theorem box17503_10_gram121_run24_eq : (box17503_10_gram121_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a2517251)) = box17503_10_gram121_run24 := by decide +kernel

private def box17503_10_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram121_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a172a1a251))).map Grid.toRows)
private def box17503_10_gram121_run32 : Option (Grid 11) := box17503_10_gram121_run32Rows.map Grid.ofRows
private theorem box17503_10_gram121_run32_eq : (box17503_10_gram121_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a172a1a251)) = box17503_10_gram121_run32 := by decide +kernel

private def box17503_10_gram121_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram121_run32.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_10_gram121_run40 : Option (Grid 11) := box17503_10_gram121_run40Rows.map Grid.ofRows
private theorem box17503_10_gram121_run40_eq : (box17503_10_gram121_run32.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_10_gram121_run40 := by decide +kernel

private theorem box17503_10_gram121_run : box17503_10_gram119_right.bind (run row17503Orientation.signs 42 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187a07375a174a19781748151a85187708387a175a1918487a384a1a981a381a081) = box17503_10_gram121_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187a07375a174a19781748151a85187708387a175a1918487a384a1a981a381a081 box17503_10_gram121_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187a07375a174a19781748151a851877083 box17503_10_gram121_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187 box17503_10_gram121_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a2517251 box17503_10_gram121_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a285a974976297a192a172a1a251 box17503_10_gram121_run32_eq (box17503_10_gram121_run40_eq)))))

def box17503_10_gram121 : Tree 11 := .close 42 0xa21021a99276a285a974976297a192a172a1a251a94182a021a09276a28591a2a251725182a021a05187927675a1a25172515187a07375a174a19781748151a85187708387a175a1918487a384a1a981a381a081
private theorem box17503_10_gram121_checked : box17503_10_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram119_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram121_run (by decide +kernel)

def box17503_10_gram119 : Tree 11 := .split 8 0xa041403175a887a35183a38143818031 1 10 (36117040247763) box17503_10_gram120 box17503_10_gram121
private theorem box17503_10_gram119_checked : box17503_10_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram118_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram119_run box17503_10_gram119_left_eq box17503_10_gram119_right_eq box17503_10_gram120_checked box17503_10_gram121_checked

private def box17503_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram118_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_10_gram122_run0 : Option (Grid 11) := box17503_10_gram122_run0Rows.map Grid.ofRows
private theorem box17503_10_gram122_run0_eq : (box17503_10_gram118_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_10_gram122_run0 := by decide +kernel

private theorem box17503_10_gram122_run : box17503_10_gram118_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_10_gram122_run0 :=
  box17503_10_gram122_run0_eq

private def box17503_10_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram122_run0 0 0 1 10 (36117040247763) false).map Grid.toRows)
private def box17503_10_gram122_left : Option (Grid 11) := box17503_10_gram122_leftRows.map Grid.ofRows
private theorem box17503_10_gram122_left_eq : splitChild? row17503Orientation.signs box17503_10_gram122_run0 0 0 1 10 (36117040247763) false = box17503_10_gram122_left := by decide +kernel

private def box17503_10_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram122_run0 0 0 1 10 (36117040247763) true).map Grid.toRows)
private def box17503_10_gram122_right : Option (Grid 11) := box17503_10_gram122_rightRows.map Grid.ofRows
private theorem box17503_10_gram122_right_eq : splitChild? row17503Orientation.signs box17503_10_gram122_run0 0 0 1 10 (36117040247763) true = box17503_10_gram122_right := by decide +kernel

private def box17503_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram122_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_10_gram123_run0 : Option (Grid 11) := box17503_10_gram123_run0Rows.map Grid.ofRows
private theorem box17503_10_gram123_run0_eq : (box17503_10_gram122_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_10_gram123_run0 := by decide +kernel

private theorem box17503_10_gram123_run : box17503_10_gram122_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_10_gram123_run0 :=
  box17503_10_gram123_run0_eq

private def box17503_10_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram123_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram123_left : Option (Grid 11) := box17503_10_gram123_leftRows.map Grid.ofRows
private theorem box17503_10_gram123_left_eq : splitChild? row17503Orientation.signs box17503_10_gram123_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram123_left := by decide +kernel

private def box17503_10_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram123_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram123_right : Option (Grid 11) := box17503_10_gram123_rightRows.map Grid.ofRows
private theorem box17503_10_gram123_right_eq : splitChild? row17503Orientation.signs box17503_10_gram123_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram123_right := by decide +kernel

private def box17503_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram123_left.bind (run row17503Orientation.signs 8 0x512021a951879276a28587a1725182a021a087a575a1a251a041403151a897a14381512050a8a984918484a1a081))).map Grid.toRows)
private def box17503_10_gram124_run0 : Option (Grid 11) := box17503_10_gram124_run0Rows.map Grid.ofRows
private theorem box17503_10_gram124_run0_eq : (box17503_10_gram123_left.bind (run row17503Orientation.signs 8 0x512021a951879276a28587a1725182a021a087a575a1a251a041403151a897a14381512050a8a984918484a1a081)) = box17503_10_gram124_run0 := by decide +kernel

private def box17503_10_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram124_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a28587a1725182a021a087a575a1a251a041403151a8))).map Grid.toRows)
private def box17503_10_gram124_run8 : Option (Grid 11) := box17503_10_gram124_run8Rows.map Grid.ofRows
private theorem box17503_10_gram124_run8_eq : (box17503_10_gram124_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a28587a1725182a021a087a575a1a251a041403151a8)) = box17503_10_gram124_run8 := by decide +kernel

private def box17503_10_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram124_run8.bind (run row17503Orientation.signs 7 0x512021a951879276a28587a17251))).map Grid.toRows)
private def box17503_10_gram124_run16 : Option (Grid 11) := box17503_10_gram124_run16Rows.map Grid.ofRows
private theorem box17503_10_gram124_run16_eq : (box17503_10_gram124_run8.bind (run row17503Orientation.signs 7 0x512021a951879276a28587a17251)) = box17503_10_gram124_run16 := by decide +kernel

private theorem box17503_10_gram124_run : box17503_10_gram123_left.bind (run row17503Orientation.signs 23 0x512021a951879276a28587a1725182a021a087a575a1a251a041403151a897a14381512050a8a984918484a1a081) = box17503_10_gram124_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x512021a951879276a28587a1725182a021a087a575a1a251a041403151a897a14381512050a8a984918484a1a081 box17503_10_gram124_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x512021a951879276a28587a1725182a021a087a575a1a251a041403151a8 box17503_10_gram124_run8_eq (box17503_10_gram124_run16_eq))

def box17503_10_gram124 : Tree 11 := .close 23 0x512021a951879276a28587a1725182a021a087a575a1a251a041403151a897a14381512050a8a984918484a1a081
private theorem box17503_10_gram124_checked : box17503_10_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram123_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram124_run (by decide +kernel)

private def box17503_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram123_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a19781a25151a85187a087708387a175a1512051a850a8a984918487a384a1a381))).map Grid.toRows)
private def box17503_10_gram125_run0 : Option (Grid 11) := box17503_10_gram125_run0Rows.map Grid.ofRows
private theorem box17503_10_gram125_run0_eq : (box17503_10_gram123_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a19781a25151a85187a087708387a175a1512051a850a8a984918487a384a1a381)) = box17503_10_gram125_run0 := by decide +kernel

private def box17503_10_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram125_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a19781a25151a85187a087708387a175a1))).map Grid.toRows)
private def box17503_10_gram125_run8 : Option (Grid 11) := box17503_10_gram125_run8Rows.map Grid.ofRows
private theorem box17503_10_gram125_run8_eq : (box17503_10_gram125_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a19781a25151a85187a087708387a175a1)) = box17503_10_gram125_run8 := by decide +kernel

private def box17503_10_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram125_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a1))).map Grid.toRows)
private def box17503_10_gram125_run16 : Option (Grid 11) := box17503_10_gram125_run16Rows.map Grid.ofRows
private theorem box17503_10_gram125_run16_eq : (box17503_10_gram125_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a1)) = box17503_10_gram125_run16 := by decide +kernel

private def box17503_10_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram125_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251))).map Grid.toRows)
private def box17503_10_gram125_run24 : Option (Grid 11) := box17503_10_gram125_run24Rows.map Grid.ofRows
private theorem box17503_10_gram125_run24_eq : (box17503_10_gram125_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251)) = box17503_10_gram125_run24 := by decide +kernel

private def box17503_10_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram125_run24.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251))).map Grid.toRows)
private def box17503_10_gram125_run32 : Option (Grid 11) := box17503_10_gram125_run32Rows.map Grid.ofRows
private theorem box17503_10_gram125_run32_eq : (box17503_10_gram125_run24.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251)) = box17503_10_gram125_run32 := by decide +kernel

private theorem box17503_10_gram125_run : box17503_10_gram123_right.bind (run row17503Orientation.signs 37 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a19781a25151a85187a087708387a175a1512051a850a8a984918487a384a1a381) = box17503_10_gram125_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a19781a25151a85187a087708387a175a1512051a850a8a984918487a384a1a381 box17503_10_gram125_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a19781a25151a85187a087708387a175a1 box17503_10_gram125_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a1 box17503_10_gram125_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251 box17503_10_gram125_run24_eq (box17503_10_gram125_run32_eq))))

def box17503_10_gram125 : Tree 11 := .close 37 0x976297a192a172a1a251a941a92121a0512021a9927691a2a251725121a051875087927697a175a172a19781a25151a85187a087708387a175a1512051a850a8a984918487a384a1a381
private theorem box17503_10_gram125_checked : box17503_10_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram123_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram125_run (by decide +kernel)

def box17503_10_gram123 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-136319630653018) box17503_10_gram124 box17503_10_gram125
private theorem box17503_10_gram123_checked : box17503_10_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram122_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram123_run box17503_10_gram123_left_eq box17503_10_gram123_right_eq box17503_10_gram124_checked box17503_10_gram125_checked

private def box17503_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram122_right.bind (run row17503Orientation.signs 2 0x40a1a081))).map Grid.toRows)
private def box17503_10_gram126_run0 : Option (Grid 11) := box17503_10_gram126_run0Rows.map Grid.ofRows
private theorem box17503_10_gram126_run0_eq : (box17503_10_gram122_right.bind (run row17503Orientation.signs 2 0x40a1a081)) = box17503_10_gram126_run0 := by decide +kernel

private theorem box17503_10_gram126_run : box17503_10_gram122_right.bind (run row17503Orientation.signs 2 0x40a1a081) = box17503_10_gram126_run0 :=
  box17503_10_gram126_run0_eq

private def box17503_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram126_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram126_left : Option (Grid 11) := box17503_10_gram126_leftRows.map Grid.ofRows
private theorem box17503_10_gram126_left_eq : splitChild? row17503Orientation.signs box17503_10_gram126_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram126_left := by decide +kernel

private def box17503_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram126_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram126_right : Option (Grid 11) := box17503_10_gram126_rightRows.map Grid.ofRows
private theorem box17503_10_gram126_right_eq : splitChild? row17503Orientation.signs box17503_10_gram126_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram126_right := by decide +kernel

private def box17503_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram126_left.bind (run row17503Orientation.signs 8 0x512050a8a041403143819041a285a984918484a1a081))).map Grid.toRows)
private def box17503_10_gram127_run0 : Option (Grid 11) := box17503_10_gram127_run0Rows.map Grid.ofRows
private theorem box17503_10_gram127_run0_eq : (box17503_10_gram126_left.bind (run row17503Orientation.signs 8 0x512050a8a041403143819041a285a984918484a1a081)) = box17503_10_gram127_run0 := by decide +kernel

private def box17503_10_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram127_run0.bind (run row17503Orientation.signs 3 0x512050a8a041))).map Grid.toRows)
private def box17503_10_gram127_run8 : Option (Grid 11) := box17503_10_gram127_run8Rows.map Grid.ofRows
private theorem box17503_10_gram127_run8_eq : (box17503_10_gram127_run0.bind (run row17503Orientation.signs 3 0x512050a8a041)) = box17503_10_gram127_run8 := by decide +kernel

private theorem box17503_10_gram127_run : box17503_10_gram126_left.bind (run row17503Orientation.signs 11 0x512050a8a041403143819041a285a984918484a1a081) = box17503_10_gram127_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x512050a8a041403143819041a285a984918484a1a081 box17503_10_gram127_run0_eq (box17503_10_gram127_run8_eq)

private def box17503_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram127_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram127_left : Option (Grid 11) := box17503_10_gram127_leftRows.map Grid.ofRows
private theorem box17503_10_gram127_left_eq : splitChild? row17503Orientation.signs box17503_10_gram127_run8 0 0 1 8 (186794272551659) false = box17503_10_gram127_left := by decide +kernel

private def box17503_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram127_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram127_right : Option (Grid 11) := box17503_10_gram127_rightRows.map Grid.ofRows
private theorem box17503_10_gram127_right_eq : splitChild? row17503Orientation.signs box17503_10_gram127_run8 0 0 1 8 (186794272551659) true = box17503_10_gram127_right := by decide +kernel

private def box17503_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram127_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a172a1a25121a0a98051a89184908484a190a1a0818031))).map Grid.toRows)
private def box17503_10_gram128_run0 : Option (Grid 11) := box17503_10_gram128_run0Rows.map Grid.ofRows
private theorem box17503_10_gram128_run0_eq : (box17503_10_gram127_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a172a1a25121a0a98051a89184908484a190a1a0818031)) = box17503_10_gram128_run0 := by decide +kernel

private def box17503_10_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram128_run0.bind (run row17503Orientation.signs 7 0x21a7729697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_10_gram128_run8 : Option (Grid 11) := box17503_10_gram128_run8Rows.map Grid.ofRows
private theorem box17503_10_gram128_run8_eq : (box17503_10_gram128_run0.bind (run row17503Orientation.signs 7 0x21a7729697a192a172a1a25121a0)) = box17503_10_gram128_run8 := by decide +kernel

private theorem box17503_10_gram128_run : box17503_10_gram127_left.bind (run row17503Orientation.signs 15 0x21a7729697a192a172a1a25121a0a98051a89184908484a190a1a0818031) = box17503_10_gram128_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a7729697a192a172a1a25121a0a98051a89184908484a190a1a0818031 box17503_10_gram128_run0_eq (box17503_10_gram128_run8_eq)

def box17503_10_gram128 : Tree 11 := .close 15 0x21a7729697a192a172a1a25121a0a98051a89184908484a190a1a0818031
private theorem box17503_10_gram128_checked : box17503_10_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram127_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram128_run (by decide +kernel)

private def box17503_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram127_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a984a0818431))).map Grid.toRows)
private def box17503_10_gram129_run0 : Option (Grid 11) := box17503_10_gram129_run0Rows.map Grid.ofRows
private theorem box17503_10_gram129_run0_eq : (box17503_10_gram127_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a984a0818431)) = box17503_10_gram129_run0 := by decide +kernel

private def box17503_10_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram129_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_10_gram129_run8 : Option (Grid 11) := box17503_10_gram129_run8Rows.map Grid.ofRows
private theorem box17503_10_gram129_run8_eq : (box17503_10_gram129_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_10_gram129_run8 := by decide +kernel

private theorem box17503_10_gram129_run : box17503_10_gram127_right.bind (run row17503Orientation.signs 10 0x927697a192a172a1a25121a051a8a984a0818431) = box17503_10_gram129_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a051a8a984a0818431 box17503_10_gram129_run0_eq (box17503_10_gram129_run8_eq)

def box17503_10_gram129 : Tree 11 := .close 10 0x927697a192a172a1a25121a051a8a984a0818431
private theorem box17503_10_gram129_checked : box17503_10_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram127_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram129_run (by decide +kernel)

def box17503_10_gram127 : Tree 11 := .split 11 0x512050a8a041403143819041a285a984918484a1a081 1 8 (186794272551659) box17503_10_gram128 box17503_10_gram129
private theorem box17503_10_gram127_checked : box17503_10_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram126_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram127_run box17503_10_gram127_left_eq box17503_10_gram127_right_eq box17503_10_gram128_checked box17503_10_gram129_checked

private def box17503_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram126_right.bind (run row17503Orientation.signs 8 0x512050a8a041904140314381918484a1))).map Grid.toRows)
private def box17503_10_gram130_run0 : Option (Grid 11) := box17503_10_gram130_run0Rows.map Grid.ofRows
private theorem box17503_10_gram130_run0_eq : (box17503_10_gram126_right.bind (run row17503Orientation.signs 8 0x512050a8a041904140314381918484a1)) = box17503_10_gram130_run0 := by decide +kernel

private theorem box17503_10_gram130_run : box17503_10_gram126_right.bind (run row17503Orientation.signs 8 0x512050a8a041904140314381918484a1) = box17503_10_gram130_run0 :=
  box17503_10_gram130_run0_eq

private def box17503_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram130_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram130_left : Option (Grid 11) := box17503_10_gram130_leftRows.map Grid.ofRows
private theorem box17503_10_gram130_left_eq : splitChild? row17503Orientation.signs box17503_10_gram130_run0 0 0 1 8 (186794272551659) false = box17503_10_gram130_left := by decide +kernel

private def box17503_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram130_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram130_right : Option (Grid 11) := box17503_10_gram130_rightRows.map Grid.ofRows
private theorem box17503_10_gram130_right_eq : splitChild? row17503Orientation.signs box17503_10_gram130_run0 0 0 1 8 (186794272551659) true = box17503_10_gram130_right := by decide +kernel

private def box17503_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram130_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927697a187a175a172a1a251a980215051a850a89184908487a3904384a190a140a1a981a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram131_run0 : Option (Grid 11) := box17503_10_gram131_run0Rows.map Grid.ofRows
private theorem box17503_10_gram131_run0_eq : (box17503_10_gram130_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927697a187a175a172a1a251a980215051a850a89184908487a3904384a190a140a1a981a3814381a0818031)) = box17503_10_gram131_run0 := by decide +kernel

private def box17503_10_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram131_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927697a187a175a172a1a251a980215051a850a89184908487a39043))).map Grid.toRows)
private def box17503_10_gram131_run8 : Option (Grid 11) := box17503_10_gram131_run8Rows.map Grid.ofRows
private theorem box17503_10_gram131_run8_eq : (box17503_10_gram131_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927697a187a175a172a1a251a980215051a850a89184908487a39043)) = box17503_10_gram131_run8 := by decide +kernel

private def box17503_10_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram131_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927697a187a175a172a1a251))).map Grid.toRows)
private def box17503_10_gram131_run16 : Option (Grid 11) := box17503_10_gram131_run16Rows.map Grid.ofRows
private theorem box17503_10_gram131_run16_eq : (box17503_10_gram131_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927697a187a175a172a1a251)) = box17503_10_gram131_run16 := by decide +kernel

private def box17503_10_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram131_run16.bind (run row17503Orientation.signs 4 0xa52121a05120a210))).map Grid.toRows)
private def box17503_10_gram131_run24 : Option (Grid 11) := box17503_10_gram131_run24Rows.map Grid.ofRows
private theorem box17503_10_gram131_run24_eq : (box17503_10_gram131_run16.bind (run row17503Orientation.signs 4 0xa52121a05120a210)) = box17503_10_gram131_run24 := by decide +kernel

private theorem box17503_10_gram131_run : box17503_10_gram130_left.bind (run row17503Orientation.signs 28 0xa52121a05120a21021a95187927697a187a175a172a1a251a980215051a850a89184908487a3904384a190a140a1a981a3814381a0818031) = box17503_10_gram131_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa52121a05120a21021a95187927697a187a175a172a1a251a980215051a850a89184908487a3904384a190a140a1a981a3814381a0818031 box17503_10_gram131_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa52121a05120a21021a95187927697a187a175a172a1a251a980215051a850a89184908487a39043 box17503_10_gram131_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa52121a05120a21021a95187927697a187a175a172a1a251 box17503_10_gram131_run16_eq (box17503_10_gram131_run24_eq)))

def box17503_10_gram131 : Tree 11 := .close 28 0xa52121a05120a21021a95187927697a187a175a172a1a251a980215051a850a89184908487a3904384a190a140a1a981a3814381a0818031
private theorem box17503_10_gram131_checked : box17503_10_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram130_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram131_run (by decide +kernel)

private def box17503_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram130_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908484a190a140a1a981a081))).map Grid.toRows)
private def box17503_10_gram132_run0 : Option (Grid 11) := box17503_10_gram132_run0Rows.map Grid.ofRows
private theorem box17503_10_gram132_run0_eq : (box17503_10_gram130_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908484a190a140a1a981a081)) = box17503_10_gram132_run0 := by decide +kernel

private def box17503_10_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram132_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0))).map Grid.toRows)
private def box17503_10_gram132_run8 : Option (Grid 11) := box17503_10_gram132_run8Rows.map Grid.ofRows
private theorem box17503_10_gram132_run8_eq : (box17503_10_gram132_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0)) = box17503_10_gram132_run8 := by decide +kernel

private theorem box17503_10_gram132_run : box17503_10_gram130_right.bind (run row17503Orientation.signs 16 0x512021a950a8927697a172a1a25121a0a98051a8908484a190a140a1a981a081) = box17503_10_gram132_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a950a8927697a172a1a25121a0a98051a8908484a190a140a1a981a081 box17503_10_gram132_run0_eq (box17503_10_gram132_run8_eq)

def box17503_10_gram132 : Tree 11 := .close 16 0x512021a950a8927697a172a1a25121a0a98051a8908484a190a140a1a981a081
private theorem box17503_10_gram132_checked : box17503_10_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram130_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram132_run (by decide +kernel)

def box17503_10_gram130 : Tree 11 := .split 8 0x512050a8a041904140314381918484a1 1 8 (186794272551659) box17503_10_gram131 box17503_10_gram132
private theorem box17503_10_gram130_checked : box17503_10_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram126_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram130_run box17503_10_gram130_left_eq box17503_10_gram130_right_eq box17503_10_gram131_checked box17503_10_gram132_checked

def box17503_10_gram126 : Tree 11 := .split 2 0x40a1a081 8 10 (-136319630653018) box17503_10_gram127 box17503_10_gram130
private theorem box17503_10_gram126_checked : box17503_10_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram122_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram126_run box17503_10_gram126_left_eq box17503_10_gram126_right_eq box17503_10_gram127_checked box17503_10_gram130_checked

def box17503_10_gram122 : Tree 11 := .split 3 0xa08184318031 1 10 (36117040247763) box17503_10_gram123 box17503_10_gram126
private theorem box17503_10_gram122_checked : box17503_10_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram122_run box17503_10_gram122_left_eq box17503_10_gram122_right_eq box17503_10_gram123_checked box17503_10_gram126_checked

def box17503_10_gram118 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram119 box17503_10_gram122
private theorem box17503_10_gram118_checked : box17503_10_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram112_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram118_run box17503_10_gram118_left_eq box17503_10_gram118_right_eq box17503_10_gram119_checked box17503_10_gram122_checked

def box17503_10_gram112 : Tree 11 := .split 2 0x53a8a285 1 10 (23591716447107) box17503_10_gram113 box17503_10_gram118
private theorem box17503_10_gram112_checked : box17503_10_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram111_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram112_run box17503_10_gram112_left_eq box17503_10_gram112_right_eq box17503_10_gram113_checked box17503_10_gram118_checked

private theorem box17503_10_gram133_run : box17503_10_gram111_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram111_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram111_right

private def box17503_10_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram111_right 0 0 1 10 (23591716447107) false).map Grid.toRows)
private def box17503_10_gram133_left : Option (Grid 11) := box17503_10_gram133_leftRows.map Grid.ofRows
private theorem box17503_10_gram133_left_eq : splitChild? row17503Orientation.signs box17503_10_gram111_right 0 0 1 10 (23591716447107) false = box17503_10_gram133_left := by decide +kernel

private def box17503_10_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram111_right 0 0 1 10 (23591716447107) true).map Grid.toRows)
private def box17503_10_gram133_right : Option (Grid 11) := box17503_10_gram133_rightRows.map Grid.ofRows
private theorem box17503_10_gram133_right_eq : splitChild? row17503Orientation.signs box17503_10_gram111_right 0 0 1 10 (23591716447107) true = box17503_10_gram133_right := by decide +kernel

private def box17503_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram133_left.bind (run row17503Orientation.signs 5 0x87a575a1518353a8a381))).map Grid.toRows)
private def box17503_10_gram134_run0 : Option (Grid 11) := box17503_10_gram134_run0Rows.map Grid.ofRows
private theorem box17503_10_gram134_run0_eq : (box17503_10_gram133_left.bind (run row17503Orientation.signs 5 0x87a575a1518353a8a381)) = box17503_10_gram134_run0 := by decide +kernel

private theorem box17503_10_gram134_run : box17503_10_gram133_left.bind (run row17503Orientation.signs 5 0x87a575a1518353a8a381) = box17503_10_gram134_run0 :=
  box17503_10_gram134_run0_eq

private def box17503_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram134_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram134_left : Option (Grid 11) := box17503_10_gram134_leftRows.map Grid.ofRows
private theorem box17503_10_gram134_left_eq : splitChild? row17503Orientation.signs box17503_10_gram134_run0 0 0 1 8 (174642295447019) false = box17503_10_gram134_left := by decide +kernel

private def box17503_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram134_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram134_right : Option (Grid 11) := box17503_10_gram134_rightRows.map Grid.ofRows
private theorem box17503_10_gram134_right_eq : splitChild? row17503Orientation.signs box17503_10_gram134_run0 0 0 1 8 (174642295447019) true = box17503_10_gram134_right := by decide +kernel

private def box17503_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram134_left.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a1a98197817481a871a2518731215050a8a1875187a08750879184718370838173807387a184a18031))).map Grid.toRows)
private def box17503_10_gram135_run0 : Option (Grid 11) := box17503_10_gram135_run0Rows.map Grid.ofRows
private theorem box17503_10_gram135_run0_eq : (box17503_10_gram134_left.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a1a98197817481a871a2518731215050a8a1875187a08750879184718370838173807387a184a18031)) = box17503_10_gram135_run0 := by decide +kernel

private def box17503_10_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram135_run0.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a1a98197817481a871a2518731215050a8a1875187a0875087))).map Grid.toRows)
private def box17503_10_gram135_run8 : Option (Grid 11) := box17503_10_gram135_run8Rows.map Grid.ofRows
private theorem box17503_10_gram135_run8_eq : (box17503_10_gram135_run0.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a1a98197817481a871a2518731215050a8a1875187a0875087)) = box17503_10_gram135_run8 := by decide +kernel

private def box17503_10_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram135_run8.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a1a98197817481a871))).map Grid.toRows)
private def box17503_10_gram135_run16 : Option (Grid 11) := box17503_10_gram135_run16Rows.map Grid.ofRows
private theorem box17503_10_gram135_run16_eq : (box17503_10_gram135_run8.bind (run row17503Orientation.signs 8 0x8794976284a174a192a172a1a98197817481a871)) = box17503_10_gram135_run16 := by decide +kernel

private def box17503_10_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram135_run16.bind (run row17503Orientation.signs 2 0x87949762))).map Grid.toRows)
private def box17503_10_gram135_run24 : Option (Grid 11) := box17503_10_gram135_run24Rows.map Grid.ofRows
private theorem box17503_10_gram135_run24_eq : (box17503_10_gram135_run16.bind (run row17503Orientation.signs 2 0x87949762)) = box17503_10_gram135_run24 := by decide +kernel

private theorem box17503_10_gram135_run : box17503_10_gram134_left.bind (run row17503Orientation.signs 26 0x8794976284a174a192a172a1a98197817481a871a2518731215050a8a1875187a08750879184718370838173807387a184a18031) = box17503_10_gram135_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8794976284a174a192a172a1a98197817481a871a2518731215050a8a1875187a08750879184718370838173807387a184a18031 box17503_10_gram135_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8794976284a174a192a172a1a98197817481a871a2518731215050a8a1875187a0875087 box17503_10_gram135_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8794976284a174a192a172a1a98197817481a871 box17503_10_gram135_run16_eq (box17503_10_gram135_run24_eq)))

def box17503_10_gram135 : Tree 11 := .close 26 0x8794976284a174a192a172a1a98197817481a871a2518731215050a8a1875187a08750879184718370838173807387a184a18031
private theorem box17503_10_gram135_checked : box17503_10_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram134_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram135_run (by decide +kernel)

private def box17503_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram134_right.bind (run row17503Orientation.signs 8 0xa94242a1a951a251a921952142a021a092769781a251725121a05187a0877083a07387a175a1a251403171a851a8918487a384a1a381438184318031))).map Grid.toRows)
private def box17503_10_gram136_run0 : Option (Grid 11) := box17503_10_gram136_run0Rows.map Grid.ofRows
private theorem box17503_10_gram136_run0_eq : (box17503_10_gram134_right.bind (run row17503Orientation.signs 8 0xa94242a1a951a251a921952142a021a092769781a251725121a05187a0877083a07387a175a1a251403171a851a8918487a384a1a381438184318031)) = box17503_10_gram136_run0 := by decide +kernel

private def box17503_10_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram136_run0.bind (run row17503Orientation.signs 8 0xa94242a1a951a251a921952142a021a092769781a251725121a05187a0877083a07387a175a1a251403171a8))).map Grid.toRows)
private def box17503_10_gram136_run8 : Option (Grid 11) := box17503_10_gram136_run8Rows.map Grid.ofRows
private theorem box17503_10_gram136_run8_eq : (box17503_10_gram136_run0.bind (run row17503Orientation.signs 8 0xa94242a1a951a251a921952142a021a092769781a251725121a05187a0877083a07387a175a1a251403171a8)) = box17503_10_gram136_run8 := by decide +kernel

private def box17503_10_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram136_run8.bind (run row17503Orientation.signs 8 0xa94242a1a951a251a921952142a021a092769781a251725121a05187))).map Grid.toRows)
private def box17503_10_gram136_run16 : Option (Grid 11) := box17503_10_gram136_run16Rows.map Grid.ofRows
private theorem box17503_10_gram136_run16_eq : (box17503_10_gram136_run8.bind (run row17503Orientation.signs 8 0xa94242a1a951a251a921952142a021a092769781a251725121a05187)) = box17503_10_gram136_run16 := by decide +kernel

private def box17503_10_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram136_run16.bind (run row17503Orientation.signs 6 0xa94242a1a951a251a9219521))).map Grid.toRows)
private def box17503_10_gram136_run24 : Option (Grid 11) := box17503_10_gram136_run24Rows.map Grid.ofRows
private theorem box17503_10_gram136_run24_eq : (box17503_10_gram136_run16.bind (run row17503Orientation.signs 6 0xa94242a1a951a251a9219521)) = box17503_10_gram136_run24 := by decide +kernel

private theorem box17503_10_gram136_run : box17503_10_gram134_right.bind (run row17503Orientation.signs 30 0xa94242a1a951a251a921952142a021a092769781a251725121a05187a0877083a07387a175a1a251403171a851a8918487a384a1a381438184318031) = box17503_10_gram136_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa94242a1a951a251a921952142a021a092769781a251725121a05187a0877083a07387a175a1a251403171a851a8918487a384a1a381438184318031 box17503_10_gram136_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa94242a1a951a251a921952142a021a092769781a251725121a05187a0877083a07387a175a1a251403171a8 box17503_10_gram136_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa94242a1a951a251a921952142a021a092769781a251725121a05187 box17503_10_gram136_run16_eq (box17503_10_gram136_run24_eq)))

def box17503_10_gram136 : Tree 11 := .close 30 0xa94242a1a951a251a921952142a021a092769781a251725121a05187a0877083a07387a175a1a251403171a851a8918487a384a1a381438184318031
private theorem box17503_10_gram136_checked : box17503_10_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram134_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram136_run (by decide +kernel)

def box17503_10_gram134 : Tree 11 := .split 5 0x87a575a1518353a8a381 1 8 (174642295447019) box17503_10_gram135 box17503_10_gram136
private theorem box17503_10_gram134_checked : box17503_10_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram133_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram134_run box17503_10_gram134_left_eq box17503_10_gram134_right_eq box17503_10_gram135_checked box17503_10_gram136_checked

private def box17503_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram133_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_10_gram137_run0 : Option (Grid 11) := box17503_10_gram137_run0Rows.map Grid.ofRows
private theorem box17503_10_gram137_run0_eq : (box17503_10_gram133_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_10_gram137_run0 := by decide +kernel

private theorem box17503_10_gram137_run : box17503_10_gram133_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_10_gram137_run0 :=
  box17503_10_gram137_run0_eq

private def box17503_10_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram137_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram137_left : Option (Grid 11) := box17503_10_gram137_leftRows.map Grid.ofRows
private theorem box17503_10_gram137_left_eq : splitChild? row17503Orientation.signs box17503_10_gram137_run0 0 0 1 8 (174642295447019) false = box17503_10_gram137_left := by decide +kernel

private def box17503_10_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram137_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram137_right : Option (Grid 11) := box17503_10_gram137_rightRows.map Grid.ofRows
private theorem box17503_10_gram137_right_eq : splitChild? row17503Orientation.signs box17503_10_gram137_run0 0 0 1 8 (174642295447019) true = box17503_10_gram137_right := by decide +kernel

private def box17503_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram137_left.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187a0879183708387a19381a0819041403175a871a887a39183a083a38143818031))).map Grid.toRows)
private def box17503_10_gram138_run0 : Option (Grid 11) := box17503_10_gram138_run0Rows.map Grid.ofRows
private theorem box17503_10_gram138_run0_eq : (box17503_10_gram137_left.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187a0879183708387a19381a0819041403175a871a887a39183a083a38143818031)) = box17503_10_gram138_run0 := by decide +kernel

private def box17503_10_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram138_run0.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187a0879183708387a19381a08190414031))).map Grid.toRows)
private def box17503_10_gram138_run8 : Option (Grid 11) := box17503_10_gram138_run8Rows.map Grid.ofRows
private theorem box17503_10_gram138_run8_eq : (box17503_10_gram138_run0.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187a0879183708387a19381a08190414031)) = box17503_10_gram138_run8 := by decide +kernel

private def box17503_10_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram138_run8.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187))).map Grid.toRows)
private def box17503_10_gram138_run16 : Option (Grid 11) := box17503_10_gram138_run16Rows.map Grid.ofRows
private theorem box17503_10_gram138_run16_eq : (box17503_10_gram138_run8.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187)) = box17503_10_gram138_run16 := by decide +kernel

private def box17503_10_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram138_run16.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a1))).map Grid.toRows)
private def box17503_10_gram138_run24 : Option (Grid 11) := box17503_10_gram138_run24Rows.map Grid.ofRows
private theorem box17503_10_gram138_run24_eq : (box17503_10_gram138_run16.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a1)) = box17503_10_gram138_run24 := by decide +kernel

private def box17503_10_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram138_run24.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a2519041))).map Grid.toRows)
private def box17503_10_gram138_run32 : Option (Grid 11) := box17503_10_gram138_run32Rows.map Grid.ofRows
private theorem box17503_10_gram138_run32_eq : (box17503_10_gram138_run24.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a2519041)) = box17503_10_gram138_run32 := by decide +kernel

private def box17503_10_gram138_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram138_run32.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762))).map Grid.toRows)
private def box17503_10_gram138_run40 : Option (Grid 11) := box17503_10_gram138_run40Rows.map Grid.ofRows
private theorem box17503_10_gram138_run40_eq : (box17503_10_gram138_run32.bind (run row17503Orientation.signs 8 0xa92121a0a98021a99276a285a97491a29762)) = box17503_10_gram138_run40 := by decide +kernel

private def box17503_10_gram138_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram138_run40.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_10_gram138_run48 : Option (Grid 11) := box17503_10_gram138_run48Rows.map Grid.ofRows
private theorem box17503_10_gram138_run48_eq : (box17503_10_gram138_run40.bind (run row17503Orientation.signs 1 0xa921)) = box17503_10_gram138_run48 := by decide +kernel

private theorem box17503_10_gram138_run : box17503_10_gram137_left.bind (run row17503Orientation.signs 49 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187a0879183708387a19381a0819041403175a871a887a39183a083a38143818031) = box17503_10_gram138_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187a0879183708387a19381a0819041403175a871a887a39183a083a38143818031 box17503_10_gram138_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187a0879183708387a19381a08190414031 box17503_10_gram138_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187 box17503_10_gram138_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a1 box17503_10_gram138_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a2519041 box17503_10_gram138_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa92121a0a98021a99276a285a97491a29762 box17503_10_gram138_run40_eq (box17503_10_gram138_run48_eq))))))

def box17503_10_gram138 : Tree 11 := .close 49 0xa92121a0a98021a99276a285a97491a29762905274a192a172a197817451a251904182a021a051875087927691a450a275a154a172a140a19781a251a98051a85187a0879183708387a19381a0819041403175a871a887a39183a083a38143818031
private theorem box17503_10_gram138_checked : box17503_10_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram137_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram138_run (by decide +kernel)

private def box17503_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram137_right.bind (run row17503Orientation.signs 8 0x75a15183a041403175a853a851a8a381438184318031))).map Grid.toRows)
private def box17503_10_gram139_run0 : Option (Grid 11) := box17503_10_gram139_run0Rows.map Grid.ofRows
private theorem box17503_10_gram139_run0_eq : (box17503_10_gram137_right.bind (run row17503Orientation.signs 8 0x75a15183a041403175a853a851a8a381438184318031)) = box17503_10_gram139_run0 := by decide +kernel

private def box17503_10_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram139_run0.bind (run row17503Orientation.signs 3 0x75a15183a041))).map Grid.toRows)
private def box17503_10_gram139_run8 : Option (Grid 11) := box17503_10_gram139_run8Rows.map Grid.ofRows
private theorem box17503_10_gram139_run8_eq : (box17503_10_gram139_run0.bind (run row17503Orientation.signs 3 0x75a15183a041)) = box17503_10_gram139_run8 := by decide +kernel

private theorem box17503_10_gram139_run : box17503_10_gram137_right.bind (run row17503Orientation.signs 11 0x75a15183a041403175a853a851a8a381438184318031) = box17503_10_gram139_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x75a15183a041403175a853a851a8a381438184318031 box17503_10_gram139_run0_eq (box17503_10_gram139_run8_eq)

private def box17503_10_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram139_run8 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram139_left : Option (Grid 11) := box17503_10_gram139_leftRows.map Grid.ofRows
private theorem box17503_10_gram139_left_eq : splitChild? row17503Orientation.signs box17503_10_gram139_run8 0 0 8 10 (-111268983051704) false = box17503_10_gram139_left := by decide +kernel

private def box17503_10_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram139_run8 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram139_right : Option (Grid 11) := box17503_10_gram139_rightRows.map Grid.ofRows
private theorem box17503_10_gram139_right_eq : splitChild? row17503Orientation.signs box17503_10_gram139_run8 0 0 8 10 (-111268983051704) true = box17503_10_gram139_right := by decide +kernel

private def box17503_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram139_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a25121a0a25121a0a25121a0a2515187a087708387a187a575a151a8518353a8a081))).map Grid.toRows)
private def box17503_10_gram140_run0 : Option (Grid 11) := box17503_10_gram140_run0Rows.map Grid.ofRows
private theorem box17503_10_gram140_run0_eq : (box17503_10_gram139_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a25121a0a25121a0a25121a0a2515187a087708387a187a575a151a8518353a8a081)) = box17503_10_gram140_run0 := by decide +kernel

private def box17503_10_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram140_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a25121a0a25121a0a25121a0a2515187a087))).map Grid.toRows)
private def box17503_10_gram140_run8 : Option (Grid 11) := box17503_10_gram140_run8Rows.map Grid.ofRows
private theorem box17503_10_gram140_run8_eq : (box17503_10_gram140_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a25121a0a25121a0a25121a0a2515187a087)) = box17503_10_gram140_run8 := by decide +kernel

private def box17503_10_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram140_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a251))).map Grid.toRows)
private def box17503_10_gram140_run16 : Option (Grid 11) := box17503_10_gram140_run16Rows.map Grid.ofRows
private theorem box17503_10_gram140_run16_eq : (box17503_10_gram140_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a251)) = box17503_10_gram140_run16 := by decide +kernel

private def box17503_10_gram140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram140_run16.bind (run row17503Orientation.signs 5 0xa25121a0a25121a07451))).map Grid.toRows)
private def box17503_10_gram140_run24 : Option (Grid 11) := box17503_10_gram140_run24Rows.map Grid.ofRows
private theorem box17503_10_gram140_run24_eq : (box17503_10_gram140_run16.bind (run row17503Orientation.signs 5 0xa25121a0a25121a07451)) = box17503_10_gram140_run24 := by decide +kernel

private theorem box17503_10_gram140_run : box17503_10_gram139_left.bind (run row17503Orientation.signs 29 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a25121a0a25121a0a25121a0a2515187a087708387a187a575a151a8518353a8a081) = box17503_10_gram140_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a25121a0a25121a0a25121a0a2515187a087708387a187a575a151a8518353a8a081 box17503_10_gram140_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a25121a0a25121a0a25121a0a2515187a087 box17503_10_gram140_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a251 box17503_10_gram140_run16_eq (box17503_10_gram140_run24_eq)))

private def box17503_10_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram140_run24 0 0 1 10 (36117040247763) false).map Grid.toRows)
private def box17503_10_gram140_left : Option (Grid 11) := box17503_10_gram140_leftRows.map Grid.ofRows
private theorem box17503_10_gram140_left_eq : splitChild? row17503Orientation.signs box17503_10_gram140_run24 0 0 1 10 (36117040247763) false = box17503_10_gram140_left := by decide +kernel

private def box17503_10_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram140_run24 0 0 1 10 (36117040247763) true).map Grid.toRows)
private def box17503_10_gram140_right : Option (Grid 11) := box17503_10_gram140_rightRows.map Grid.ofRows
private theorem box17503_10_gram140_right_eq : splitChild? row17503Orientation.signs box17503_10_gram140_run24 0 0 1 10 (36117040247763) true = box17503_10_gram140_right := by decide +kernel

private def box17503_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram140_left.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087a984918487a184a1a081a25121a0))).map Grid.toRows)
private def box17503_10_gram141_run0 : Option (Grid 11) := box17503_10_gram141_run0Rows.map Grid.ofRows
private theorem box17503_10_gram141_run0_eq : (box17503_10_gram140_left.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087a984918487a184a1a081a25121a0)) = box17503_10_gram141_run0 := by decide +kernel

private def box17503_10_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram141_run0.bind (run row17503Orientation.signs 7 0x729692a172a19781a25121a05187))).map Grid.toRows)
private def box17503_10_gram141_run8 : Option (Grid 11) := box17503_10_gram141_run8Rows.map Grid.ofRows
private theorem box17503_10_gram141_run8_eq : (box17503_10_gram141_run0.bind (run row17503Orientation.signs 7 0x729692a172a19781a25121a05187)) = box17503_10_gram141_run8 := by decide +kernel

private theorem box17503_10_gram141_run : box17503_10_gram140_left.bind (run row17503Orientation.signs 15 0x729692a172a19781a25121a05187a087a984918487a184a1a081a25121a0) = box17503_10_gram141_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x729692a172a19781a25121a05187a087a984918487a184a1a081a25121a0 box17503_10_gram141_run0_eq (box17503_10_gram141_run8_eq)

def box17503_10_gram141 : Tree 11 := .close 15 0x729692a172a19781a25121a05187a087a984918487a184a1a081a25121a0
private theorem box17503_10_gram141_checked : box17503_10_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram140_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram141_run (by decide +kernel)

private def box17503_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram140_right.bind (run row17503Orientation.signs 8 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041403121a05187508775a197814381a25121a051a8a984918484a174a1a25121a0))).map Grid.toRows)
private def box17503_10_gram142_run0 : Option (Grid 11) := box17503_10_gram142_run0Rows.map Grid.ofRows
private theorem box17503_10_gram142_run0_eq : (box17503_10_gram140_right.bind (run row17503Orientation.signs 8 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041403121a05187508775a197814381a25121a051a8a984918484a174a1a25121a0)) = box17503_10_gram142_run0 := by decide +kernel

private def box17503_10_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram142_run0.bind (run row17503Orientation.signs 8 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041403121a05187508775a197814381a251))).map Grid.toRows)
private def box17503_10_gram142_run8 : Option (Grid 11) := box17503_10_gram142_run8Rows.map Grid.ofRows
private theorem box17503_10_gram142_run8_eq : (box17503_10_gram142_run0.bind (run row17503Orientation.signs 8 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041403121a05187508775a197814381a251)) = box17503_10_gram142_run8 := by decide +kernel

private def box17503_10_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram142_run8.bind (run row17503Orientation.signs 8 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041))).map Grid.toRows)
private def box17503_10_gram142_run16 : Option (Grid 11) := box17503_10_gram142_run16Rows.map Grid.ofRows
private theorem box17503_10_gram142_run16_eq : (box17503_10_gram142_run8.bind (run row17503Orientation.signs 8 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041)) = box17503_10_gram142_run16 := by decide +kernel

private def box17503_10_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram142_run16.bind (run row17503Orientation.signs 8 0x512021a99276a974976297a192a19781a2517251a94121a09276))).map Grid.toRows)
private def box17503_10_gram142_run24 : Option (Grid 11) := box17503_10_gram142_run24Rows.map Grid.ofRows
private theorem box17503_10_gram142_run24_eq : (box17503_10_gram142_run16.bind (run row17503Orientation.signs 8 0x512021a99276a974976297a192a19781a2517251a94121a09276)) = box17503_10_gram142_run24 := by decide +kernel

private def box17503_10_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram142_run24.bind (run row17503Orientation.signs 5 0x512021a99276a9749762))).map Grid.toRows)
private def box17503_10_gram142_run32 : Option (Grid 11) := box17503_10_gram142_run32Rows.map Grid.ofRows
private theorem box17503_10_gram142_run32_eq : (box17503_10_gram142_run24.bind (run row17503Orientation.signs 5 0x512021a99276a9749762)) = box17503_10_gram142_run32 := by decide +kernel

private theorem box17503_10_gram142_run : box17503_10_gram140_right.bind (run row17503Orientation.signs 37 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041403121a05187508775a197814381a25121a051a8a984918484a174a1a25121a0) = box17503_10_gram142_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041403121a05187508775a197814381a25121a051a8a984918484a174a1a25121a0 box17503_10_gram142_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041403121a05187508775a197814381a251 box17503_10_gram142_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041 box17503_10_gram142_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a99276a974976297a192a19781a2517251a94121a09276 box17503_10_gram142_run24_eq (box17503_10_gram142_run32_eq))))

def box17503_10_gram142 : Tree 11 := .close 37 0x512021a99276a974976297a192a19781a2517251a94121a0927691a2a251725121a09276a2517251a041403121a05187508775a197814381a25121a051a8a984918484a174a1a25121a0
private theorem box17503_10_gram142_checked : box17503_10_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram140_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram142_run (by decide +kernel)

def box17503_10_gram140 : Tree 11 := .split 29 0xa25121a0a25121a07451a25121a0518775a154a1a25121a0a25121a0a25121a0a25121a0a2515187a087708387a187a575a151a8518353a8a081 1 10 (36117040247763) box17503_10_gram141 box17503_10_gram142
private theorem box17503_10_gram140_checked : box17503_10_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram139_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram140_run box17503_10_gram140_left_eq box17503_10_gram140_right_eq box17503_10_gram141_checked box17503_10_gram142_checked

private def box17503_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram139_right.bind (run row17503Orientation.signs 8 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a140a1a25121a05187a08787a175a1a25151a870a8518787a3918384a1a381a081))).map Grid.toRows)
private def box17503_10_gram143_run0 : Option (Grid 11) := box17503_10_gram143_run0Rows.map Grid.ofRows
private theorem box17503_10_gram143_run0_eq : (box17503_10_gram139_right.bind (run row17503Orientation.signs 8 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a140a1a25121a05187a08787a175a1a25151a870a8518787a3918384a1a381a081)) = box17503_10_gram143_run0 := by decide +kernel

private def box17503_10_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram143_run0.bind (run row17503Orientation.signs 8 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a140a1a25121a05187a08787a175a1a251))).map Grid.toRows)
private def box17503_10_gram143_run8 : Option (Grid 11) := box17503_10_gram143_run8Rows.map Grid.ofRows
private theorem box17503_10_gram143_run8_eq : (box17503_10_gram143_run0.bind (run row17503Orientation.signs 8 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a140a1a25121a05187a08787a175a1a251)) = box17503_10_gram143_run8 := by decide +kernel

private def box17503_10_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram143_run8.bind (run row17503Orientation.signs 8 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a1))).map Grid.toRows)
private def box17503_10_gram143_run16 : Option (Grid 11) := box17503_10_gram143_run16Rows.map Grid.ofRows
private theorem box17503_10_gram143_run16_eq : (box17503_10_gram143_run8.bind (run row17503Orientation.signs 8 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a1)) = box17503_10_gram143_run16 := by decide +kernel

private def box17503_10_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram143_run16.bind (run row17503Orientation.signs 8 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a0))).map Grid.toRows)
private def box17503_10_gram143_run24 : Option (Grid 11) := box17503_10_gram143_run24Rows.map Grid.ofRows
private theorem box17503_10_gram143_run24_eq : (box17503_10_gram143_run16.bind (run row17503Orientation.signs 8 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a0)) = box17503_10_gram143_run24 := by decide +kernel

private def box17503_10_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram143_run24.bind (run row17503Orientation.signs 8 0x9276976297817251924121a04298927691a2))).map Grid.toRows)
private def box17503_10_gram143_run32 : Option (Grid 11) := box17503_10_gram143_run32Rows.map Grid.ofRows
private theorem box17503_10_gram143_run32_eq : (box17503_10_gram143_run24.bind (run row17503Orientation.signs 8 0x9276976297817251924121a04298927691a2)) = box17503_10_gram143_run32 := by decide +kernel

private def box17503_10_gram143_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram143_run32.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_10_gram143_run40 : Option (Grid 11) := box17503_10_gram143_run40Rows.map Grid.ofRows
private theorem box17503_10_gram143_run40_eq : (box17503_10_gram143_run32.bind (run row17503Orientation.signs 1 0x9276)) = box17503_10_gram143_run40 := by decide +kernel

private theorem box17503_10_gram143_run : box17503_10_gram139_right.bind (run row17503Orientation.signs 41 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a140a1a25121a05187a08787a175a1a25151a870a8518787a3918384a1a381a081) = box17503_10_gram143_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a140a1a25121a05187a08787a175a1a25151a870a8518787a3918384a1a381a081 box17503_10_gram143_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a140a1a25121a05187a08787a175a1a251 box17503_10_gram143_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a1 box17503_10_gram143_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a0 box17503_10_gram143_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x9276976297817251924121a04298927691a2 box17503_10_gram143_run32_eq (box17503_10_gram143_run40_eq)))))

def box17503_10_gram143 : Tree 11 := .close 41 0x9276976297817251924121a04298927691a2976275a192a142a1a2517251425182a021a0a9809276a2517251904121a054a140a1a25121a05187a08787a175a1a25151a870a8518787a3918384a1a381a081
private theorem box17503_10_gram143_checked : box17503_10_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram139_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram143_run (by decide +kernel)

def box17503_10_gram139 : Tree 11 := .split 11 0x75a15183a041403175a853a851a8a381438184318031 8 10 (-111268983051704) box17503_10_gram140 box17503_10_gram143
private theorem box17503_10_gram139_checked : box17503_10_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram137_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram139_run box17503_10_gram139_left_eq box17503_10_gram139_right_eq box17503_10_gram140_checked box17503_10_gram143_checked

def box17503_10_gram137 : Tree 11 := .split 1 0x84a1 1 8 (174642295447019) box17503_10_gram138 box17503_10_gram139
private theorem box17503_10_gram137_checked : box17503_10_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram133_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram137_run box17503_10_gram137_left_eq box17503_10_gram137_right_eq box17503_10_gram138_checked box17503_10_gram139_checked

def box17503_10_gram133 : Tree 11 := .split 0 0x0 1 10 (23591716447107) box17503_10_gram134 box17503_10_gram137
private theorem box17503_10_gram133_checked : box17503_10_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram111_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram133_run box17503_10_gram133_left_eq box17503_10_gram133_right_eq box17503_10_gram134_checked box17503_10_gram137_checked

def box17503_10_gram111 : Tree 11 := .split 1 0x8431 8 10 (-123794306852361) box17503_10_gram112 box17503_10_gram133
private theorem box17503_10_gram111_checked : box17503_10_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram101_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram111_run box17503_10_gram111_left_eq box17503_10_gram111_right_eq box17503_10_gram112_checked box17503_10_gram133_checked

def box17503_10_gram101 : Tree 11 := .split 0 0x0 1 8 (150338341237739) box17503_10_gram102 box17503_10_gram111
theorem box17503_10_gram101_checked : box17503_10_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram101_run box17503_10_gram101_left_eq box17503_10_gram101_right_eq box17503_10_gram102_checked box17503_10_gram111_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
