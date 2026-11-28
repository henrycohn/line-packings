module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram394_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram395_run0 : Option (Grid 11) := box17503_9_gram395_run0Rows.map Grid.ofRows
private theorem box17503_9_gram395_run0_eq : (box17503_9_gram394_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram395_run0 := by decide +kernel

private theorem box17503_9_gram395_run : box17503_9_gram394_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram395_run0 :=
  box17503_9_gram395_run0_eq

private def box17503_9_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram395_run0 0 0 1 10 (72774703502950) false).map Grid.toRows)
private def box17503_9_gram395_left : Option (Grid 11) := box17503_9_gram395_leftRows.map Grid.ofRows
private theorem box17503_9_gram395_left_eq : splitChild? row17503Orientation.signs box17503_9_gram395_run0 0 0 1 10 (72774703502950) false = box17503_9_gram395_left := by decide +kernel

private def box17503_9_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram395_run0 0 0 1 10 (72774703502950) true).map Grid.toRows)
private def box17503_9_gram395_right : Option (Grid 11) := box17503_9_gram395_rightRows.map Grid.ofRows
private theorem box17503_9_gram395_right_eq : splitChild? row17503Orientation.signs box17503_9_gram395_run0 0 0 1 10 (72774703502950) true = box17503_9_gram395_right := by decide +kernel

private theorem box17503_9_gram396_run : box17503_9_gram395_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram395_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram395_left

private def box17503_9_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram395_left 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram396_left : Option (Grid 11) := box17503_9_gram396_leftRows.map Grid.ofRows
private theorem box17503_9_gram396_left_eq : splitChild? row17503Orientation.signs box17503_9_gram395_left 0 0 8 10 (-72774703502951) false = box17503_9_gram396_left := by decide +kernel

private def box17503_9_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram395_left 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram396_right : Option (Grid 11) := box17503_9_gram396_rightRows.map Grid.ofRows
private theorem box17503_9_gram396_right_eq : splitChild? row17503Orientation.signs box17503_9_gram395_left 0 0 8 10 (-72774703502951) true = box17503_9_gram396_right := by decide +kernel

private theorem box17503_9_gram397_run : box17503_9_gram396_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram396_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram396_left

private def box17503_9_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram396_left 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram397_left : Option (Grid 11) := box17503_9_gram397_leftRows.map Grid.ofRows
private theorem box17503_9_gram397_left_eq : splitChild? row17503Orientation.signs box17503_9_gram396_left 0 0 1 8 (125347651575098) false = box17503_9_gram397_left := by decide +kernel

private def box17503_9_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram396_left 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram397_right : Option (Grid 11) := box17503_9_gram397_rightRows.map Grid.ofRows
private theorem box17503_9_gram397_right_eq : splitChild? row17503Orientation.signs box17503_9_gram396_left 0 0 1 8 (125347651575098) true = box17503_9_gram397_right := by decide +kernel

private def box17503_9_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram397_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_9_gram398_run0 : Option (Grid 11) := box17503_9_gram398_run0Rows.map Grid.ofRows
private theorem box17503_9_gram398_run0_eq : (box17503_9_gram397_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_9_gram398_run0 := by decide +kernel

private theorem box17503_9_gram398_run : box17503_9_gram397_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_9_gram398_run0 :=
  box17503_9_gram398_run0_eq

def box17503_9_gram398 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_9_gram398_checked : box17503_9_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram397_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram398_run (by decide +kernel)

private def box17503_9_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram397_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_9_gram399_run0 : Option (Grid 11) := box17503_9_gram399_run0Rows.map Grid.ofRows
private theorem box17503_9_gram399_run0_eq : (box17503_9_gram397_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_9_gram399_run0 := by decide +kernel

private theorem box17503_9_gram399_run : box17503_9_gram397_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_9_gram399_run0 :=
  box17503_9_gram399_run0_eq

def box17503_9_gram399 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_9_gram399_checked : box17503_9_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram397_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram399_run (by decide +kernel)

def box17503_9_gram397 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram398 box17503_9_gram399
private theorem box17503_9_gram397_checked : box17503_9_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram396_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram397_run box17503_9_gram397_left_eq box17503_9_gram397_right_eq box17503_9_gram398_checked box17503_9_gram399_checked

private def box17503_9_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram396_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_9_gram400_run0 : Option (Grid 11) := box17503_9_gram400_run0Rows.map Grid.ofRows
private theorem box17503_9_gram400_run0_eq : (box17503_9_gram396_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_9_gram400_run0 := by decide +kernel

private theorem box17503_9_gram400_run : box17503_9_gram396_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_9_gram400_run0 :=
  box17503_9_gram400_run0_eq

def box17503_9_gram400 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_9_gram400_checked : box17503_9_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram396_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram400_run (by decide +kernel)

def box17503_9_gram396 : Tree 11 := .split 0 0x0 8 10 (-72774703502951) box17503_9_gram397 box17503_9_gram400
private theorem box17503_9_gram396_checked : box17503_9_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram395_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram396_run box17503_9_gram396_left_eq box17503_9_gram396_right_eq box17503_9_gram397_checked box17503_9_gram400_checked

private def box17503_9_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram395_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_9_gram401_run0 : Option (Grid 11) := box17503_9_gram401_run0Rows.map Grid.ofRows
private theorem box17503_9_gram401_run0_eq : (box17503_9_gram395_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_9_gram401_run0 := by decide +kernel

private theorem box17503_9_gram401_run : box17503_9_gram395_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_9_gram401_run0 :=
  box17503_9_gram401_run0_eq

private def box17503_9_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram401_run0 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram401_left : Option (Grid 11) := box17503_9_gram401_leftRows.map Grid.ofRows
private theorem box17503_9_gram401_left_eq : splitChild? row17503Orientation.signs box17503_9_gram401_run0 0 0 8 10 (-72774703502951) false = box17503_9_gram401_left := by decide +kernel

private def box17503_9_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram401_run0 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram401_right : Option (Grid 11) := box17503_9_gram401_rightRows.map Grid.ofRows
private theorem box17503_9_gram401_right_eq : splitChild? row17503Orientation.signs box17503_9_gram401_run0 0 0 8 10 (-72774703502951) true = box17503_9_gram401_right := by decide +kernel

private def box17503_9_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram401_left.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_9_gram402_run0 : Option (Grid 11) := box17503_9_gram402_run0Rows.map Grid.ofRows
private theorem box17503_9_gram402_run0_eq : (box17503_9_gram401_left.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_9_gram402_run0 := by decide +kernel

private theorem box17503_9_gram402_run : box17503_9_gram401_left.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_9_gram402_run0 :=
  box17503_9_gram402_run0_eq

private def box17503_9_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram402_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram402_left : Option (Grid 11) := box17503_9_gram402_leftRows.map Grid.ofRows
private theorem box17503_9_gram402_left_eq : splitChild? row17503Orientation.signs box17503_9_gram402_run0 0 0 1 8 (125347651575098) false = box17503_9_gram402_left := by decide +kernel

private def box17503_9_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram402_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram402_right : Option (Grid 11) := box17503_9_gram402_rightRows.map Grid.ofRows
private theorem box17503_9_gram402_right_eq : splitChild? row17503Orientation.signs box17503_9_gram402_run0 0 0 1 8 (125347651575098) true = box17503_9_gram402_right := by decide +kernel

private def box17503_9_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram402_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_9_gram403_run0 : Option (Grid 11) := box17503_9_gram403_run0Rows.map Grid.ofRows
private theorem box17503_9_gram403_run0_eq : (box17503_9_gram402_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_9_gram403_run0 := by decide +kernel

private theorem box17503_9_gram403_run : box17503_9_gram402_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_9_gram403_run0 :=
  box17503_9_gram403_run0_eq

def box17503_9_gram403 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_9_gram403_checked : box17503_9_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram402_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram403_run (by decide +kernel)

private def box17503_9_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram402_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0a08787a575a182a14081a251904175a851a870a887a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram404_run0 : Option (Grid 11) := box17503_9_gram404_run0Rows.map Grid.ofRows
private theorem box17503_9_gram404_run0_eq : (box17503_9_gram402_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0a08787a575a182a14081a251904175a851a870a887a3518384a1a381a0818031)) = box17503_9_gram404_run0 := by decide +kernel

private def box17503_9_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram404_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0a08787a575a182a14081a251904175a8))).map Grid.toRows)
private def box17503_9_gram404_run8 : Option (Grid 11) := box17503_9_gram404_run8Rows.map Grid.ofRows
private theorem box17503_9_gram404_run8_eq : (box17503_9_gram404_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0a08787a575a182a14081a251904175a8)) = box17503_9_gram404_run8 := by decide +kernel

private def box17503_9_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram404_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0))).map Grid.toRows)
private def box17503_9_gram404_run16 : Option (Grid 11) := box17503_9_gram404_run16Rows.map Grid.ofRows
private theorem box17503_9_gram404_run16_eq : (box17503_9_gram404_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0)) = box17503_9_gram404_run16 := by decide +kernel

private def box17503_9_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram404_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a19781))).map Grid.toRows)
private def box17503_9_gram404_run24 : Option (Grid 11) := box17503_9_gram404_run24Rows.map Grid.ofRows
private theorem box17503_9_gram404_run24_eq : (box17503_9_gram404_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a19781)) = box17503_9_gram404_run24 := by decide +kernel

private theorem box17503_9_gram404_run : box17503_9_gram402_right.bind (run row17503Orientation.signs 32 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0a08787a575a182a14081a251904175a851a870a887a3518384a1a381a0818031) = box17503_9_gram404_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0a08787a575a182a14081a251904175a851a870a887a3518384a1a381a0818031 box17503_9_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0a08787a575a182a14081a251904175a8 box17503_9_gram404_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0 box17503_9_gram404_run16_eq (box17503_9_gram404_run24_eq)))

def box17503_9_gram404 : Tree 11 := .close 32 0xa21021a99276a2857285918475a1978184a082a0a9805187a087a28587a182a0a08787a575a182a14081a251904175a851a870a887a3518384a1a381a0818031
private theorem box17503_9_gram404_checked : box17503_9_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram402_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram404_run (by decide +kernel)

def box17503_9_gram402 : Tree 11 := .split 3 0x53a8a083a381 1 8 (125347651575098) box17503_9_gram403 box17503_9_gram404
private theorem box17503_9_gram402_checked : box17503_9_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram401_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram402_run box17503_9_gram402_left_eq box17503_9_gram402_right_eq box17503_9_gram403_checked box17503_9_gram404_checked

private theorem box17503_9_gram405_run : box17503_9_gram401_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram401_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram401_right

private def box17503_9_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram401_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram405_left : Option (Grid 11) := box17503_9_gram405_leftRows.map Grid.ofRows
private theorem box17503_9_gram405_left_eq : splitChild? row17503Orientation.signs box17503_9_gram401_right 0 0 1 8 (125347651575098) false = box17503_9_gram405_left := by decide +kernel

private def box17503_9_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram401_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram405_right : Option (Grid 11) := box17503_9_gram405_rightRows.map Grid.ofRows
private theorem box17503_9_gram405_right_eq : splitChild? row17503Orientation.signs box17503_9_gram401_right 0 0 1 8 (125347651575098) true = box17503_9_gram405_right := by decide +kernel

private def box17503_9_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram405_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_9_gram406_run0 : Option (Grid 11) := box17503_9_gram406_run0Rows.map Grid.ofRows
private theorem box17503_9_gram406_run0_eq : (box17503_9_gram405_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_9_gram406_run0 := by decide +kernel

private theorem box17503_9_gram406_run : box17503_9_gram405_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_9_gram406_run0 :=
  box17503_9_gram406_run0_eq

def box17503_9_gram406 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_9_gram406_checked : box17503_9_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram405_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram406_run (by decide +kernel)

private def box17503_9_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram405_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_9_gram407_run0 : Option (Grid 11) := box17503_9_gram407_run0Rows.map Grid.ofRows
private theorem box17503_9_gram407_run0_eq : (box17503_9_gram405_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_9_gram407_run0 := by decide +kernel

private theorem box17503_9_gram407_run : box17503_9_gram405_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_9_gram407_run0 :=
  box17503_9_gram407_run0_eq

def box17503_9_gram407 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_9_gram407_checked : box17503_9_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram405_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram407_run (by decide +kernel)

def box17503_9_gram405 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram406 box17503_9_gram407
private theorem box17503_9_gram405_checked : box17503_9_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram401_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram405_run box17503_9_gram405_left_eq box17503_9_gram405_right_eq box17503_9_gram406_checked box17503_9_gram407_checked

def box17503_9_gram401 : Tree 11 := .split 1 0xa371 8 10 (-72774703502951) box17503_9_gram402 box17503_9_gram405
private theorem box17503_9_gram401_checked : box17503_9_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram395_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram401_run box17503_9_gram401_left_eq box17503_9_gram401_right_eq box17503_9_gram402_checked box17503_9_gram405_checked

def box17503_9_gram395 : Tree 11 := .split 1 0x8031 1 10 (72774703502950) box17503_9_gram396 box17503_9_gram401
theorem box17503_9_gram395_checked : box17503_9_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram394_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram395_run box17503_9_gram395_left_eq box17503_9_gram395_right_eq box17503_9_gram396_checked box17503_9_gram401_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
