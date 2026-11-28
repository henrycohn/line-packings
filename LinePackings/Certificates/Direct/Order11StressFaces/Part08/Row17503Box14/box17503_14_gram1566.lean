module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram1566_run : box17503_14_gram1565_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1565_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1565_left

private def box17503_14_gram1566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1565_left 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1566_left : Option (Grid 11) := box17503_14_gram1566_leftRows.map Grid.ofRows
private theorem box17503_14_gram1566_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1565_left 0 0 1 10 (114367572421611) false = box17503_14_gram1566_left := by decide +kernel

private def box17503_14_gram1566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1565_left 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1566_right : Option (Grid 11) := box17503_14_gram1566_rightRows.map Grid.ofRows
private theorem box17503_14_gram1566_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1565_left 0 0 1 10 (114367572421611) true = box17503_14_gram1566_right := by decide +kernel

private theorem box17503_14_gram1567_run : box17503_14_gram1566_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1566_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1566_left

private def box17503_14_gram1567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1566_left 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1567_left : Option (Grid 11) := box17503_14_gram1567_leftRows.map Grid.ofRows
private theorem box17503_14_gram1567_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1566_left 0 0 8 10 (-65054350993799) false = box17503_14_gram1567_left := by decide +kernel

private def box17503_14_gram1567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1566_left 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1567_right : Option (Grid 11) := box17503_14_gram1567_rightRows.map Grid.ofRows
private theorem box17503_14_gram1567_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1566_left 0 0 8 10 (-65054350993799) true = box17503_14_gram1567_right := by decide +kernel

private def box17503_14_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1567_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8))).map Grid.toRows)
private def box17503_14_gram1568_run0 : Option (Grid 11) := box17503_14_gram1568_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1568_run0_eq : (box17503_14_gram1567_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8)) = box17503_14_gram1568_run0 := by decide +kernel

private theorem box17503_14_gram1568_run : box17503_14_gram1567_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8) = box17503_14_gram1568_run0 :=
  box17503_14_gram1568_run0_eq

private def box17503_14_gram1568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1568_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1568_left : Option (Grid 11) := box17503_14_gram1568_leftRows.map Grid.ofRows
private theorem box17503_14_gram1568_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1568_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1568_left := by decide +kernel

private def box17503_14_gram1568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1568_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1568_right : Option (Grid 11) := box17503_14_gram1568_rightRows.map Grid.ofRows
private theorem box17503_14_gram1568_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1568_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1568_right := by decide +kernel

private def box17503_14_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1568_left.bind (run row17503Orientation.signs 8 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a2859183954375a154a193814381408182a053a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1569_run0 : Option (Grid 11) := box17503_14_gram1569_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1569_run0_eq : (box17503_14_gram1568_left.bind (run row17503Orientation.signs 8 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a2859183954375a154a193814381408182a053a851a89184918387a184a1a3819381a0818031)) = box17503_14_gram1569_run0 := by decide +kernel

private def box17503_14_gram1569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1569_run0.bind (run row17503Orientation.signs 8 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a2859183954375a154a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_14_gram1569_run8 : Option (Grid 11) := box17503_14_gram1569_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1569_run8_eq : (box17503_14_gram1569_run0.bind (run row17503Orientation.signs 8 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a2859183954375a154a193814381408182a053a851a8)) = box17503_14_gram1569_run8 := by decide +kernel

private def box17503_14_gram1569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1569_run8.bind (run row17503Orientation.signs 8 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a28591839543))).map Grid.toRows)
private def box17503_14_gram1569_run16 : Option (Grid 11) := box17503_14_gram1569_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1569_run16_eq : (box17503_14_gram1569_run8.bind (run row17503Orientation.signs 8 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a28591839543)) = box17503_14_gram1569_run16 := by decide +kernel

private def box17503_14_gram1569_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1569_run16.bind (run row17503Orientation.signs 8 0x976292a17251a921972121a021a972969276a28592859184a981))).map Grid.toRows)
private def box17503_14_gram1569_run24 : Option (Grid 11) := box17503_14_gram1569_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1569_run24_eq : (box17503_14_gram1569_run16.bind (run row17503Orientation.signs 8 0x976292a17251a921972121a021a972969276a28592859184a981)) = box17503_14_gram1569_run24 := by decide +kernel

private def box17503_14_gram1569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1569_run24.bind (run row17503Orientation.signs 5 0x976292a17251a9219721))).map Grid.toRows)
private def box17503_14_gram1569_run32 : Option (Grid 11) := box17503_14_gram1569_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1569_run32_eq : (box17503_14_gram1569_run24.bind (run row17503Orientation.signs 5 0x976292a17251a9219721)) = box17503_14_gram1569_run32 := by decide +kernel

private theorem box17503_14_gram1569_run : box17503_14_gram1568_left.bind (run row17503Orientation.signs 37 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a2859183954375a154a193814381408182a053a851a89184918387a184a1a3819381a0818031) = box17503_14_gram1569_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a2859183954375a154a193814381408182a053a851a89184918387a184a1a3819381a0818031 box17503_14_gram1569_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a2859183954375a154a193814381408182a053a851a8 box17503_14_gram1569_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a28591839543 box17503_14_gram1569_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x976292a17251a921972121a021a972969276a28592859184a981 box17503_14_gram1569_run24_eq (box17503_14_gram1569_run32_eq))))

def box17503_14_gram1569 : Tree 11 := .close 37 0x976292a17251a921972121a021a972969276a28592859184a9819781725184a082a021a0a2859183954375a154a193814381408182a053a851a89184918387a184a1a3819381a0818031
private theorem box17503_14_gram1569_checked : box17503_14_gram1569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1568_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1569_run (by decide +kernel)

private def box17503_14_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1568_right.bind (run row17503Orientation.signs 8 0xa285954382a0a28582a0a28554a193814381903182a053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1570_run0 : Option (Grid 11) := box17503_14_gram1570_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1570_run0_eq : (box17503_14_gram1568_right.bind (run row17503Orientation.signs 8 0xa285954382a0a28582a0a28554a193814381903182a053a891a851a850a8918484a1a3819381a0818031)) = box17503_14_gram1570_run0 := by decide +kernel

private def box17503_14_gram1570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1570_run0.bind (run row17503Orientation.signs 8 0xa285954382a0a28582a0a28554a193814381903182a053a891a8))).map Grid.toRows)
private def box17503_14_gram1570_run8 : Option (Grid 11) := box17503_14_gram1570_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1570_run8_eq : (box17503_14_gram1570_run0.bind (run row17503Orientation.signs 8 0xa285954382a0a28582a0a28554a193814381903182a053a891a8)) = box17503_14_gram1570_run8 := by decide +kernel

private def box17503_14_gram1570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1570_run8.bind (run row17503Orientation.signs 5 0xa285954382a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1570_run16 : Option (Grid 11) := box17503_14_gram1570_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1570_run16_eq : (box17503_14_gram1570_run8.bind (run row17503Orientation.signs 5 0xa285954382a0a28582a0)) = box17503_14_gram1570_run16 := by decide +kernel

private theorem box17503_14_gram1570_run : box17503_14_gram1568_right.bind (run row17503Orientation.signs 21 0xa285954382a0a28582a0a28554a193814381903182a053a891a851a850a8918484a1a3819381a0818031) = box17503_14_gram1570_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa285954382a0a28582a0a28554a193814381903182a053a891a851a850a8918484a1a3819381a0818031 box17503_14_gram1570_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa285954382a0a28582a0a28554a193814381903182a053a891a8 box17503_14_gram1570_run8_eq (box17503_14_gram1570_run16_eq))

private def box17503_14_gram1570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1570_run16 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1570_left : Option (Grid 11) := box17503_14_gram1570_leftRows.map Grid.ofRows
private theorem box17503_14_gram1570_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1570_run16 0 0 1 10 (108203419743134) false = box17503_14_gram1570_left := by decide +kernel

private def box17503_14_gram1570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1570_run16 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1570_right : Option (Grid 11) := box17503_14_gram1570_rightRows.map Grid.ofRows
private theorem box17503_14_gram1570_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1570_run16 0 0 1 10 (108203419743134) true = box17503_14_gram1570_right := by decide +kernel

private def box17503_14_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1570_left.bind (run row17503Orientation.signs 8 0x927697a192a1a94091849084905284a192a172a140a1a981a08121a0))).map Grid.toRows)
private def box17503_14_gram1571_run0 : Option (Grid 11) := box17503_14_gram1571_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1571_run0_eq : (box17503_14_gram1570_left.bind (run row17503Orientation.signs 8 0x927697a192a1a94091849084905284a192a172a140a1a981a08121a0)) = box17503_14_gram1571_run0 := by decide +kernel

private def box17503_14_gram1571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1571_run0.bind (run row17503Orientation.signs 6 0x927697a192a1a94091849084))).map Grid.toRows)
private def box17503_14_gram1571_run8 : Option (Grid 11) := box17503_14_gram1571_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1571_run8_eq : (box17503_14_gram1571_run0.bind (run row17503Orientation.signs 6 0x927697a192a1a94091849084)) = box17503_14_gram1571_run8 := by decide +kernel

private theorem box17503_14_gram1571_run : box17503_14_gram1570_left.bind (run row17503Orientation.signs 14 0x927697a192a1a94091849084905284a192a172a140a1a981a08121a0) = box17503_14_gram1571_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a1a94091849084905284a192a172a140a1a981a08121a0 box17503_14_gram1571_run0_eq (box17503_14_gram1571_run8_eq)

def box17503_14_gram1571 : Tree 11 := .close 14 0x927697a192a1a94091849084905284a192a172a140a1a981a08121a0
private theorem box17503_14_gram1571_checked : box17503_14_gram1571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1570_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1571_run (by decide +kernel)

private def box17503_14_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1570_right.bind (run row17503Orientation.signs 8 0x927697a192a1725121a0a94091849084905284a192a140a1a981a08121a0))).map Grid.toRows)
private def box17503_14_gram1572_run0 : Option (Grid 11) := box17503_14_gram1572_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1572_run0_eq : (box17503_14_gram1570_right.bind (run row17503Orientation.signs 8 0x927697a192a1725121a0a94091849084905284a192a140a1a981a08121a0)) = box17503_14_gram1572_run0 := by decide +kernel

private def box17503_14_gram1572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1572_run0.bind (run row17503Orientation.signs 7 0x927697a192a1725121a0a9409184))).map Grid.toRows)
private def box17503_14_gram1572_run8 : Option (Grid 11) := box17503_14_gram1572_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1572_run8_eq : (box17503_14_gram1572_run0.bind (run row17503Orientation.signs 7 0x927697a192a1725121a0a9409184)) = box17503_14_gram1572_run8 := by decide +kernel

private theorem box17503_14_gram1572_run : box17503_14_gram1570_right.bind (run row17503Orientation.signs 15 0x927697a192a1725121a0a94091849084905284a192a140a1a981a08121a0) = box17503_14_gram1572_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a1725121a0a94091849084905284a192a140a1a981a08121a0 box17503_14_gram1572_run0_eq (box17503_14_gram1572_run8_eq)

def box17503_14_gram1572 : Tree 11 := .close 15 0x927697a192a1725121a0a94091849084905284a192a140a1a981a08121a0
private theorem box17503_14_gram1572_checked : box17503_14_gram1572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1570_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1572_run (by decide +kernel)

def box17503_14_gram1570 : Tree 11 := .split 21 0xa285954382a0a28582a0a28554a193814381903182a053a891a851a850a8918484a1a3819381a0818031 1 10 (108203419743134) box17503_14_gram1571 box17503_14_gram1572
private theorem box17503_14_gram1570_checked : box17503_14_gram1570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1568_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1570_run box17503_14_gram1570_left_eq box17503_14_gram1570_right_eq box17503_14_gram1571_checked box17503_14_gram1572_checked

def box17503_14_gram1568 : Tree 11 := .split 4 0x87a575a1a25151a8 1 8 (164730420639040) box17503_14_gram1569 box17503_14_gram1570
private theorem box17503_14_gram1568_checked : box17503_14_gram1568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1567_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1568_run box17503_14_gram1568_left_eq box17503_14_gram1568_right_eq box17503_14_gram1569_checked box17503_14_gram1570_checked

private def box17503_14_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1567_right.bind (run row17503Orientation.signs 8 0x87a174a17451904187a575a154a14081a25151a8918484a140a1))).map Grid.toRows)
private def box17503_14_gram1573_run0 : Option (Grid 11) := box17503_14_gram1573_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1573_run0_eq : (box17503_14_gram1567_right.bind (run row17503Orientation.signs 8 0x87a174a17451904187a575a154a14081a25151a8918484a140a1)) = box17503_14_gram1573_run0 := by decide +kernel

private def box17503_14_gram1573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1573_run0.bind (run row17503Orientation.signs 5 0x87a174a17451904187a5))).map Grid.toRows)
private def box17503_14_gram1573_run8 : Option (Grid 11) := box17503_14_gram1573_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1573_run8_eq : (box17503_14_gram1573_run0.bind (run row17503Orientation.signs 5 0x87a174a17451904187a5)) = box17503_14_gram1573_run8 := by decide +kernel

private theorem box17503_14_gram1573_run : box17503_14_gram1567_right.bind (run row17503Orientation.signs 13 0x87a174a17451904187a575a154a14081a25151a8918484a140a1) = box17503_14_gram1573_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x87a174a17451904187a575a154a14081a25151a8918484a140a1 box17503_14_gram1573_run0_eq (box17503_14_gram1573_run8_eq)

private def box17503_14_gram1573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1573_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1573_left : Option (Grid 11) := box17503_14_gram1573_leftRows.map Grid.ofRows
private theorem box17503_14_gram1573_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1573_run8 0 0 1 8 (164730420639040) false = box17503_14_gram1573_left := by decide +kernel

private def box17503_14_gram1573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1573_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1573_right : Option (Grid 11) := box17503_14_gram1573_rightRows.map Grid.ofRows
private theorem box17503_14_gram1573_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1573_run8 0 0 1 8 (164730420639040) true = box17503_14_gram1573_right := by decide +kernel

private def box17503_14_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1573_left.bind (run row17503Orientation.signs 8 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a082a075a853a871a851a850a8a0879184918387a184a1a3819381a08140818031))).map Grid.toRows)
private def box17503_14_gram1574_run0 : Option (Grid 11) := box17503_14_gram1574_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1574_run0_eq : (box17503_14_gram1573_left.bind (run row17503Orientation.signs 8 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a082a075a853a871a851a850a8a0879184918387a184a1a3819381a08140818031)) = box17503_14_gram1574_run0 := by decide +kernel

private def box17503_14_gram1574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1574_run0.bind (run row17503Orientation.signs 8 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a082a075a853a871a851a850a8a0879184))).map Grid.toRows)
private def box17503_14_gram1574_run8 : Option (Grid 11) := box17503_14_gram1574_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1574_run8_eq : (box17503_14_gram1574_run0.bind (run row17503Orientation.signs 8 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a082a075a853a871a851a850a8a0879184)) = box17503_14_gram1574_run8 := by decide +kernel

private def box17503_14_gram1574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1574_run8.bind (run row17503Orientation.signs 8 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a0))).map Grid.toRows)
private def box17503_14_gram1574_run16 : Option (Grid 11) := box17503_14_gram1574_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1574_run16_eq : (box17503_14_gram1574_run8.bind (run row17503Orientation.signs 8 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a0)) = box17503_14_gram1574_run16 := by decide +kernel

private def box17503_14_gram1574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1574_run16.bind (run row17503Orientation.signs 8 0x905295a19231a9212130321021a99276a285728591849084))).map Grid.toRows)
private def box17503_14_gram1574_run24 : Option (Grid 11) := box17503_14_gram1574_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1574_run24_eq : (box17503_14_gram1574_run16.bind (run row17503Orientation.signs 8 0x905295a19231a9212130321021a99276a285728591849084)) = box17503_14_gram1574_run24 := by decide +kernel

private def box17503_14_gram1574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1574_run24.bind (run row17503Orientation.signs 4 0x905295a19231a921))).map Grid.toRows)
private def box17503_14_gram1574_run32 : Option (Grid 11) := box17503_14_gram1574_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1574_run32_eq : (box17503_14_gram1574_run24.bind (run row17503Orientation.signs 4 0x905295a19231a921)) = box17503_14_gram1574_run32 := by decide +kernel

private theorem box17503_14_gram1574_run : box17503_14_gram1573_left.bind (run row17503Orientation.signs 36 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a082a075a853a871a851a850a8a0879184918387a184a1a3819381a08140818031) = box17503_14_gram1574_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a082a075a853a871a851a850a8a0879184918387a184a1a3819381a08140818031 box17503_14_gram1574_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a082a075a853a871a851a850a8a0879184 box17503_14_gram1574_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a0 box17503_14_gram1574_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x905295a19231a9212130321021a99276a285728591849084 box17503_14_gram1574_run24_eq (box17503_14_gram1574_run32_eq))))

def box17503_14_gram1574 : Tree 11 := .close 36 0x905295a19231a9212130321021a99276a2857285918490849183954375a1a98197819381438184a082a075a853a871a851a850a8a0879184918387a184a1a3819381a08140818031
private theorem box17503_14_gram1574_checked : box17503_14_gram1574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1573_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1574_run (by decide +kernel)

private def box17503_14_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1573_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a2859084918375a154a193814381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1575_run0 : Option (Grid 11) := box17503_14_gram1575_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1575_run0_eq : (box17503_14_gram1573_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a2859084918375a154a193814381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_14_gram1575_run0 := by decide +kernel

private def box17503_14_gram1575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1575_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a2859084918375a154a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_14_gram1575_run8 : Option (Grid 11) := box17503_14_gram1575_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1575_run8_eq : (box17503_14_gram1575_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a2859084918375a154a193814381408182a053a851a8)) = box17503_14_gram1575_run8 := by decide +kernel

private def box17503_14_gram1575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1575_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a28590849183))).map Grid.toRows)
private def box17503_14_gram1575_run16 : Option (Grid 11) := box17503_14_gram1575_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1575_run16_eq : (box17503_14_gram1575_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a28590849183)) = box17503_14_gram1575_run16 := by decide +kernel

private def box17503_14_gram1575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1575_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381))).map Grid.toRows)
private def box17503_14_gram1575_run24 : Option (Grid 11) := box17503_14_gram1575_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1575_run24_eq : (box17503_14_gram1575_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381)) = box17503_14_gram1575_run24 := by decide +kernel

private def box17503_14_gram1575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1575_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a0))).map Grid.toRows)
private def box17503_14_gram1575_run32 : Option (Grid 11) := box17503_14_gram1575_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1575_run32_eq : (box17503_14_gram1575_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a0)) = box17503_14_gram1575_run32 := by decide +kernel

private def box17503_14_gram1575_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1575_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a92042987296))).map Grid.toRows)
private def box17503_14_gram1575_run40 : Option (Grid 11) := box17503_14_gram1575_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1575_run40_eq : (box17503_14_gram1575_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a49243976242a182a03240a92042987296)) = box17503_14_gram1575_run40 := by decide +kernel

private def box17503_14_gram1575_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1575_run40.bind (run row17503Orientation.signs 7 0x21a7219772969276a28597a491a4))).map Grid.toRows)
private def box17503_14_gram1575_run48 : Option (Grid 11) := box17503_14_gram1575_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1575_run48_eq : (box17503_14_gram1575_run40.bind (run row17503Orientation.signs 7 0x21a7219772969276a28597a491a4)) = box17503_14_gram1575_run48 := by decide +kernel

private theorem box17503_14_gram1575_run : box17503_14_gram1573_right.bind (run row17503Orientation.signs 55 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a2859084918375a154a193814381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_14_gram1575_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a2859084918375a154a193814381408182a053a851a850a89184918384a1a3819381a0818031 box17503_14_gram1575_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a2859084918375a154a193814381408182a053a851a8 box17503_14_gram1575_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a28590849183 box17503_14_gram1575_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381 box17503_14_gram1575_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a0 box17503_14_gram1575_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a28597a491a49243976242a182a03240a92042987296 box17503_14_gram1575_run40_eq (box17503_14_gram1575_run48_eq))))))

def box17503_14_gram1575 : Tree 11 := .close 55 0x21a7219772969276a28597a491a49243976242a182a03240a920429872969276a285928590529781725182a042a021a09276a28592859183954397819381725182a021a0a28582a0a2859084918375a154a193814381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_14_gram1575_checked : box17503_14_gram1575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1573_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1575_run (by decide +kernel)

def box17503_14_gram1573 : Tree 11 := .split 13 0x87a174a17451904187a575a154a14081a25151a8918484a140a1 1 8 (164730420639040) box17503_14_gram1574 box17503_14_gram1575
private theorem box17503_14_gram1573_checked : box17503_14_gram1573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1567_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1573_run box17503_14_gram1573_left_eq box17503_14_gram1573_right_eq box17503_14_gram1574_checked box17503_14_gram1575_checked

def box17503_14_gram1567 : Tree 11 := .split 0 0x0 8 10 (-65054350993799) box17503_14_gram1568 box17503_14_gram1573
private theorem box17503_14_gram1567_checked : box17503_14_gram1567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1566_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1567_run box17503_14_gram1567_left_eq box17503_14_gram1567_right_eq box17503_14_gram1568_checked box17503_14_gram1573_checked

private def box17503_14_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1566_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram1576_run0 : Option (Grid 11) := box17503_14_gram1576_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1576_run0_eq : (box17503_14_gram1566_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram1576_run0 := by decide +kernel

private theorem box17503_14_gram1576_run : box17503_14_gram1566_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_14_gram1576_run0 :=
  box17503_14_gram1576_run0_eq

private def box17503_14_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1576_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1576_left : Option (Grid 11) := box17503_14_gram1576_leftRows.map Grid.ofRows
private theorem box17503_14_gram1576_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1576_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram1576_left := by decide +kernel

private def box17503_14_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1576_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1576_right : Option (Grid 11) := box17503_14_gram1576_rightRows.map Grid.ofRows
private theorem box17503_14_gram1576_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1576_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram1576_right := by decide +kernel

private def box17503_14_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1576_left.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_14_gram1577_run0 : Option (Grid 11) := box17503_14_gram1577_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1577_run0_eq : (box17503_14_gram1576_left.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_14_gram1577_run0 := by decide +kernel

private theorem box17503_14_gram1577_run : box17503_14_gram1576_left.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_14_gram1577_run0 :=
  box17503_14_gram1577_run0_eq

private def box17503_14_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1577_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1577_left : Option (Grid 11) := box17503_14_gram1577_leftRows.map Grid.ofRows
private theorem box17503_14_gram1577_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1577_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1577_left := by decide +kernel

private def box17503_14_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1577_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1577_right : Option (Grid 11) := box17503_14_gram1577_rightRows.map Grid.ofRows
private theorem box17503_14_gram1577_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1577_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1577_right := by decide +kernel

private def box17503_14_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1577_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1578_run0 : Option (Grid 11) := box17503_14_gram1578_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1578_run0_eq : (box17503_14_gram1577_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_14_gram1578_run0 := by decide +kernel

private def box17503_14_gram1578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1578_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a2859084954354a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_14_gram1578_run8 : Option (Grid 11) := box17503_14_gram1578_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1578_run8_eq : (box17503_14_gram1578_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a2859084954354a1a981938143814081903182a053a8)) = box17503_14_gram1578_run8 := by decide +kernel

private def box17503_14_gram1578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1578_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a28590849543))).map Grid.toRows)
private def box17503_14_gram1578_run16 : Option (Grid 11) := box17503_14_gram1578_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1578_run16_eq : (box17503_14_gram1578_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a28590849543)) = box17503_14_gram1578_run16 := by decide +kernel

private def box17503_14_gram1578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1578_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285))).map Grid.toRows)
private def box17503_14_gram1578_run24 : Option (Grid 11) := box17503_14_gram1578_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1578_run24_eq : (box17503_14_gram1578_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285)) = box17503_14_gram1578_run24 := by decide +kernel

private def box17503_14_gram1578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1578_run24.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a150a1a04121a0a980a9404098))).map Grid.toRows)
private def box17503_14_gram1578_run32 : Option (Grid 11) := box17503_14_gram1578_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1578_run32_eq : (box17503_14_gram1578_run24.bind (run row17503Orientation.signs 8 0x90a2a092905292a190a150a1a04121a0a980a9404098)) = box17503_14_gram1578_run32 := by decide +kernel

private def box17503_14_gram1578_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1578_run32.bind (run row17503Orientation.signs 3 0x90a2a0929052))).map Grid.toRows)
private def box17503_14_gram1578_run40 : Option (Grid 11) := box17503_14_gram1578_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1578_run40_eq : (box17503_14_gram1578_run32.bind (run row17503Orientation.signs 3 0x90a2a0929052)) = box17503_14_gram1578_run40 := by decide +kernel

private theorem box17503_14_gram1578_run : box17503_14_gram1577_left.bind (run row17503Orientation.signs 43 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_14_gram1578_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_14_gram1578_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a2859084954354a1a981938143814081903182a053a8 box17503_14_gram1578_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a28590849543 box17503_14_gram1578_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285 box17503_14_gram1578_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2a092905292a190a150a1a04121a0a980a9404098 box17503_14_gram1578_run32_eq (box17503_14_gram1578_run40_eq)))))

def box17503_14_gram1578 : Tree 11 := .close 43 0x90a2a092905292a190a150a1a04121a0a980a9404098a28591a2905292a182a021a0a940a285905282a0a285928582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_14_gram1578_checked : box17503_14_gram1578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1577_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1578_run (by decide +kernel)

private def box17503_14_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1577_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a09381438153a891a851a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1579_run0 : Option (Grid 11) := box17503_14_gram1579_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1579_run0_eq : (box17503_14_gram1577_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a09381438153a891a851a890a4918484a140a1a381a0818031)) = box17503_14_gram1579_run0 := by decide +kernel

private def box17503_14_gram1579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1579_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a09381438153a891a8))).map Grid.toRows)
private def box17503_14_gram1579_run8 : Option (Grid 11) := box17503_14_gram1579_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1579_run8_eq : (box17503_14_gram1579_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a09381438153a891a8)) = box17503_14_gram1579_run8 := by decide +kernel

private def box17503_14_gram1579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1579_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_14_gram1579_run16 : Option (Grid 11) := box17503_14_gram1579_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1579_run16_eq : (box17503_14_gram1579_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_14_gram1579_run16 := by decide +kernel

private theorem box17503_14_gram1579_run : box17503_14_gram1577_right.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a28582a09381438153a891a851a890a4918484a140a1a381a0818031) = box17503_14_gram1579_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a09381438153a891a851a890a4918484a140a1a381a0818031 box17503_14_gram1579_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a09381438153a891a8 box17503_14_gram1579_run8_eq (box17503_14_gram1579_run16_eq))

private def box17503_14_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1579_run16 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1579_left : Option (Grid 11) := box17503_14_gram1579_leftRows.map Grid.ofRows
private theorem box17503_14_gram1579_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1579_run16 0 0 1 10 (120531725100087) false = box17503_14_gram1579_left := by decide +kernel

private def box17503_14_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1579_run16 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1579_right : Option (Grid 11) := box17503_14_gram1579_rightRows.map Grid.ofRows
private theorem box17503_14_gram1579_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1579_run16 0 0 1 10 (120531725100087) true = box17503_14_gram1579_right := by decide +kernel

private def box17503_14_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1579_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a021a0a9404098a285905292a1a98182a021a050a891849084954384a154a140a1a081))).map Grid.toRows)
private def box17503_14_gram1580_run0 : Option (Grid 11) := box17503_14_gram1580_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1580_run0_eq : (box17503_14_gram1579_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a021a0a9404098a285905292a1a98182a021a050a891849084954384a154a140a1a081)) = box17503_14_gram1580_run0 := by decide +kernel

private def box17503_14_gram1580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1580_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a021a0a9404098a285905292a1a98182a021a0))).map Grid.toRows)
private def box17503_14_gram1580_run8 : Option (Grid 11) := box17503_14_gram1580_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1580_run8_eq : (box17503_14_gram1580_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a021a0a9404098a285905292a1a98182a021a0)) = box17503_14_gram1580_run8 := by decide +kernel

private def box17503_14_gram1580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1580_run8.bind (run row17503Orientation.signs 7 0x905292a190a150a1a04191a021a0))).map Grid.toRows)
private def box17503_14_gram1580_run16 : Option (Grid 11) := box17503_14_gram1580_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1580_run16_eq : (box17503_14_gram1580_run8.bind (run row17503Orientation.signs 7 0x905292a190a150a1a04191a021a0)) = box17503_14_gram1580_run16 := by decide +kernel

private theorem box17503_14_gram1580_run : box17503_14_gram1579_left.bind (run row17503Orientation.signs 23 0x905292a190a150a1a04191a021a0a9404098a285905292a1a98182a021a050a891849084954384a154a140a1a081) = box17503_14_gram1580_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292a190a150a1a04191a021a0a9404098a285905292a1a98182a021a050a891849084954384a154a140a1a081 box17503_14_gram1580_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a190a150a1a04191a021a0a9404098a285905292a1a98182a021a0 box17503_14_gram1580_run8_eq (box17503_14_gram1580_run16_eq))

def box17503_14_gram1580 : Tree 11 := .close 23 0x905292a190a150a1a04191a021a0a9404098a285905292a1a98182a021a050a891849084954384a154a140a1a081
private theorem box17503_14_gram1580_checked : box17503_14_gram1580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1579_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1580_run (by decide +kernel)

private def box17503_14_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1579_right.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098905292a121a050a891849084a943954384a154a140a1a981a381a081))).map Grid.toRows)
private def box17503_14_gram1581_run0 : Option (Grid 11) := box17503_14_gram1581_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1581_run0_eq : (box17503_14_gram1579_right.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098905292a121a050a891849084a943954384a154a140a1a981a381a081)) = box17503_14_gram1581_run0 := by decide +kernel

private def box17503_14_gram1581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1581_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098905292a121a050a891849084))).map Grid.toRows)
private def box17503_14_gram1581_run8 : Option (Grid 11) := box17503_14_gram1581_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1581_run8_eq : (box17503_14_gram1581_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098905292a121a050a891849084)) = box17503_14_gram1581_run8 := by decide +kernel

private def box17503_14_gram1581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1581_run8.bind (run row17503Orientation.signs 5 0x908490a240a1a0418490))).map Grid.toRows)
private def box17503_14_gram1581_run16 : Option (Grid 11) := box17503_14_gram1581_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1581_run16_eq : (box17503_14_gram1581_run8.bind (run row17503Orientation.signs 5 0x908490a240a1a0418490)) = box17503_14_gram1581_run16 := by decide +kernel

private theorem box17503_14_gram1581_run : box17503_14_gram1579_right.bind (run row17503Orientation.signs 21 0x908490a240a1a0418490a9404098905292a121a050a891849084a943954384a154a140a1a981a381a081) = box17503_14_gram1581_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x908490a240a1a0418490a9404098905292a121a050a891849084a943954384a154a140a1a981a381a081 box17503_14_gram1581_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x908490a240a1a0418490a9404098905292a121a050a891849084 box17503_14_gram1581_run8_eq (box17503_14_gram1581_run16_eq))

def box17503_14_gram1581 : Tree 11 := .close 21 0x908490a240a1a0418490a9404098905292a121a050a891849084a943954384a154a140a1a981a381a081
private theorem box17503_14_gram1581_checked : box17503_14_gram1581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1579_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1581_run (by decide +kernel)

def box17503_14_gram1579 : Tree 11 := .split 18 0xa28582a0a28582a0a28582a09381438153a891a851a890a4918484a140a1a381a0818031 1 10 (120531725100087) box17503_14_gram1580 box17503_14_gram1581
private theorem box17503_14_gram1579_checked : box17503_14_gram1579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1577_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1579_run box17503_14_gram1579_left_eq box17503_14_gram1579_right_eq box17503_14_gram1580_checked box17503_14_gram1581_checked

def box17503_14_gram1577 : Tree 11 := .split 3 0xa25191a851a8 1 8 (164730420639040) box17503_14_gram1578 box17503_14_gram1579
private theorem box17503_14_gram1577_checked : box17503_14_gram1577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1576_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1577_run box17503_14_gram1577_left_eq box17503_14_gram1577_right_eq box17503_14_gram1578_checked box17503_14_gram1579_checked

private def box17503_14_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1576_right.bind (run row17503Orientation.signs 3 0x54a1a25151a8))).map Grid.toRows)
private def box17503_14_gram1582_run0 : Option (Grid 11) := box17503_14_gram1582_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1582_run0_eq : (box17503_14_gram1576_right.bind (run row17503Orientation.signs 3 0x54a1a25151a8)) = box17503_14_gram1582_run0 := by decide +kernel

private theorem box17503_14_gram1582_run : box17503_14_gram1576_right.bind (run row17503Orientation.signs 3 0x54a1a25151a8) = box17503_14_gram1582_run0 :=
  box17503_14_gram1582_run0_eq

private def box17503_14_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1582_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1582_left : Option (Grid 11) := box17503_14_gram1582_leftRows.map Grid.ofRows
private theorem box17503_14_gram1582_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1582_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1582_left := by decide +kernel

private def box17503_14_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1582_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1582_right : Option (Grid 11) := box17503_14_gram1582_rightRows.map Grid.ofRows
private theorem box17503_14_gram1582_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1582_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1582_right := by decide +kernel

private def box17503_14_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1582_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a154a17451903182a075a853a851a850a8918487a384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1583_run0 : Option (Grid 11) := box17503_14_gram1583_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1583_run0_eq : (box17503_14_gram1582_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a154a17451903182a075a853a851a850a8918487a384a140a1a3819381a0818031)) = box17503_14_gram1583_run0 := by decide +kernel

private def box17503_14_gram1583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1583_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a154a17451903182a075a853a851a850a8))).map Grid.toRows)
private def box17503_14_gram1583_run8 : Option (Grid 11) := box17503_14_gram1583_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1583_run8_eq : (box17503_14_gram1583_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a154a17451903182a075a853a851a850a8)) = box17503_14_gram1583_run8 := by decide +kernel

private def box17503_14_gram1583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1583_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a1))).map Grid.toRows)
private def box17503_14_gram1583_run16 : Option (Grid 11) := box17503_14_gram1583_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1583_run16_eq : (box17503_14_gram1583_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a1)) = box17503_14_gram1583_run16 := by decide +kernel

private def box17503_14_gram1583_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1583_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a28591849183))).map Grid.toRows)
private def box17503_14_gram1583_run24 : Option (Grid 11) := box17503_14_gram1583_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1583_run24_eq : (box17503_14_gram1583_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a28591849183)) = box17503_14_gram1583_run24 := by decide +kernel

private def box17503_14_gram1583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1583_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a285928590849543))).map Grid.toRows)
private def box17503_14_gram1583_run32 : Option (Grid 11) := box17503_14_gram1583_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1583_run32_eq : (box17503_14_gram1583_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a285928590849543)) = box17503_14_gram1583_run32 := by decide +kernel

private def box17503_14_gram1583_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1583_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981))).map Grid.toRows)
private def box17503_14_gram1583_run40 : Option (Grid 11) := box17503_14_gram1583_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1583_run40_eq : (box17503_14_gram1583_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981)) = box17503_14_gram1583_run40 := by decide +kernel

private def box17503_14_gram1583_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1583_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980))).map Grid.toRows)
private def box17503_14_gram1583_run48 : Option (Grid 11) := box17503_14_gram1583_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1583_run48_eq : (box17503_14_gram1583_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1725182a021a0a980)) = box17503_14_gram1583_run48 := by decide +kernel

private def box17503_14_gram1583_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1583_run48.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_14_gram1583_run56 : Option (Grid 11) := box17503_14_gram1583_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1583_run56_eq : (box17503_14_gram1583_run48.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_14_gram1583_run56 := by decide +kernel

private theorem box17503_14_gram1583_run : box17503_14_gram1582_left.bind (run row17503Orientation.signs 61 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a154a17451903182a075a853a851a850a8918487a384a140a1a3819381a0818031) = box17503_14_gram1583_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a154a17451903182a075a853a851a850a8918487a384a140a1a3819381a0818031 box17503_14_gram1583_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a154a17451903182a075a853a851a850a8 box17503_14_gram1583_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a1 box17503_14_gram1583_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a28591849183 box17503_14_gram1583_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a285928590849543 box17503_14_gram1583_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981 box17503_14_gram1583_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a28597a491a4976292a1725182a021a0a980 box17503_14_gram1583_run48_eq (box17503_14_gram1583_run56_eq)))))))

def box17503_14_gram1583 : Tree 11 := .close 61 0x21a7219772969276a28597a491a4976292a1725182a021a0a980a9407296a2859285918497629052a981725182a021a07296a28592859084954393814381408184a082a0a285918491839381408184a082a0a285918375a174a154a17451903182a075a853a851a850a8918487a384a140a1a3819381a0818031
private theorem box17503_14_gram1583_checked : box17503_14_gram1583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1582_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1583_run (by decide +kernel)

private def box17503_14_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1582_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285938182a0a285918393814381904182a053a851a89184918384a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1584_run0 : Option (Grid 11) := box17503_14_gram1584_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1584_run0_eq : (box17503_14_gram1582_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285938182a0a285918393814381904182a053a851a89184918384a140a1a381a0818031)) = box17503_14_gram1584_run0 := by decide +kernel

private def box17503_14_gram1584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1584_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285938182a0a285918393814381904182a053a8))).map Grid.toRows)
private def box17503_14_gram1584_run8 : Option (Grid 11) := box17503_14_gram1584_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1584_run8_eq : (box17503_14_gram1584_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285938182a0a285918393814381904182a053a8)) = box17503_14_gram1584_run8 := by decide +kernel

private def box17503_14_gram1584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1584_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859381))).map Grid.toRows)
private def box17503_14_gram1584_run16 : Option (Grid 11) := box17503_14_gram1584_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1584_run16_eq : (box17503_14_gram1584_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859381)) = box17503_14_gram1584_run16 := by decide +kernel

private theorem box17503_14_gram1584_run : box17503_14_gram1582_right.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a285938182a0a285918393814381904182a053a851a89184918384a140a1a381a0818031) = box17503_14_gram1584_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a285938182a0a285918393814381904182a053a851a89184918384a140a1a381a0818031 box17503_14_gram1584_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a285938182a0a285918393814381904182a053a8 box17503_14_gram1584_run8_eq (box17503_14_gram1584_run16_eq))

private def box17503_14_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1584_run16 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1584_left : Option (Grid 11) := box17503_14_gram1584_leftRows.map Grid.ofRows
private theorem box17503_14_gram1584_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1584_run16 0 0 1 10 (120531725100087) false = box17503_14_gram1584_left := by decide +kernel

private def box17503_14_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1584_run16 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1584_right : Option (Grid 11) := box17503_14_gram1584_rightRows.map Grid.ofRows
private theorem box17503_14_gram1584_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1584_run16 0 0 1 10 (120531725100087) true = box17503_14_gram1584_right := by decide +kernel

private def box17503_14_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1584_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a980a940905275a192a1a98121a051a850a8a28591849084954384a154a140a1a08182a0))).map Grid.toRows)
private def box17503_14_gram1585_run0 : Option (Grid 11) := box17503_14_gram1585_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1585_run0_eq : (box17503_14_gram1584_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a980a940905275a192a1a98121a051a850a8a28591849084954384a154a140a1a08182a0)) = box17503_14_gram1585_run0 := by decide +kernel

private def box17503_14_gram1585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1585_run0.bind (run row17503Orientation.signs 8 0x927697a192a17251a980a940905275a192a1a98121a051a850a8a285))).map Grid.toRows)
private def box17503_14_gram1585_run8 : Option (Grid 11) := box17503_14_gram1585_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1585_run8_eq : (box17503_14_gram1585_run0.bind (run row17503Orientation.signs 8 0x927697a192a17251a980a940905275a192a1a98121a051a850a8a285)) = box17503_14_gram1585_run8 := by decide +kernel

private def box17503_14_gram1585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1585_run8.bind (run row17503Orientation.signs 6 0x927697a192a17251a980a940))).map Grid.toRows)
private def box17503_14_gram1585_run16 : Option (Grid 11) := box17503_14_gram1585_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1585_run16_eq : (box17503_14_gram1585_run8.bind (run row17503Orientation.signs 6 0x927697a192a17251a980a940)) = box17503_14_gram1585_run16 := by decide +kernel

private theorem box17503_14_gram1585_run : box17503_14_gram1584_left.bind (run row17503Orientation.signs 22 0x927697a192a17251a980a940905275a192a1a98121a051a850a8a28591849084954384a154a140a1a08182a0) = box17503_14_gram1585_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x927697a192a17251a980a940905275a192a1a98121a051a850a8a28591849084954384a154a140a1a08182a0 box17503_14_gram1585_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x927697a192a17251a980a940905275a192a1a98121a051a850a8a285 box17503_14_gram1585_run8_eq (box17503_14_gram1585_run16_eq))

def box17503_14_gram1585 : Tree 11 := .close 22 0x927697a192a17251a980a940905275a192a1a98121a051a850a8a28591849084954384a154a140a1a08182a0
private theorem box17503_14_gram1585_checked : box17503_14_gram1585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1584_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1585_run (by decide +kernel)

private def box17503_14_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1584_right.bind (run row17503Orientation.signs 8 0x809490a292a140a1a041a9404098a285905292a1a98182a021a091a850a8a28591849084954384a154a140a1a08182a0))).map Grid.toRows)
private def box17503_14_gram1586_run0 : Option (Grid 11) := box17503_14_gram1586_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1586_run0_eq : (box17503_14_gram1584_right.bind (run row17503Orientation.signs 8 0x809490a292a140a1a041a9404098a285905292a1a98182a021a091a850a8a28591849084954384a154a140a1a08182a0)) = box17503_14_gram1586_run0 := by decide +kernel

private def box17503_14_gram1586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1586_run0.bind (run row17503Orientation.signs 8 0x809490a292a140a1a041a9404098a285905292a1a98182a021a091a850a8a285))).map Grid.toRows)
private def box17503_14_gram1586_run8 : Option (Grid 11) := box17503_14_gram1586_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1586_run8_eq : (box17503_14_gram1586_run0.bind (run row17503Orientation.signs 8 0x809490a292a140a1a041a9404098a285905292a1a98182a021a091a850a8a285)) = box17503_14_gram1586_run8 := by decide +kernel

private def box17503_14_gram1586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1586_run8.bind (run row17503Orientation.signs 8 0x809490a292a140a1a041a9404098a285))).map Grid.toRows)
private def box17503_14_gram1586_run16 : Option (Grid 11) := box17503_14_gram1586_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1586_run16_eq : (box17503_14_gram1586_run8.bind (run row17503Orientation.signs 8 0x809490a292a140a1a041a9404098a285)) = box17503_14_gram1586_run16 := by decide +kernel

private theorem box17503_14_gram1586_run : box17503_14_gram1584_right.bind (run row17503Orientation.signs 24 0x809490a292a140a1a041a9404098a285905292a1a98182a021a091a850a8a28591849084954384a154a140a1a08182a0) = box17503_14_gram1586_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a292a140a1a041a9404098a285905292a1a98182a021a091a850a8a28591849084954384a154a140a1a08182a0 box17503_14_gram1586_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a292a140a1a041a9404098a285905292a1a98182a021a091a850a8a285 box17503_14_gram1586_run8_eq (box17503_14_gram1586_run16_eq))

def box17503_14_gram1586 : Tree 11 := .close 24 0x809490a292a140a1a041a9404098a285905292a1a98182a021a091a850a8a28591849084954384a154a140a1a08182a0
private theorem box17503_14_gram1586_checked : box17503_14_gram1586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1584_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1586_run (by decide +kernel)

def box17503_14_gram1584 : Tree 11 := .split 22 0xa28582a0a28582a0a285938182a0a285918393814381904182a053a851a89184918384a140a1a381a0818031 1 10 (120531725100087) box17503_14_gram1585 box17503_14_gram1586
private theorem box17503_14_gram1584_checked : box17503_14_gram1584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1582_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1584_run box17503_14_gram1584_left_eq box17503_14_gram1584_right_eq box17503_14_gram1585_checked box17503_14_gram1586_checked

def box17503_14_gram1582 : Tree 11 := .split 3 0x54a1a25151a8 1 8 (164730420639040) box17503_14_gram1583 box17503_14_gram1584
private theorem box17503_14_gram1582_checked : box17503_14_gram1582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1576_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1582_run box17503_14_gram1582_left_eq box17503_14_gram1582_right_eq box17503_14_gram1583_checked box17503_14_gram1584_checked

def box17503_14_gram1576 : Tree 11 := .split 1 0x51a4 8 10 (-65054350993799) box17503_14_gram1577 box17503_14_gram1582
private theorem box17503_14_gram1576_checked : box17503_14_gram1576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1566_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1576_run box17503_14_gram1576_left_eq box17503_14_gram1576_right_eq box17503_14_gram1577_checked box17503_14_gram1582_checked

def box17503_14_gram1566 : Tree 11 := .split 0 0x0 1 10 (114367572421611) box17503_14_gram1567 box17503_14_gram1576
theorem box17503_14_gram1566_checked : box17503_14_gram1566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1565_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1566_run box17503_14_gram1566_left_eq box17503_14_gram1566_right_eq box17503_14_gram1567_checked box17503_14_gram1576_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
