module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram511_run : box17503_4_gram469_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram469_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram469_right

private def box17503_4_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram469_right 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram511_left : Option (Grid 11) := box17503_4_gram511_leftRows.map Grid.ofRows
private theorem box17503_4_gram511_left_eq : splitChild? row17503Orientation.signs box17503_4_gram469_right 0 0 1 10 (119471492268051) false = box17503_4_gram511_left := by decide +kernel

private def box17503_4_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram469_right 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram511_right : Option (Grid 11) := box17503_4_gram511_rightRows.map Grid.ofRows
private theorem box17503_4_gram511_right_eq : splitChild? row17503Orientation.signs box17503_4_gram469_right 0 0 1 10 (119471492268051) true = box17503_4_gram511_right := by decide +kernel

private def box17503_4_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram511_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_4_gram512_run0 : Option (Grid 11) := box17503_4_gram512_run0Rows.map Grid.ofRows
private theorem box17503_4_gram512_run0_eq : (box17503_4_gram511_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_4_gram512_run0 := by decide +kernel

private theorem box17503_4_gram512_run : box17503_4_gram511_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_4_gram512_run0 :=
  box17503_4_gram512_run0_eq

private def box17503_4_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram512_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram512_left : Option (Grid 11) := box17503_4_gram512_leftRows.map Grid.ofRows
private theorem box17503_4_gram512_left_eq : splitChild? row17503Orientation.signs box17503_4_gram512_run0 0 0 1 8 (121934801418028) false = box17503_4_gram512_left := by decide +kernel

private def box17503_4_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram512_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram512_right : Option (Grid 11) := box17503_4_gram512_rightRows.map Grid.ofRows
private theorem box17503_4_gram512_right_eq : splitChild? row17503Orientation.signs box17503_4_gram512_run0 0 0 1 8 (121934801418028) true = box17503_4_gram512_right := by decide +kernel

private def box17503_4_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram512_left.bind (run row17503Orientation.signs 8 0x408184a0408184a0a081a08384a1a38187318031))).map Grid.toRows)
private def box17503_4_gram513_run0 : Option (Grid 11) := box17503_4_gram513_run0Rows.map Grid.ofRows
private theorem box17503_4_gram513_run0_eq : (box17503_4_gram512_left.bind (run row17503Orientation.signs 8 0x408184a0408184a0a081a08384a1a38187318031)) = box17503_4_gram513_run0 := by decide +kernel

private def box17503_4_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram513_run0.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_4_gram513_run8 : Option (Grid 11) := box17503_4_gram513_run8Rows.map Grid.ofRows
private theorem box17503_4_gram513_run8_eq : (box17503_4_gram513_run0.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_4_gram513_run8 := by decide +kernel

private theorem box17503_4_gram513_run : box17503_4_gram512_left.bind (run row17503Orientation.signs 10 0x408184a0408184a0a081a08384a1a38187318031) = box17503_4_gram513_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x408184a0408184a0a081a08384a1a38187318031 box17503_4_gram513_run0_eq (box17503_4_gram513_run8_eq)

private def box17503_4_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram513_run8 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram513_left : Option (Grid 11) := box17503_4_gram513_leftRows.map Grid.ofRows
private theorem box17503_4_gram513_left_eq : splitChild? row17503Orientation.signs box17503_4_gram513_run8 0 0 8 10 (-106655564436006) false = box17503_4_gram513_left := by decide +kernel

private def box17503_4_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram513_run8 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram513_right : Option (Grid 11) := box17503_4_gram513_rightRows.map Grid.ofRows
private theorem box17503_4_gram513_right_eq : splitChild? row17503Orientation.signs box17503_4_gram513_run8 0 0 8 10 (-106655564436006) true = box17503_4_gram513_right := by decide +kernel

private def box17503_4_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram513_left.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a98197818271725184a0215075a850a85187a0879184718350a287a175a14081a25184a075a851a870a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_4_gram514_run0 : Option (Grid 11) := box17503_4_gram514_run0Rows.map Grid.ofRows
private theorem box17503_4_gram514_run0_eq : (box17503_4_gram513_left.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a98197818271725184a0215075a850a85187a0879184718350a287a175a14081a25184a075a851a870a887a3a381a081408184a0)) = box17503_4_gram514_run0 := by decide +kernel

private def box17503_4_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram514_run0.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a98197818271725184a0215075a850a85187a0879184718350a287a175a14081a25184a0))).map Grid.toRows)
private def box17503_4_gram514_run8 : Option (Grid 11) := box17503_4_gram514_run8Rows.map Grid.ofRows
private theorem box17503_4_gram514_run8_eq : (box17503_4_gram514_run0.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a98197818271725184a0215075a850a85187a0879184718350a287a175a14081a25184a0)) = box17503_4_gram514_run8 := by decide +kernel

private def box17503_4_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram514_run8.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a98197818271725184a0215075a850a85187a087))).map Grid.toRows)
private def box17503_4_gram514_run16 : Option (Grid 11) := box17503_4_gram514_run16Rows.map Grid.ofRows
private theorem box17503_4_gram514_run16_eq : (box17503_4_gram514_run8.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a98197818271725184a0215075a850a85187a087)) = box17503_4_gram514_run16 := by decide +kernel

private def box17503_4_gram514_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram514_run16.bind (run row17503Orientation.signs 7 0x312021a99276a2859184a9819781))).map Grid.toRows)
private def box17503_4_gram514_run24 : Option (Grid 11) := box17503_4_gram514_run24Rows.map Grid.ofRows
private theorem box17503_4_gram514_run24_eq : (box17503_4_gram514_run16.bind (run row17503Orientation.signs 7 0x312021a99276a2859184a9819781)) = box17503_4_gram514_run24 := by decide +kernel

private theorem box17503_4_gram514_run : box17503_4_gram513_left.bind (run row17503Orientation.signs 31 0x312021a99276a2859184a98197818271725184a0215075a850a85187a0879184718350a287a175a14081a25184a075a851a870a887a3a381a081408184a0) = box17503_4_gram514_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312021a99276a2859184a98197818271725184a0215075a850a85187a0879184718350a287a175a14081a25184a075a851a870a887a3a381a081408184a0 box17503_4_gram514_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312021a99276a2859184a98197818271725184a0215075a850a85187a0879184718350a287a175a14081a25184a0 box17503_4_gram514_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a99276a2859184a98197818271725184a0215075a850a85187a087 box17503_4_gram514_run16_eq (box17503_4_gram514_run24_eq)))

def box17503_4_gram514 : Tree 11 := .close 31 0x312021a99276a2859184a98197818271725184a0215075a850a85187a0879184718350a287a175a14081a25184a075a851a870a887a3a381a081408184a0
private theorem box17503_4_gram514_checked : box17503_4_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram513_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram514_run (by decide +kernel)

private def box17503_4_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram513_right.bind (run row17503Orientation.signs 8 0x9276728592a1978182a0215050a85187a087a285918450a287a175a182a1a981a25184a075a851a870a8918487a3a081408184a0))).map Grid.toRows)
private def box17503_4_gram515_run0 : Option (Grid 11) := box17503_4_gram515_run0Rows.map Grid.ofRows
private theorem box17503_4_gram515_run0_eq : (box17503_4_gram513_right.bind (run row17503Orientation.signs 8 0x9276728592a1978182a0215050a85187a087a285918450a287a175a182a1a981a25184a075a851a870a8918487a3a081408184a0)) = box17503_4_gram515_run0 := by decide +kernel

private def box17503_4_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram515_run0.bind (run row17503Orientation.signs 8 0x9276728592a1978182a0215050a85187a087a285918450a287a175a182a1a981a25184a0))).map Grid.toRows)
private def box17503_4_gram515_run8 : Option (Grid 11) := box17503_4_gram515_run8Rows.map Grid.ofRows
private theorem box17503_4_gram515_run8_eq : (box17503_4_gram515_run0.bind (run row17503Orientation.signs 8 0x9276728592a1978182a0215050a85187a087a285918450a287a175a182a1a981a25184a0)) = box17503_4_gram515_run8 := by decide +kernel

private def box17503_4_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram515_run8.bind (run row17503Orientation.signs 8 0x9276728592a1978182a0215050a85187a087a285))).map Grid.toRows)
private def box17503_4_gram515_run16 : Option (Grid 11) := box17503_4_gram515_run16Rows.map Grid.ofRows
private theorem box17503_4_gram515_run16_eq : (box17503_4_gram515_run8.bind (run row17503Orientation.signs 8 0x9276728592a1978182a0215050a85187a087a285)) = box17503_4_gram515_run16 := by decide +kernel

private def box17503_4_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram515_run16.bind (run row17503Orientation.signs 2 0x92767285))).map Grid.toRows)
private def box17503_4_gram515_run24 : Option (Grid 11) := box17503_4_gram515_run24Rows.map Grid.ofRows
private theorem box17503_4_gram515_run24_eq : (box17503_4_gram515_run16.bind (run row17503Orientation.signs 2 0x92767285)) = box17503_4_gram515_run24 := by decide +kernel

private theorem box17503_4_gram515_run : box17503_4_gram513_right.bind (run row17503Orientation.signs 26 0x9276728592a1978182a0215050a85187a087a285918450a287a175a182a1a981a25184a075a851a870a8918487a3a081408184a0) = box17503_4_gram515_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9276728592a1978182a0215050a85187a087a285918450a287a175a182a1a981a25184a075a851a870a8918487a3a081408184a0 box17503_4_gram515_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9276728592a1978182a0215050a85187a087a285918450a287a175a182a1a981a25184a0 box17503_4_gram515_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9276728592a1978182a0215050a85187a087a285 box17503_4_gram515_run16_eq (box17503_4_gram515_run24_eq)))

def box17503_4_gram515 : Tree 11 := .close 26 0x9276728592a1978182a0215050a85187a087a285918450a287a175a182a1a981a25184a075a851a870a8918487a3a081408184a0
private theorem box17503_4_gram515_checked : box17503_4_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram513_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram515_run (by decide +kernel)

def box17503_4_gram513 : Tree 11 := .split 10 0x408184a0408184a0a081a08384a1a38187318031 8 10 (-106655564436006) box17503_4_gram514 box17503_4_gram515
private theorem box17503_4_gram513_checked : box17503_4_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram512_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram513_run box17503_4_gram513_left_eq box17503_4_gram513_right_eq box17503_4_gram514_checked box17503_4_gram515_checked

private def box17503_4_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram512_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_4_gram516_run0 : Option (Grid 11) := box17503_4_gram516_run0Rows.map Grid.ofRows
private theorem box17503_4_gram516_run0_eq : (box17503_4_gram512_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_4_gram516_run0 := by decide +kernel

private theorem box17503_4_gram516_run : box17503_4_gram512_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_4_gram516_run0 :=
  box17503_4_gram516_run0_eq

private def box17503_4_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram516_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram516_left : Option (Grid 11) := box17503_4_gram516_leftRows.map Grid.ofRows
private theorem box17503_4_gram516_left_eq : splitChild? row17503Orientation.signs box17503_4_gram516_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram516_left := by decide +kernel

private def box17503_4_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram516_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram516_right : Option (Grid 11) := box17503_4_gram516_rightRows.map Grid.ofRows
private theorem box17503_4_gram516_right_eq : splitChild? row17503Orientation.signs box17503_4_gram516_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram516_right := by decide +kernel

private def box17503_4_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram516_left.bind (run row17503Orientation.signs 8 0x745187a575a154a151a8518375a853a8a381))).map Grid.toRows)
private def box17503_4_gram517_run0 : Option (Grid 11) := box17503_4_gram517_run0Rows.map Grid.ofRows
private theorem box17503_4_gram517_run0_eq : (box17503_4_gram516_left.bind (run row17503Orientation.signs 8 0x745187a575a154a151a8518375a853a8a381)) = box17503_4_gram517_run0 := by decide +kernel

private def box17503_4_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram517_run0.bind (run row17503Orientation.signs 1 0x7451))).map Grid.toRows)
private def box17503_4_gram517_run8 : Option (Grid 11) := box17503_4_gram517_run8Rows.map Grid.ofRows
private theorem box17503_4_gram517_run8_eq : (box17503_4_gram517_run0.bind (run row17503Orientation.signs 1 0x7451)) = box17503_4_gram517_run8 := by decide +kernel

private theorem box17503_4_gram517_run : box17503_4_gram516_left.bind (run row17503Orientation.signs 9 0x745187a575a154a151a8518375a853a8a381) = box17503_4_gram517_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x745187a575a154a151a8518375a853a8a381 box17503_4_gram517_run0_eq (box17503_4_gram517_run8_eq)

private def box17503_4_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram517_run8 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram517_left : Option (Grid 11) := box17503_4_gram517_leftRows.map Grid.ofRows
private theorem box17503_4_gram517_left_eq : splitChild? row17503Orientation.signs box17503_4_gram517_run8 0 0 1 10 (106655564436005) false = box17503_4_gram517_left := by decide +kernel

private def box17503_4_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram517_run8 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram517_right : Option (Grid 11) := box17503_4_gram517_rightRows.map Grid.ofRows
private theorem box17503_4_gram517_right_eq : splitChild? row17503Orientation.signs box17503_4_gram517_run8 0 0 1 10 (106655564436005) true = box17503_4_gram517_right := by decide +kernel

private def box17503_4_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram517_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a1978182a051a882a571a4918487a184a174a1a081a251))).map Grid.toRows)
private def box17503_4_gram518_run0 : Option (Grid 11) := box17503_4_gram518_run0Rows.map Grid.ofRows
private theorem box17503_4_gram518_run0_eq : (box17503_4_gram517_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a1978182a051a882a571a4918487a184a174a1a081a251)) = box17503_4_gram518_run0 := by decide +kernel

private def box17503_4_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram518_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a1978182a051a8))).map Grid.toRows)
private def box17503_4_gram518_run8 : Option (Grid 11) := box17503_4_gram518_run8Rows.map Grid.ofRows
private theorem box17503_4_gram518_run8_eq : (box17503_4_gram518_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a1978182a051a8)) = box17503_4_gram518_run8 := by decide +kernel

private def box17503_4_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram518_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_4_gram518_run16 : Option (Grid 11) := box17503_4_gram518_run16Rows.map Grid.ofRows
private theorem box17503_4_gram518_run16_eq : (box17503_4_gram518_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_4_gram518_run16 := by decide +kernel

private theorem box17503_4_gram518_run : box17503_4_gram517_left.bind (run row17503Orientation.signs 18 0xa21021a99276a2857285a97475a1978182a051a882a571a4918487a184a174a1a081a251) = box17503_4_gram518_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a2857285a97475a1978182a051a882a571a4918487a184a174a1a081a251 box17503_4_gram518_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a2857285a97475a1978182a051a8 box17503_4_gram518_run8_eq (box17503_4_gram518_run16_eq))

def box17503_4_gram518 : Tree 11 := .close 18 0xa21021a99276a2857285a97475a1978182a051a882a571a4918487a184a174a1a081a251
private theorem box17503_4_gram518_checked : box17503_4_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram517_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram518_run (by decide +kernel)

private def box17503_4_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram517_right.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1904182a042a021a0a28597a474a182a082a571a4918484a174a140a1a081a251))).map Grid.toRows)
private def box17503_4_gram519_run0 : Option (Grid 11) := box17503_4_gram519_run0Rows.map Grid.ofRows
private theorem box17503_4_gram519_run0_eq : (box17503_4_gram517_right.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1904182a042a021a0a28597a474a182a082a571a4918484a174a140a1a081a251)) = box17503_4_gram519_run0 := by decide +kernel

private def box17503_4_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram519_run0.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1904182a042a021a0a28597a474a182a0))).map Grid.toRows)
private def box17503_4_gram519_run8 : Option (Grid 11) := box17503_4_gram519_run8Rows.map Grid.ofRows
private theorem box17503_4_gram519_run8_eq : (box17503_4_gram519_run0.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1904182a042a021a0a28597a474a182a0)) = box17503_4_gram519_run8 := by decide +kernel

private def box17503_4_gram519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram519_run8.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1))).map Grid.toRows)
private def box17503_4_gram519_run16 : Option (Grid 11) := box17503_4_gram519_run16Rows.map Grid.ofRows
private theorem box17503_4_gram519_run16_eq : (box17503_4_gram519_run8.bind (run row17503Orientation.signs 8 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1)) = box17503_4_gram519_run16 := by decide +kernel

private def box17503_4_gram519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram519_run16.bind (run row17503Orientation.signs 6 0x809490a29052a94292a142a1))).map Grid.toRows)
private def box17503_4_gram519_run24 : Option (Grid 11) := box17503_4_gram519_run24Rows.map Grid.ofRows
private theorem box17503_4_gram519_run24_eq : (box17503_4_gram519_run16.bind (run row17503Orientation.signs 6 0x809490a29052a94292a142a1)) = box17503_4_gram519_run24 := by decide +kernel

private theorem box17503_4_gram519_run : box17503_4_gram517_right.bind (run row17503Orientation.signs 30 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1904182a042a021a0a28597a474a182a082a571a4918484a174a140a1a081a251) = box17503_4_gram519_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1904182a042a021a0a28597a474a182a082a571a4918484a174a140a1a081a251 box17503_4_gram519_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1904182a042a021a0a28597a474a182a0 box17503_4_gram519_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1 box17503_4_gram519_run16_eq (box17503_4_gram519_run24_eq)))

def box17503_4_gram519 : Tree 11 := .close 30 0x809490a29052a94292a142a121a0a98050a842989276a285a08272a1904182a042a021a0a28597a474a182a082a571a4918484a174a140a1a081a251
private theorem box17503_4_gram519_checked : box17503_4_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram517_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram519_run (by decide +kernel)

def box17503_4_gram517 : Tree 11 := .split 9 0x745187a575a154a151a8518375a853a8a381 1 10 (106655564436005) box17503_4_gram518 box17503_4_gram519
private theorem box17503_4_gram517_checked : box17503_4_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram516_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram517_run box17503_4_gram517_left_eq box17503_4_gram517_right_eq box17503_4_gram518_checked box17503_4_gram519_checked

private def box17503_4_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram516_right.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a17451904184a082a087a582a575a154a14081a25151a8518375a853a884a1a081))).map Grid.toRows)
private def box17503_4_gram520_run0 : Option (Grid 11) := box17503_4_gram520_run0Rows.map Grid.ofRows
private theorem box17503_4_gram520_run0_eq : (box17503_4_gram516_right.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a17451904184a082a087a582a575a154a14081a25151a8518375a853a884a1a081)) = box17503_4_gram520_run0 := by decide +kernel

private def box17503_4_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram520_run0.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a17451904184a082a087a582a575a154a1))).map Grid.toRows)
private def box17503_4_gram520_run8 : Option (Grid 11) := box17503_4_gram520_run8Rows.map Grid.ofRows
private theorem box17503_4_gram520_run8_eq : (box17503_4_gram520_run0.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a17451904184a082a087a582a575a154a1)) = box17503_4_gram520_run8 := by decide +kernel

private def box17503_4_gram520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram520_run8.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a1))).map Grid.toRows)
private def box17503_4_gram520_run16 : Option (Grid 11) := box17503_4_gram520_run16Rows.map Grid.ofRows
private theorem box17503_4_gram520_run16_eq : (box17503_4_gram520_run8.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a1)) = box17503_4_gram520_run16 := by decide +kernel

private def box17503_4_gram520_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram520_run16.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a0))).map Grid.toRows)
private def box17503_4_gram520_run24 : Option (Grid 11) := box17503_4_gram520_run24Rows.map Grid.ofRows
private theorem box17503_4_gram520_run24_eq : (box17503_4_gram520_run16.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a0)) = box17503_4_gram520_run24 := by decide +kernel

private def box17503_4_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram520_run24.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a32142a021a03210))).map Grid.toRows)
private def box17503_4_gram520_run32 : Option (Grid 11) := box17503_4_gram520_run32Rows.map Grid.ofRows
private theorem box17503_4_gram520_run32_eq : (box17503_4_gram520_run24.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a32142a021a03210)) = box17503_4_gram520_run32 := by decide +kernel

private def box17503_4_gram520_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram520_run32.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_4_gram520_run40 : Option (Grid 11) := box17503_4_gram520_run40Rows.map Grid.ofRows
private theorem box17503_4_gram520_run40_eq : (box17503_4_gram520_run32.bind (run row17503Orientation.signs 1 0xa942)) = box17503_4_gram520_run40 := by decide +kernel

private theorem box17503_4_gram520_run : box17503_4_gram516_right.bind (run row17503Orientation.signs 41 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a17451904184a082a087a582a575a154a14081a25151a8518375a853a884a1a081) = box17503_4_gram520_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a17451904184a082a087a582a575a154a14081a25151a8518375a853a884a1a081 box17503_4_gram520_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a17451904184a082a087a582a575a154a1 box17503_4_gram520_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a1 box17503_4_gram520_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a0 box17503_4_gram520_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa942a93292a142a19381a32142a021a03210 box17503_4_gram520_run32_eq (box17503_4_gram520_run40_eq)))))

def box17503_4_gram520 : Tree 11 := .close 41 0xa942a93292a142a19381a32142a021a0321021a942989276a285728575a1978182a021a0a980a087a28571a4918487a174a17451904184a082a087a582a575a154a14081a25151a8518375a853a884a1a081
private theorem box17503_4_gram520_checked : box17503_4_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram516_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram520_run (by decide +kernel)

def box17503_4_gram516 : Tree 11 := .split 3 0xa083a3818031 8 10 (-106655564436006) box17503_4_gram517 box17503_4_gram520
private theorem box17503_4_gram516_checked : box17503_4_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram512_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram516_run box17503_4_gram516_left_eq box17503_4_gram516_right_eq box17503_4_gram517_checked box17503_4_gram520_checked

def box17503_4_gram512 : Tree 11 := .split 1 0xa371 1 8 (121934801418028) box17503_4_gram513 box17503_4_gram516
private theorem box17503_4_gram512_checked : box17503_4_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram511_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram512_run box17503_4_gram512_left_eq box17503_4_gram512_right_eq box17503_4_gram513_checked box17503_4_gram516_checked

private def box17503_4_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram511_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_4_gram521_run0 : Option (Grid 11) := box17503_4_gram521_run0Rows.map Grid.ofRows
private theorem box17503_4_gram521_run0_eq : (box17503_4_gram511_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_4_gram521_run0 := by decide +kernel

private theorem box17503_4_gram521_run : box17503_4_gram511_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_4_gram521_run0 :=
  box17503_4_gram521_run0_eq

private def box17503_4_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram521_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram521_left : Option (Grid 11) := box17503_4_gram521_leftRows.map Grid.ofRows
private theorem box17503_4_gram521_left_eq : splitChild? row17503Orientation.signs box17503_4_gram521_run0 0 0 1 8 (121934801418028) false = box17503_4_gram521_left := by decide +kernel

private def box17503_4_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram521_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram521_right : Option (Grid 11) := box17503_4_gram521_rightRows.map Grid.ofRows
private theorem box17503_4_gram521_right_eq : splitChild? row17503Orientation.signs box17503_4_gram521_run0 0 0 1 8 (121934801418028) true = box17503_4_gram521_right := by decide +kernel

private def box17503_4_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram521_left.bind (run row17503Orientation.signs 7 0x408184a0a081a041408184a18031))).map Grid.toRows)
private def box17503_4_gram522_run0 : Option (Grid 11) := box17503_4_gram522_run0Rows.map Grid.ofRows
private theorem box17503_4_gram522_run0_eq : (box17503_4_gram521_left.bind (run row17503Orientation.signs 7 0x408184a0a081a041408184a18031)) = box17503_4_gram522_run0 := by decide +kernel

private theorem box17503_4_gram522_run : box17503_4_gram521_left.bind (run row17503Orientation.signs 7 0x408184a0a081a041408184a18031) = box17503_4_gram522_run0 :=
  box17503_4_gram522_run0_eq

private def box17503_4_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram522_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram522_left : Option (Grid 11) := box17503_4_gram522_leftRows.map Grid.ofRows
private theorem box17503_4_gram522_left_eq : splitChild? row17503Orientation.signs box17503_4_gram522_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram522_left := by decide +kernel

private def box17503_4_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram522_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram522_right : Option (Grid 11) := box17503_4_gram522_rightRows.map Grid.ofRows
private theorem box17503_4_gram522_right_eq : splitChild? row17503Orientation.signs box17503_4_gram522_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram522_right := by decide +kernel

private def box17503_4_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram522_left.bind (run row17503Orientation.signs 5 0x904175a882a5918484a0))).map Grid.toRows)
private def box17503_4_gram523_run0 : Option (Grid 11) := box17503_4_gram523_run0Rows.map Grid.ofRows
private theorem box17503_4_gram523_run0_eq : (box17503_4_gram522_left.bind (run row17503Orientation.signs 5 0x904175a882a5918484a0)) = box17503_4_gram523_run0 := by decide +kernel

private theorem box17503_4_gram523_run : box17503_4_gram522_left.bind (run row17503Orientation.signs 5 0x904175a882a5918484a0) = box17503_4_gram523_run0 :=
  box17503_4_gram523_run0_eq

private def box17503_4_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram523_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram523_left : Option (Grid 11) := box17503_4_gram523_leftRows.map Grid.ofRows
private theorem box17503_4_gram523_left_eq : splitChild? row17503Orientation.signs box17503_4_gram523_run0 0 0 1 10 (132287420100097) false = box17503_4_gram523_left := by decide +kernel

private def box17503_4_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram523_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram523_right : Option (Grid 11) := box17503_4_gram523_rightRows.map Grid.ofRows
private theorem box17503_4_gram523_right_eq : splitChild? row17503Orientation.signs box17503_4_gram523_run0 0 0 1 10 (132287420100097) true = box17503_4_gram523_right := by decide +kernel

private def box17503_4_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram523_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1a9819781873182a09184718387a1a25184a0215051a850a887a3a381a081))).map Grid.toRows)
private def box17503_4_gram524_run0 : Option (Grid 11) := box17503_4_gram524_run0Rows.map Grid.ofRows
private theorem box17503_4_gram524_run0_eq : (box17503_4_gram523_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1a9819781873182a09184718387a1a25184a0215051a850a887a3a381a081)) = box17503_4_gram524_run0 := by decide +kernel

private def box17503_4_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram524_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1a9819781873182a09184718387a1))).map Grid.toRows)
private def box17503_4_gram524_run8 : Option (Grid 11) := box17503_4_gram524_run8Rows.map Grid.ofRows
private theorem box17503_4_gram524_run8_eq : (box17503_4_gram524_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1a9819781873182a09184718387a1)) = box17503_4_gram524_run8 := by decide +kernel

private def box17503_4_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram524_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285))).map Grid.toRows)
private def box17503_4_gram524_run16 : Option (Grid 11) := box17503_4_gram524_run16Rows.map Grid.ofRows
private theorem box17503_4_gram524_run16_eq : (box17503_4_gram524_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285)) = box17503_4_gram524_run16 := by decide +kernel

private theorem box17503_4_gram524_run : box17503_4_gram523_left.bind (run row17503Orientation.signs 21 0xa21021a99276a285728575a1a9819781873182a09184718387a1a25184a0215051a850a887a3a381a081) = box17503_4_gram524_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a285728575a1a9819781873182a09184718387a1a25184a0215051a850a887a3a381a081 box17503_4_gram524_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a285728575a1a9819781873182a09184718387a1 box17503_4_gram524_run8_eq (box17503_4_gram524_run16_eq))

def box17503_4_gram524 : Tree 11 := .close 21 0xa21021a99276a285728575a1a9819781873182a09184718387a1a25184a0215051a850a887a3a381a081
private theorem box17503_4_gram524_checked : box17503_4_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram523_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram524_run (by decide +kernel)

private def box17503_4_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram523_right.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a095439062605254a1938143814081a25184a0215053a851a850a891a4a381a081))).map Grid.toRows)
private def box17503_4_gram525_run0 : Option (Grid 11) := box17503_4_gram525_run0Rows.map Grid.ofRows
private theorem box17503_4_gram525_run0_eq : (box17503_4_gram523_right.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a095439062605254a1938143814081a25184a0215053a851a850a891a4a381a081)) = box17503_4_gram525_run0 := by decide +kernel

private def box17503_4_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram525_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a095439062605254a1938143814081a251))).map Grid.toRows)
private def box17503_4_gram525_run8 : Option (Grid 11) := box17503_4_gram525_run8Rows.map Grid.ofRows
private theorem box17503_4_gram525_run8_eq : (box17503_4_gram525_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a095439062605254a1938143814081a251)) = box17503_4_gram525_run8 := by decide +kernel

private def box17503_4_gram525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram525_run8.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a0))).map Grid.toRows)
private def box17503_4_gram525_run16 : Option (Grid 11) := box17503_4_gram525_run16Rows.map Grid.ofRows
private theorem box17503_4_gram525_run16_eq : (box17503_4_gram525_run8.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a0)) = box17503_4_gram525_run16 := by decide +kernel

private def box17503_4_gram525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram525_run16.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a2859084a082905292a14081))).map Grid.toRows)
private def box17503_4_gram525_run24 : Option (Grid 11) := box17503_4_gram525_run24Rows.map Grid.ofRows
private theorem box17503_4_gram525_run24_eq : (box17503_4_gram525_run16.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a2859084a082905292a14081)) = box17503_4_gram525_run24 := by decide +kernel

private def box17503_4_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram525_run24.bind (run row17503Orientation.signs 3 0xa92191802180))).map Grid.toRows)
private def box17503_4_gram525_run32 : Option (Grid 11) := box17503_4_gram525_run32Rows.map Grid.ofRows
private theorem box17503_4_gram525_run32_eq : (box17503_4_gram525_run24.bind (run row17503Orientation.signs 3 0xa92191802180)) = box17503_4_gram525_run32 := by decide +kernel

private theorem box17503_4_gram525_run : box17503_4_gram523_right.bind (run row17503Orientation.signs 35 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a095439062605254a1938143814081a25184a0215053a851a850a891a4a381a081) = box17503_4_gram525_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a095439062605254a1938143814081a25184a0215053a851a850a891a4a381a081 box17503_4_gram525_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a095439062605254a1938143814081a251 box17503_4_gram525_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a0 box17503_4_gram525_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa92191802180a940a920a2859084a082905292a14081 box17503_4_gram525_run24_eq (box17503_4_gram525_run32_eq))))

def box17503_4_gram525 : Tree 11 := .close 35 0xa92191802180a940a920a2859084a082905292a1408184a082a0a9802180213032a8a28582a095439062605254a1938143814081a25184a0215053a851a850a891a4a381a081
private theorem box17503_4_gram525_checked : box17503_4_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram523_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram525_run (by decide +kernel)

def box17503_4_gram523 : Tree 11 := .split 5 0x904175a882a5918484a0 1 10 (132287420100097) box17503_4_gram524 box17503_4_gram525
private theorem box17503_4_gram523_checked : box17503_4_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram522_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram523_run box17503_4_gram523_left_eq box17503_4_gram523_right_eq box17503_4_gram524_checked box17503_4_gram525_checked

private def box17503_4_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram522_right.bind (run row17503Orientation.signs 2 0x9041a081))).map Grid.toRows)
private def box17503_4_gram526_run0 : Option (Grid 11) := box17503_4_gram526_run0Rows.map Grid.ofRows
private theorem box17503_4_gram526_run0_eq : (box17503_4_gram522_right.bind (run row17503Orientation.signs 2 0x9041a081)) = box17503_4_gram526_run0 := by decide +kernel

private theorem box17503_4_gram526_run : box17503_4_gram522_right.bind (run row17503Orientation.signs 2 0x9041a081) = box17503_4_gram526_run0 :=
  box17503_4_gram526_run0_eq

private def box17503_4_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram526_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram526_left : Option (Grid 11) := box17503_4_gram526_leftRows.map Grid.ofRows
private theorem box17503_4_gram526_left_eq : splitChild? row17503Orientation.signs box17503_4_gram526_run0 0 0 1 10 (132287420100097) false = box17503_4_gram526_left := by decide +kernel

private def box17503_4_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram526_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram526_right : Option (Grid 11) := box17503_4_gram526_rightRows.map Grid.ofRows
private theorem box17503_4_gram526_right_eq : splitChild? row17503Orientation.signs box17503_4_gram526_run0 0 0 1 10 (132287420100097) true = box17503_4_gram526_right := by decide +kernel

private def box17503_4_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram526_left.bind (run row17503Orientation.signs 8 0x927692857285954397819381438182a075a8918487a154a1a25184a053a851a887a3a381a081))).map Grid.toRows)
private def box17503_4_gram527_run0 : Option (Grid 11) := box17503_4_gram527_run0Rows.map Grid.ofRows
private theorem box17503_4_gram527_run0_eq : (box17503_4_gram526_left.bind (run row17503Orientation.signs 8 0x927692857285954397819381438182a075a8918487a154a1a25184a053a851a887a3a381a081)) = box17503_4_gram527_run0 := by decide +kernel

private def box17503_4_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram527_run0.bind (run row17503Orientation.signs 8 0x927692857285954397819381438182a075a8918487a1))).map Grid.toRows)
private def box17503_4_gram527_run8 : Option (Grid 11) := box17503_4_gram527_run8Rows.map Grid.ofRows
private theorem box17503_4_gram527_run8_eq : (box17503_4_gram527_run0.bind (run row17503Orientation.signs 8 0x927692857285954397819381438182a075a8918487a1)) = box17503_4_gram527_run8 := by decide +kernel

private def box17503_4_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram527_run8.bind (run row17503Orientation.signs 3 0x927692857285))).map Grid.toRows)
private def box17503_4_gram527_run16 : Option (Grid 11) := box17503_4_gram527_run16Rows.map Grid.ofRows
private theorem box17503_4_gram527_run16_eq : (box17503_4_gram527_run8.bind (run row17503Orientation.signs 3 0x927692857285)) = box17503_4_gram527_run16 := by decide +kernel

private theorem box17503_4_gram527_run : box17503_4_gram526_left.bind (run row17503Orientation.signs 19 0x927692857285954397819381438182a075a8918487a154a1a25184a053a851a887a3a381a081) = box17503_4_gram527_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927692857285954397819381438182a075a8918487a154a1a25184a053a851a887a3a381a081 box17503_4_gram527_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927692857285954397819381438182a075a8918487a1 box17503_4_gram527_run8_eq (box17503_4_gram527_run16_eq))

def box17503_4_gram527 : Tree 11 := .close 19 0x927692857285954397819381438182a075a8918487a154a1a25184a053a851a887a3a381a081
private theorem box17503_4_gram527_checked : box17503_4_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram526_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram527_run (by decide +kernel)

private def box17503_4_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram526_right.bind (run row17503Orientation.signs 8 0x806486926092905292a182a021a0a92021a9a2859285908495439062a9819381438184a082a09184605254a14081a25184a0215053a851a850a8a381a041))).map Grid.toRows)
private def box17503_4_gram528_run0 : Option (Grid 11) := box17503_4_gram528_run0Rows.map Grid.ofRows
private theorem box17503_4_gram528_run0_eq : (box17503_4_gram526_right.bind (run row17503Orientation.signs 8 0x806486926092905292a182a021a0a92021a9a2859285908495439062a9819381438184a082a09184605254a14081a25184a0215053a851a850a8a381a041)) = box17503_4_gram528_run0 := by decide +kernel

private def box17503_4_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram528_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a182a021a0a92021a9a2859285908495439062a9819381438184a082a09184605254a14081))).map Grid.toRows)
private def box17503_4_gram528_run8 : Option (Grid 11) := box17503_4_gram528_run8Rows.map Grid.ofRows
private theorem box17503_4_gram528_run8_eq : (box17503_4_gram528_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a182a021a0a92021a9a2859285908495439062a9819381438184a082a09184605254a14081)) = box17503_4_gram528_run8 := by decide +kernel

private def box17503_4_gram528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram528_run8.bind (run row17503Orientation.signs 8 0x806486926092905292a182a021a0a92021a9a2859285908495439062a981))).map Grid.toRows)
private def box17503_4_gram528_run16 : Option (Grid 11) := box17503_4_gram528_run16Rows.map Grid.ofRows
private theorem box17503_4_gram528_run16_eq : (box17503_4_gram528_run8.bind (run row17503Orientation.signs 8 0x806486926092905292a182a021a0a92021a9a2859285908495439062a981)) = box17503_4_gram528_run16 := by decide +kernel

private def box17503_4_gram528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram528_run16.bind (run row17503Orientation.signs 7 0x806486926092905292a182a021a0))).map Grid.toRows)
private def box17503_4_gram528_run24 : Option (Grid 11) := box17503_4_gram528_run24Rows.map Grid.ofRows
private theorem box17503_4_gram528_run24_eq : (box17503_4_gram528_run16.bind (run row17503Orientation.signs 7 0x806486926092905292a182a021a0)) = box17503_4_gram528_run24 := by decide +kernel

private theorem box17503_4_gram528_run : box17503_4_gram526_right.bind (run row17503Orientation.signs 31 0x806486926092905292a182a021a0a92021a9a2859285908495439062a9819381438184a082a09184605254a14081a25184a0215053a851a850a8a381a041) = box17503_4_gram528_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x806486926092905292a182a021a0a92021a9a2859285908495439062a9819381438184a082a09184605254a14081a25184a0215053a851a850a8a381a041 box17503_4_gram528_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x806486926092905292a182a021a0a92021a9a2859285908495439062a9819381438184a082a09184605254a14081 box17503_4_gram528_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x806486926092905292a182a021a0a92021a9a2859285908495439062a981 box17503_4_gram528_run16_eq (box17503_4_gram528_run24_eq)))

def box17503_4_gram528 : Tree 11 := .close 31 0x806486926092905292a182a021a0a92021a9a2859285908495439062a9819381438184a082a09184605254a14081a25184a0215053a851a850a8a381a041
private theorem box17503_4_gram528_checked : box17503_4_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram526_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram528_run (by decide +kernel)

def box17503_4_gram526 : Tree 11 := .split 2 0x9041a081 1 10 (132287420100097) box17503_4_gram527 box17503_4_gram528
private theorem box17503_4_gram526_checked : box17503_4_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram522_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram526_run box17503_4_gram526_left_eq box17503_4_gram526_right_eq box17503_4_gram527_checked box17503_4_gram528_checked

def box17503_4_gram522 : Tree 11 := .split 7 0x408184a0a081a041408184a18031 8 10 (-106655564436006) box17503_4_gram523 box17503_4_gram526
private theorem box17503_4_gram522_checked : box17503_4_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram521_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram522_run box17503_4_gram522_left_eq box17503_4_gram522_right_eq box17503_4_gram523_checked box17503_4_gram526_checked

private def box17503_4_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram521_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram529_run0 : Option (Grid 11) := box17503_4_gram529_run0Rows.map Grid.ofRows
private theorem box17503_4_gram529_run0_eq : (box17503_4_gram521_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram529_run0 := by decide +kernel

private theorem box17503_4_gram529_run : box17503_4_gram521_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram529_run0 :=
  box17503_4_gram529_run0_eq

private def box17503_4_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram529_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram529_left : Option (Grid 11) := box17503_4_gram529_leftRows.map Grid.ofRows
private theorem box17503_4_gram529_left_eq : splitChild? row17503Orientation.signs box17503_4_gram529_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram529_left := by decide +kernel

private def box17503_4_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram529_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram529_right : Option (Grid 11) := box17503_4_gram529_rightRows.map Grid.ofRows
private theorem box17503_4_gram529_right_eq : splitChild? row17503Orientation.signs box17503_4_gram529_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram529_right := by decide +kernel

private def box17503_4_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram529_left.bind (run row17503Orientation.signs 3 0x9031938182a5))).map Grid.toRows)
private def box17503_4_gram530_run0 : Option (Grid 11) := box17503_4_gram530_run0Rows.map Grid.ofRows
private theorem box17503_4_gram530_run0_eq : (box17503_4_gram529_left.bind (run row17503Orientation.signs 3 0x9031938182a5)) = box17503_4_gram530_run0 := by decide +kernel

private theorem box17503_4_gram530_run : box17503_4_gram529_left.bind (run row17503Orientation.signs 3 0x9031938182a5) = box17503_4_gram530_run0 :=
  box17503_4_gram530_run0_eq

private def box17503_4_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram530_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram530_left : Option (Grid 11) := box17503_4_gram530_leftRows.map Grid.ofRows
private theorem box17503_4_gram530_left_eq : splitChild? row17503Orientation.signs box17503_4_gram530_run0 0 0 1 10 (132287420100097) false = box17503_4_gram530_left := by decide +kernel

private def box17503_4_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram530_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram530_right : Option (Grid 11) := box17503_4_gram530_rightRows.map Grid.ofRows
private theorem box17503_4_gram530_right_eq : splitChild? row17503Orientation.signs box17503_4_gram530_run0 0 0 1 10 (132287420100097) true = box17503_4_gram530_right := by decide +kernel

private def box17503_4_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram530_left.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a474a1a251215050a8745375a154a14381a081a03175a853a851a884a1a981a381))).map Grid.toRows)
private def box17503_4_gram531_run0 : Option (Grid 11) := box17503_4_gram531_run0Rows.map Grid.ofRows
private theorem box17503_4_gram531_run0_eq : (box17503_4_gram530_left.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a474a1a251215050a8745375a154a14381a081a03175a853a851a884a1a981a381)) = box17503_4_gram531_run0 := by decide +kernel

private def box17503_4_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram531_run0.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a474a1a251215050a8745375a154a14381))).map Grid.toRows)
private def box17503_4_gram531_run8 : Option (Grid 11) := box17503_4_gram531_run8Rows.map Grid.ofRows
private theorem box17503_4_gram531_run8_eq : (box17503_4_gram531_run0.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a474a1a251215050a8745375a154a14381)) = box17503_4_gram531_run8 := by decide +kernel

private def box17503_4_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram531_run8.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a4))).map Grid.toRows)
private def box17503_4_gram531_run16 : Option (Grid 11) := box17503_4_gram531_run16Rows.map Grid.ofRows
private theorem box17503_4_gram531_run16_eq : (box17503_4_gram531_run8.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a4)) = box17503_4_gram531_run16 := by decide +kernel

private def box17503_4_gram531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram531_run16.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a941))).map Grid.toRows)
private def box17503_4_gram531_run24 : Option (Grid 11) := box17503_4_gram531_run24Rows.map Grid.ofRows
private theorem box17503_4_gram531_run24_eq : (box17503_4_gram531_run16.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a941)) = box17503_4_gram531_run24 := by decide +kernel

private def box17503_4_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram531_run24.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1))).map Grid.toRows)
private def box17503_4_gram531_run32 : Option (Grid 11) := box17503_4_gram531_run32Rows.map Grid.ofRows
private theorem box17503_4_gram531_run32_eq : (box17503_4_gram531_run24.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1)) = box17503_4_gram531_run32 := by decide +kernel

private def box17503_4_gram531_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram531_run32.bind (run row17503Orientation.signs 7 0xa941a9219180a92021a772969276))).map Grid.toRows)
private def box17503_4_gram531_run40 : Option (Grid 11) := box17503_4_gram531_run40Rows.map Grid.ofRows
private theorem box17503_4_gram531_run40_eq : (box17503_4_gram531_run32.bind (run row17503Orientation.signs 7 0xa941a9219180a92021a772969276)) = box17503_4_gram531_run40 := by decide +kernel

private theorem box17503_4_gram531_run : box17503_4_gram530_left.bind (run row17503Orientation.signs 47 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a474a1a251215050a8745375a154a14381a081a03175a853a851a884a1a981a381) = box17503_4_gram531_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a474a1a251215050a8745375a154a14381a081a03175a853a851a884a1a981a381 box17503_4_gram531_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a474a1a251215050a8745375a154a14381 box17503_4_gram531_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a4 box17503_4_gram531_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a941 box17503_4_gram531_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1 box17503_4_gram531_run32_eq (box17503_4_gram531_run40_eq)))))

def box17503_4_gram531 : Tree 11 := .close 47 0xa941a9219180a92021a77296927697a192a19081a94191a2905292a190a1a941954391a2a94191a2a94191a2a94191a272a121a0a28582a0a28582a071a474a1a251215050a8745375a154a14381a081a03175a853a851a884a1a981a381
private theorem box17503_4_gram531_checked : box17503_4_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram530_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram531_run (by decide +kernel)

private def box17503_4_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram530_right.bind (run row17503Orientation.signs 8 0x54a153a891a851a891a451a484a1a381))).map Grid.toRows)
private def box17503_4_gram532_run0 : Option (Grid 11) := box17503_4_gram532_run0Rows.map Grid.ofRows
private theorem box17503_4_gram532_run0_eq : (box17503_4_gram530_right.bind (run row17503Orientation.signs 8 0x54a153a891a851a891a451a484a1a381)) = box17503_4_gram532_run0 := by decide +kernel

private theorem box17503_4_gram532_run : box17503_4_gram530_right.bind (run row17503Orientation.signs 8 0x54a153a891a851a891a451a484a1a381) = box17503_4_gram532_run0 :=
  box17503_4_gram532_run0_eq

private def box17503_4_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram532_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram532_left : Option (Grid 11) := box17503_4_gram532_leftRows.map Grid.ofRows
private theorem box17503_4_gram532_left_eq : splitChild? row17503Orientation.signs box17503_4_gram532_run0 0 0 1 8 (134340177725078) false = box17503_4_gram532_left := by decide +kernel

private def box17503_4_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram532_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram532_right : Option (Grid 11) := box17503_4_gram532_rightRows.map Grid.ofRows
private theorem box17503_4_gram532_right_eq : splitChild? row17503Orientation.signs box17503_4_gram532_run0 0 0 1 8 (134340177725078) true = box17503_4_gram532_right := by decide +kernel

private def box17503_4_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram532_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a02180a250215091a851a850a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram533_run0 : Option (Grid 11) := box17503_4_gram533_run0Rows.map Grid.ofRows
private theorem box17503_4_gram533_run0_eq : (box17503_4_gram532_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a02180a250215091a851a850a8a985954384a1a38193814381a0818031)) = box17503_4_gram533_run0 := by decide +kernel

private def box17503_4_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram533_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a02180a250215091a851a850a8))).map Grid.toRows)
private def box17503_4_gram533_run8 : Option (Grid 11) := box17503_4_gram533_run8Rows.map Grid.ofRows
private theorem box17503_4_gram533_run8_eq : (box17503_4_gram533_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a02180a250215091a851a850a8)) = box17503_4_gram533_run8 := by decide +kernel

private def box17503_4_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram533_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a28591a4a9439381))).map Grid.toRows)
private def box17503_4_gram533_run16 : Option (Grid 11) := box17503_4_gram533_run16Rows.map Grid.ofRows
private theorem box17503_4_gram533_run16_eq : (box17503_4_gram533_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a28591a4a9439381)) = box17503_4_gram533_run16 := by decide +kernel

private theorem box17503_4_gram533_run : box17503_4_gram532_left.bind (run row17503Orientation.signs 23 0x321032a921a9a28591a4a9439381438182a02180a250215091a851a850a8a985954384a1a38193814381a0818031) = box17503_4_gram533_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a9a28591a4a9439381438182a02180a250215091a851a850a8a985954384a1a38193814381a0818031 box17503_4_gram533_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9a28591a4a9439381438182a02180a250215091a851a850a8 box17503_4_gram533_run8_eq (box17503_4_gram533_run16_eq))

def box17503_4_gram533 : Tree 11 := .close 23 0x321032a921a9a28591a4a9439381438182a02180a250215091a851a850a8a985954384a1a38193814381a0818031
private theorem box17503_4_gram533_checked : box17503_4_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram532_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram533_run (by decide +kernel)

private def box17503_4_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram532_right.bind (run row17503Orientation.signs 8 0x905292a1a9819081a2519031215050a8519891a4954354a19381a081a03191a851a8a9859543a381938143818031))).map Grid.toRows)
private def box17503_4_gram534_run0 : Option (Grid 11) := box17503_4_gram534_run0Rows.map Grid.ofRows
private theorem box17503_4_gram534_run0_eq : (box17503_4_gram532_right.bind (run row17503Orientation.signs 8 0x905292a1a9819081a2519031215050a8519891a4954354a19381a081a03191a851a8a9859543a381938143818031)) = box17503_4_gram534_run0 := by decide +kernel

private def box17503_4_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram534_run0.bind (run row17503Orientation.signs 8 0x905292a1a9819081a2519031215050a8519891a4954354a19381a081a031))).map Grid.toRows)
private def box17503_4_gram534_run8 : Option (Grid 11) := box17503_4_gram534_run8Rows.map Grid.ofRows
private theorem box17503_4_gram534_run8_eq : (box17503_4_gram534_run0.bind (run row17503Orientation.signs 8 0x905292a1a9819081a2519031215050a8519891a4954354a19381a081a031)) = box17503_4_gram534_run8 := by decide +kernel

private def box17503_4_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram534_run8.bind (run row17503Orientation.signs 7 0x905292a1a9819081a25190312150))).map Grid.toRows)
private def box17503_4_gram534_run16 : Option (Grid 11) := box17503_4_gram534_run16Rows.map Grid.ofRows
private theorem box17503_4_gram534_run16_eq : (box17503_4_gram534_run8.bind (run row17503Orientation.signs 7 0x905292a1a9819081a25190312150)) = box17503_4_gram534_run16 := by decide +kernel

private theorem box17503_4_gram534_run : box17503_4_gram532_right.bind (run row17503Orientation.signs 23 0x905292a1a9819081a2519031215050a8519891a4954354a19381a081a03191a851a8a9859543a381938143818031) = box17503_4_gram534_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292a1a9819081a2519031215050a8519891a4954354a19381a081a03191a851a8a9859543a381938143818031 box17503_4_gram534_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a9819081a2519031215050a8519891a4954354a19381a081a031 box17503_4_gram534_run8_eq (box17503_4_gram534_run16_eq))

def box17503_4_gram534 : Tree 11 := .close 23 0x905292a1a9819081a2519031215050a8519891a4954354a19381a081a03191a851a8a9859543a381938143818031
private theorem box17503_4_gram534_checked : box17503_4_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram532_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram534_run (by decide +kernel)

def box17503_4_gram532 : Tree 11 := .split 8 0x54a153a891a851a891a451a484a1a381 1 8 (134340177725078) box17503_4_gram533 box17503_4_gram534
private theorem box17503_4_gram532_checked : box17503_4_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram530_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram532_run box17503_4_gram532_left_eq box17503_4_gram532_right_eq box17503_4_gram533_checked box17503_4_gram534_checked

def box17503_4_gram530 : Tree 11 := .split 3 0x9031938182a5 1 10 (132287420100097) box17503_4_gram531 box17503_4_gram532
private theorem box17503_4_gram530_checked : box17503_4_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram529_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram530_run box17503_4_gram530_left_eq box17503_4_gram530_right_eq box17503_4_gram531_checked box17503_4_gram532_checked

private def box17503_4_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram529_right.bind (run row17503Orientation.signs 3 0x408184a1a381))).map Grid.toRows)
private def box17503_4_gram535_run0 : Option (Grid 11) := box17503_4_gram535_run0Rows.map Grid.ofRows
private theorem box17503_4_gram535_run0_eq : (box17503_4_gram529_right.bind (run row17503Orientation.signs 3 0x408184a1a381)) = box17503_4_gram535_run0 := by decide +kernel

private theorem box17503_4_gram535_run : box17503_4_gram529_right.bind (run row17503Orientation.signs 3 0x408184a1a381) = box17503_4_gram535_run0 :=
  box17503_4_gram535_run0_eq

private def box17503_4_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram535_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram535_left : Option (Grid 11) := box17503_4_gram535_leftRows.map Grid.ofRows
private theorem box17503_4_gram535_left_eq : splitChild? row17503Orientation.signs box17503_4_gram535_run0 0 0 1 10 (132287420100097) false = box17503_4_gram535_left := by decide +kernel

private def box17503_4_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram535_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram535_right : Option (Grid 11) := box17503_4_gram535_rightRows.map Grid.ofRows
private theorem box17503_4_gram535_right_eq : splitChild? row17503Orientation.signs box17503_4_gram535_run0 0 0 1 10 (132287420100097) true = box17503_4_gram535_right := by decide +kernel

private def box17503_4_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram535_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941927691a272a121a0a28582a0a28582a0a251904151a850a884a1a981a081a041))).map Grid.toRows)
private def box17503_4_gram536_run0 : Option (Grid 11) := box17503_4_gram536_run0Rows.map Grid.ofRows
private theorem box17503_4_gram536_run0_eq : (box17503_4_gram535_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941927691a272a121a0a28582a0a28582a0a251904151a850a884a1a981a081a041)) = box17503_4_gram536_run0 := by decide +kernel

private def box17503_4_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram536_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941927691a272a121a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_4_gram536_run8 : Option (Grid 11) := box17503_4_gram536_run8Rows.map Grid.ofRows
private theorem box17503_4_gram536_run8_eq : (box17503_4_gram536_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941927691a272a121a0a28582a0a28582a0)) = box17503_4_gram536_run8 := by decide +kernel

private def box17503_4_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram536_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a941))).map Grid.toRows)
private def box17503_4_gram536_run16 : Option (Grid 11) := box17503_4_gram536_run16Rows.map Grid.ofRows
private theorem box17503_4_gram536_run16_eq : (box17503_4_gram536_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a941)) = box17503_4_gram536_run16 := by decide +kernel

private theorem box17503_4_gram536_run : box17503_4_gram535_left.bind (run row17503Orientation.signs 21 0x809490a2905292a1a941927691a272a121a0a28582a0a28582a0a251904151a850a884a1a981a081a041) = box17503_4_gram536_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a1a941927691a272a121a0a28582a0a28582a0a251904151a850a884a1a981a081a041 box17503_4_gram536_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a941927691a272a121a0a28582a0a28582a0 box17503_4_gram536_run8_eq (box17503_4_gram536_run16_eq))

def box17503_4_gram536 : Tree 11 := .close 21 0x809490a2905292a1a941927691a272a121a0a28582a0a28582a0a251904151a850a884a1a981a081a041
private theorem box17503_4_gram536_checked : box17503_4_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram535_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram536_run (by decide +kernel)

private def box17503_4_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram535_right.bind (run row17503Orientation.signs 8 0xa28582a0a285903182a054a19381a251215053a851a850a891a451a484a1a081a031))).map Grid.toRows)
private def box17503_4_gram537_run0 : Option (Grid 11) := box17503_4_gram537_run0Rows.map Grid.ofRows
private theorem box17503_4_gram537_run0_eq : (box17503_4_gram535_right.bind (run row17503Orientation.signs 8 0xa28582a0a285903182a054a19381a251215053a851a850a891a451a484a1a081a031)) = box17503_4_gram537_run0 := by decide +kernel

private def box17503_4_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram537_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285903182a054a19381a2512150))).map Grid.toRows)
private def box17503_4_gram537_run8 : Option (Grid 11) := box17503_4_gram537_run8Rows.map Grid.ofRows
private theorem box17503_4_gram537_run8_eq : (box17503_4_gram537_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285903182a054a19381a2512150)) = box17503_4_gram537_run8 := by decide +kernel

private def box17503_4_gram537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram537_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_4_gram537_run16 : Option (Grid 11) := box17503_4_gram537_run16Rows.map Grid.ofRows
private theorem box17503_4_gram537_run16_eq : (box17503_4_gram537_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_4_gram537_run16 := by decide +kernel

private theorem box17503_4_gram537_run : box17503_4_gram535_right.bind (run row17503Orientation.signs 17 0xa28582a0a285903182a054a19381a251215053a851a850a891a451a484a1a081a031) = box17503_4_gram537_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a285903182a054a19381a251215053a851a850a891a451a484a1a081a031 box17503_4_gram537_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a285903182a054a19381a2512150 box17503_4_gram537_run8_eq (box17503_4_gram537_run16_eq))

private def box17503_4_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram537_run16 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram537_left : Option (Grid 11) := box17503_4_gram537_leftRows.map Grid.ofRows
private theorem box17503_4_gram537_left_eq : splitChild? row17503Orientation.signs box17503_4_gram537_run16 0 0 1 8 (134340177725078) false = box17503_4_gram537_left := by decide +kernel

private def box17503_4_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram537_run16 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram537_right : Option (Grid 11) := box17503_4_gram537_rightRows.map Grid.ofRows
private theorem box17503_4_gram537_right_eq : splitChild? row17503Orientation.signs box17503_4_gram537_run16 0 0 1 8 (134340177725078) true = box17503_4_gram537_right := by decide +kernel

private def box17503_4_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram537_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09184a943954384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram538_run0 : Option (Grid 11) := box17503_4_gram538_run0Rows.map Grid.ofRows
private theorem box17503_4_gram538_run0_eq : (box17503_4_gram537_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09184a943954384a140a1a981a38193814381a0818031)) = box17503_4_gram538_run0 := by decide +kernel

private def box17503_4_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram538_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09184a9439543))).map Grid.toRows)
private def box17503_4_gram538_run8 : Option (Grid 11) := box17503_4_gram538_run8Rows.map Grid.ofRows
private theorem box17503_4_gram538_run8_eq : (box17503_4_gram538_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09184a9439543)) = box17503_4_gram538_run8 := by decide +kernel

private theorem box17503_4_gram538_run : box17503_4_gram537_left.bind (run row17503Orientation.signs 16 0x809490a2905292a121a09184a943954384a140a1a981a38193814381a0818031) = box17503_4_gram538_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a121a09184a943954384a140a1a981a38193814381a0818031 box17503_4_gram538_run0_eq (box17503_4_gram538_run8_eq)

def box17503_4_gram538 : Tree 11 := .close 16 0x809490a2905292a121a09184a943954384a140a1a981a38193814381a0818031
private theorem box17503_4_gram538_checked : box17503_4_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram537_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram538_run (by decide +kernel)

private def box17503_4_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram537_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a943954340a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram539_run0 : Option (Grid 11) := box17503_4_gram539_run0Rows.map Grid.ofRows
private theorem box17503_4_gram539_run0_eq : (box17503_4_gram537_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a943954340a1a981a38193814381a0818031)) = box17503_4_gram539_run0 := by decide +kernel

private def box17503_4_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram539_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a121a091a8a943))).map Grid.toRows)
private def box17503_4_gram539_run8 : Option (Grid 11) := box17503_4_gram539_run8Rows.map Grid.ofRows
private theorem box17503_4_gram539_run8_eq : (box17503_4_gram539_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a121a091a8a943)) = box17503_4_gram539_run8 := by decide +kernel

private theorem box17503_4_gram539_run : box17503_4_gram537_right.bind (run row17503Orientation.signs 15 0x809490a2905292a121a091a8a943954340a1a981a38193814381a0818031) = box17503_4_gram539_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a121a091a8a943954340a1a981a38193814381a0818031 box17503_4_gram539_run0_eq (box17503_4_gram539_run8_eq)

def box17503_4_gram539 : Tree 11 := .close 15 0x809490a2905292a121a091a8a943954340a1a981a38193814381a0818031
private theorem box17503_4_gram539_checked : box17503_4_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram537_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram539_run (by decide +kernel)

def box17503_4_gram537 : Tree 11 := .split 17 0xa28582a0a285903182a054a19381a251215053a851a850a891a451a484a1a081a031 1 8 (134340177725078) box17503_4_gram538 box17503_4_gram539
private theorem box17503_4_gram537_checked : box17503_4_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram535_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram537_run box17503_4_gram537_left_eq box17503_4_gram537_right_eq box17503_4_gram538_checked box17503_4_gram539_checked

def box17503_4_gram535 : Tree 11 := .split 3 0x408184a1a381 1 10 (132287420100097) box17503_4_gram536 box17503_4_gram537
private theorem box17503_4_gram535_checked : box17503_4_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram529_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram535_run box17503_4_gram535_left_eq box17503_4_gram535_right_eq box17503_4_gram536_checked box17503_4_gram537_checked

def box17503_4_gram529 : Tree 11 := .split 1 0x8031 8 10 (-106655564436006) box17503_4_gram530 box17503_4_gram535
private theorem box17503_4_gram529_checked : box17503_4_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram521_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram529_run box17503_4_gram529_left_eq box17503_4_gram529_right_eq box17503_4_gram530_checked box17503_4_gram535_checked

def box17503_4_gram521 : Tree 11 := .split 2 0x91a451a4 1 8 (121934801418028) box17503_4_gram522 box17503_4_gram529
private theorem box17503_4_gram521_checked : box17503_4_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram511_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram521_run box17503_4_gram521_left_eq box17503_4_gram521_right_eq box17503_4_gram522_checked box17503_4_gram529_checked

def box17503_4_gram511 : Tree 11 := .split 0 0x0 1 10 (119471492268051) box17503_4_gram512 box17503_4_gram521
theorem box17503_4_gram511_checked : box17503_4_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram469_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram511_run box17503_4_gram511_left_eq box17503_4_gram511_right_eq box17503_4_gram512_checked box17503_4_gram521_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
