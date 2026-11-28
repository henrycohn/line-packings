module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.Bounds

/-! # Gram checks for row 29424 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_6_gram23_run : box29424_6_gram11_right.bind (run row29424Orientation.signs 0 0x0) = box29424_6_gram11_right :=
  run_from_zero row29424Orientation.signs 0 box29424_6_gram11_right

private def box29424_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram11_right 0 0 2 4 (-139240354903860) false).map Grid.toRows)
private def box29424_6_gram23_left : Option (Grid 12) := box29424_6_gram23_leftRows.map Grid.ofRows
private theorem box29424_6_gram23_left_eq : splitChild? row29424Orientation.signs box29424_6_gram11_right 0 0 2 4 (-139240354903860) false = box29424_6_gram23_left := by decide +kernel

private def box29424_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram11_right 0 0 2 4 (-139240354903860) true).map Grid.toRows)
private def box29424_6_gram23_right : Option (Grid 12) := box29424_6_gram23_rightRows.map Grid.ofRows
private theorem box29424_6_gram23_right_eq : splitChild? row29424Orientation.signs box29424_6_gram11_right 0 0 2 4 (-139240354903860) true = box29424_6_gram23_right := by decide +kernel

private def box29424_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram23_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_6_gram24_run0 : Option (Grid 12) := box29424_6_gram24_run0Rows.map Grid.ofRows
private theorem box29424_6_gram24_run0_eq : (box29424_6_gram23_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_6_gram24_run0 := by decide +kernel

private theorem box29424_6_gram24_run : box29424_6_gram23_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_6_gram24_run0 :=
  box29424_6_gram24_run0_eq

def box29424_6_gram24 : Tree 12 := .close 1 0x4120
private theorem box29424_6_gram24_checked : box29424_6_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram24_run (by decide +kernel)

private def box29424_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram23_right.bind (run row29424Orientation.signs 5 0x92616021617421747642))).map Grid.toRows)
private def box29424_6_gram25_run0 : Option (Grid 12) := box29424_6_gram25_run0Rows.map Grid.ofRows
private theorem box29424_6_gram25_run0_eq : (box29424_6_gram23_right.bind (run row29424Orientation.signs 5 0x92616021617421747642)) = box29424_6_gram25_run0 := by decide +kernel

private theorem box29424_6_gram25_run : box29424_6_gram23_right.bind (run row29424Orientation.signs 5 0x92616021617421747642) = box29424_6_gram25_run0 :=
  box29424_6_gram25_run0_eq

private def box29424_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram25_run0 0 0 0 8 (184640569268579) false).map Grid.toRows)
private def box29424_6_gram25_left : Option (Grid 12) := box29424_6_gram25_leftRows.map Grid.ofRows
private theorem box29424_6_gram25_left_eq : splitChild? row29424Orientation.signs box29424_6_gram25_run0 0 0 0 8 (184640569268579) false = box29424_6_gram25_left := by decide +kernel

private def box29424_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram25_run0 0 0 0 8 (184640569268579) true).map Grid.toRows)
private def box29424_6_gram25_right : Option (Grid 12) := box29424_6_gram25_rightRows.map Grid.ofRows
private theorem box29424_6_gram25_right_eq : splitChild? row29424Orientation.signs box29424_6_gram25_run0 0 0 0 8 (184640569268579) true = box29424_6_gram25_right := by decide +kernel

private def box29424_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram25_left.bind (run row29424Orientation.signs 26 0x70829281874081406174217470828472874071407082847287408130708284728341874081407082847287408472876084208120))).map Grid.toRows)
private def box29424_6_gram26_run0 : Option (Grid 12) := box29424_6_gram26_run0Rows.map Grid.ofRows
private theorem box29424_6_gram26_run0_eq : (box29424_6_gram25_left.bind (run row29424Orientation.signs 26 0x70829281874081406174217470828472874071407082847287408130708284728341874081407082847287408472876084208120)) = box29424_6_gram26_run0 := by decide +kernel

private theorem box29424_6_gram26_run : box29424_6_gram25_left.bind (run row29424Orientation.signs 26 0x70829281874081406174217470828472874071407082847287408130708284728341874081407082847287408472876084208120) = box29424_6_gram26_run0 :=
  box29424_6_gram26_run0_eq

private def box29424_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram26_run0 0 0 2 4 (-120663147192119) false).map Grid.toRows)
private def box29424_6_gram26_left : Option (Grid 12) := box29424_6_gram26_leftRows.map Grid.ofRows
private theorem box29424_6_gram26_left_eq : splitChild? row29424Orientation.signs box29424_6_gram26_run0 0 0 2 4 (-120663147192119) false = box29424_6_gram26_left := by decide +kernel

private def box29424_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram26_run0 0 0 2 4 (-120663147192119) true).map Grid.toRows)
private def box29424_6_gram26_right : Option (Grid 12) := box29424_6_gram26_rightRows.map Grid.ofRows
private theorem box29424_6_gram26_right_eq : splitChild? row29424Orientation.signs box29424_6_gram26_run0 0 0 2 4 (-120663147192119) true = box29424_6_gram26_right := by decide +kernel

private def box29424_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram26_left.bind (run row29424Orientation.signs 27 0x7140617483927162706291329281b1656584a67461742174913292816340814071406310217460747082867284728742764232408420))).map Grid.toRows)
private def box29424_6_gram27_run0 : Option (Grid 12) := box29424_6_gram27_run0Rows.map Grid.ofRows
private theorem box29424_6_gram27_run0_eq : (box29424_6_gram26_left.bind (run row29424Orientation.signs 27 0x7140617483927162706291329281b1656584a67461742174913292816340814071406310217460747082867284728742764232408420)) = box29424_6_gram27_run0 := by decide +kernel

private theorem box29424_6_gram27_run : box29424_6_gram26_left.bind (run row29424Orientation.signs 27 0x7140617483927162706291329281b1656584a67461742174913292816340814071406310217460747082867284728742764232408420) = box29424_6_gram27_run0 :=
  box29424_6_gram27_run0_eq

private def box29424_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram27_run0 0 0 0 8 (173773886659347) false).map Grid.toRows)
private def box29424_6_gram27_left : Option (Grid 12) := box29424_6_gram27_leftRows.map Grid.ofRows
private theorem box29424_6_gram27_left_eq : splitChild? row29424Orientation.signs box29424_6_gram27_run0 0 0 0 8 (173773886659347) false = box29424_6_gram27_left := by decide +kernel

private def box29424_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram27_run0 0 0 0 8 (173773886659347) true).map Grid.toRows)
private def box29424_6_gram27_right : Option (Grid 12) := box29424_6_gram27_rightRows.map Grid.ofRows
private theorem box29424_6_gram27_right_eq : splitChild? row29424Orientation.signs box29424_6_gram27_run0 0 0 0 8 (173773886659347) true = box29424_6_gram27_right := by decide +kernel

private def box29424_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram27_left.bind (run row29424Orientation.signs 32 0xa19881a7a1b5ba84b1929132b8919281b861b261a970a470a098b196b486a186b165617421749043a98297828672a072973265b1b89194819281a471b861942173407140a287b496b196a186a6849782708287429132968192813280834081408420))).map Grid.toRows)
private def box29424_6_gram28_run0 : Option (Grid 12) := box29424_6_gram28_run0Rows.map Grid.ofRows
private theorem box29424_6_gram28_run0_eq : (box29424_6_gram27_left.bind (run row29424Orientation.signs 32 0xa19881a7a1b5ba84b1929132b8919281b861b261a970a470a098b196b486a186b165617421749043a98297828672a072973265b1b89194819281a471b861942173407140a287b496b196a186a6849782708287429132968192813280834081408420)) = box29424_6_gram28_run0 := by decide +kernel

private def box29424_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram28_run0.bind (run row29424Orientation.signs 17 0xa19881a7a1b5ba84b1929132b8919281b861b261a970a470a098b196b486a186b165))).map Grid.toRows)
private def box29424_6_gram28_run32 : Option (Grid 12) := box29424_6_gram28_run32Rows.map Grid.ofRows
private theorem box29424_6_gram28_run32_eq : (box29424_6_gram28_run0.bind (run row29424Orientation.signs 17 0xa19881a7a1b5ba84b1929132b8919281b861b261a970a470a098b196b486a186b165)) = box29424_6_gram28_run32 := by decide +kernel

private theorem box29424_6_gram28_run : box29424_6_gram27_left.bind (run row29424Orientation.signs 49 0xa19881a7a1b5ba84b1929132b8919281b861b261a970a470a098b196b486a186b165617421749043a98297828672a072973265b1b89194819281a471b861942173407140a287b496b196a186a6849782708287429132968192813280834081408420) = box29424_6_gram28_run32 :=
  run_from_eq row29424Orientation.signs 32 17 0xa19881a7a1b5ba84b1929132b8919281b861b261a970a470a098b196b486a186b165617421749043a98297828672a072973265b1b89194819281a471b861942173407140a287b496b196a186a6849782708287429132968192813280834081408420 box29424_6_gram28_run0_eq (box29424_6_gram28_run32_eq)

def box29424_6_gram28 : Tree 12 := .close 49 0xa19881a7a1b5ba84b1929132b8919281b861b261a970a470a098b196b486a186b165617421749043a98297828672a072973265b1b89194819281a471b861942173407140a287b496b196a186a6849782708287429132968192813280834081408420
private theorem box29424_6_gram28_checked : box29424_6_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram28_run (by decide +kernel)

private def box29424_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram27_right.bind (run row29424Orientation.signs 32 0xa471a186b16586218130a684839265b19281a471b196a186b165a684913265b19681928196218130b396b1968392978291329681928186213280834081408420))).map Grid.toRows)
private def box29424_6_gram29_run0 : Option (Grid 12) := box29424_6_gram29_run0Rows.map Grid.ofRows
private theorem box29424_6_gram29_run0_eq : (box29424_6_gram27_right.bind (run row29424Orientation.signs 32 0xa471a186b16586218130a684839265b19281a471b196a186b165a684913265b19681928196218130b396b1968392978291329681928186213280834081408420)) = box29424_6_gram29_run0 := by decide +kernel

private theorem box29424_6_gram29_run : box29424_6_gram27_right.bind (run row29424Orientation.signs 32 0xa471a186b16586218130a684839265b19281a471b196a186b165a684913265b19681928196218130b396b1968392978291329681928186213280834081408420) = box29424_6_gram29_run0 :=
  box29424_6_gram29_run0_eq

private def box29424_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram29_run0 0 0 2 4 (-129951751047990) false).map Grid.toRows)
private def box29424_6_gram29_left : Option (Grid 12) := box29424_6_gram29_leftRows.map Grid.ofRows
private theorem box29424_6_gram29_left_eq : splitChild? row29424Orientation.signs box29424_6_gram29_run0 0 0 2 4 (-129951751047990) false = box29424_6_gram29_left := by decide +kernel

private def box29424_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram29_run0 0 0 2 4 (-129951751047990) true).map Grid.toRows)
private def box29424_6_gram29_right : Option (Grid 12) := box29424_6_gram29_rightRows.map Grid.ofRows
private theorem box29424_6_gram29_right_eq : splitChild? row29424Orientation.signs box29424_6_gram29_run0 0 0 2 4 (-129951751047990) true = box29424_6_gram29_right := by decide +kernel

private def box29424_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram29_left.bind (run row29424Orientation.signs 32 0x61a5a175617475b365b3b392a192a982b762913265b1b2919281b261b75175416321328083407340634081407140a687a287b196a684a67461742174867284726072716270628742764260429132968192818621324081408420))).map Grid.toRows)
private def box29424_6_gram30_run0 : Option (Grid 12) := box29424_6_gram30_run0Rows.map Grid.ofRows
private theorem box29424_6_gram30_run0_eq : (box29424_6_gram29_left.bind (run row29424Orientation.signs 32 0x61a5a175617475b365b3b392a192a982b762913265b1b2919281b261b75175416321328083407340634081407140a687a287b196a684a67461742174867284726072716270628742764260429132968192818621324081408420)) = box29424_6_gram30_run0 := by decide +kernel

private def box29424_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram30_run0.bind (run row29424Orientation.signs 13 0x61a5a175617475b365b3b392a192a982b762913265b1b2919281))).map Grid.toRows)
private def box29424_6_gram30_run32 : Option (Grid 12) := box29424_6_gram30_run32Rows.map Grid.ofRows
private theorem box29424_6_gram30_run32_eq : (box29424_6_gram30_run0.bind (run row29424Orientation.signs 13 0x61a5a175617475b365b3b392a192a982b762913265b1b2919281)) = box29424_6_gram30_run32 := by decide +kernel

private theorem box29424_6_gram30_run : box29424_6_gram29_left.bind (run row29424Orientation.signs 45 0x61a5a175617475b365b3b392a192a982b762913265b1b2919281b261b75175416321328083407340634081407140a687a287b196a684a67461742174867284726072716270628742764260429132968192818621324081408420) = box29424_6_gram30_run32 :=
  run_from_eq row29424Orientation.signs 32 13 0x61a5a175617475b365b3b392a192a982b762913265b1b2919281b261b75175416321328083407340634081407140a687a287b196a684a67461742174867284726072716270628742764260429132968192818621324081408420 box29424_6_gram30_run0_eq (box29424_6_gram30_run32_eq)

def box29424_6_gram30 : Tree 12 := .close 45 0x61a5a175617475b365b3b392a192a982b762913265b1b2919281b261b75175416321328083407340634081407140a687a287b196a684a67461742174867284726072716270628742764260429132968192818621324081408420
private theorem box29424_6_gram30_checked : box29424_6_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram30_run (by decide +kernel)

private def box29424_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram29_right.bind (run row29424Orientation.signs 26 0xa19881a6a16565b3b392b291a971a671b26163213240a186a684a674617497827162764297329132928132418621814021408420))).map Grid.toRows)
private def box29424_6_gram31_run0 : Option (Grid 12) := box29424_6_gram31_run0Rows.map Grid.ofRows
private theorem box29424_6_gram31_run0_eq : (box29424_6_gram29_right.bind (run row29424Orientation.signs 26 0xa19881a6a16565b3b392b291a971a671b26163213240a186a684a674617497827162764297329132928132418621814021408420)) = box29424_6_gram31_run0 := by decide +kernel

private theorem box29424_6_gram31_run : box29424_6_gram29_right.bind (run row29424Orientation.signs 26 0xa19881a6a16565b3b392b291a971a671b26163213240a186a684a674617497827162764297329132928132418621814021408420) = box29424_6_gram31_run0 :=
  box29424_6_gram31_run0_eq

def box29424_6_gram31 : Tree 12 := .close 26 0xa19881a6a16565b3b392b291a971a671b26163213240a186a684a674617497827162764297329132928132418621814021408420
private theorem box29424_6_gram31_checked : box29424_6_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram31_run (by decide +kernel)

def box29424_6_gram29 : Tree 12 := .split 32 0xa471a186b16586218130a684839265b19281a471b196a186b165a684913265b19681928196218130b396b1968392978291329681928186213280834081408420 2 4 (-129951751047990) box29424_6_gram30 box29424_6_gram31
private theorem box29424_6_gram29_checked : box29424_6_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram29_run box29424_6_gram29_left_eq box29424_6_gram29_right_eq box29424_6_gram30_checked box29424_6_gram31_checked

def box29424_6_gram27 : Tree 12 := .split 27 0x7140617483927162706291329281b1656584a67461742174913292816340814071406310217460747082867284728742764232408420 0 8 (173773886659347) box29424_6_gram28 box29424_6_gram29
private theorem box29424_6_gram27_checked : box29424_6_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box29424_6_gram27_run box29424_6_gram27_left_eq box29424_6_gram27_right_eq box29424_6_gram28_checked box29424_6_gram29_checked

private def box29424_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram26_right.bind (run row29424Orientation.signs 32 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192913265b19281b26186216321a970a670a4708430813021308320a098b396a086b165a684658461749043b192a0829082a672973291329281a4715471b26175419621862194217340634032407140843083203210b196b1656584a284617470627642604291329681928197613241973196218621602173408140714021408420))).map Grid.toRows)
private def box29424_6_gram32_run0 : Option (Grid 12) := box29424_6_gram32_run0Rows.map Grid.ofRows
private theorem box29424_6_gram32_run0_eq : (box29424_6_gram26_right.bind (run row29424Orientation.signs 32 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192913265b19281b26186216321a970a670a4708430813021308320a098b396a086b165a684658461749043b192a0829082a672973291329281a4715471b26175419621862194217340634032407140843083203210b196b1656584a284617470627642604291329681928197613241973196218621602173408140714021408420)) = box29424_6_gram32_run0 := by decide +kernel

private def box29424_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram32_run0.bind (run row29424Orientation.signs 32 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192913265b19281b26186216321a970a670a4708430813021308320a098b396a086b165a684658461749043b192a0829082a672973291329281a4715471b2617541))).map Grid.toRows)
private def box29424_6_gram32_run32 : Option (Grid 12) := box29424_6_gram32_run32Rows.map Grid.ofRows
private theorem box29424_6_gram32_run32_eq : (box29424_6_gram32_run0.bind (run row29424Orientation.signs 32 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192913265b19281b26186216321a970a670a4708430813021308320a098b396a086b165a684658461749043b192a0829082a672973291329281a4715471b2617541)) = box29424_6_gram32_run32 := by decide +kernel

private def box29424_6_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram32_run32.bind (run row29424Orientation.signs 32 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192))).map Grid.toRows)
private def box29424_6_gram32_run64 : Option (Grid 12) := box29424_6_gram32_run64Rows.map Grid.ofRows
private theorem box29424_6_gram32_run64_eq : (box29424_6_gram32_run32.bind (run row29424Orientation.signs 32 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192)) = box29424_6_gram32_run64 := by decide +kernel

private def box29424_6_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram32_run64.bind (run row29424Orientation.signs 1 0x7165))).map Grid.toRows)
private def box29424_6_gram32_run96 : Option (Grid 12) := box29424_6_gram32_run96Rows.map Grid.ofRows
private theorem box29424_6_gram32_run96_eq : (box29424_6_gram32_run64.bind (run row29424Orientation.signs 1 0x7165)) = box29424_6_gram32_run96 := by decide +kernel

private theorem box29424_6_gram32_run : box29424_6_gram26_right.bind (run row29424Orientation.signs 97 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192913265b19281b26186216321a970a670a4708430813021308320a098b396a086b165a684658461749043b192a0829082a672973291329281a4715471b26175419621862194217340634032407140843083203210b196b1656584a284617470627642604291329681928197613241973196218621602173408140714021408420) = box29424_6_gram32_run96 :=
  run_from_eq row29424Orientation.signs 32 65 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192913265b19281b26186216321a970a670a4708430813021308320a098b396a086b165a684658461749043b192a0829082a672973291329281a4715471b26175419621862194217340634032407140843083203210b196b1656584a284617470627642604291329681928197613241973196218621602173408140714021408420 box29424_6_gram32_run0_eq (run_from_eq row29424Orientation.signs 32 33 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192913265b19281b26186216321a970a670a4708430813021308320a098b396a086b165a684658461749043b192a0829082a672973291329281a4715471b2617541 box29424_6_gram32_run32_eq (run_from_eq row29424Orientation.signs 32 1 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192 box29424_6_gram32_run64_eq (box29424_6_gram32_run96_eq)))

def box29424_6_gram32 : Tree 12 := .close 97 0x7165657476b375b365b3b7a375a3b763ba53b753b392a3729281756154615361b261a261a6516321a67021303210a398a198a186b165a684a08465b3b763b392b192913265b19281b26186216321a970a670a4708430813021308320a098b396a086b165a684658461749043b192a0829082a672973291329281a4715471b26175419621862194217340634032407140843083203210b196b1656584a284617470627642604291329681928197613241973196218621602173408140714021408420
private theorem box29424_6_gram32_checked : box29424_6_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram32_run (by decide +kernel)

def box29424_6_gram26 : Tree 12 := .split 26 0x70829281874081406174217470828472874071407082847287408130708284728341874081407082847287408472876084208120 2 4 (-120663147192119) box29424_6_gram27 box29424_6_gram32
private theorem box29424_6_gram26_checked : box29424_6_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box29424_6_gram26_run box29424_6_gram26_left_eq box29424_6_gram26_right_eq box29424_6_gram27_checked box29424_6_gram32_checked

private def box29424_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram25_right.bind (run row29424Orientation.signs 8 0x90829681928181408472873081308320))).map Grid.toRows)
private def box29424_6_gram33_run0 : Option (Grid 12) := box29424_6_gram33_run0Rows.map Grid.ofRows
private theorem box29424_6_gram33_run0_eq : (box29424_6_gram25_right.bind (run row29424Orientation.signs 8 0x90829681928181408472873081308320)) = box29424_6_gram33_run0 := by decide +kernel

private theorem box29424_6_gram33_run : box29424_6_gram25_right.bind (run row29424Orientation.signs 8 0x90829681928181408472873081308320) = box29424_6_gram33_run0 :=
  box29424_6_gram33_run0_eq

private def box29424_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram33_run0 0 0 2 4 (-120663147192119) false).map Grid.toRows)
private def box29424_6_gram33_left : Option (Grid 12) := box29424_6_gram33_leftRows.map Grid.ofRows
private theorem box29424_6_gram33_left_eq : splitChild? row29424Orientation.signs box29424_6_gram33_run0 0 0 2 4 (-120663147192119) false = box29424_6_gram33_left := by decide +kernel

private def box29424_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram33_run0 0 0 2 4 (-120663147192119) true).map Grid.toRows)
private def box29424_6_gram33_right : Option (Grid 12) := box29424_6_gram33_rightRows.map Grid.ofRows
private theorem box29424_6_gram33_right_eq : splitChild? row29424Orientation.signs box29424_6_gram33_run0 0 0 2 4 (-120663147192119) true = box29424_6_gram33_right := by decide +kernel

private def box29424_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram33_left.bind (run row29424Orientation.signs 15 0x832181408130847283729761876197319621734061742174716276423240))).map Grid.toRows)
private def box29424_6_gram34_run0 : Option (Grid 12) := box29424_6_gram34_run0Rows.map Grid.ofRows
private theorem box29424_6_gram34_run0_eq : (box29424_6_gram33_left.bind (run row29424Orientation.signs 15 0x832181408130847283729761876197319621734061742174716276423240)) = box29424_6_gram34_run0 := by decide +kernel

private theorem box29424_6_gram34_run : box29424_6_gram33_left.bind (run row29424Orientation.signs 15 0x832181408130847283729761876197319621734061742174716276423240) = box29424_6_gram34_run0 :=
  box29424_6_gram34_run0_eq

private def box29424_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram34_run0 0 0 0 8 (195507251877811) false).map Grid.toRows)
private def box29424_6_gram34_left : Option (Grid 12) := box29424_6_gram34_leftRows.map Grid.ofRows
private theorem box29424_6_gram34_left_eq : splitChild? row29424Orientation.signs box29424_6_gram34_run0 0 0 0 8 (195507251877811) false = box29424_6_gram34_left := by decide +kernel

private def box29424_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram34_run0 0 0 0 8 (195507251877811) true).map Grid.toRows)
private def box29424_6_gram34_right : Option (Grid 12) := box29424_6_gram34_rightRows.map Grid.ofRows
private theorem box29424_6_gram34_right_eq : splitChild? row29424Orientation.signs box29424_6_gram34_run0 0 0 0 8 (195507251877811) true = box29424_6_gram34_right := by decide +kernel

private def box29424_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram34_left.bind (run row29424Orientation.signs 11 0xb1656584617421747140708291329281874081308420))).map Grid.toRows)
private def box29424_6_gram35_run0 : Option (Grid 12) := box29424_6_gram35_run0Rows.map Grid.ofRows
private theorem box29424_6_gram35_run0_eq : (box29424_6_gram34_left.bind (run row29424Orientation.signs 11 0xb1656584617421747140708291329281874081308420)) = box29424_6_gram35_run0 := by decide +kernel

private theorem box29424_6_gram35_run : box29424_6_gram34_left.bind (run row29424Orientation.signs 11 0xb1656584617421747140708291329281874081308420) = box29424_6_gram35_run0 :=
  box29424_6_gram35_run0_eq

private def box29424_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram35_run0 0 0 2 4 (-129951751047990) false).map Grid.toRows)
private def box29424_6_gram35_left : Option (Grid 12) := box29424_6_gram35_leftRows.map Grid.ofRows
private theorem box29424_6_gram35_left_eq : splitChild? row29424Orientation.signs box29424_6_gram35_run0 0 0 2 4 (-129951751047990) false = box29424_6_gram35_left := by decide +kernel

private def box29424_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram35_run0 0 0 2 4 (-129951751047990) true).map Grid.toRows)
private def box29424_6_gram35_right : Option (Grid 12) := box29424_6_gram35_rightRows.map Grid.ofRows
private theorem box29424_6_gram35_right_eq : splitChild? row29424Orientation.signs box29424_6_gram35_run0 0 0 2 4 (-129951751047990) true = box29424_6_gram35_right := by decide +kernel

private def box29424_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram35_left.bind (run row29424Orientation.signs 32 0xb1a5ba84ba51a470a198a098b196b486a9829132b89196819281a471b86181408130a287b196a186a6846174217483929082a6728672847271628742764270429132968192818621324081408420))).map Grid.toRows)
private def box29424_6_gram36_run0 : Option (Grid 12) := box29424_6_gram36_run0Rows.map Grid.ofRows
private theorem box29424_6_gram36_run0_eq : (box29424_6_gram35_left.bind (run row29424Orientation.signs 32 0xb1a5ba84ba51a470a198a098b196b486a9829132b89196819281a471b86181408130a287b196a186a6846174217483929082a6728672847271628742764270429132968192818621324081408420)) = box29424_6_gram36_run0 := by decide +kernel

private def box29424_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram36_run0.bind (run row29424Orientation.signs 7 0xb1a5ba84ba51a470a198a098b196))).map Grid.toRows)
private def box29424_6_gram36_run32 : Option (Grid 12) := box29424_6_gram36_run32Rows.map Grid.ofRows
private theorem box29424_6_gram36_run32_eq : (box29424_6_gram36_run0.bind (run row29424Orientation.signs 7 0xb1a5ba84ba51a470a198a098b196)) = box29424_6_gram36_run32 := by decide +kernel

private theorem box29424_6_gram36_run : box29424_6_gram35_left.bind (run row29424Orientation.signs 39 0xb1a5ba84ba51a470a198a098b196b486a9829132b89196819281a471b86181408130a287b196a186a6846174217483929082a6728672847271628742764270429132968192818621324081408420) = box29424_6_gram36_run32 :=
  run_from_eq row29424Orientation.signs 32 7 0xb1a5ba84ba51a470a198a098b196b486a9829132b89196819281a471b86181408130a287b196a186a6846174217483929082a6728672847271628742764270429132968192818621324081408420 box29424_6_gram36_run0_eq (box29424_6_gram36_run32_eq)

def box29424_6_gram36 : Tree 12 := .close 39 0xb1a5ba84ba51a470a198a098b196b486a9829132b89196819281a471b86181408130a287b196a186a6846174217483929082a6728672847271628742764270429132968192818621324081408420
private theorem box29424_6_gram36_checked : box29424_6_gram36.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram36_run (by decide +kernel)

private def box29424_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram35_right.bind (run row29424Orientation.signs 32 0xa198a16565b3b392b2919281a971a671b26163219740324071409430a186b165a6846584617497829082a67271627642704291329032928132418621b321814021408420))).map Grid.toRows)
private def box29424_6_gram37_run0 : Option (Grid 12) := box29424_6_gram37_run0Rows.map Grid.ofRows
private theorem box29424_6_gram37_run0_eq : (box29424_6_gram35_right.bind (run row29424Orientation.signs 32 0xa198a16565b3b392b2919281a971a671b26163219740324071409430a186b165a6846584617497829082a67271627642704291329032928132418621b321814021408420)) = box29424_6_gram37_run0 := by decide +kernel

private def box29424_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram37_run0.bind (run row29424Orientation.signs 2 0xa198a165))).map Grid.toRows)
private def box29424_6_gram37_run32 : Option (Grid 12) := box29424_6_gram37_run32Rows.map Grid.ofRows
private theorem box29424_6_gram37_run32_eq : (box29424_6_gram37_run0.bind (run row29424Orientation.signs 2 0xa198a165)) = box29424_6_gram37_run32 := by decide +kernel

private theorem box29424_6_gram37_run : box29424_6_gram35_right.bind (run row29424Orientation.signs 34 0xa198a16565b3b392b2919281a971a671b26163219740324071409430a186b165a6846584617497829082a67271627642704291329032928132418621b321814021408420) = box29424_6_gram37_run32 :=
  run_from_eq row29424Orientation.signs 32 2 0xa198a16565b3b392b2919281a971a671b26163219740324071409430a186b165a6846584617497829082a67271627642704291329032928132418621b321814021408420 box29424_6_gram37_run0_eq (box29424_6_gram37_run32_eq)

def box29424_6_gram37 : Tree 12 := .close 34 0xa198a16565b3b392b2919281a971a671b26163219740324071409430a186b165a6846584617497829082a67271627642704291329032928132418621b321814021408420
private theorem box29424_6_gram37_checked : box29424_6_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram37_run (by decide +kernel)

def box29424_6_gram35 : Tree 12 := .split 11 0xb1656584617421747140708291329281874081308420 2 4 (-129951751047990) box29424_6_gram36 box29424_6_gram37
private theorem box29424_6_gram35_checked : box29424_6_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box29424_6_gram35_run box29424_6_gram35_left_eq box29424_6_gram35_right_eq box29424_6_gram36_checked box29424_6_gram37_checked

private def box29424_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram34_right.bind (run row29424Orientation.signs 20 0x94308430813083929082948192818430813091329281908383929132928183408140843081308420))).map Grid.toRows)
private def box29424_6_gram38_run0 : Option (Grid 12) := box29424_6_gram38_run0Rows.map Grid.ofRows
private theorem box29424_6_gram38_run0_eq : (box29424_6_gram34_right.bind (run row29424Orientation.signs 20 0x94308430813083929082948192818430813091329281908383929132928183408140843081308420)) = box29424_6_gram38_run0 := by decide +kernel

private theorem box29424_6_gram38_run : box29424_6_gram34_right.bind (run row29424Orientation.signs 20 0x94308430813083929082948192818430813091329281908383929132928183408140843081308420) = box29424_6_gram38_run0 :=
  box29424_6_gram38_run0_eq

private def box29424_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram38_run0 0 0 2 4 (-129951751047990) false).map Grid.toRows)
private def box29424_6_gram38_left : Option (Grid 12) := box29424_6_gram38_leftRows.map Grid.ofRows
private theorem box29424_6_gram38_left_eq : splitChild? row29424Orientation.signs box29424_6_gram38_run0 0 0 2 4 (-129951751047990) false = box29424_6_gram38_left := by decide +kernel

private def box29424_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram38_run0 0 0 2 4 (-129951751047990) true).map Grid.toRows)
private def box29424_6_gram38_right : Option (Grid 12) := box29424_6_gram38_rightRows.map Grid.ofRows
private theorem box29424_6_gram38_right_eq : splitChild? row29424Orientation.signs box29424_6_gram38_run0 0 0 2 4 (-129951751047990) true = box29424_6_gram38_right := by decide +kernel

private def box29424_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram38_left.bind (run row29424Orientation.signs 32 0xb1a5ba84ba51a470a198a098b486b186b891a971a471b861b196a186b165a68465846174a98297829082a6728672874297329132968192818140714084308130a287a284617421748392867284727162874276427042913232408420))).map Grid.toRows)
private def box29424_6_gram39_run0 : Option (Grid 12) := box29424_6_gram39_run0Rows.map Grid.ofRows
private theorem box29424_6_gram39_run0_eq : (box29424_6_gram38_left.bind (run row29424Orientation.signs 32 0xb1a5ba84ba51a470a198a098b486b186b891a971a471b861b196a186b165a68465846174a98297829082a6728672874297329132968192818140714084308130a287a284617421748392867284727162874276427042913232408420)) = box29424_6_gram39_run0 := by decide +kernel

private def box29424_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram39_run0.bind (run row29424Orientation.signs 14 0xb1a5ba84ba51a470a198a098b486b186b891a971a471b861b196a186))).map Grid.toRows)
private def box29424_6_gram39_run32 : Option (Grid 12) := box29424_6_gram39_run32Rows.map Grid.ofRows
private theorem box29424_6_gram39_run32_eq : (box29424_6_gram39_run0.bind (run row29424Orientation.signs 14 0xb1a5ba84ba51a470a198a098b486b186b891a971a471b861b196a186)) = box29424_6_gram39_run32 := by decide +kernel

private theorem box29424_6_gram39_run : box29424_6_gram38_left.bind (run row29424Orientation.signs 46 0xb1a5ba84ba51a470a198a098b486b186b891a971a471b861b196a186b165a68465846174a98297829082a6728672874297329132968192818140714084308130a287a284617421748392867284727162874276427042913232408420) = box29424_6_gram39_run32 :=
  run_from_eq row29424Orientation.signs 32 14 0xb1a5ba84ba51a470a198a098b486b186b891a971a471b861b196a186b165a68465846174a98297829082a6728672874297329132968192818140714084308130a287a284617421748392867284727162874276427042913232408420 box29424_6_gram39_run0_eq (box29424_6_gram39_run32_eq)

def box29424_6_gram39 : Tree 12 := .close 46 0xb1a5ba84ba51a470a198a098b486b186b891a971a471b861b196a186b165a68465846174a98297829082a6728672874297329132968192818140714084308130a287a284617421748392867284727162874276427042913232408420
private theorem box29424_6_gram39_checked : box29424_6_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram39_run (by decide +kernel)

private def box29424_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram38_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b792b392a392a192a382a972a672a3729132b29196819281b261734196218621b32163219740324071402140943081302130a3983298a287b165a6846584a2846174876491439043839297829082716270628742764270426042948192813280834081408420))).map Grid.toRows)
private def box29424_6_gram40_run0 : Option (Grid 12) := box29424_6_gram40_run0Rows.map Grid.ofRows
private theorem box29424_6_gram40_run0_eq : (box29424_6_gram38_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b792b392a392a192a382a972a672a3729132b29196819281b261734196218621b32163219740324071402140943081302130a3983298a287b165a6846584a2846174876491439043839297829082716270628742764270426042948192813280834081408420)) = box29424_6_gram40_run0 := by decide +kernel

private def box29424_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram40_run0.bind (run row29424Orientation.signs 24 0x91b6b1a5ba73ba63b763b792b392a392a192a382a972a672a3729132b29196819281b261734196218621b32163219740))).map Grid.toRows)
private def box29424_6_gram40_run32 : Option (Grid 12) := box29424_6_gram40_run32Rows.map Grid.ofRows
private theorem box29424_6_gram40_run32_eq : (box29424_6_gram40_run0.bind (run row29424Orientation.signs 24 0x91b6b1a5ba73ba63b763b792b392a392a192a382a972a672a3729132b29196819281b261734196218621b32163219740)) = box29424_6_gram40_run32 := by decide +kernel

private theorem box29424_6_gram40_run : box29424_6_gram38_right.bind (run row29424Orientation.signs 56 0x91b6b1a5ba73ba63b763b792b392a392a192a382a972a672a3729132b29196819281b261734196218621b32163219740324071402140943081302130a3983298a287b165a6846584a2846174876491439043839297829082716270628742764270426042948192813280834081408420) = box29424_6_gram40_run32 :=
  run_from_eq row29424Orientation.signs 32 24 0x91b6b1a5ba73ba63b763b792b392a392a192a382a972a672a3729132b29196819281b261734196218621b32163219740324071402140943081302130a3983298a287b165a6846584a2846174876491439043839297829082716270628742764270426042948192813280834081408420 box29424_6_gram40_run0_eq (box29424_6_gram40_run32_eq)

def box29424_6_gram40 : Tree 12 := .close 56 0x91b6b1a5ba73ba63b763b792b392a392a192a382a972a672a3729132b29196819281b261734196218621b32163219740324071402140943081302130a3983298a287b165a6846584a2846174876491439043839297829082716270628742764270426042948192813280834081408420
private theorem box29424_6_gram40_checked : box29424_6_gram40.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram40_run (by decide +kernel)

def box29424_6_gram38 : Tree 12 := .split 20 0x94308430813083929082948192818430813091329281908383929132928183408140843081308420 2 4 (-129951751047990) box29424_6_gram39 box29424_6_gram40
private theorem box29424_6_gram38_checked : box29424_6_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram38_run box29424_6_gram38_left_eq box29424_6_gram38_right_eq box29424_6_gram39_checked box29424_6_gram40_checked

def box29424_6_gram34 : Tree 12 := .split 15 0x832181408130847283729761876197319621734061742174716276423240 0 8 (195507251877811) box29424_6_gram35 box29424_6_gram38
private theorem box29424_6_gram34_checked : box29424_6_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box29424_6_gram34_run box29424_6_gram34_left_eq box29424_6_gram34_right_eq box29424_6_gram35_checked box29424_6_gram38_checked

private def box29424_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram33_right.bind (run row29424Orientation.signs 32 0xa431a470a398a198a165a984a684a08465b384939143b3928672813265b19281b2619421b3216321a970a4709740324094303210a098a186a086b165a68465846174876491439043b1929782a0829082a672a47270626042913294819281b2613241862160218740834071402140943084308130b165a28461742174904390827642704265819481928183419041948081408420))).map Grid.toRows)
private def box29424_6_gram41_run0 : Option (Grid 12) := box29424_6_gram41_run0Rows.map Grid.ofRows
private theorem box29424_6_gram41_run0_eq : (box29424_6_gram33_right.bind (run row29424Orientation.signs 32 0xa431a470a398a198a165a984a684a08465b384939143b3928672813265b19281b2619421b3216321a970a4709740324094303210a098a186a086b165a68465846174876491439043b1929782a0829082a672a47270626042913294819281b2613241862160218740834071402140943084308130b165a28461742174904390827642704265819481928183419041948081408420)) = box29424_6_gram41_run0 := by decide +kernel

private def box29424_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram41_run0.bind (run row29424Orientation.signs 32 0xa431a470a398a198a165a984a684a08465b384939143b3928672813265b19281b2619421b3216321a970a4709740324094303210a098a186a086b165a68465846174876491439043b1929782a0829082a672a472))).map Grid.toRows)
private def box29424_6_gram41_run32 : Option (Grid 12) := box29424_6_gram41_run32Rows.map Grid.ofRows
private theorem box29424_6_gram41_run32_eq : (box29424_6_gram41_run0.bind (run row29424Orientation.signs 32 0xa431a470a398a198a165a984a684a08465b384939143b3928672813265b19281b2619421b3216321a970a4709740324094303210a098a186a086b165a68465846174876491439043b1929782a0829082a672a472)) = box29424_6_gram41_run32 := by decide +kernel

private def box29424_6_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram41_run32.bind (run row29424Orientation.signs 10 0xa431a470a398a198a165a984a684a08465b38493))).map Grid.toRows)
private def box29424_6_gram41_run64 : Option (Grid 12) := box29424_6_gram41_run64Rows.map Grid.ofRows
private theorem box29424_6_gram41_run64_eq : (box29424_6_gram41_run32.bind (run row29424Orientation.signs 10 0xa431a470a398a198a165a984a684a08465b38493)) = box29424_6_gram41_run64 := by decide +kernel

private theorem box29424_6_gram41_run : box29424_6_gram33_right.bind (run row29424Orientation.signs 74 0xa431a470a398a198a165a984a684a08465b384939143b3928672813265b19281b2619421b3216321a970a4709740324094303210a098a186a086b165a68465846174876491439043b1929782a0829082a672a47270626042913294819281b2613241862160218740834071402140943084308130b165a28461742174904390827642704265819481928183419041948081408420) = box29424_6_gram41_run64 :=
  run_from_eq row29424Orientation.signs 32 42 0xa431a470a398a198a165a984a684a08465b384939143b3928672813265b19281b2619421b3216321a970a4709740324094303210a098a186a086b165a68465846174876491439043b1929782a0829082a672a47270626042913294819281b2613241862160218740834071402140943084308130b165a28461742174904390827642704265819481928183419041948081408420 box29424_6_gram41_run0_eq (run_from_eq row29424Orientation.signs 32 10 0xa431a470a398a198a165a984a684a08465b384939143b3928672813265b19281b2619421b3216321a970a4709740324094303210a098a186a086b165a68465846174876491439043b1929782a0829082a672a472 box29424_6_gram41_run32_eq (box29424_6_gram41_run64_eq))

def box29424_6_gram41 : Tree 12 := .close 74 0xa431a470a398a198a165a984a684a08465b384939143b3928672813265b19281b2619421b3216321a970a4709740324094303210a098a186a086b165a68465846174876491439043b1929782a0829082a672a47270626042913294819281b2613241862160218740834071402140943084308130b165a28461742174904390827642704265819481928183419041948081408420
private theorem box29424_6_gram41_checked : box29424_6_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram41_run (by decide +kernel)

def box29424_6_gram33 : Tree 12 := .split 8 0x90829681928181408472873081308320 2 4 (-120663147192119) box29424_6_gram34 box29424_6_gram41
private theorem box29424_6_gram33_checked : box29424_6_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram33_run box29424_6_gram33_left_eq box29424_6_gram33_right_eq box29424_6_gram34_checked box29424_6_gram41_checked

def box29424_6_gram25 : Tree 12 := .split 5 0x92616021617421747642 0 8 (184640569268579) box29424_6_gram26 box29424_6_gram33
private theorem box29424_6_gram25_checked : box29424_6_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram25_run box29424_6_gram25_left_eq box29424_6_gram25_right_eq box29424_6_gram26_checked box29424_6_gram33_checked

def box29424_6_gram23 : Tree 12 := .split 0 0x0 2 4 (-139240354903860) box29424_6_gram24 box29424_6_gram25
theorem box29424_6_gram23_checked : box29424_6_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram23_run box29424_6_gram23_left_eq box29424_6_gram23_right_eq box29424_6_gram24_checked box29424_6_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
