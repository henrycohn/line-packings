module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram721_run : box17503_6_gram705_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram705_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram705_right

private def box17503_6_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram705_right 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram721_left : Option (Grid 11) := box17503_6_gram721_leftRows.map Grid.ofRows
private theorem box17503_6_gram721_left_eq : splitChild? row17503Orientation.signs box17503_6_gram705_right 0 0 1 8 (123295766157314) false = box17503_6_gram721_left := by decide +kernel

private def box17503_6_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram705_right 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram721_right : Option (Grid 11) := box17503_6_gram721_rightRows.map Grid.ofRows
private theorem box17503_6_gram721_right_eq : splitChild? row17503Orientation.signs box17503_6_gram705_right 0 0 1 8 (123295766157314) true = box17503_6_gram721_right := by decide +kernel

private def box17503_6_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram721_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram722_run0 : Option (Grid 11) := box17503_6_gram722_run0Rows.map Grid.ofRows
private theorem box17503_6_gram722_run0_eq : (box17503_6_gram721_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram722_run0 := by decide +kernel

private theorem box17503_6_gram722_run : box17503_6_gram721_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram722_run0 :=
  box17503_6_gram722_run0_eq

private def box17503_6_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram722_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram722_left : Option (Grid 11) := box17503_6_gram722_leftRows.map Grid.ofRows
private theorem box17503_6_gram722_left_eq : splitChild? row17503Orientation.signs box17503_6_gram722_run0 0 0 1 10 (159067640473903) false = box17503_6_gram722_left := by decide +kernel

private def box17503_6_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram722_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram722_right : Option (Grid 11) := box17503_6_gram722_rightRows.map Grid.ofRows
private theorem box17503_6_gram722_right_eq : splitChild? row17503Orientation.signs box17503_6_gram722_run0 0 0 1 10 (159067640473903) true = box17503_6_gram722_right := by decide +kernel

private def box17503_6_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram722_left.bind (run row17503Orientation.signs 8 0xa041a9819381408191a451a484a1a981))).map Grid.toRows)
private def box17503_6_gram723_run0 : Option (Grid 11) := box17503_6_gram723_run0Rows.map Grid.ofRows
private theorem box17503_6_gram723_run0_eq : (box17503_6_gram722_left.bind (run row17503Orientation.signs 8 0xa041a9819381408191a451a484a1a981)) = box17503_6_gram723_run0 := by decide +kernel

private theorem box17503_6_gram723_run : box17503_6_gram722_left.bind (run row17503Orientation.signs 8 0xa041a9819381408191a451a484a1a981) = box17503_6_gram723_run0 :=
  box17503_6_gram723_run0_eq

private def box17503_6_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram723_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram723_left : Option (Grid 11) := box17503_6_gram723_leftRows.map Grid.ofRows
private theorem box17503_6_gram723_left_eq : splitChild? row17503Orientation.signs box17503_6_gram723_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram723_left := by decide +kernel

private def box17503_6_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram723_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram723_right : Option (Grid 11) := box17503_6_gram723_rightRows.map Grid.ofRows
private theorem box17503_6_gram723_right_eq : splitChild? row17503Orientation.signs box17503_6_gram723_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram723_right := by decide +kernel

private def box17503_6_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram723_left.bind (run row17503Orientation.signs 8 0x4251605254a19031215091a851a850a882a5a081))).map Grid.toRows)
private def box17503_6_gram724_run0 : Option (Grid 11) := box17503_6_gram724_run0Rows.map Grid.ofRows
private theorem box17503_6_gram724_run0_eq : (box17503_6_gram723_left.bind (run row17503Orientation.signs 8 0x4251605254a19031215091a851a850a882a5a081)) = box17503_6_gram724_run0 := by decide +kernel

private def box17503_6_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram724_run0.bind (run row17503Orientation.signs 2 0x42516052))).map Grid.toRows)
private def box17503_6_gram724_run8 : Option (Grid 11) := box17503_6_gram724_run8Rows.map Grid.ofRows
private theorem box17503_6_gram724_run8_eq : (box17503_6_gram724_run0.bind (run row17503Orientation.signs 2 0x42516052)) = box17503_6_gram724_run8 := by decide +kernel

private theorem box17503_6_gram724_run : box17503_6_gram723_left.bind (run row17503Orientation.signs 10 0x4251605254a19031215091a851a850a882a5a081) = box17503_6_gram724_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4251605254a19031215091a851a850a882a5a081 box17503_6_gram724_run0_eq (box17503_6_gram724_run8_eq)

private def box17503_6_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram724_run8 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram724_left : Option (Grid 11) := box17503_6_gram724_leftRows.map Grid.ofRows
private theorem box17503_6_gram724_left_eq : splitChild? row17503Orientation.signs box17503_6_gram724_run8 0 0 1 8 (110973928951480) false = box17503_6_gram724_left := by decide +kernel

private def box17503_6_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram724_run8 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram724_right : Option (Grid 11) := box17503_6_gram724_rightRows.map Grid.ofRows
private theorem box17503_6_gram724_right_eq : splitChild? row17503Orientation.signs box17503_6_gram724_run8 0 0 1 8 (110973928951480) true = box17503_6_gram724_right := by decide +kernel

private def box17503_6_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram724_left.bind (run row17503Orientation.signs 8 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a193814381908182a0638042802180a2504250215053a851a850a8918484a1a381a08140818031))).map Grid.toRows)
private def box17503_6_gram725_run0 : Option (Grid 11) := box17503_6_gram725_run0Rows.map Grid.ofRows
private theorem box17503_6_gram725_run0_eq : (box17503_6_gram724_left.bind (run row17503Orientation.signs 8 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a193814381908182a0638042802180a2504250215053a851a850a8918484a1a381a08140818031)) = box17503_6_gram725_run0 := by decide +kernel

private def box17503_6_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram725_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a193814381908182a0638042802180a2504250215053a8))).map Grid.toRows)
private def box17503_6_gram725_run8 : Option (Grid 11) := box17503_6_gram725_run8Rows.map Grid.ofRows
private theorem box17503_6_gram725_run8_eq : (box17503_6_gram725_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a193814381908182a0638042802180a2504250215053a8)) = box17503_6_gram725_run8 := by decide +kernel

private def box17503_6_gram725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram725_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a1938143819081))).map Grid.toRows)
private def box17503_6_gram725_run16 : Option (Grid 11) := box17503_6_gram725_run16Rows.map Grid.ofRows
private theorem box17503_6_gram725_run16_eq : (box17503_6_gram725_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a1938143819081)) = box17503_6_gram725_run16 := by decide +kernel

private def box17503_6_gram725_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram725_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a164802130a9206420321032a942982198a285))).map Grid.toRows)
private def box17503_6_gram725_run24 : Option (Grid 11) := box17503_6_gram725_run24Rows.map Grid.ofRows
private theorem box17503_6_gram725_run24_eq : (box17503_6_gram725_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a164802130a9206420321032a942982198a285)) = box17503_6_gram725_run24 := by decide +kernel

private def box17503_6_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram725_run24.bind (run row17503Orientation.signs 5 0x9642643292a142a16480))).map Grid.toRows)
private def box17503_6_gram725_run32 : Option (Grid 11) := box17503_6_gram725_run32Rows.map Grid.ofRows
private theorem box17503_6_gram725_run32_eq : (box17503_6_gram725_run24.bind (run row17503Orientation.signs 5 0x9642643292a142a16480)) = box17503_6_gram725_run32 := by decide +kernel

private theorem box17503_6_gram725_run : box17503_6_gram724_left.bind (run row17503Orientation.signs 37 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a193814381908182a0638042802180a2504250215053a851a850a8918484a1a381a08140818031) = box17503_6_gram725_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a193814381908182a0638042802180a2504250215053a851a850a8918484a1a381a08140818031 box17503_6_gram725_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a193814381908182a0638042802180a2504250215053a8 box17503_6_gram725_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a1938143819081 box17503_6_gram725_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9642643292a142a164802130a9206420321032a942982198a285 box17503_6_gram725_run24_eq (box17503_6_gram725_run32_eq))))

def box17503_6_gram725 : Tree 11 := .close 37 0x9642643292a142a164802130a9206420321032a942982198a2859285a9439543906254a193814381908182a0638042802180a2504250215053a851a850a8918484a1a381a08140818031
private theorem box17503_6_gram725_checked : box17503_6_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram724_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram725_run (by decide +kernel)

private def box17503_6_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram724_right.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9a28591a4a9439381438182a02180a250215091a851a850a891a484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram726_run0 : Option (Grid 11) := box17503_6_gram726_run0Rows.map Grid.ofRows
private theorem box17503_6_gram726_run0_eq : (box17503_6_gram724_right.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9a28591a4a9439381438182a02180a250215091a851a850a891a484a1a381a0818031)) = box17503_6_gram726_run0 := by decide +kernel

private def box17503_6_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram726_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9a28591a4a9439381438182a02180a2502150))).map Grid.toRows)
private def box17503_6_gram726_run8 : Option (Grid 11) := box17503_6_gram726_run8Rows.map Grid.ofRows
private theorem box17503_6_gram726_run8_eq : (box17503_6_gram726_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9a28591a4a9439381438182a02180a2502150)) = box17503_6_gram726_run8 := by decide +kernel

private def box17503_6_gram726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram726_run8.bind (run row17503Orientation.signs 6 0xa9212130321032a921a9a285))).map Grid.toRows)
private def box17503_6_gram726_run16 : Option (Grid 11) := box17503_6_gram726_run16Rows.map Grid.ofRows
private theorem box17503_6_gram726_run16_eq : (box17503_6_gram726_run8.bind (run row17503Orientation.signs 6 0xa9212130321032a921a9a285)) = box17503_6_gram726_run16 := by decide +kernel

private theorem box17503_6_gram726_run : box17503_6_gram724_right.bind (run row17503Orientation.signs 22 0xa9212130321032a921a9a28591a4a9439381438182a02180a250215091a851a850a891a484a1a381a0818031) = box17503_6_gram726_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa9212130321032a921a9a28591a4a9439381438182a02180a250215091a851a850a891a484a1a381a0818031 box17503_6_gram726_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa9212130321032a921a9a28591a4a9439381438182a02180a2502150 box17503_6_gram726_run8_eq (box17503_6_gram726_run16_eq))

def box17503_6_gram726 : Tree 11 := .close 22 0xa9212130321032a921a9a28591a4a9439381438182a02180a250215091a851a850a891a484a1a381a0818031
private theorem box17503_6_gram726_checked : box17503_6_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram724_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram726_run (by decide +kernel)

def box17503_6_gram724 : Tree 11 := .split 10 0x4251605254a19031215091a851a850a882a5a081 1 8 (110973928951480) box17503_6_gram725 box17503_6_gram726
private theorem box17503_6_gram724_checked : box17503_6_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram723_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram724_run box17503_6_gram724_left_eq box17503_6_gram724_right_eq box17503_6_gram725_checked box17503_6_gram726_checked

private def box17503_6_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram723_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a14381a25153a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_6_gram727_run0 : Option (Grid 11) := box17503_6_gram727_run0Rows.map Grid.ofRows
private theorem box17503_6_gram727_run0_eq : (box17503_6_gram723_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a14381a25153a851a850a884a1a381a081)) = box17503_6_gram727_run0 := by decide +kernel

private def box17503_6_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram727_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a1))).map Grid.toRows)
private def box17503_6_gram727_run8 : Option (Grid 11) := box17503_6_gram727_run8Rows.map Grid.ofRows
private theorem box17503_6_gram727_run8_eq : (box17503_6_gram727_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a1)) = box17503_6_gram727_run8 := by decide +kernel

private def box17503_6_gram727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram727_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9419031))).map Grid.toRows)
private def box17503_6_gram727_run16 : Option (Grid 11) := box17503_6_gram727_run16Rows.map Grid.ofRows
private theorem box17503_6_gram727_run16_eq : (box17503_6_gram727_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9419031)) = box17503_6_gram727_run16 := by decide +kernel

private theorem box17503_6_gram727_run : box17503_6_gram723_right.bind (run row17503Orientation.signs 22 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a14381a25153a851a850a884a1a381a081) = box17503_6_gram727_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a14381a25153a851a850a884a1a381a081 box17503_6_gram727_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a1 box17503_6_gram727_run8_eq (box17503_6_gram727_run16_eq))

def box17503_6_gram727 : Tree 11 := .close 22 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a14381a25153a851a850a884a1a381a081
private theorem box17503_6_gram727_checked : box17503_6_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram723_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram727_run (by decide +kernel)

def box17503_6_gram723 : Tree 11 := .split 8 0xa041a9819381408191a451a484a1a981 8 10 (-108188775249351) box17503_6_gram724 box17503_6_gram727
private theorem box17503_6_gram723_checked : box17503_6_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram722_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram723_run box17503_6_gram723_left_eq box17503_6_gram723_right_eq box17503_6_gram724_checked box17503_6_gram727_checked

private def box17503_6_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram722_right.bind (run row17503Orientation.signs 8 0x504354a193814381408153a851a891a451a484a1a981a381a031))).map Grid.toRows)
private def box17503_6_gram728_run0 : Option (Grid 11) := box17503_6_gram728_run0Rows.map Grid.ofRows
private theorem box17503_6_gram728_run0_eq : (box17503_6_gram722_right.bind (run row17503Orientation.signs 8 0x504354a193814381408153a851a891a451a484a1a981a381a031)) = box17503_6_gram728_run0 := by decide +kernel

private def box17503_6_gram728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram728_run0.bind (run row17503Orientation.signs 5 0x504354a1938143814081))).map Grid.toRows)
private def box17503_6_gram728_run8 : Option (Grid 11) := box17503_6_gram728_run8Rows.map Grid.ofRows
private theorem box17503_6_gram728_run8_eq : (box17503_6_gram728_run0.bind (run row17503Orientation.signs 5 0x504354a1938143814081)) = box17503_6_gram728_run8 := by decide +kernel

private theorem box17503_6_gram728_run : box17503_6_gram722_right.bind (run row17503Orientation.signs 13 0x504354a193814381408153a851a891a451a484a1a981a381a031) = box17503_6_gram728_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x504354a193814381408153a851a891a451a484a1a981a381a031 box17503_6_gram728_run0_eq (box17503_6_gram728_run8_eq)

private def box17503_6_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram728_run8 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram728_left : Option (Grid 11) := box17503_6_gram728_leftRows.map Grid.ofRows
private theorem box17503_6_gram728_left_eq : splitChild? row17503Orientation.signs box17503_6_gram728_run8 0 0 8 10 (-108188775249351) false = box17503_6_gram728_left := by decide +kernel

private def box17503_6_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram728_run8 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram728_right : Option (Grid 11) := box17503_6_gram728_rightRows.map Grid.ofRows
private theorem box17503_6_gram728_right_eq : splitChild? row17503Orientation.signs box17503_6_gram728_run8 0 0 8 10 (-108188775249351) true = box17503_6_gram728_right := by decide +kernel

private def box17503_6_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram728_left.bind (run row17503Orientation.signs 8 0x6194903153a891a882a591a484a1a981a381))).map Grid.toRows)
private def box17503_6_gram729_run0 : Option (Grid 11) := box17503_6_gram729_run0Rows.map Grid.ofRows
private theorem box17503_6_gram729_run0_eq : (box17503_6_gram728_left.bind (run row17503Orientation.signs 8 0x6194903153a891a882a591a484a1a981a381)) = box17503_6_gram729_run0 := by decide +kernel

private def box17503_6_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram729_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_6_gram729_run8 : Option (Grid 11) := box17503_6_gram729_run8Rows.map Grid.ofRows
private theorem box17503_6_gram729_run8_eq : (box17503_6_gram729_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_6_gram729_run8 := by decide +kernel

private theorem box17503_6_gram729_run : box17503_6_gram728_left.bind (run row17503Orientation.signs 9 0x6194903153a891a882a591a484a1a981a381) = box17503_6_gram729_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x6194903153a891a882a591a484a1a981a381 box17503_6_gram729_run0_eq (box17503_6_gram729_run8_eq)

private def box17503_6_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram729_run8 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram729_left : Option (Grid 11) := box17503_6_gram729_leftRows.map Grid.ofRows
private theorem box17503_6_gram729_left_eq : splitChild? row17503Orientation.signs box17503_6_gram729_run8 0 0 1 8 (110973928951480) false = box17503_6_gram729_left := by decide +kernel

private def box17503_6_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram729_run8 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram729_right : Option (Grid 11) := box17503_6_gram729_rightRows.map Grid.ofRows
private theorem box17503_6_gram729_right_eq : splitChild? row17503Orientation.signs box17503_6_gram729_run8 0 0 1 8 (110973928951480) true = box17503_6_gram729_right := by decide +kernel

private def box17503_6_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram729_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a25050a884a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram730_run0 : Option (Grid 11) := box17503_6_gram730_run0Rows.map Grid.ofRows
private theorem box17503_6_gram730_run0_eq : (box17503_6_gram729_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a25050a884a1a381a0818031)) = box17503_6_gram730_run0 := by decide +kernel

private def box17503_6_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram730_run0.bind (run row17503Orientation.signs 7 0x312032a921a9a28591a4a9439381))).map Grid.toRows)
private def box17503_6_gram730_run8 : Option (Grid 11) := box17503_6_gram730_run8Rows.map Grid.ofRows
private theorem box17503_6_gram730_run8_eq : (box17503_6_gram730_run0.bind (run row17503Orientation.signs 7 0x312032a921a9a28591a4a9439381)) = box17503_6_gram730_run8 := by decide +kernel

private theorem box17503_6_gram730_run : box17503_6_gram729_left.bind (run row17503Orientation.signs 15 0x312032a921a9a28591a4a9439381438182a0a25050a884a1a381a0818031) = box17503_6_gram730_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a9a28591a4a9439381438182a0a25050a884a1a381a0818031 box17503_6_gram730_run0_eq (box17503_6_gram730_run8_eq)

def box17503_6_gram730 : Tree 11 := .close 15 0x312032a921a9a28591a4a9439381438182a0a25050a884a1a381a0818031
private theorem box17503_6_gram730_checked : box17503_6_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram729_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram730_run (by decide +kernel)

private def box17503_6_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram729_right.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a891a851a850a8a98591a495a354a37183a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram731_run0 : Option (Grid 11) := box17503_6_gram731_run0Rows.map Grid.ofRows
private theorem box17503_6_gram731_run0_eq : (box17503_6_gram729_right.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a891a851a850a8a98591a495a354a37183a94387a184a1a38193814381a0818031)) = box17503_6_gram731_run0 := by decide +kernel

private def box17503_6_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram731_run0.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a891a851a850a8a98591a495a354a37183))).map Grid.toRows)
private def box17503_6_gram731_run8 : Option (Grid 11) := box17503_6_gram731_run8Rows.map Grid.ofRows
private theorem box17503_6_gram731_run8_eq : (box17503_6_gram731_run0.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a891a851a850a8a98591a495a354a37183)) = box17503_6_gram731_run8 := by decide +kernel

private def box17503_6_gram731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram731_run8.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a8))).map Grid.toRows)
private def box17503_6_gram731_run16 : Option (Grid 11) := box17503_6_gram731_run16Rows.map Grid.ofRows
private theorem box17503_6_gram731_run16_eq : (box17503_6_gram731_run8.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a8)) = box17503_6_gram731_run16 := by decide +kernel

private def box17503_6_gram731_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram731_run16.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543))).map Grid.toRows)
private def box17503_6_gram731_run24 : Option (Grid 11) := box17503_6_gram731_run24Rows.map Grid.ofRows
private theorem box17503_6_gram731_run24_eq : (box17503_6_gram731_run16.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543)) = box17503_6_gram731_run24 := by decide +kernel

private def box17503_6_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram731_run24.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943905292a1849193819081a25164804280))).map Grid.toRows)
private def box17503_6_gram731_run32 : Option (Grid 11) := box17503_6_gram731_run32Rows.map Grid.ofRows
private theorem box17503_6_gram731_run32_eq : (box17503_6_gram731_run24.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943905292a1849193819081a25164804280)) = box17503_6_gram731_run32 := by decide +kernel

private def box17503_6_gram731_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram731_run32.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943))).map Grid.toRows)
private def box17503_6_gram731_run40 : Option (Grid 11) := box17503_6_gram731_run40Rows.map Grid.ofRows
private theorem box17503_6_gram731_run40_eq : (box17503_6_gram731_run32.bind (run row17503Orientation.signs 8 0x928082409230321032a921a942968295a253a943)) = box17503_6_gram731_run40 := by decide +kernel

private def box17503_6_gram731_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram731_run40.bind (run row17503Orientation.signs 2 0x92808240))).map Grid.toRows)
private def box17503_6_gram731_run48 : Option (Grid 11) := box17503_6_gram731_run48Rows.map Grid.ofRows
private theorem box17503_6_gram731_run48_eq : (box17503_6_gram731_run40.bind (run row17503Orientation.signs 2 0x92808240)) = box17503_6_gram731_run48 := by decide +kernel

private theorem box17503_6_gram731_run : box17503_6_gram729_right.bind (run row17503Orientation.signs 50 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a891a851a850a8a98591a495a354a37183a94387a184a1a38193814381a0818031) = box17503_6_gram731_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a891a851a850a8a98591a495a354a37183a94387a184a1a38193814381a0818031 box17503_6_gram731_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a891a851a850a8a98591a495a354a37183 box17503_6_gram731_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a8 box17503_6_gram731_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543 box17503_6_gram731_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x928082409230321032a921a942968295a253a943905292a1849193819081a25164804280 box17503_6_gram731_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x928082409230321032a921a942968295a253a943 box17503_6_gram731_run40_eq (box17503_6_gram731_run48_eq))))))

def box17503_6_gram731 : Tree 11 := .close 50 0x928082409230321032a921a942968295a253a943905292a1849193819081a251648042802180215095a8519891a44253a9439543504360529381438140818671425153a891a851a850a8a98591a495a354a37183a94387a184a1a38193814381a0818031
private theorem box17503_6_gram731_checked : box17503_6_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram729_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram731_run (by decide +kernel)

def box17503_6_gram729 : Tree 11 := .split 9 0x6194903153a891a882a591a484a1a981a381 1 8 (110973928951480) box17503_6_gram730 box17503_6_gram731
private theorem box17503_6_gram729_checked : box17503_6_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram728_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram729_run box17503_6_gram729_left_eq box17503_6_gram729_right_eq box17503_6_gram730_checked box17503_6_gram731_checked

private def box17503_6_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram728_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_6_gram732_run0 : Option (Grid 11) := box17503_6_gram732_run0Rows.map Grid.ofRows
private theorem box17503_6_gram732_run0_eq : (box17503_6_gram728_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_6_gram732_run0 := by decide +kernel

private theorem box17503_6_gram732_run : box17503_6_gram728_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_6_gram732_run0 :=
  box17503_6_gram732_run0_eq

private def box17503_6_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram732_run0 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram732_left : Option (Grid 11) := box17503_6_gram732_leftRows.map Grid.ofRows
private theorem box17503_6_gram732_left_eq : splitChild? row17503Orientation.signs box17503_6_gram732_run0 0 0 1 8 (110973928951480) false = box17503_6_gram732_left := by decide +kernel

private def box17503_6_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram732_run0 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram732_right : Option (Grid 11) := box17503_6_gram732_rightRows.map Grid.ofRows
private theorem box17503_6_gram732_right_eq : splitChild? row17503Orientation.signs box17503_6_gram732_run0 0 0 1 8 (110973928951480) true = box17503_6_gram732_right := by decide +kernel

private def box17503_6_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram732_left.bind (run row17503Orientation.signs 8 0x92a1a291a9212130a920321032a921a991a8a985a2859285a943954354a193814381908182a0a250215051a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram733_run0 : Option (Grid 11) := box17503_6_gram733_run0Rows.map Grid.ofRows
private theorem box17503_6_gram733_run0_eq : (box17503_6_gram732_left.bind (run row17503Orientation.signs 8 0x92a1a291a9212130a920321032a921a991a8a985a2859285a943954354a193814381908182a0a250215051a850a8918484a1a381a0818031)) = box17503_6_gram733_run0 := by decide +kernel

private def box17503_6_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram733_run0.bind (run row17503Orientation.signs 8 0x92a1a291a9212130a920321032a921a991a8a985a2859285a943954354a193814381908182a0a250))).map Grid.toRows)
private def box17503_6_gram733_run8 : Option (Grid 11) := box17503_6_gram733_run8Rows.map Grid.ofRows
private theorem box17503_6_gram733_run8_eq : (box17503_6_gram733_run0.bind (run row17503Orientation.signs 8 0x92a1a291a9212130a920321032a921a991a8a985a2859285a943954354a193814381908182a0a250)) = box17503_6_gram733_run8 := by decide +kernel

private def box17503_6_gram733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram733_run8.bind (run row17503Orientation.signs 8 0x92a1a291a9212130a920321032a921a991a8a985a2859285))).map Grid.toRows)
private def box17503_6_gram733_run16 : Option (Grid 11) := box17503_6_gram733_run16Rows.map Grid.ofRows
private theorem box17503_6_gram733_run16_eq : (box17503_6_gram733_run8.bind (run row17503Orientation.signs 8 0x92a1a291a9212130a920321032a921a991a8a985a2859285)) = box17503_6_gram733_run16 := by decide +kernel

private def box17503_6_gram733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram733_run16.bind (run row17503Orientation.signs 4 0x92a1a291a9212130))).map Grid.toRows)
private def box17503_6_gram733_run24 : Option (Grid 11) := box17503_6_gram733_run24Rows.map Grid.ofRows
private theorem box17503_6_gram733_run24_eq : (box17503_6_gram733_run16.bind (run row17503Orientation.signs 4 0x92a1a291a9212130)) = box17503_6_gram733_run24 := by decide +kernel

private theorem box17503_6_gram733_run : box17503_6_gram732_left.bind (run row17503Orientation.signs 28 0x92a1a291a9212130a920321032a921a991a8a985a2859285a943954354a193814381908182a0a250215051a850a8918484a1a381a0818031) = box17503_6_gram733_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x92a1a291a9212130a920321032a921a991a8a985a2859285a943954354a193814381908182a0a250215051a850a8918484a1a381a0818031 box17503_6_gram733_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x92a1a291a9212130a920321032a921a991a8a985a2859285a943954354a193814381908182a0a250 box17503_6_gram733_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x92a1a291a9212130a920321032a921a991a8a985a2859285 box17503_6_gram733_run16_eq (box17503_6_gram733_run24_eq)))

def box17503_6_gram733 : Tree 11 := .close 28 0x92a1a291a9212130a920321032a921a991a8a985a2859285a943954354a193814381908182a0a250215051a850a8918484a1a381a0818031
private theorem box17503_6_gram733_checked : box17503_6_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram732_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram733_run (by decide +kernel)

private def box17503_6_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram732_right.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a4a943954354a19381438182a0a25091a851a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_6_gram734_run0 : Option (Grid 11) := box17503_6_gram734_run0Rows.map Grid.ofRows
private theorem box17503_6_gram734_run0_eq : (box17503_6_gram732_right.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a4a943954354a19381438182a0a25091a851a850a891a484a1a981a381a0818031)) = box17503_6_gram734_run0 := by decide +kernel

private def box17503_6_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram734_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a4a943954354a19381438182a0a25091a8))).map Grid.toRows)
private def box17503_6_gram734_run8 : Option (Grid 11) := box17503_6_gram734_run8Rows.map Grid.ofRows
private theorem box17503_6_gram734_run8_eq : (box17503_6_gram734_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a4a943954354a19381438182a0a25091a8)) = box17503_6_gram734_run8 := by decide +kernel

private def box17503_6_gram734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram734_run8.bind (run row17503Orientation.signs 6 0x312032a921a9a985a28591a4))).map Grid.toRows)
private def box17503_6_gram734_run16 : Option (Grid 11) := box17503_6_gram734_run16Rows.map Grid.ofRows
private theorem box17503_6_gram734_run16_eq : (box17503_6_gram734_run8.bind (run row17503Orientation.signs 6 0x312032a921a9a985a28591a4)) = box17503_6_gram734_run16 := by decide +kernel

private theorem box17503_6_gram734_run : box17503_6_gram732_right.bind (run row17503Orientation.signs 22 0x312032a921a9a985a28591a4a943954354a19381438182a0a25091a851a850a891a484a1a981a381a0818031) = box17503_6_gram734_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a921a9a985a28591a4a943954354a19381438182a0a25091a851a850a891a484a1a981a381a0818031 box17503_6_gram734_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a9a985a28591a4a943954354a19381438182a0a25091a8 box17503_6_gram734_run8_eq (box17503_6_gram734_run16_eq))

def box17503_6_gram734 : Tree 11 := .close 22 0x312032a921a9a985a28591a4a943954354a19381438182a0a25091a851a850a891a484a1a981a381a0818031
private theorem box17503_6_gram734_checked : box17503_6_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram732_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram734_run (by decide +kernel)

def box17503_6_gram732 : Tree 11 := .split 3 0x9031938191a8 1 8 (110973928951480) box17503_6_gram733 box17503_6_gram734
private theorem box17503_6_gram732_checked : box17503_6_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram728_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram732_run box17503_6_gram732_left_eq box17503_6_gram732_right_eq box17503_6_gram733_checked box17503_6_gram734_checked

def box17503_6_gram728 : Tree 11 := .split 13 0x504354a193814381408153a851a891a451a484a1a981a381a031 8 10 (-108188775249351) box17503_6_gram729 box17503_6_gram732
private theorem box17503_6_gram728_checked : box17503_6_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram722_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram728_run box17503_6_gram728_left_eq box17503_6_gram728_right_eq box17503_6_gram729_checked box17503_6_gram732_checked

def box17503_6_gram722 : Tree 11 := .split 1 0x8031 1 10 (159067640473903) box17503_6_gram723 box17503_6_gram728
private theorem box17503_6_gram722_checked : box17503_6_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram721_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram722_run box17503_6_gram722_left_eq box17503_6_gram722_right_eq box17503_6_gram723_checked box17503_6_gram728_checked

private def box17503_6_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram721_right.bind (run row17503Orientation.signs 6 0x903191a4a981938191a8a081))).map Grid.toRows)
private def box17503_6_gram735_run0 : Option (Grid 11) := box17503_6_gram735_run0Rows.map Grid.ofRows
private theorem box17503_6_gram735_run0_eq : (box17503_6_gram721_right.bind (run row17503Orientation.signs 6 0x903191a4a981938191a8a081)) = box17503_6_gram735_run0 := by decide +kernel

private theorem box17503_6_gram735_run : box17503_6_gram721_right.bind (run row17503Orientation.signs 6 0x903191a4a981938191a8a081) = box17503_6_gram735_run0 :=
  box17503_6_gram735_run0_eq

private def box17503_6_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram735_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram735_left : Option (Grid 11) := box17503_6_gram735_leftRows.map Grid.ofRows
private theorem box17503_6_gram735_left_eq : splitChild? row17503Orientation.signs box17503_6_gram735_run0 0 0 1 10 (159067640473903) false = box17503_6_gram735_left := by decide +kernel

private def box17503_6_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram735_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram735_right : Option (Grid 11) := box17503_6_gram735_rightRows.map Grid.ofRows
private theorem box17503_6_gram735_right_eq : splitChild? row17503Orientation.signs box17503_6_gram735_run0 0 0 1 10 (159067640473903) true = box17503_6_gram735_right := by decide +kernel

private def box17503_6_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram735_left.bind (run row17503Orientation.signs 7 0x438153a851a851a484a140a1a371))).map Grid.toRows)
private def box17503_6_gram736_run0 : Option (Grid 11) := box17503_6_gram736_run0Rows.map Grid.ofRows
private theorem box17503_6_gram736_run0_eq : (box17503_6_gram735_left.bind (run row17503Orientation.signs 7 0x438153a851a851a484a140a1a371)) = box17503_6_gram736_run0 := by decide +kernel

private theorem box17503_6_gram736_run : box17503_6_gram735_left.bind (run row17503Orientation.signs 7 0x438153a851a851a484a140a1a371) = box17503_6_gram736_run0 :=
  box17503_6_gram736_run0_eq

private def box17503_6_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram736_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram736_left : Option (Grid 11) := box17503_6_gram736_leftRows.map Grid.ofRows
private theorem box17503_6_gram736_left_eq : splitChild? row17503Orientation.signs box17503_6_gram736_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram736_left := by decide +kernel

private def box17503_6_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram736_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram736_right : Option (Grid 11) := box17503_6_gram736_rightRows.map Grid.ofRows
private theorem box17503_6_gram736_right_eq : splitChild? row17503Orientation.signs box17503_6_gram736_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram736_right := by decide +kernel

private def box17503_6_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram736_left.bind (run row17503Orientation.signs 8 0x95a891a4a94191a8a98591a495a895a39381a371a94175a853a891a891a4718387a154a1a981))).map Grid.toRows)
private def box17503_6_gram737_run0 : Option (Grid 11) := box17503_6_gram737_run0Rows.map Grid.ofRows
private theorem box17503_6_gram737_run0_eq : (box17503_6_gram736_left.bind (run row17503Orientation.signs 8 0x95a891a4a94191a8a98591a495a895a39381a371a94175a853a891a891a4718387a154a1a981)) = box17503_6_gram737_run0 := by decide +kernel

private def box17503_6_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram737_run0.bind (run row17503Orientation.signs 8 0x95a891a4a94191a8a98591a495a895a39381a371a941))).map Grid.toRows)
private def box17503_6_gram737_run8 : Option (Grid 11) := box17503_6_gram737_run8Rows.map Grid.ofRows
private theorem box17503_6_gram737_run8_eq : (box17503_6_gram737_run0.bind (run row17503Orientation.signs 8 0x95a891a4a94191a8a98591a495a895a39381a371a941)) = box17503_6_gram737_run8 := by decide +kernel

private def box17503_6_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram737_run8.bind (run row17503Orientation.signs 3 0x95a891a4a941))).map Grid.toRows)
private def box17503_6_gram737_run16 : Option (Grid 11) := box17503_6_gram737_run16Rows.map Grid.ofRows
private theorem box17503_6_gram737_run16_eq : (box17503_6_gram737_run8.bind (run row17503Orientation.signs 3 0x95a891a4a941)) = box17503_6_gram737_run16 := by decide +kernel

private theorem box17503_6_gram737_run : box17503_6_gram736_left.bind (run row17503Orientation.signs 19 0x95a891a4a94191a8a98591a495a895a39381a371a94175a853a891a891a4718387a154a1a981) = box17503_6_gram737_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x95a891a4a94191a8a98591a495a895a39381a371a94175a853a891a891a4718387a154a1a981 box17503_6_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x95a891a4a94191a8a98591a495a895a39381a371a941 box17503_6_gram737_run8_eq (box17503_6_gram737_run16_eq))

private def box17503_6_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram737_run16 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram737_left : Option (Grid 11) := box17503_6_gram737_leftRows.map Grid.ofRows
private theorem box17503_6_gram737_left_eq : splitChild? row17503Orientation.signs box17503_6_gram737_run16 0 0 1 8 (135617603363148) false = box17503_6_gram737_left := by decide +kernel

private def box17503_6_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram737_run16 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram737_right : Option (Grid 11) := box17503_6_gram737_rightRows.map Grid.ofRows
private theorem box17503_6_gram737_right_eq : splitChild? row17503Orientation.signs box17503_6_gram737_run16 0 0 1 8 (135617603363148) true = box17503_6_gram737_right := by decide +kernel

private def box17503_6_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram737_left.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a1438190814081a251a941215053a851a850a851987183504387a184a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram738_run0 : Option (Grid 11) := box17503_6_gram738_run0Rows.map Grid.ofRows
private theorem box17503_6_gram738_run0_eq : (box17503_6_gram737_left.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a1438190814081a251a941215053a851a850a851987183504387a184a1a381a0818031)) = box17503_6_gram738_run0 := by decide +kernel

private def box17503_6_gram738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram738_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a1438190814081a251a941215053a851a850a8))).map Grid.toRows)
private def box17503_6_gram738_run8 : Option (Grid 11) := box17503_6_gram738_run8Rows.map Grid.ofRows
private theorem box17503_6_gram738_run8_eq : (box17503_6_gram738_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a1438190814081a251a941215053a851a850a8)) = box17503_6_gram738_run8 := by decide +kernel

private def box17503_6_gram738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram738_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a14381))).map Grid.toRows)
private def box17503_6_gram738_run16 : Option (Grid 11) := box17503_6_gram738_run16Rows.map Grid.ofRows
private theorem box17503_6_gram738_run16_eq : (box17503_6_gram738_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a14381)) = box17503_6_gram738_run16 := by decide +kernel

private def box17503_6_gram738_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram738_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a25397a193817251a94191802150))).map Grid.toRows)
private def box17503_6_gram738_run24 : Option (Grid 11) := box17503_6_gram738_run24Rows.map Grid.ofRows
private theorem box17503_6_gram738_run24_eq : (box17503_6_gram738_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927691a4a25397a193817251a94191802150)) = box17503_6_gram738_run24 := by decide +kernel

private def box17503_6_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram738_run24.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_6_gram738_run32 : Option (Grid 11) := box17503_6_gram738_run32Rows.map Grid.ofRows
private theorem box17503_6_gram738_run32_eq : (box17503_6_gram738_run24.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_6_gram738_run32 := by decide +kernel

private theorem box17503_6_gram738_run : box17503_6_gram737_left.bind (run row17503Orientation.signs 36 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a1438190814081a251a941215053a851a850a851987183504387a184a1a381a0818031) = box17503_6_gram738_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a1438190814081a251a941215053a851a850a851987183504387a184a1a381a0818031 box17503_6_gram738_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a1438190814081a251a941215053a851a850a8 box17503_6_gram738_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a14381 box17503_6_gram738_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927691a4a25397a193817251a94191802150 box17503_6_gram738_run24_eq (box17503_6_gram738_run32_eq))))

def box17503_6_gram738 : Tree 11 := .close 36 0x321032a921a9927691a4a25397a193817251a94191802150321091a45043905275a154a192a1438190814081a251a941215053a851a850a851987183504387a184a1a381a0818031
private theorem box17503_6_gram738_checked : box17503_6_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram737_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram738_run (by decide +kernel)

private def box17503_6_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram737_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a25397a19381a371a2517251a941215075a853a891a851a850a85198a0987183504387a1a08190818031))).map Grid.toRows)
private def box17503_6_gram739_run0 : Option (Grid 11) := box17503_6_gram739_run0Rows.map Grid.ofRows
private theorem box17503_6_gram739_run0_eq : (box17503_6_gram737_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a25397a19381a371a2517251a941215075a853a891a851a850a85198a0987183504387a1a08190818031)) = box17503_6_gram739_run0 := by decide +kernel

private def box17503_6_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram739_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a25397a19381a371a2517251a941215075a853a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram739_run8 : Option (Grid 11) := box17503_6_gram739_run8Rows.map Grid.ofRows
private theorem box17503_6_gram739_run8_eq : (box17503_6_gram739_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a25397a19381a371a2517251a941215075a853a891a851a850a8)) = box17503_6_gram739_run8 := by decide +kernel

private def box17503_6_gram739_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram739_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a25397a19381a371a251))).map Grid.toRows)
private def box17503_6_gram739_run16 : Option (Grid 11) := box17503_6_gram739_run16Rows.map Grid.ofRows
private theorem box17503_6_gram739_run16_eq : (box17503_6_gram739_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a25397a19381a371a251)) = box17503_6_gram739_run16 := by decide +kernel

private def box17503_6_gram739_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram739_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_6_gram739_run24 : Option (Grid 11) := box17503_6_gram739_run24Rows.map Grid.ofRows
private theorem box17503_6_gram739_run24_eq : (box17503_6_gram739_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_6_gram739_run24 := by decide +kernel

private theorem box17503_6_gram739_run : box17503_6_gram737_right.bind (run row17503Orientation.signs 25 0x321032a921a99276a25397a19381a371a2517251a941215075a853a891a851a850a85198a0987183504387a1a08190818031) = box17503_6_gram739_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a99276a25397a19381a371a2517251a941215075a853a891a851a850a85198a0987183504387a1a08190818031 box17503_6_gram739_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a99276a25397a19381a371a2517251a941215075a853a891a851a850a8 box17503_6_gram739_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a99276a25397a19381a371a251 box17503_6_gram739_run16_eq (box17503_6_gram739_run24_eq)))

def box17503_6_gram739 : Tree 11 := .close 25 0x321032a921a99276a25397a19381a371a2517251a941215075a853a891a851a850a85198a0987183504387a1a08190818031
private theorem box17503_6_gram739_checked : box17503_6_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram737_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram739_run (by decide +kernel)

def box17503_6_gram737 : Tree 11 := .split 19 0x95a891a4a94191a8a98591a495a895a39381a371a94175a853a891a891a4718387a154a1a981 1 8 (135617603363148) box17503_6_gram738 box17503_6_gram739
private theorem box17503_6_gram737_checked : box17503_6_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram736_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram737_run box17503_6_gram737_left_eq box17503_6_gram737_right_eq box17503_6_gram738_checked box17503_6_gram739_checked

private def box17503_6_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram736_right.bind (run row17503Orientation.signs 3 0x91a8504354a1))).map Grid.toRows)
private def box17503_6_gram740_run0 : Option (Grid 11) := box17503_6_gram740_run0Rows.map Grid.ofRows
private theorem box17503_6_gram740_run0_eq : (box17503_6_gram736_right.bind (run row17503Orientation.signs 3 0x91a8504354a1)) = box17503_6_gram740_run0 := by decide +kernel

private theorem box17503_6_gram740_run : box17503_6_gram736_right.bind (run row17503Orientation.signs 3 0x91a8504354a1) = box17503_6_gram740_run0 :=
  box17503_6_gram740_run0_eq

private def box17503_6_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram740_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram740_left : Option (Grid 11) := box17503_6_gram740_leftRows.map Grid.ofRows
private theorem box17503_6_gram740_left_eq : splitChild? row17503Orientation.signs box17503_6_gram740_run0 0 0 1 8 (135617603363148) false = box17503_6_gram740_left := by decide +kernel

private def box17503_6_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram740_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram740_right : Option (Grid 11) := box17503_6_gram740_rightRows.map Grid.ofRows
private theorem box17503_6_gram740_right_eq : splitChild? row17503Orientation.signs box17503_6_gram740_run0 0 0 1 8 (135617603363148) true = box17503_6_gram740_right := by decide +kernel

private def box17503_6_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram740_left.bind (run row17503Orientation.signs 8 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543605254a19381438182a0a250215051a850a891a484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_6_gram741_run0 : Option (Grid 11) := box17503_6_gram741_run0Rows.map Grid.ofRows
private theorem box17503_6_gram741_run0_eq : (box17503_6_gram740_left.bind (run row17503Orientation.signs 8 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543605254a19381438182a0a250215051a850a891a484a140a1a981a381a0818031)) = box17503_6_gram741_run0 := by decide +kernel

private def box17503_6_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram741_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543605254a19381438182a0a250215051a8))).map Grid.toRows)
private def box17503_6_gram741_run8 : Option (Grid 11) := box17503_6_gram741_run8Rows.map Grid.ofRows
private theorem box17503_6_gram741_run8_eq : (box17503_6_gram741_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543605254a19381438182a0a250215051a8)) = box17503_6_gram741_run8 := by decide +kernel

private def box17503_6_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram741_run8.bind (run row17503Orientation.signs 8 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543))).map Grid.toRows)
private def box17503_6_gram741_run16 : Option (Grid 11) := box17503_6_gram741_run16Rows.map Grid.ofRows
private theorem box17503_6_gram741_run16_eq : (box17503_6_gram741_run8.bind (run row17503Orientation.signs 8 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543)) = box17503_6_gram741_run16 := by decide +kernel

private def box17503_6_gram741_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram741_run16.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823121303210))).map Grid.toRows)
private def box17503_6_gram741_run24 : Option (Grid 11) := box17503_6_gram741_run24Rows.map Grid.ofRows
private theorem box17503_6_gram741_run24_eq : (box17503_6_gram741_run16.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823121303210)) = box17503_6_gram741_run24 := by decide +kernel

private def box17503_6_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram741_run24.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_6_gram741_run32 : Option (Grid 11) := box17503_6_gram741_run32Rows.map Grid.ofRows
private theorem box17503_6_gram741_run32_eq : (box17503_6_gram741_run24.bind (run row17503Orientation.signs 1 0x8064)) = box17503_6_gram741_run32 := by decide +kernel

private theorem box17503_6_gram741_run : box17503_6_gram740_left.bind (run row17503Orientation.signs 33 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543605254a19381438182a0a250215051a850a891a484a140a1a981a381a0818031) = box17503_6_gram741_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543605254a19381438182a0a250215051a850a891a484a140a1a981a381a0818031 box17503_6_gram741_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543605254a19381438182a0a250215051a8 box17503_6_gram741_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543 box17503_6_gram741_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x806486926092905292a19081823121303210 box17503_6_gram741_run24_eq (box17503_6_gram741_run32_eq))))

def box17503_6_gram741 : Tree 11 := .close 33 0x806486926092905292a1908182312130321032a921a991a8a985a28591a4a9439543605254a19381438182a0a250215051a850a891a484a140a1a981a381a0818031
private theorem box17503_6_gram741_checked : box17503_6_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram740_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram741_run (by decide +kernel)

private def box17503_6_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram740_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a193814381a94175a853a891a851a850a891a4718387a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_6_gram742_run0 : Option (Grid 11) := box17503_6_gram742_run0Rows.map Grid.ofRows
private theorem box17503_6_gram742_run0_eq : (box17503_6_gram740_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a193814381a94175a853a891a851a850a891a4718387a184a1a981a381a0818031)) = box17503_6_gram742_run0 := by decide +kernel

private def box17503_6_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram742_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a193814381a94175a853a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram742_run8 : Option (Grid 11) := box17503_6_gram742_run8Rows.map Grid.ofRows
private theorem box17503_6_gram742_run8_eq : (box17503_6_gram742_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a193814381a94175a853a891a851a850a8)) = box17503_6_gram742_run8 := by decide +kernel

private def box17503_6_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram742_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a1))).map Grid.toRows)
private def box17503_6_gram742_run16 : Option (Grid 11) := box17503_6_gram742_run16Rows.map Grid.ofRows
private theorem box17503_6_gram742_run16_eq : (box17503_6_gram742_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a1)) = box17503_6_gram742_run16 := by decide +kernel

private def box17503_6_gram742_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram742_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251))).map Grid.toRows)
private def box17503_6_gram742_run24 : Option (Grid 11) := box17503_6_gram742_run24Rows.map Grid.ofRows
private theorem box17503_6_gram742_run24_eq : (box17503_6_gram742_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251)) = box17503_6_gram742_run24 := by decide +kernel

private def box17503_6_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram742_run24.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9419180))).map Grid.toRows)
private def box17503_6_gram742_run32 : Option (Grid 11) := box17503_6_gram742_run32Rows.map Grid.ofRows
private theorem box17503_6_gram742_run32_eq : (box17503_6_gram742_run24.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9419180)) = box17503_6_gram742_run32 := by decide +kernel

private def box17503_6_gram742_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram742_run32.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_6_gram742_run40 : Option (Grid 11) := box17503_6_gram742_run40Rows.map Grid.ofRows
private theorem box17503_6_gram742_run40_eq : (box17503_6_gram742_run32.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_6_gram742_run40 := by decide +kernel

private theorem box17503_6_gram742_run : box17503_6_gram740_right.bind (run row17503Orientation.signs 42 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a193814381a94175a853a891a851a850a891a4718387a184a1a981a381a0818031) = box17503_6_gram742_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a193814381a94175a853a891a851a850a891a4718387a184a1a981a381a0818031 box17503_6_gram742_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a193814381a94175a853a891a851a850a8 box17503_6_gram742_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a1 box17503_6_gram742_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251 box17503_6_gram742_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9927697a19381a2517251a9419180 box17503_6_gram742_run32_eq (box17503_6_gram742_run40_eq)))))

def box17503_6_gram742 : Tree 11 := .close 42 0x321032a921a9927697a19381a2517251a94191802150519891a4905275a192a19081a251215095a891a85198a98591a4954354a193814381a94175a853a891a851a850a891a4718387a184a1a981a381a0818031
private theorem box17503_6_gram742_checked : box17503_6_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram740_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram742_run (by decide +kernel)

def box17503_6_gram740 : Tree 11 := .split 3 0x91a8504354a1 1 8 (135617603363148) box17503_6_gram741 box17503_6_gram742
private theorem box17503_6_gram740_checked : box17503_6_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram736_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram740_run box17503_6_gram740_left_eq box17503_6_gram740_right_eq box17503_6_gram741_checked box17503_6_gram742_checked

def box17503_6_gram736 : Tree 11 := .split 7 0x438153a851a851a484a140a1a371 8 10 (-108188775249351) box17503_6_gram737 box17503_6_gram740
private theorem box17503_6_gram736_checked : box17503_6_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram735_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram736_run box17503_6_gram736_left_eq box17503_6_gram736_right_eq box17503_6_gram737_checked box17503_6_gram740_checked

private def box17503_6_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram735_right.bind (run row17503Orientation.signs 8 0x95a8a94191a495a39381a94153a8a371703191a891a4718387a184a1a981))).map Grid.toRows)
private def box17503_6_gram743_run0 : Option (Grid 11) := box17503_6_gram743_run0Rows.map Grid.ofRows
private theorem box17503_6_gram743_run0_eq : (box17503_6_gram735_right.bind (run row17503Orientation.signs 8 0x95a8a94191a495a39381a94153a8a371703191a891a4718387a184a1a981)) = box17503_6_gram743_run0 := by decide +kernel

private def box17503_6_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram743_run0.bind (run row17503Orientation.signs 7 0x95a8a94191a495a39381a94153a8))).map Grid.toRows)
private def box17503_6_gram743_run8 : Option (Grid 11) := box17503_6_gram743_run8Rows.map Grid.ofRows
private theorem box17503_6_gram743_run8_eq : (box17503_6_gram743_run0.bind (run row17503Orientation.signs 7 0x95a8a94191a495a39381a94153a8)) = box17503_6_gram743_run8 := by decide +kernel

private theorem box17503_6_gram743_run : box17503_6_gram735_right.bind (run row17503Orientation.signs 15 0x95a8a94191a495a39381a94153a8a371703191a891a4718387a184a1a981) = box17503_6_gram743_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x95a8a94191a495a39381a94153a8a371703191a891a4718387a184a1a981 box17503_6_gram743_run0_eq (box17503_6_gram743_run8_eq)

private def box17503_6_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram743_run8 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram743_left : Option (Grid 11) := box17503_6_gram743_leftRows.map Grid.ofRows
private theorem box17503_6_gram743_left_eq : splitChild? row17503Orientation.signs box17503_6_gram743_run8 0 0 8 10 (-108188775249351) false = box17503_6_gram743_left := by decide +kernel

private def box17503_6_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram743_run8 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram743_right : Option (Grid 11) := box17503_6_gram743_rightRows.map Grid.ofRows
private theorem box17503_6_gram743_right_eq : splitChild? row17503Orientation.signs box17503_6_gram743_run8 0 0 8 10 (-108188775249351) true = box17503_6_gram743_right := by decide +kernel

private def box17503_6_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram743_left.bind (run row17503Orientation.signs 8 0x321032a921a9a2539381a251a94121305198329591a495a392a39381a371a94153a891a8a985a28591a4718387a1a981))).map Grid.toRows)
private def box17503_6_gram744_run0 : Option (Grid 11) := box17503_6_gram744_run0Rows.map Grid.ofRows
private theorem box17503_6_gram744_run0_eq : (box17503_6_gram743_left.bind (run row17503Orientation.signs 8 0x321032a921a9a2539381a251a94121305198329591a495a392a39381a371a94153a891a8a985a28591a4718387a1a981)) = box17503_6_gram744_run0 := by decide +kernel

private def box17503_6_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram744_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2539381a251a94121305198329591a495a392a39381a371a941))).map Grid.toRows)
private def box17503_6_gram744_run8 : Option (Grid 11) := box17503_6_gram744_run8Rows.map Grid.ofRows
private theorem box17503_6_gram744_run8_eq : (box17503_6_gram744_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2539381a251a94121305198329591a495a392a39381a371a941)) = box17503_6_gram744_run8 := by decide +kernel

private def box17503_6_gram744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram744_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a2539381a251a9412130))).map Grid.toRows)
private def box17503_6_gram744_run16 : Option (Grid 11) := box17503_6_gram744_run16Rows.map Grid.ofRows
private theorem box17503_6_gram744_run16_eq : (box17503_6_gram744_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a2539381a251a9412130)) = box17503_6_gram744_run16 := by decide +kernel

private theorem box17503_6_gram744_run : box17503_6_gram743_left.bind (run row17503Orientation.signs 24 0x321032a921a9a2539381a251a94121305198329591a495a392a39381a371a94153a891a8a985a28591a4718387a1a981) = box17503_6_gram744_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a9a2539381a251a94121305198329591a495a392a39381a371a94153a891a8a985a28591a4718387a1a981 box17503_6_gram744_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a9a2539381a251a94121305198329591a495a392a39381a371a941 box17503_6_gram744_run8_eq (box17503_6_gram744_run16_eq))

def box17503_6_gram744 : Tree 11 := .close 24 0x321032a921a9a2539381a251a94121305198329591a495a392a39381a371a94153a891a8a985a28591a4718387a1a981
private theorem box17503_6_gram744_checked : box17503_6_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram743_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram744_run (by decide +kernel)

private def box17503_6_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram743_right.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1938143814081a25195a8519891a48491a94195a891a4a94153a891a851a8a985))).map Grid.toRows)
private def box17503_6_gram745_run0 : Option (Grid 11) := box17503_6_gram745_run0Rows.map Grid.ofRows
private theorem box17503_6_gram745_run0_eq : (box17503_6_gram743_right.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1938143814081a25195a8519891a48491a94195a891a4a94153a891a851a8a985)) = box17503_6_gram745_run0 := by decide +kernel

private def box17503_6_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram745_run0.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1938143814081a25195a8519891a48491))).map Grid.toRows)
private def box17503_6_gram745_run8 : Option (Grid 11) := box17503_6_gram745_run8Rows.map Grid.ofRows
private theorem box17503_6_gram745_run8_eq : (box17503_6_gram745_run0.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1938143814081a25195a8519891a48491)) = box17503_6_gram745_run8 := by decide +kernel

private def box17503_6_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram745_run8.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1))).map Grid.toRows)
private def box17503_6_gram745_run16 : Option (Grid 11) := box17503_6_gram745_run16Rows.map Grid.ofRows
private theorem box17503_6_gram745_run16_eq : (box17503_6_gram745_run8.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1)) = box17503_6_gram745_run16 := by decide +kernel

private def box17503_6_gram745_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram745_run16.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19781a251))).map Grid.toRows)
private def box17503_6_gram745_run24 : Option (Grid 11) := box17503_6_gram745_run24Rows.map Grid.ofRows
private theorem box17503_6_gram745_run24_eq : (box17503_6_gram745_run16.bind (run row17503Orientation.signs 8 0x907660929052605297a192a19781a251)) = box17503_6_gram745_run24 := by decide +kernel

private theorem box17503_6_gram745_run : box17503_6_gram743_right.bind (run row17503Orientation.signs 32 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1938143814081a25195a8519891a48491a94195a891a4a94153a891a851a8a985) = box17503_6_gram745_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1938143814081a25195a8519891a48491a94195a891a4a94153a891a851a8a985 box17503_6_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1938143814081a25195a8519891a48491 box17503_6_gram745_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1 box17503_6_gram745_run16_eq (box17503_6_gram745_run24_eq)))

def box17503_6_gram745 : Tree 11 := .close 32 0x907660929052605297a192a19781a251a9419031213065983295504354a192a1938143814081a25195a8519891a48491a94195a891a4a94153a891a851a8a985
private theorem box17503_6_gram745_checked : box17503_6_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram743_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram745_run (by decide +kernel)

def box17503_6_gram743 : Tree 11 := .split 15 0x95a8a94191a495a39381a94153a8a371703191a891a4718387a184a1a981 8 10 (-108188775249351) box17503_6_gram744 box17503_6_gram745
private theorem box17503_6_gram743_checked : box17503_6_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram735_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram743_run box17503_6_gram743_left_eq box17503_6_gram743_right_eq box17503_6_gram744_checked box17503_6_gram745_checked

def box17503_6_gram735 : Tree 11 := .split 6 0x903191a4a981938191a8a081 1 10 (159067640473903) box17503_6_gram736 box17503_6_gram743
private theorem box17503_6_gram735_checked : box17503_6_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram721_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram735_run box17503_6_gram735_left_eq box17503_6_gram735_right_eq box17503_6_gram736_checked box17503_6_gram743_checked

def box17503_6_gram721 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram722 box17503_6_gram735
theorem box17503_6_gram721_checked : box17503_6_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram705_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram721_run box17503_6_gram721_left_eq box17503_6_gram721_right_eq box17503_6_gram722_checked box17503_6_gram735_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
