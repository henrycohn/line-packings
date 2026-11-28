module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_0_gram503_run : box17503_0_gram502_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram502_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram502_left

private def box17503_0_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram502_left 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram503_left : Option (Grid 11) := box17503_0_gram503_leftRows.map Grid.ofRows
private theorem box17503_0_gram503_left_eq : splitChild? row17503Orientation.signs box17503_0_gram502_left 0 0 8 10 (-116609310415178) false = box17503_0_gram503_left := by decide +kernel

private def box17503_0_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram502_left 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram503_right : Option (Grid 11) := box17503_0_gram503_rightRows.map Grid.ofRows
private theorem box17503_0_gram503_right_eq : splitChild? row17503Orientation.signs box17503_0_gram502_left 0 0 8 10 (-116609310415178) true = box17503_0_gram503_right := by decide +kernel

private def box17503_0_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram503_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_0_gram504_run0 : Option (Grid 11) := box17503_0_gram504_run0Rows.map Grid.ofRows
private theorem box17503_0_gram504_run0_eq : (box17503_0_gram503_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_0_gram504_run0 := by decide +kernel

private theorem box17503_0_gram504_run : box17503_0_gram503_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_0_gram504_run0 :=
  box17503_0_gram504_run0_eq

private def box17503_0_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram504_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram504_left : Option (Grid 11) := box17503_0_gram504_leftRows.map Grid.ofRows
private theorem box17503_0_gram504_left_eq : splitChild? row17503Orientation.signs box17503_0_gram504_run0 0 0 1 8 (119229662738392) false = box17503_0_gram504_left := by decide +kernel

private def box17503_0_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram504_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram504_right : Option (Grid 11) := box17503_0_gram504_rightRows.map Grid.ofRows
private theorem box17503_0_gram504_right_eq : splitChild? row17503Orientation.signs box17503_0_gram504_run0 0 0 1 8 (119229662738392) true = box17503_0_gram504_right := by decide +kernel

private def box17503_0_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram504_left.bind (run row17503Orientation.signs 3 0x938140818031))).map Grid.toRows)
private def box17503_0_gram505_run0 : Option (Grid 11) := box17503_0_gram505_run0Rows.map Grid.ofRows
private theorem box17503_0_gram505_run0_eq : (box17503_0_gram504_left.bind (run row17503Orientation.signs 3 0x938140818031)) = box17503_0_gram505_run0 := by decide +kernel

private theorem box17503_0_gram505_run : box17503_0_gram504_left.bind (run row17503Orientation.signs 3 0x938140818031) = box17503_0_gram505_run0 :=
  box17503_0_gram505_run0_eq

private def box17503_0_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram505_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram505_left : Option (Grid 11) := box17503_0_gram505_leftRows.map Grid.ofRows
private theorem box17503_0_gram505_left_eq : splitChild? row17503Orientation.signs box17503_0_gram505_run0 0 0 1 10 (155628454705762) false = box17503_0_gram505_left := by decide +kernel

private def box17503_0_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram505_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram505_right : Option (Grid 11) := box17503_0_gram505_rightRows.map Grid.ofRows
private theorem box17503_0_gram505_right_eq : splitChild? row17503Orientation.signs box17503_0_gram505_run0 0 0 1 10 (155628454705762) true = box17503_0_gram505_right := by decide +kernel

private def box17503_0_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram505_left.bind (run row17503Orientation.signs 8 0x91a4504354a1a9819381438153a891a451a484a1a981a371))).map Grid.toRows)
private def box17503_0_gram506_run0 : Option (Grid 11) := box17503_0_gram506_run0Rows.map Grid.ofRows
private theorem box17503_0_gram506_run0_eq : (box17503_0_gram505_left.bind (run row17503Orientation.signs 8 0x91a4504354a1a9819381438153a891a451a484a1a981a371)) = box17503_0_gram506_run0 := by decide +kernel

private def box17503_0_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram506_run0.bind (run row17503Orientation.signs 4 0x91a4504354a1a981))).map Grid.toRows)
private def box17503_0_gram506_run8 : Option (Grid 11) := box17503_0_gram506_run8Rows.map Grid.ofRows
private theorem box17503_0_gram506_run8_eq : (box17503_0_gram506_run0.bind (run row17503Orientation.signs 4 0x91a4504354a1a981)) = box17503_0_gram506_run8 := by decide +kernel

private theorem box17503_0_gram506_run : box17503_0_gram505_left.bind (run row17503Orientation.signs 12 0x91a4504354a1a9819381438153a891a451a484a1a981a371) = box17503_0_gram506_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a4504354a1a9819381438153a891a451a484a1a981a371 box17503_0_gram506_run0_eq (box17503_0_gram506_run8_eq)

private def box17503_0_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram506_run8 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram506_left : Option (Grid 11) := box17503_0_gram506_leftRows.map Grid.ofRows
private theorem box17503_0_gram506_left_eq : splitChild? row17503Orientation.signs box17503_0_gram506_run8 0 0 8 10 (-129615691845373) false = box17503_0_gram506_left := by decide +kernel

private def box17503_0_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram506_run8 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram506_right : Option (Grid 11) := box17503_0_gram506_rightRows.map Grid.ofRows
private theorem box17503_0_gram506_right_eq : splitChild? row17503Orientation.signs box17503_0_gram506_run8 0 0 8 10 (-129615691845373) true = box17503_0_gram506_right := by decide +kernel

private def box17503_0_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram506_left.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a28590529381928182313210954354a1a98192319031218091a851a850a882a591a4a981a381))).map Grid.toRows)
private def box17503_0_gram507_run0 : Option (Grid 11) := box17503_0_gram507_run0Rows.map Grid.ofRows
private theorem box17503_0_gram507_run0_eq : (box17503_0_gram506_left.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a28590529381928182313210954354a1a98192319031218091a851a850a882a591a4a981a381)) = box17503_0_gram507_run0 := by decide +kernel

private def box17503_0_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram507_run0.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a28590529381928182313210954354a1a98192319031))).map Grid.toRows)
private def box17503_0_gram507_run8 : Option (Grid 11) := box17503_0_gram507_run8Rows.map Grid.ofRows
private theorem box17503_0_gram507_run8_eq : (box17503_0_gram507_run0.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a28590529381928182313210954354a1a98192319031)) = box17503_0_gram507_run8 := by decide +kernel

private def box17503_0_gram507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram507_run8.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a28590529381))).map Grid.toRows)
private def box17503_0_gram507_run16 : Option (Grid 11) := box17503_0_gram507_run16Rows.map Grid.ofRows
private theorem box17503_0_gram507_run16_eq : (box17503_0_gram507_run8.bind (run row17503Orientation.signs 8 0x82919281823191802130321032a921a9a28590529381)) = box17503_0_gram507_run16 := by decide +kernel

private def box17503_0_gram507_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram507_run16.bind (run row17503Orientation.signs 3 0x829192818231))).map Grid.toRows)
private def box17503_0_gram507_run24 : Option (Grid 11) := box17503_0_gram507_run24Rows.map Grid.ofRows
private theorem box17503_0_gram507_run24_eq : (box17503_0_gram507_run16.bind (run row17503Orientation.signs 3 0x829192818231)) = box17503_0_gram507_run24 := by decide +kernel

private theorem box17503_0_gram507_run : box17503_0_gram506_left.bind (run row17503Orientation.signs 27 0x82919281823191802130321032a921a9a28590529381928182313210954354a1a98192319031218091a851a850a882a591a4a981a381) = box17503_0_gram507_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x82919281823191802130321032a921a9a28590529381928182313210954354a1a98192319031218091a851a850a882a591a4a981a381 box17503_0_gram507_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x82919281823191802130321032a921a9a28590529381928182313210954354a1a98192319031 box17503_0_gram507_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x82919281823191802130321032a921a9a28590529381 box17503_0_gram507_run16_eq (box17503_0_gram507_run24_eq)))

def box17503_0_gram507 : Tree 11 := .close 27 0x82919281823191802130321032a921a9a28590529381928182313210954354a1a98192319031218091a851a850a882a591a4a981a381
private theorem box17503_0_gram507_checked : box17503_0_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram506_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram507_run (by decide +kernel)

private def box17503_0_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram506_right.bind (run row17503Orientation.signs 8 0x81909180905292a1a9819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a1938143814081903153a891a851a884a1a381))).map Grid.toRows)
private def box17503_0_gram508_run0 : Option (Grid 11) := box17503_0_gram508_run0Rows.map Grid.ofRows
private theorem box17503_0_gram508_run0_eq : (box17503_0_gram506_right.bind (run row17503Orientation.signs 8 0x81909180905292a1a9819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a1938143814081903153a891a851a884a1a381)) = box17503_0_gram508_run0 := by decide +kernel

private def box17503_0_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram508_run0.bind (run row17503Orientation.signs 8 0x81909180905292a1a9819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a19381))).map Grid.toRows)
private def box17503_0_gram508_run8 : Option (Grid 11) := box17503_0_gram508_run8Rows.map Grid.ofRows
private theorem box17503_0_gram508_run8_eq : (box17503_0_gram508_run0.bind (run row17503Orientation.signs 8 0x81909180905292a1a9819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a19381)) = box17503_0_gram508_run8 := by decide +kernel

private def box17503_0_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram508_run8.bind (run row17503Orientation.signs 8 0x81909180905292a1a9819081a2512180215091a850a8a98591a49543))).map Grid.toRows)
private def box17503_0_gram508_run16 : Option (Grid 11) := box17503_0_gram508_run16Rows.map Grid.ofRows
private theorem box17503_0_gram508_run16_eq : (box17503_0_gram508_run8.bind (run row17503Orientation.signs 8 0x81909180905292a1a9819081a2512180215091a850a8a98591a49543)) = box17503_0_gram508_run16 := by decide +kernel

private def box17503_0_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram508_run16.bind (run row17503Orientation.signs 6 0x81909180905292a1a9819081))).map Grid.toRows)
private def box17503_0_gram508_run24 : Option (Grid 11) := box17503_0_gram508_run24Rows.map Grid.ofRows
private theorem box17503_0_gram508_run24_eq : (box17503_0_gram508_run16.bind (run row17503Orientation.signs 6 0x81909180905292a1a9819081)) = box17503_0_gram508_run24 := by decide +kernel

private theorem box17503_0_gram508_run : box17503_0_gram506_right.bind (run row17503Orientation.signs 30 0x81909180905292a1a9819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a1938143814081903153a891a851a884a1a381) = box17503_0_gram508_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x81909180905292a1a9819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a1938143814081903153a891a851a884a1a381 box17503_0_gram508_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x81909180905292a1a9819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a19381 box17503_0_gram508_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x81909180905292a1a9819081a2512180215091a850a8a98591a49543 box17503_0_gram508_run16_eq (box17503_0_gram508_run24_eq)))

def box17503_0_gram508 : Tree 11 := .close 30 0x81909180905292a1a9819081a2512180215091a850a8a98591a495439381a081a04191a8a985954354a1938143814081903153a891a851a884a1a381
private theorem box17503_0_gram508_checked : box17503_0_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram506_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram508_run (by decide +kernel)

def box17503_0_gram506 : Tree 11 := .split 12 0x91a4504354a1a9819381438153a891a451a484a1a981a371 8 10 (-129615691845373) box17503_0_gram507 box17503_0_gram508
private theorem box17503_0_gram506_checked : box17503_0_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram505_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram506_run box17503_0_gram506_left_eq box17503_0_gram506_right_eq box17503_0_gram507_checked box17503_0_gram508_checked

private def box17503_0_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram505_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a9814381903153a891a891a451a484a1a981a381))).map Grid.toRows)
private def box17503_0_gram509_run0 : Option (Grid 11) := box17503_0_gram509_run0Rows.map Grid.ofRows
private theorem box17503_0_gram509_run0_eq : (box17503_0_gram505_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a9814381903153a891a891a451a484a1a981a381)) = box17503_0_gram509_run0 := by decide +kernel

private def box17503_0_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram509_run0.bind (run row17503Orientation.signs 5 0x91a4504354a1a9814381))).map Grid.toRows)
private def box17503_0_gram509_run8 : Option (Grid 11) := box17503_0_gram509_run8Rows.map Grid.ofRows
private theorem box17503_0_gram509_run8_eq : (box17503_0_gram509_run0.bind (run row17503Orientation.signs 5 0x91a4504354a1a9814381)) = box17503_0_gram509_run8 := by decide +kernel

private theorem box17503_0_gram509_run : box17503_0_gram505_right.bind (run row17503Orientation.signs 13 0x91a4504354a1a9814381903153a891a891a451a484a1a981a381) = box17503_0_gram509_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a4504354a1a9814381903153a891a891a451a484a1a981a381 box17503_0_gram509_run0_eq (box17503_0_gram509_run8_eq)

private def box17503_0_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram509_run8 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram509_left : Option (Grid 11) := box17503_0_gram509_leftRows.map Grid.ofRows
private theorem box17503_0_gram509_left_eq : splitChild? row17503Orientation.signs box17503_0_gram509_run8 0 0 8 10 (-129615691845373) false = box17503_0_gram509_left := by decide +kernel

private def box17503_0_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram509_run8 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram509_right : Option (Grid 11) := box17503_0_gram509_rightRows.map Grid.ofRows
private theorem box17503_0_gram509_right_eq : splitChild? row17503Orientation.signs box17503_0_gram509_run8 0 0 8 10 (-129615691845373) true = box17503_0_gram509_right := by decide +kernel

private def box17503_0_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram509_left.bind (run row17503Orientation.signs 8 0x321032a921a9a2859381a9418231321091a4a941218091a882a5))).map Grid.toRows)
private def box17503_0_gram510_run0 : Option (Grid 11) := box17503_0_gram510_run0Rows.map Grid.ofRows
private theorem box17503_0_gram510_run0_eq : (box17503_0_gram509_left.bind (run row17503Orientation.signs 8 0x321032a921a9a2859381a9418231321091a4a941218091a882a5)) = box17503_0_gram510_run0 := by decide +kernel

private def box17503_0_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram510_run0.bind (run row17503Orientation.signs 5 0x321032a921a9a2859381))).map Grid.toRows)
private def box17503_0_gram510_run8 : Option (Grid 11) := box17503_0_gram510_run8Rows.map Grid.ofRows
private theorem box17503_0_gram510_run8_eq : (box17503_0_gram510_run0.bind (run row17503Orientation.signs 5 0x321032a921a9a2859381)) = box17503_0_gram510_run8 := by decide +kernel

private theorem box17503_0_gram510_run : box17503_0_gram509_left.bind (run row17503Orientation.signs 13 0x321032a921a9a2859381a9418231321091a4a941218091a882a5) = box17503_0_gram510_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x321032a921a9a2859381a9418231321091a4a941218091a882a5 box17503_0_gram510_run0_eq (box17503_0_gram510_run8_eq)

def box17503_0_gram510 : Tree 11 := .close 13 0x321032a921a9a2859381a9418231321091a4a941218091a882a5
private theorem box17503_0_gram510_checked : box17503_0_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram509_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram510_run (by decide +kernel)

private def box17503_0_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram509_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_0_gram511_run0 : Option (Grid 11) := box17503_0_gram511_run0Rows.map Grid.ofRows
private theorem box17503_0_gram511_run0_eq : (box17503_0_gram509_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_0_gram511_run0 := by decide +kernel

private theorem box17503_0_gram511_run : box17503_0_gram509_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_0_gram511_run0 :=
  box17503_0_gram511_run0_eq

private def box17503_0_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram511_run0 0 0 1 8 (106660006695400) false).map Grid.toRows)
private def box17503_0_gram511_left : Option (Grid 11) := box17503_0_gram511_leftRows.map Grid.ofRows
private theorem box17503_0_gram511_left_eq : splitChild? row17503Orientation.signs box17503_0_gram511_run0 0 0 1 8 (106660006695400) false = box17503_0_gram511_left := by decide +kernel

private def box17503_0_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram511_run0 0 0 1 8 (106660006695400) true).map Grid.toRows)
private def box17503_0_gram511_right : Option (Grid 11) := box17503_0_gram511_rightRows.map Grid.ofRows
private theorem box17503_0_gram511_right_eq : splitChild? row17503Orientation.signs box17503_0_gram511_run0 0 0 1 8 (106660006695400) true = box17503_0_gram511_right := by decide +kernel

private def box17503_0_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram511_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081a280a25091a850a8a98591a495a3a943a38193814381a08180312180))).map Grid.toRows)
private def box17503_0_gram512_run0 : Option (Grid 11) := box17503_0_gram512_run0Rows.map Grid.ofRows
private theorem box17503_0_gram512_run0_eq : (box17503_0_gram511_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081a280a25091a850a8a98591a495a3a943a38193814381a08180312180)) = box17503_0_gram512_run0 := by decide +kernel

private def box17503_0_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram512_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a280a25091a850a8a98591a4))).map Grid.toRows)
private def box17503_0_gram512_run8 : Option (Grid 11) := box17503_0_gram512_run8Rows.map Grid.ofRows
private theorem box17503_0_gram512_run8_eq : (box17503_0_gram512_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a280a25091a850a8a98591a4)) = box17503_0_gram512_run8 := by decide +kernel

private def box17503_0_gram512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram512_run8.bind (run row17503Orientation.signs 2 0x90a29052))).map Grid.toRows)
private def box17503_0_gram512_run16 : Option (Grid 11) := box17503_0_gram512_run16Rows.map Grid.ofRows
private theorem box17503_0_gram512_run16_eq : (box17503_0_gram512_run8.bind (run row17503Orientation.signs 2 0x90a29052)) = box17503_0_gram512_run16 := by decide +kernel

private theorem box17503_0_gram512_run : box17503_0_gram511_left.bind (run row17503Orientation.signs 18 0x90a2905292a19081a280a25091a850a8a98591a495a3a943a38193814381a08180312180) = box17503_0_gram512_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90a2905292a19081a280a25091a850a8a98591a495a3a943a38193814381a08180312180 box17503_0_gram512_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2905292a19081a280a25091a850a8a98591a4 box17503_0_gram512_run8_eq (box17503_0_gram512_run16_eq))

def box17503_0_gram512 : Tree 11 := .close 18 0x90a2905292a19081a280a25091a850a8a98591a495a3a943a38193814381a08180312180
private theorem box17503_0_gram512_checked : box17503_0_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram511_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram512_run (by decide +kernel)

private def box17503_0_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram511_right.bind (run row17503Orientation.signs 8 0x907697a460929052605274a192a1978174819081a251a941218091a851a870a850a85198a98591a495a37183a94387a1a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram513_run0 : Option (Grid 11) := box17503_0_gram513_run0Rows.map Grid.ofRows
private theorem box17503_0_gram513_run0_eq : (box17503_0_gram511_right.bind (run row17503Orientation.signs 8 0x907697a460929052605274a192a1978174819081a251a941218091a851a870a850a85198a98591a495a37183a94387a1a38193814381a0818031)) = box17503_0_gram513_run0 := by decide +kernel

private def box17503_0_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram513_run0.bind (run row17503Orientation.signs 8 0x907697a460929052605274a192a1978174819081a251a941218091a851a870a850a85198a98591a495a3))).map Grid.toRows)
private def box17503_0_gram513_run8 : Option (Grid 11) := box17503_0_gram513_run8Rows.map Grid.ofRows
private theorem box17503_0_gram513_run8_eq : (box17503_0_gram513_run0.bind (run row17503Orientation.signs 8 0x907697a460929052605274a192a1978174819081a251a941218091a851a870a850a85198a98591a495a3)) = box17503_0_gram513_run8 := by decide +kernel

private def box17503_0_gram513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram513_run8.bind (run row17503Orientation.signs 8 0x907697a460929052605274a192a1978174819081a251a9412180))).map Grid.toRows)
private def box17503_0_gram513_run16 : Option (Grid 11) := box17503_0_gram513_run16Rows.map Grid.ofRows
private theorem box17503_0_gram513_run16_eq : (box17503_0_gram513_run8.bind (run row17503Orientation.signs 8 0x907697a460929052605274a192a1978174819081a251a9412180)) = box17503_0_gram513_run16 := by decide +kernel

private def box17503_0_gram513_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram513_run16.bind (run row17503Orientation.signs 5 0x907697a4609290526052))).map Grid.toRows)
private def box17503_0_gram513_run24 : Option (Grid 11) := box17503_0_gram513_run24Rows.map Grid.ofRows
private theorem box17503_0_gram513_run24_eq : (box17503_0_gram513_run16.bind (run row17503Orientation.signs 5 0x907697a4609290526052)) = box17503_0_gram513_run24 := by decide +kernel

private theorem box17503_0_gram513_run : box17503_0_gram511_right.bind (run row17503Orientation.signs 29 0x907697a460929052605274a192a1978174819081a251a941218091a851a870a850a85198a98591a495a37183a94387a1a38193814381a0818031) = box17503_0_gram513_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x907697a460929052605274a192a1978174819081a251a941218091a851a870a850a85198a98591a495a37183a94387a1a38193814381a0818031 box17503_0_gram513_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x907697a460929052605274a192a1978174819081a251a941218091a851a870a850a85198a98591a495a3 box17503_0_gram513_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x907697a460929052605274a192a1978174819081a251a9412180 box17503_0_gram513_run16_eq (box17503_0_gram513_run24_eq)))

def box17503_0_gram513 : Tree 11 := .close 29 0x907697a460929052605274a192a1978174819081a251a941218091a851a870a850a85198a98591a495a37183a94387a1a38193814381a0818031
private theorem box17503_0_gram513_checked : box17503_0_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram511_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram513_run (by decide +kernel)

def box17503_0_gram511 : Tree 11 := .split 1 0x53a8 1 8 (106660006695400) box17503_0_gram512 box17503_0_gram513
private theorem box17503_0_gram511_checked : box17503_0_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram509_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram511_run box17503_0_gram511_left_eq box17503_0_gram511_right_eq box17503_0_gram512_checked box17503_0_gram513_checked

def box17503_0_gram509 : Tree 11 := .split 13 0x91a4504354a1a9814381903153a891a891a451a484a1a981a381 8 10 (-129615691845373) box17503_0_gram510 box17503_0_gram511
private theorem box17503_0_gram509_checked : box17503_0_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram505_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram509_run box17503_0_gram509_left_eq box17503_0_gram509_right_eq box17503_0_gram510_checked box17503_0_gram511_checked

def box17503_0_gram505 : Tree 11 := .split 3 0x938140818031 1 10 (155628454705762) box17503_0_gram506 box17503_0_gram509
private theorem box17503_0_gram505_checked : box17503_0_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram504_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram505_run box17503_0_gram505_left_eq box17503_0_gram505_right_eq box17503_0_gram506_checked box17503_0_gram509_checked

private def box17503_0_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram504_right.bind (run row17503Orientation.signs 8 0x519895a3938191a4a94153a891a4a371a94175a891a891a4718387a1))).map Grid.toRows)
private def box17503_0_gram514_run0 : Option (Grid 11) := box17503_0_gram514_run0Rows.map Grid.ofRows
private theorem box17503_0_gram514_run0_eq : (box17503_0_gram504_right.bind (run row17503Orientation.signs 8 0x519895a3938191a4a94153a891a4a371a94175a891a891a4718387a1)) = box17503_0_gram514_run0 := by decide +kernel

private def box17503_0_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram514_run0.bind (run row17503Orientation.signs 6 0x519895a3938191a4a94153a8))).map Grid.toRows)
private def box17503_0_gram514_run8 : Option (Grid 11) := box17503_0_gram514_run8Rows.map Grid.ofRows
private theorem box17503_0_gram514_run8_eq : (box17503_0_gram514_run0.bind (run row17503Orientation.signs 6 0x519895a3938191a4a94153a8)) = box17503_0_gram514_run8 := by decide +kernel

private theorem box17503_0_gram514_run : box17503_0_gram504_right.bind (run row17503Orientation.signs 14 0x519895a3938191a4a94153a891a4a371a94175a891a891a4718387a1) = box17503_0_gram514_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x519895a3938191a4a94153a891a4a371a94175a891a891a4718387a1 box17503_0_gram514_run0_eq (box17503_0_gram514_run8_eq)

private def box17503_0_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram514_run8 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram514_left : Option (Grid 11) := box17503_0_gram514_leftRows.map Grid.ofRows
private theorem box17503_0_gram514_left_eq : splitChild? row17503Orientation.signs box17503_0_gram514_run8 0 0 1 10 (155628454705762) false = box17503_0_gram514_left := by decide +kernel

private def box17503_0_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram514_run8 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram514_right : Option (Grid 11) := box17503_0_gram514_rightRows.map Grid.ofRows
private theorem box17503_0_gram514_right_eq : splitChild? row17503Orientation.signs box17503_0_gram514_run8 0 0 1 10 (155628454705762) true = box17503_0_gram514_right := by decide +kernel

private def box17503_0_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram514_left.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a7954374a154a193814381a371745153a8519891a495a3718387a184a154a1a371a941))).map Grid.toRows)
private def box17503_0_gram515_run0 : Option (Grid 11) := box17503_0_gram515_run0Rows.map Grid.ofRows
private theorem box17503_0_gram515_run0_eq : (box17503_0_gram514_left.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a7954374a154a193814381a371745153a8519891a495a3718387a184a154a1a371a941)) = box17503_0_gram515_run0 := by decide +kernel

private def box17503_0_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram515_run0.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a7954374a154a193814381a371745153a85198))).map Grid.toRows)
private def box17503_0_gram515_run8 : Option (Grid 11) := box17503_0_gram515_run8Rows.map Grid.ofRows
private theorem box17503_0_gram515_run8_eq : (box17503_0_gram515_run0.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a7954374a154a193814381a371745153a85198)) = box17503_0_gram515_run8 := by decide +kernel

private def box17503_0_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram515_run8.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a79543))).map Grid.toRows)
private def box17503_0_gram515_run16 : Option (Grid 11) := box17503_0_gram515_run16Rows.map Grid.ofRows
private theorem box17503_0_gram515_run16_eq : (box17503_0_gram515_run8.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a79543)) = box17503_0_gram515_run16 := by decide +kernel

private def box17503_0_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram515_run16.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a8))).map Grid.toRows)
private def box17503_0_gram515_run24 : Option (Grid 11) := box17503_0_gram515_run24Rows.map Grid.ofRows
private theorem box17503_0_gram515_run24_eq : (box17503_0_gram515_run16.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a8)) = box17503_0_gram515_run24 := by decide +kernel

private def box17503_0_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram515_run24.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381))).map Grid.toRows)
private def box17503_0_gram515_run32 : Option (Grid 11) := box17503_0_gram515_run32Rows.map Grid.ofRows
private theorem box17503_0_gram515_run32_eq : (box17503_0_gram515_run24.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381)) = box17503_0_gram515_run32 := by decide +kernel

private def box17503_0_gram515_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram515_run32.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a981938172514251))).map Grid.toRows)
private def box17503_0_gram515_run40 : Option (Grid 11) := box17503_0_gram515_run40Rows.map Grid.ofRows
private theorem box17503_0_gram515_run40_eq : (box17503_0_gram515_run32.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a981938172514251)) = box17503_0_gram515_run40 := by decide +kernel

private def box17503_0_gram515_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram515_run40.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a1))).map Grid.toRows)
private def box17503_0_gram515_run48 : Option (Grid 11) := box17503_0_gram515_run48Rows.map Grid.ofRows
private theorem box17503_0_gram515_run48_eq : (box17503_0_gram515_run40.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a1)) = box17503_0_gram515_run48 := by decide +kernel

private def box17503_0_gram515_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram515_run48.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a8))).map Grid.toRows)
private def box17503_0_gram515_run56 : Option (Grid 11) := box17503_0_gram515_run56Rows.map Grid.ofRows
private theorem box17503_0_gram515_run56_eq : (box17503_0_gram515_run48.bind (run row17503Orientation.signs 8 0x42939253425354a192a193814381a2712130321053a8)) = box17503_0_gram515_run56 := by decide +kernel

private def box17503_0_gram515_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram515_run56.bind (run row17503Orientation.signs 3 0x429392534253))).map Grid.toRows)
private def box17503_0_gram515_run64 : Option (Grid 11) := box17503_0_gram515_run64Rows.map Grid.ofRows
private theorem box17503_0_gram515_run64_eq : (box17503_0_gram515_run56.bind (run row17503Orientation.signs 3 0x429392534253)) = box17503_0_gram515_run64 := by decide +kernel

private theorem box17503_0_gram515_run : box17503_0_gram514_left.bind (run row17503Orientation.signs 67 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a7954374a154a193814381a371745153a8519891a495a3718387a184a154a1a371a941) = box17503_0_gram515_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a7954374a154a193814381a371745153a8519891a495a3718387a184a154a1a371a941 box17503_0_gram515_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a7954374a154a193814381a371745153a85198 box17503_0_gram515_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a79543 box17503_0_gram515_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a8 box17503_0_gram515_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381 box17503_0_gram515_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a981938172514251 box17503_0_gram515_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a1 box17503_0_gram515_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x42939253425354a192a193814381a2712130321053a8 box17503_0_gram515_run56_eq (box17503_0_gram515_run64_eq))))))))

def box17503_0_gram515 : Tree 11 := .close 67 0x42939253425354a192a193814381a2712130321053a85198219872964296927691a4954397a154a192a18491a391a98193817251425191a85198a98591a4954375a154a19381a94191a85198a985954354a1938191a85198a985954354a153a8519864a7954374a154a193814381a371745153a8519891a495a3718387a184a154a1a371a941
private theorem box17503_0_gram515_checked : box17503_0_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram514_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram515_run (by decide +kernel)

private def box17503_0_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram514_right.bind (run row17503Orientation.signs 8 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a37174517251a94175a853a891a85198a98591a495a3718387a154a1a981a081a371))).map Grid.toRows)
private def box17503_0_gram516_run0 : Option (Grid 11) := box17503_0_gram516_run0Rows.map Grid.ofRows
private theorem box17503_0_gram516_run0_eq : (box17503_0_gram514_right.bind (run row17503Orientation.signs 8 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a37174517251a94175a853a891a85198a98591a495a3718387a154a1a981a081a371)) = box17503_0_gram516_run0 := by decide +kernel

private def box17503_0_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram516_run0.bind (run row17503Orientation.signs 8 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a37174517251a94175a853a891a85198a985))).map Grid.toRows)
private def box17503_0_gram516_run8 : Option (Grid 11) := box17503_0_gram516_run8Rows.map Grid.ofRows
private theorem box17503_0_gram516_run8_eq : (box17503_0_gram516_run0.bind (run row17503Orientation.signs 8 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a37174517251a94175a853a891a85198a985)) = box17503_0_gram516_run8 := by decide +kernel

private def box17503_0_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram516_run8.bind (run row17503Orientation.signs 8 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a371))).map Grid.toRows)
private def box17503_0_gram516_run16 : Option (Grid 11) := box17503_0_gram516_run16Rows.map Grid.ofRows
private theorem box17503_0_gram516_run16_eq : (box17503_0_gram516_run8.bind (run row17503Orientation.signs 8 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a371)) = box17503_0_gram516_run16 := by decide +kernel

private def box17503_0_gram516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram516_run16.bind (run row17503Orientation.signs 8 0x9052953250a19231903121303210219772963295))).map Grid.toRows)
private def box17503_0_gram516_run24 : Option (Grid 11) := box17503_0_gram516_run24Rows.map Grid.ofRows
private theorem box17503_0_gram516_run24_eq : (box17503_0_gram516_run16.bind (run row17503Orientation.signs 8 0x9052953250a19231903121303210219772963295)) = box17503_0_gram516_run24 := by decide +kernel

private def box17503_0_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram516_run24.bind (run row17503Orientation.signs 2 0x90529532))).map Grid.toRows)
private def box17503_0_gram516_run32 : Option (Grid 11) := box17503_0_gram516_run32Rows.map Grid.ofRows
private theorem box17503_0_gram516_run32_eq : (box17503_0_gram516_run24.bind (run row17503Orientation.signs 2 0x90529532)) = box17503_0_gram516_run32 := by decide +kernel

private theorem box17503_0_gram516_run : box17503_0_gram514_right.bind (run row17503Orientation.signs 34 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a37174517251a94175a853a891a85198a98591a495a3718387a154a1a981a081a371) = box17503_0_gram516_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a37174517251a94175a853a891a85198a98591a495a3718387a154a1a981a081a371 box17503_0_gram516_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a37174517251a94175a853a891a85198a985 box17503_0_gram516_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a371 box17503_0_gram516_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9052953250a19231903121303210219772963295 box17503_0_gram516_run24_eq (box17503_0_gram516_run32_eq))))

def box17503_0_gram516 : Tree 11 := .close 34 0x9052953250a1923190312130321021977296329597a491a495a392a374a197819381a37174517251a94175a853a891a85198a98591a495a3718387a154a1a981a081a371
private theorem box17503_0_gram516_checked : box17503_0_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram514_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram516_run (by decide +kernel)

def box17503_0_gram514 : Tree 11 := .split 14 0x519895a3938191a4a94153a891a4a371a94175a891a891a4718387a1 1 10 (155628454705762) box17503_0_gram515 box17503_0_gram516
private theorem box17503_0_gram514_checked : box17503_0_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram504_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram514_run box17503_0_gram514_left_eq box17503_0_gram514_right_eq box17503_0_gram515_checked box17503_0_gram516_checked

def box17503_0_gram504 : Tree 11 := .split 2 0x82a5a285 1 8 (119229662738392) box17503_0_gram505 box17503_0_gram514
private theorem box17503_0_gram504_checked : box17503_0_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram503_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram504_run box17503_0_gram504_left_eq box17503_0_gram504_right_eq box17503_0_gram505_checked box17503_0_gram514_checked

private theorem box17503_0_gram517_run : box17503_0_gram503_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram503_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram503_right

private def box17503_0_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram503_right 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram517_left : Option (Grid 11) := box17503_0_gram517_leftRows.map Grid.ofRows
private theorem box17503_0_gram517_left_eq : splitChild? row17503Orientation.signs box17503_0_gram503_right 0 0 1 8 (119229662738392) false = box17503_0_gram517_left := by decide +kernel

private def box17503_0_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram503_right 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram517_right : Option (Grid 11) := box17503_0_gram517_rightRows.map Grid.ofRows
private theorem box17503_0_gram517_right_eq : splitChild? row17503Orientation.signs box17503_0_gram503_right 0 0 1 8 (119229662738392) true = box17503_0_gram517_right := by decide +kernel

private def box17503_0_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram517_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram518_run0 : Option (Grid 11) := box17503_0_gram518_run0Rows.map Grid.ofRows
private theorem box17503_0_gram518_run0_eq : (box17503_0_gram517_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram518_run0 := by decide +kernel

private theorem box17503_0_gram518_run : box17503_0_gram517_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram518_run0 :=
  box17503_0_gram518_run0_eq

private def box17503_0_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram518_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram518_left : Option (Grid 11) := box17503_0_gram518_leftRows.map Grid.ofRows
private theorem box17503_0_gram518_left_eq : splitChild? row17503Orientation.signs box17503_0_gram518_run0 0 0 1 10 (155628454705762) false = box17503_0_gram518_left := by decide +kernel

private def box17503_0_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram518_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram518_right : Option (Grid 11) := box17503_0_gram518_rightRows.map Grid.ofRows
private theorem box17503_0_gram518_right_eq : splitChild? row17503Orientation.signs box17503_0_gram518_run0 0 0 1 10 (155628454705762) true = box17503_0_gram518_right := by decide +kernel

private def box17503_0_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram518_left.bind (run row17503Orientation.signs 3 0x91a451a4a081))).map Grid.toRows)
private def box17503_0_gram519_run0 : Option (Grid 11) := box17503_0_gram519_run0Rows.map Grid.ofRows
private theorem box17503_0_gram519_run0_eq : (box17503_0_gram518_left.bind (run row17503Orientation.signs 3 0x91a451a4a081)) = box17503_0_gram519_run0 := by decide +kernel

private theorem box17503_0_gram519_run : box17503_0_gram518_left.bind (run row17503Orientation.signs 3 0x91a451a4a081) = box17503_0_gram519_run0 :=
  box17503_0_gram519_run0_eq

private def box17503_0_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram519_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram519_left : Option (Grid 11) := box17503_0_gram519_leftRows.map Grid.ofRows
private theorem box17503_0_gram519_left_eq : splitChild? row17503Orientation.signs box17503_0_gram519_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram519_left := by decide +kernel

private def box17503_0_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram519_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram519_right : Option (Grid 11) := box17503_0_gram519_rightRows.map Grid.ofRows
private theorem box17503_0_gram519_right_eq : splitChild? row17503Orientation.signs box17503_0_gram519_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram519_right := by decide +kernel

private def box17503_0_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram519_left.bind (run row17503Orientation.signs 8 0x905292a1a98190819031a9212180a28591a482a0a985954354a193814381a2512180215053a851a850a882a591a484a1a981a381))).map Grid.toRows)
private def box17503_0_gram520_run0 : Option (Grid 11) := box17503_0_gram520_run0Rows.map Grid.ofRows
private theorem box17503_0_gram520_run0_eq : (box17503_0_gram519_left.bind (run row17503Orientation.signs 8 0x905292a1a98190819031a9212180a28591a482a0a985954354a193814381a2512180215053a851a850a882a591a484a1a981a381)) = box17503_0_gram520_run0 := by decide +kernel

private def box17503_0_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram520_run0.bind (run row17503Orientation.signs 8 0x905292a1a98190819031a9212180a28591a482a0a985954354a193814381a25121802150))).map Grid.toRows)
private def box17503_0_gram520_run8 : Option (Grid 11) := box17503_0_gram520_run8Rows.map Grid.ofRows
private theorem box17503_0_gram520_run8_eq : (box17503_0_gram520_run0.bind (run row17503Orientation.signs 8 0x905292a1a98190819031a9212180a28591a482a0a985954354a193814381a25121802150)) = box17503_0_gram520_run8 := by decide +kernel

private def box17503_0_gram520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram520_run8.bind (run row17503Orientation.signs 8 0x905292a1a98190819031a9212180a28591a482a0))).map Grid.toRows)
private def box17503_0_gram520_run16 : Option (Grid 11) := box17503_0_gram520_run16Rows.map Grid.ofRows
private theorem box17503_0_gram520_run16_eq : (box17503_0_gram520_run8.bind (run row17503Orientation.signs 8 0x905292a1a98190819031a9212180a28591a482a0)) = box17503_0_gram520_run16 := by decide +kernel

private def box17503_0_gram520_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram520_run16.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_0_gram520_run24 : Option (Grid 11) := box17503_0_gram520_run24Rows.map Grid.ofRows
private theorem box17503_0_gram520_run24_eq : (box17503_0_gram520_run16.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_0_gram520_run24 := by decide +kernel

private theorem box17503_0_gram520_run : box17503_0_gram519_left.bind (run row17503Orientation.signs 26 0x905292a1a98190819031a9212180a28591a482a0a985954354a193814381a2512180215053a851a850a882a591a484a1a981a381) = box17503_0_gram520_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905292a1a98190819031a9212180a28591a482a0a985954354a193814381a2512180215053a851a850a882a591a484a1a981a381 box17503_0_gram520_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a1a98190819031a9212180a28591a482a0a985954354a193814381a25121802150 box17503_0_gram520_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a98190819031a9212180a28591a482a0 box17503_0_gram520_run16_eq (box17503_0_gram520_run24_eq)))

def box17503_0_gram520 : Tree 11 := .close 26 0x905292a1a98190819031a9212180a28591a482a0a985954354a193814381a2512180215053a851a850a882a591a484a1a981a381
private theorem box17503_0_gram520_checked : box17503_0_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram519_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram520_run (by decide +kernel)

private def box17503_0_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram519_right.bind (run row17503Orientation.signs 8 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a9859184954354a193814381a25184a0215053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_0_gram521_run0 : Option (Grid 11) := box17503_0_gram521_run0Rows.map Grid.ofRows
private theorem box17503_0_gram521_run0_eq : (box17503_0_gram519_right.bind (run row17503Orientation.signs 8 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a9859184954354a193814381a25184a0215053a851a850a8918484a140a1a381a081)) = box17503_0_gram521_run0 := by decide +kernel

private def box17503_0_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram521_run0.bind (run row17503Orientation.signs 8 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a9859184954354a193814381a25184a02150))).map Grid.toRows)
private def box17503_0_gram521_run8 : Option (Grid 11) := box17503_0_gram521_run8Rows.map Grid.ofRows
private theorem box17503_0_gram521_run8_eq : (box17503_0_gram521_run0.bind (run row17503Orientation.signs 8 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a9859184954354a193814381a25184a02150)) = box17503_0_gram521_run8 := by decide +kernel

private def box17503_0_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram521_run8.bind (run row17503Orientation.signs 8 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a985))).map Grid.toRows)
private def box17503_0_gram521_run16 : Option (Grid 11) := box17503_0_gram521_run16Rows.map Grid.ofRows
private theorem box17503_0_gram521_run16_eq : (box17503_0_gram521_run8.bind (run row17503Orientation.signs 8 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a985)) = box17503_0_gram521_run16 := by decide +kernel

private def box17503_0_gram521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram521_run16.bind (run row17503Orientation.signs 8 0x93819321218021308210321021a932a8a985))).map Grid.toRows)
private def box17503_0_gram521_run24 : Option (Grid 11) := box17503_0_gram521_run24Rows.map Grid.ofRows
private theorem box17503_0_gram521_run24_eq : (box17503_0_gram521_run16.bind (run row17503Orientation.signs 8 0x93819321218021308210321021a932a8a985)) = box17503_0_gram521_run24 := by decide +kernel

private def box17503_0_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram521_run24.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_0_gram521_run32 : Option (Grid 11) := box17503_0_gram521_run32Rows.map Grid.ofRows
private theorem box17503_0_gram521_run32_eq : (box17503_0_gram521_run24.bind (run row17503Orientation.signs 1 0x9381)) = box17503_0_gram521_run32 := by decide +kernel

private theorem box17503_0_gram521_run : box17503_0_gram519_right.bind (run row17503Orientation.signs 33 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a9859184954354a193814381a25184a0215053a851a850a8918484a140a1a381a081) = box17503_0_gram521_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a9859184954354a193814381a25184a0215053a851a850a8918484a140a1a381a081 box17503_0_gram521_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a9859184954354a193814381a25184a02150 box17503_0_gram521_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a985 box17503_0_gram521_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x93819321218021308210321021a932a8a985 box17503_0_gram521_run24_eq (box17503_0_gram521_run32_eq))))

def box17503_0_gram521 : Tree 11 := .close 33 0x93819321218021308210321021a932a8a985a285928591a49543a981938182a0a9859184954354a193814381a25184a0215053a851a850a8918484a140a1a381a081
private theorem box17503_0_gram521_checked : box17503_0_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram519_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram521_run (by decide +kernel)

def box17503_0_gram519 : Tree 11 := .split 3 0x91a451a4a081 8 10 (-103602928984983) box17503_0_gram520 box17503_0_gram521
private theorem box17503_0_gram519_checked : box17503_0_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram518_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram519_run box17503_0_gram519_left_eq box17503_0_gram519_right_eq box17503_0_gram520_checked box17503_0_gram521_checked

private def box17503_0_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram518_right.bind (run row17503Orientation.signs 8 0x938191a451a454a1a98191a451a4a98191a4a981a041))).map Grid.toRows)
private def box17503_0_gram522_run0 : Option (Grid 11) := box17503_0_gram522_run0Rows.map Grid.ofRows
private theorem box17503_0_gram522_run0_eq : (box17503_0_gram518_right.bind (run row17503Orientation.signs 8 0x938191a451a454a1a98191a451a4a98191a4a981a041)) = box17503_0_gram522_run0 := by decide +kernel

private def box17503_0_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram522_run0.bind (run row17503Orientation.signs 3 0x938191a451a4))).map Grid.toRows)
private def box17503_0_gram522_run8 : Option (Grid 11) := box17503_0_gram522_run8Rows.map Grid.ofRows
private theorem box17503_0_gram522_run8_eq : (box17503_0_gram522_run0.bind (run row17503Orientation.signs 3 0x938191a451a4)) = box17503_0_gram522_run8 := by decide +kernel

private theorem box17503_0_gram522_run : box17503_0_gram518_right.bind (run row17503Orientation.signs 11 0x938191a451a454a1a98191a451a4a98191a4a981a041) = box17503_0_gram522_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x938191a451a454a1a98191a451a4a98191a4a981a041 box17503_0_gram522_run0_eq (box17503_0_gram522_run8_eq)

private def box17503_0_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram522_run8 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram522_left : Option (Grid 11) := box17503_0_gram522_leftRows.map Grid.ofRows
private theorem box17503_0_gram522_left_eq : splitChild? row17503Orientation.signs box17503_0_gram522_run8 0 0 8 10 (-103602928984983) false = box17503_0_gram522_left := by decide +kernel

private def box17503_0_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram522_run8 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram522_right : Option (Grid 11) := box17503_0_gram522_rightRows.map Grid.ofRows
private theorem box17503_0_gram522_right_eq : splitChild? row17503Orientation.signs box17503_0_gram522_run8 0 0 8 10 (-103602928984983) true = box17503_0_gram522_right := by decide +kernel

private def box17503_0_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram522_left.bind (run row17503Orientation.signs 8 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041903191a8a985954354a193814381408153a891a851a882a591a484a1a981a381))).map Grid.toRows)
private def box17503_0_gram523_run0 : Option (Grid 11) := box17503_0_gram523_run0Rows.map Grid.ofRows
private theorem box17503_0_gram523_run0_eq : (box17503_0_gram522_left.bind (run row17503Orientation.signs 8 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041903191a8a985954354a193814381408153a891a851a882a591a484a1a981a381)) = box17503_0_gram523_run0 := by decide +kernel

private def box17503_0_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram523_run0.bind (run row17503Orientation.signs 8 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041903191a8a985954354a1938143814081))).map Grid.toRows)
private def box17503_0_gram523_run8 : Option (Grid 11) := box17503_0_gram523_run8Rows.map Grid.ofRows
private theorem box17503_0_gram523_run8_eq : (box17503_0_gram523_run0.bind (run row17503Orientation.signs 8 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041903191a8a985954354a1938143814081)) = box17503_0_gram523_run8 := by decide +kernel

private def box17503_0_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram523_run8.bind (run row17503Orientation.signs 8 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041))).map Grid.toRows)
private def box17503_0_gram523_run16 : Option (Grid 11) := box17503_0_gram523_run16Rows.map Grid.ofRows
private theorem box17503_0_gram523_run16_eq : (box17503_0_gram523_run8.bind (run row17503Orientation.signs 8 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041)) = box17503_0_gram523_run16 := by decide +kernel

private def box17503_0_gram523_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram523_run16.bind (run row17503Orientation.signs 8 0x109891a49052923191803210a98591a495439062605292a1a98193819081a25121802150))).map Grid.toRows)
private def box17503_0_gram523_run24 : Option (Grid 11) := box17503_0_gram523_run24Rows.map Grid.ofRows
private theorem box17503_0_gram523_run24_eq : (box17503_0_gram523_run16.bind (run row17503Orientation.signs 8 0x109891a49052923191803210a98591a495439062605292a1a98193819081a25121802150)) = box17503_0_gram523_run24 := by decide +kernel

private def box17503_0_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram523_run24.bind (run row17503Orientation.signs 8 0x109891a49052923191803210a98591a495439062))).map Grid.toRows)
private def box17503_0_gram523_run32 : Option (Grid 11) := box17503_0_gram523_run32Rows.map Grid.ofRows
private theorem box17503_0_gram523_run32_eq : (box17503_0_gram523_run24.bind (run row17503Orientation.signs 8 0x109891a49052923191803210a98591a495439062)) = box17503_0_gram523_run32 := by decide +kernel

private def box17503_0_gram523_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram523_run32.bind (run row17503Orientation.signs 2 0x109891a4))).map Grid.toRows)
private def box17503_0_gram523_run40 : Option (Grid 11) := box17503_0_gram523_run40Rows.map Grid.ofRows
private theorem box17503_0_gram523_run40_eq : (box17503_0_gram523_run32.bind (run row17503Orientation.signs 2 0x109891a4)) = box17503_0_gram523_run40 := by decide +kernel

private theorem box17503_0_gram523_run : box17503_0_gram522_left.bind (run row17503Orientation.signs 42 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041903191a8a985954354a193814381408153a891a851a882a591a484a1a981a381) = box17503_0_gram523_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041903191a8a985954354a193814381408153a891a851a882a591a484a1a981a381 box17503_0_gram523_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041903191a8a985954354a1938143814081 box17503_0_gram523_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041 box17503_0_gram523_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x109891a49052923191803210a98591a495439062605292a1a98193819081a25121802150 box17503_0_gram523_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x109891a49052923191803210a98591a495439062 box17503_0_gram523_run32_eq (box17503_0_gram523_run40_eq)))))

def box17503_0_gram523 : Tree 11 := .close 42 0x109891a49052923191803210a98591a495439062605292a1a98193819081a2512180215091a850a8a98591a495439381a081a041903191a8a985954354a193814381408153a891a851a882a591a484a1a981a381
private theorem box17503_0_gram523_checked : box17503_0_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram522_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram523_run (by decide +kernel)

private def box17503_0_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram522_right.bind (run row17503Orientation.signs 8 0x905292a1a98190812180a28591a490a482a021a0a985a285954354a14381408182a0a25053a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_0_gram524_run0 : Option (Grid 11) := box17503_0_gram524_run0Rows.map Grid.ofRows
private theorem box17503_0_gram524_run0_eq : (box17503_0_gram522_right.bind (run row17503Orientation.signs 8 0x905292a1a98190812180a28591a490a482a021a0a985a285954354a14381408182a0a25053a851a850a884a1a381a081)) = box17503_0_gram524_run0 := by decide +kernel

private def box17503_0_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram524_run0.bind (run row17503Orientation.signs 8 0x905292a1a98190812180a28591a490a482a021a0a985a285954354a143814081))).map Grid.toRows)
private def box17503_0_gram524_run8 : Option (Grid 11) := box17503_0_gram524_run8Rows.map Grid.ofRows
private theorem box17503_0_gram524_run8_eq : (box17503_0_gram524_run0.bind (run row17503Orientation.signs 8 0x905292a1a98190812180a28591a490a482a021a0a985a285954354a143814081)) = box17503_0_gram524_run8 := by decide +kernel

private def box17503_0_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram524_run8.bind (run row17503Orientation.signs 8 0x905292a1a98190812180a28591a490a4))).map Grid.toRows)
private def box17503_0_gram524_run16 : Option (Grid 11) := box17503_0_gram524_run16Rows.map Grid.ofRows
private theorem box17503_0_gram524_run16_eq : (box17503_0_gram524_run8.bind (run row17503Orientation.signs 8 0x905292a1a98190812180a28591a490a4)) = box17503_0_gram524_run16 := by decide +kernel

private theorem box17503_0_gram524_run : box17503_0_gram522_right.bind (run row17503Orientation.signs 24 0x905292a1a98190812180a28591a490a482a021a0a985a285954354a14381408182a0a25053a851a850a884a1a381a081) = box17503_0_gram524_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905292a1a98190812180a28591a490a482a021a0a985a285954354a14381408182a0a25053a851a850a884a1a381a081 box17503_0_gram524_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a1a98190812180a28591a490a482a021a0a985a285954354a143814081 box17503_0_gram524_run8_eq (box17503_0_gram524_run16_eq))

def box17503_0_gram524 : Tree 11 := .close 24 0x905292a1a98190812180a28591a490a482a021a0a985a285954354a14381408182a0a25053a851a850a884a1a381a081
private theorem box17503_0_gram524_checked : box17503_0_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram522_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram524_run (by decide +kernel)

def box17503_0_gram522 : Tree 11 := .split 11 0x938191a451a454a1a98191a451a4a98191a4a981a041 8 10 (-103602928984983) box17503_0_gram523 box17503_0_gram524
private theorem box17503_0_gram522_checked : box17503_0_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram518_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram522_run box17503_0_gram522_left_eq box17503_0_gram522_right_eq box17503_0_gram523_checked box17503_0_gram524_checked

def box17503_0_gram518 : Tree 11 := .split 1 0x8031 1 10 (155628454705762) box17503_0_gram519 box17503_0_gram522
private theorem box17503_0_gram518_checked : box17503_0_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram517_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram518_run box17503_0_gram518_left_eq box17503_0_gram518_right_eq box17503_0_gram519_checked box17503_0_gram522_checked

private def box17503_0_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram517_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram525_run0 : Option (Grid 11) := box17503_0_gram525_run0Rows.map Grid.ofRows
private theorem box17503_0_gram525_run0_eq : (box17503_0_gram517_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram525_run0 := by decide +kernel

private theorem box17503_0_gram525_run : box17503_0_gram517_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram525_run0 :=
  box17503_0_gram525_run0_eq

private def box17503_0_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram525_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram525_left : Option (Grid 11) := box17503_0_gram525_leftRows.map Grid.ofRows
private theorem box17503_0_gram525_left_eq : splitChild? row17503Orientation.signs box17503_0_gram525_run0 0 0 1 10 (155628454705762) false = box17503_0_gram525_left := by decide +kernel

private def box17503_0_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram525_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram525_right : Option (Grid 11) := box17503_0_gram525_rightRows.map Grid.ofRows
private theorem box17503_0_gram525_right_eq : splitChild? row17503Orientation.signs box17503_0_gram525_run0 0 0 1 10 (155628454705762) true = box17503_0_gram525_right := by decide +kernel

private def box17503_0_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram525_left.bind (run row17503Orientation.signs 8 0x91a451a4504354a151a454a1a981438153a851a891a451a484a140a1a371))).map Grid.toRows)
private def box17503_0_gram526_run0 : Option (Grid 11) := box17503_0_gram526_run0Rows.map Grid.ofRows
private theorem box17503_0_gram526_run0_eq : (box17503_0_gram525_left.bind (run row17503Orientation.signs 8 0x91a451a4504354a151a454a1a981438153a851a891a451a484a140a1a371)) = box17503_0_gram526_run0 := by decide +kernel

private def box17503_0_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram526_run0.bind (run row17503Orientation.signs 7 0x91a451a4504354a151a454a1a981))).map Grid.toRows)
private def box17503_0_gram526_run8 : Option (Grid 11) := box17503_0_gram526_run8Rows.map Grid.ofRows
private theorem box17503_0_gram526_run8_eq : (box17503_0_gram526_run0.bind (run row17503Orientation.signs 7 0x91a451a4504354a151a454a1a981)) = box17503_0_gram526_run8 := by decide +kernel

private theorem box17503_0_gram526_run : box17503_0_gram525_left.bind (run row17503Orientation.signs 15 0x91a451a4504354a151a454a1a981438153a851a891a451a484a140a1a371) = box17503_0_gram526_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a451a4504354a151a454a1a981438153a851a891a451a484a140a1a371 box17503_0_gram526_run0_eq (box17503_0_gram526_run8_eq)

private def box17503_0_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram526_run8 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram526_left : Option (Grid 11) := box17503_0_gram526_leftRows.map Grid.ofRows
private theorem box17503_0_gram526_left_eq : splitChild? row17503Orientation.signs box17503_0_gram526_run8 0 0 8 10 (-103602928984983) false = box17503_0_gram526_left := by decide +kernel

private def box17503_0_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram526_run8 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram526_right : Option (Grid 11) := box17503_0_gram526_rightRows.map Grid.ofRows
private theorem box17503_0_gram526_right_eq : splitChild? row17503Orientation.signs box17503_0_gram526_run8 0 0 8 10 (-103602928984983) true = box17503_0_gram526_right := by decide +kernel

private def box17503_0_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram526_left.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a1938191a8a98551a4954354a19381438153a891a851a850a8a28591a484a1a981a381))).map Grid.toRows)
private def box17503_0_gram527_run0 : Option (Grid 11) := box17503_0_gram527_run0Rows.map Grid.ofRows
private theorem box17503_0_gram527_run0_eq : (box17503_0_gram526_left.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a1938191a8a98551a4954354a19381438153a891a851a850a8a28591a484a1a981a381)) = box17503_0_gram527_run0 := by decide +kernel

private def box17503_0_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram527_run0.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a1938191a8a98551a4954354a19381438153a8))).map Grid.toRows)
private def box17503_0_gram527_run8 : Option (Grid 11) := box17503_0_gram527_run8Rows.map Grid.ofRows
private theorem box17503_0_gram527_run8_eq : (box17503_0_gram527_run0.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a1938191a8a98551a4954354a19381438153a8)) = box17503_0_gram527_run8 := by decide +kernel

private def box17503_0_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram527_run8.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a19381))).map Grid.toRows)
private def box17503_0_gram527_run16 : Option (Grid 11) := box17503_0_gram527_run16Rows.map Grid.ofRows
private theorem box17503_0_gram527_run16_eq : (box17503_0_gram527_run8.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a19381)) = box17503_0_gram527_run16 := by decide +kernel

private def box17503_0_gram527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram527_run16.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543))).map Grid.toRows)
private def box17503_0_gram527_run24 : Option (Grid 11) := box17503_0_gram527_run24Rows.map Grid.ofRows
private theorem box17503_0_gram527_run24_eq : (box17503_0_gram527_run16.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543)) = box17503_0_gram527_run24 := by decide +kernel

private def box17503_0_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram527_run24.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a9419031918095a8a98591a49052))).map Grid.toRows)
private def box17503_0_gram527_run32 : Option (Grid 11) := box17503_0_gram527_run32Rows.map Grid.ofRows
private theorem box17503_0_gram527_run32_eq : (box17503_0_gram527_run24.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a9419031918095a8a98591a49052)) = box17503_0_gram527_run32 := by decide +kernel

private def box17503_0_gram527_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram527_run32.bind (run row17503Orientation.signs 5 0x9130931091a4905292a1))).map Grid.toRows)
private def box17503_0_gram527_run40 : Option (Grid 11) := box17503_0_gram527_run40Rows.map Grid.ofRows
private theorem box17503_0_gram527_run40_eq : (box17503_0_gram527_run32.bind (run row17503Orientation.signs 5 0x9130931091a4905292a1)) = box17503_0_gram527_run40 := by decide +kernel

private theorem box17503_0_gram527_run : box17503_0_gram526_left.bind (run row17503Orientation.signs 45 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a1938191a8a98551a4954354a19381438153a891a851a850a8a28591a484a1a981a381) = box17503_0_gram527_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a1938191a8a98551a4954354a19381438153a891a851a850a8a28591a484a1a981a381 box17503_0_gram527_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a1938191a8a98551a4954354a19381438153a8 box17503_0_gram527_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a19381 box17503_0_gram527_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543 box17503_0_gram527_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9130931091a4905292a19381a9419031918095a8a98591a49052 box17503_0_gram527_run32_eq (box17503_0_gram527_run40_eq)))))

def box17503_0_gram527 : Tree 11 := .close 45 0x9130931091a4905292a19381a9419031918095a8a98591a4905292a1a981903195a891a8a98591a49543a981938191a8a98591a4954354a1938191a8a98551a4954354a19381438153a891a851a850a8a28591a484a1a981a381
private theorem box17503_0_gram527_checked : box17503_0_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram526_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram527_run (by decide +kernel)

private def box17503_0_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram526_right.bind (run row17503Orientation.signs 8 0x90529271903195a850a8729691a497a192a1a9819381a98591a49543938191a8a985954354a19381438153a891a851a884a1a381))).map Grid.toRows)
private def box17503_0_gram528_run0 : Option (Grid 11) := box17503_0_gram528_run0Rows.map Grid.ofRows
private theorem box17503_0_gram528_run0_eq : (box17503_0_gram526_right.bind (run row17503Orientation.signs 8 0x90529271903195a850a8729691a497a192a1a9819381a98591a49543938191a8a985954354a19381438153a891a851a884a1a381)) = box17503_0_gram528_run0 := by decide +kernel

private def box17503_0_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram528_run0.bind (run row17503Orientation.signs 8 0x90529271903195a850a8729691a497a192a1a9819381a98591a49543938191a8a9859543))).map Grid.toRows)
private def box17503_0_gram528_run8 : Option (Grid 11) := box17503_0_gram528_run8Rows.map Grid.ofRows
private theorem box17503_0_gram528_run8_eq : (box17503_0_gram528_run0.bind (run row17503Orientation.signs 8 0x90529271903195a850a8729691a497a192a1a9819381a98591a49543938191a8a9859543)) = box17503_0_gram528_run8 := by decide +kernel

private def box17503_0_gram528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram528_run8.bind (run row17503Orientation.signs 8 0x90529271903195a850a8729691a497a192a1a981))).map Grid.toRows)
private def box17503_0_gram528_run16 : Option (Grid 11) := box17503_0_gram528_run16Rows.map Grid.ofRows
private theorem box17503_0_gram528_run16_eq : (box17503_0_gram528_run8.bind (run row17503Orientation.signs 8 0x90529271903195a850a8729691a497a192a1a981)) = box17503_0_gram528_run16 := by decide +kernel

private def box17503_0_gram528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram528_run16.bind (run row17503Orientation.signs 2 0x90529271))).map Grid.toRows)
private def box17503_0_gram528_run24 : Option (Grid 11) := box17503_0_gram528_run24Rows.map Grid.ofRows
private theorem box17503_0_gram528_run24_eq : (box17503_0_gram528_run16.bind (run row17503Orientation.signs 2 0x90529271)) = box17503_0_gram528_run24 := by decide +kernel

private theorem box17503_0_gram528_run : box17503_0_gram526_right.bind (run row17503Orientation.signs 26 0x90529271903195a850a8729691a497a192a1a9819381a98591a49543938191a8a985954354a19381438153a891a851a884a1a381) = box17503_0_gram528_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90529271903195a850a8729691a497a192a1a9819381a98591a49543938191a8a985954354a19381438153a891a851a884a1a381 box17503_0_gram528_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90529271903195a850a8729691a497a192a1a9819381a98591a49543938191a8a9859543 box17503_0_gram528_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90529271903195a850a8729691a497a192a1a981 box17503_0_gram528_run16_eq (box17503_0_gram528_run24_eq)))

def box17503_0_gram528 : Tree 11 := .close 26 0x90529271903195a850a8729691a497a192a1a9819381a98591a49543938191a8a985954354a19381438153a891a851a884a1a381
private theorem box17503_0_gram528_checked : box17503_0_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram526_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram528_run (by decide +kernel)

def box17503_0_gram526 : Tree 11 := .split 15 0x91a451a4504354a151a454a1a981438153a851a891a451a484a140a1a371 8 10 (-103602928984983) box17503_0_gram527 box17503_0_gram528
private theorem box17503_0_gram526_checked : box17503_0_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram525_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram526_run box17503_0_gram526_left_eq box17503_0_gram526_right_eq box17503_0_gram527_checked box17503_0_gram528_checked

private def box17503_0_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram525_right.bind (run row17503Orientation.signs 8 0x51a454a19031519891a4504354a1a9819381438153a8519891a451a484a140a1a981a371))).map Grid.toRows)
private def box17503_0_gram529_run0 : Option (Grid 11) := box17503_0_gram529_run0Rows.map Grid.ofRows
private theorem box17503_0_gram529_run0_eq : (box17503_0_gram525_right.bind (run row17503Orientation.signs 8 0x51a454a19031519891a4504354a1a9819381438153a8519891a451a484a140a1a981a371)) = box17503_0_gram529_run0 := by decide +kernel

private def box17503_0_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram529_run0.bind (run row17503Orientation.signs 8 0x51a454a19031519891a4504354a1a98193814381))).map Grid.toRows)
private def box17503_0_gram529_run8 : Option (Grid 11) := box17503_0_gram529_run8Rows.map Grid.ofRows
private theorem box17503_0_gram529_run8_eq : (box17503_0_gram529_run0.bind (run row17503Orientation.signs 8 0x51a454a19031519891a4504354a1a98193814381)) = box17503_0_gram529_run8 := by decide +kernel

private def box17503_0_gram529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram529_run8.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_0_gram529_run16 : Option (Grid 11) := box17503_0_gram529_run16Rows.map Grid.ofRows
private theorem box17503_0_gram529_run16_eq : (box17503_0_gram529_run8.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_0_gram529_run16 := by decide +kernel

private theorem box17503_0_gram529_run : box17503_0_gram525_right.bind (run row17503Orientation.signs 18 0x51a454a19031519891a4504354a1a9819381438153a8519891a451a484a140a1a981a371) = box17503_0_gram529_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x51a454a19031519891a4504354a1a9819381438153a8519891a451a484a140a1a981a371 box17503_0_gram529_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x51a454a19031519891a4504354a1a98193814381 box17503_0_gram529_run8_eq (box17503_0_gram529_run16_eq))

private def box17503_0_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram529_run16 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram529_left : Option (Grid 11) := box17503_0_gram529_leftRows.map Grid.ofRows
private theorem box17503_0_gram529_left_eq : splitChild? row17503Orientation.signs box17503_0_gram529_run16 0 0 8 10 (-103602928984983) false = box17503_0_gram529_left := by decide +kernel

private def box17503_0_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram529_run16 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram529_right : Option (Grid 11) := box17503_0_gram529_rightRows.map Grid.ofRows
private theorem box17503_0_gram529_right_eq : splitChild? row17503Orientation.signs box17503_0_gram529_run16 0 0 8 10 (-103602928984983) true = box17503_0_gram529_right := by decide +kernel

private def box17503_0_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram529_left.bind (run row17503Orientation.signs 8 0x9831931091a4a194905292a193819081a94195a891a8a98591a495a39381a371a94153a891a850a8a28591a4718387a1a981))).map Grid.toRows)
private def box17503_0_gram530_run0 : Option (Grid 11) := box17503_0_gram530_run0Rows.map Grid.ofRows
private theorem box17503_0_gram530_run0_eq : (box17503_0_gram529_left.bind (run row17503Orientation.signs 8 0x9831931091a4a194905292a193819081a94195a891a8a98591a495a39381a371a94153a891a850a8a28591a4718387a1a981)) = box17503_0_gram530_run0 := by decide +kernel

private def box17503_0_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram530_run0.bind (run row17503Orientation.signs 8 0x9831931091a4a194905292a193819081a94195a891a8a98591a495a39381a371a941))).map Grid.toRows)
private def box17503_0_gram530_run8 : Option (Grid 11) := box17503_0_gram530_run8Rows.map Grid.ofRows
private theorem box17503_0_gram530_run8_eq : (box17503_0_gram530_run0.bind (run row17503Orientation.signs 8 0x9831931091a4a194905292a193819081a94195a891a8a98591a495a39381a371a941)) = box17503_0_gram530_run8 := by decide +kernel

private def box17503_0_gram530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram530_run8.bind (run row17503Orientation.signs 8 0x9831931091a4a194905292a193819081a941))).map Grid.toRows)
private def box17503_0_gram530_run16 : Option (Grid 11) := box17503_0_gram530_run16Rows.map Grid.ofRows
private theorem box17503_0_gram530_run16_eq : (box17503_0_gram530_run8.bind (run row17503Orientation.signs 8 0x9831931091a4a194905292a193819081a941)) = box17503_0_gram530_run16 := by decide +kernel

private def box17503_0_gram530_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram530_run16.bind (run row17503Orientation.signs 1 0x9831))).map Grid.toRows)
private def box17503_0_gram530_run24 : Option (Grid 11) := box17503_0_gram530_run24Rows.map Grid.ofRows
private theorem box17503_0_gram530_run24_eq : (box17503_0_gram530_run16.bind (run row17503Orientation.signs 1 0x9831)) = box17503_0_gram530_run24 := by decide +kernel

private theorem box17503_0_gram530_run : box17503_0_gram529_left.bind (run row17503Orientation.signs 25 0x9831931091a4a194905292a193819081a94195a891a8a98591a495a39381a371a94153a891a850a8a28591a4718387a1a981) = box17503_0_gram530_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9831931091a4a194905292a193819081a94195a891a8a98591a495a39381a371a94153a891a850a8a28591a4718387a1a981 box17503_0_gram530_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9831931091a4a194905292a193819081a94195a891a8a98591a495a39381a371a941 box17503_0_gram530_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9831931091a4a194905292a193819081a941 box17503_0_gram530_run16_eq (box17503_0_gram530_run24_eq)))

def box17503_0_gram530 : Tree 11 := .close 25 0x9831931091a4a194905292a193819081a94195a891a8a98591a495a39381a371a94153a891a850a8a28591a4718387a1a981
private theorem box17503_0_gram530_checked : box17503_0_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram529_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram530_run (by decide +kernel)

private def box17503_0_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram529_right.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a98591a4954354a19381a94191a8a98551a4954354a1938153a891a851a850a8a381))).map Grid.toRows)
private def box17503_0_gram531_run0 : Option (Grid 11) := box17503_0_gram531_run0Rows.map Grid.ofRows
private theorem box17503_0_gram531_run0_eq : (box17503_0_gram529_right.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a98591a4954354a19381a94191a8a98551a4954354a1938153a891a851a850a8a381)) = box17503_0_gram531_run0 := by decide +kernel

private def box17503_0_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram531_run0.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a98591a4954354a19381a94191a8a98551a4))).map Grid.toRows)
private def box17503_0_gram531_run8 : Option (Grid 11) := box17503_0_gram531_run8Rows.map Grid.ofRows
private theorem box17503_0_gram531_run8_eq : (box17503_0_gram531_run0.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a98591a4954354a19381a94191a8a98551a4)) = box17503_0_gram531_run8 := by decide +kernel

private def box17503_0_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram531_run8.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a985))).map Grid.toRows)
private def box17503_0_gram531_run16 : Option (Grid 11) := box17503_0_gram531_run16Rows.map Grid.ofRows
private theorem box17503_0_gram531_run16_eq : (box17503_0_gram531_run8.bind (run row17503Orientation.signs 8 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a985)) = box17503_0_gram531_run16 := by decide +kernel

private def box17503_0_gram531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram531_run16.bind (run row17503Orientation.signs 7 0x931091a490529381a94192319031))).map Grid.toRows)
private def box17503_0_gram531_run24 : Option (Grid 11) := box17503_0_gram531_run24Rows.map Grid.ofRows
private theorem box17503_0_gram531_run24_eq : (box17503_0_gram531_run16.bind (run row17503Orientation.signs 7 0x931091a490529381a94192319031)) = box17503_0_gram531_run24 := by decide +kernel

private theorem box17503_0_gram531_run : box17503_0_gram529_right.bind (run row17503Orientation.signs 31 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a98591a4954354a19381a94191a8a98551a4954354a1938153a891a851a850a8a381) = box17503_0_gram531_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a98591a4954354a19381a94191a8a98551a4954354a1938153a891a851a850a8a381 box17503_0_gram531_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a98591a4954354a19381a94191a8a98551a4 box17503_0_gram531_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a985 box17503_0_gram531_run16_eq (box17503_0_gram531_run24_eq)))

def box17503_0_gram531 : Tree 11 := .close 31 0x931091a490529381a9419231903195a891a8a98591a49543a9819381a98591a4954354a19381a94191a8a98551a4954354a1938153a891a851a850a8a381
private theorem box17503_0_gram531_checked : box17503_0_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram529_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram531_run (by decide +kernel)

def box17503_0_gram529 : Tree 11 := .split 18 0x51a454a19031519891a4504354a1a9819381438153a8519891a451a484a140a1a981a371 8 10 (-103602928984983) box17503_0_gram530 box17503_0_gram531
private theorem box17503_0_gram529_checked : box17503_0_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram525_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram529_run box17503_0_gram529_left_eq box17503_0_gram529_right_eq box17503_0_gram530_checked box17503_0_gram531_checked

def box17503_0_gram525 : Tree 11 := .split 1 0x8031 1 10 (155628454705762) box17503_0_gram526 box17503_0_gram529
private theorem box17503_0_gram525_checked : box17503_0_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram517_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram525_run box17503_0_gram525_left_eq box17503_0_gram525_right_eq box17503_0_gram526_checked box17503_0_gram529_checked

def box17503_0_gram517 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram518 box17503_0_gram525
private theorem box17503_0_gram517_checked : box17503_0_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram503_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram517_run box17503_0_gram517_left_eq box17503_0_gram517_right_eq box17503_0_gram518_checked box17503_0_gram525_checked

def box17503_0_gram503 : Tree 11 := .split 0 0x0 8 10 (-116609310415178) box17503_0_gram504 box17503_0_gram517
theorem box17503_0_gram503_checked : box17503_0_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram502_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram503_run box17503_0_gram503_left_eq box17503_0_gram503_right_eq box17503_0_gram504_checked box17503_0_gram517_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
