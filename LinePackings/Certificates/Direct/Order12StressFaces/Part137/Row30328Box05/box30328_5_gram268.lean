module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram210_right.bind (run row30328Orientation.signs 5 0x72a6a6b7ba7575a665a7))).map Grid.toRows)
private def box30328_5_gram268_run0 : Option (Grid 12) := box30328_5_gram268_run0Rows.map Grid.ofRows
private theorem box30328_5_gram268_run0_eq : (box30328_5_gram210_right.bind (run row30328Orientation.signs 5 0x72a6a6b7ba7575a665a7)) = box30328_5_gram268_run0 := by decide +kernel

private theorem box30328_5_gram268_run : box30328_5_gram210_right.bind (run row30328Orientation.signs 5 0x72a6a6b7ba7575a665a7) = box30328_5_gram268_run0 :=
  box30328_5_gram268_run0_eq

private def box30328_5_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram268_run0 0 0 0 5 (157744806918971) false).map Grid.toRows)
private def box30328_5_gram268_left : Option (Grid 12) := box30328_5_gram268_leftRows.map Grid.ofRows
private theorem box30328_5_gram268_left_eq : splitChild? row30328Orientation.signs box30328_5_gram268_run0 0 0 0 5 (157744806918971) false = box30328_5_gram268_left := by decide +kernel

private def box30328_5_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram268_run0 0 0 0 5 (157744806918971) true).map Grid.toRows)
private def box30328_5_gram268_right : Option (Grid 12) := box30328_5_gram268_rightRows.map Grid.ofRows
private theorem box30328_5_gram268_right_eq : splitChild? row30328Orientation.signs box30328_5_gram268_run0 0 0 0 5 (157744806918971) true = box30328_5_gram268_right := by decide +kernel

private theorem box30328_5_gram269_run : box30328_5_gram268_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram268_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram268_left

private def box30328_5_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram268_left 0 0 0 7 (157744806918971) false).map Grid.toRows)
private def box30328_5_gram269_left : Option (Grid 12) := box30328_5_gram269_leftRows.map Grid.ofRows
private theorem box30328_5_gram269_left_eq : splitChild? row30328Orientation.signs box30328_5_gram268_left 0 0 0 7 (157744806918971) false = box30328_5_gram269_left := by decide +kernel

private def box30328_5_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram268_left 0 0 0 7 (157744806918971) true).map Grid.toRows)
private def box30328_5_gram269_right : Option (Grid 12) := box30328_5_gram269_rightRows.map Grid.ofRows
private theorem box30328_5_gram269_right_eq : splitChild? row30328Orientation.signs box30328_5_gram268_left 0 0 0 7 (157744806918971) true = box30328_5_gram269_right := by decide +kernel

private theorem box30328_5_gram270_run : box30328_5_gram269_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram269_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram269_left

private def box30328_5_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram269_left 0 0 5 7 (-72219699625389) false).map Grid.toRows)
private def box30328_5_gram270_left : Option (Grid 12) := box30328_5_gram270_leftRows.map Grid.ofRows
private theorem box30328_5_gram270_left_eq : splitChild? row30328Orientation.signs box30328_5_gram269_left 0 0 5 7 (-72219699625389) false = box30328_5_gram270_left := by decide +kernel

private def box30328_5_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram269_left 0 0 5 7 (-72219699625389) true).map Grid.toRows)
private def box30328_5_gram270_right : Option (Grid 12) := box30328_5_gram270_rightRows.map Grid.ofRows
private theorem box30328_5_gram270_right_eq : splitChild? row30328Orientation.signs box30328_5_gram269_left 0 0 5 7 (-72219699625389) true = box30328_5_gram270_right := by decide +kernel

private def box30328_5_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram270_left.bind (run row30328Orientation.signs 12 0x823082b632708650b2a672a680736052a6b765b787b5ba75))).map Grid.toRows)
private def box30328_5_gram271_run0 : Option (Grid 12) := box30328_5_gram271_run0Rows.map Grid.ofRows
private theorem box30328_5_gram271_run0_eq : (box30328_5_gram270_left.bind (run row30328Orientation.signs 12 0x823082b632708650b2a672a680736052a6b765b787b5ba75)) = box30328_5_gram271_run0 := by decide +kernel

private theorem box30328_5_gram271_run : box30328_5_gram270_left.bind (run row30328Orientation.signs 12 0x823082b632708650b2a672a680736052a6b765b787b5ba75) = box30328_5_gram271_run0 :=
  box30328_5_gram271_run0_eq

private def box30328_5_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram271_run0 0 0 0 5 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram271_left : Option (Grid 12) := box30328_5_gram271_leftRows.map Grid.ofRows
private theorem box30328_5_gram271_left_eq : splitChild? row30328Orientation.signs box30328_5_gram271_run0 0 0 0 5 (134169114948800) false = box30328_5_gram271_left := by decide +kernel

private def box30328_5_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram271_run0 0 0 0 5 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram271_right : Option (Grid 12) := box30328_5_gram271_rightRows.map Grid.ofRows
private theorem box30328_5_gram271_right_eq : splitChild? row30328Orientation.signs box30328_5_gram271_run0 0 0 0 5 (134169114948800) true = box30328_5_gram271_right := by decide +kernel

private def box30328_5_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram271_left.bind (run row30328Orientation.signs 20 0x652060b8b0a765877083b0528052873082b6b285805282508230321082b6a0523180865081502150))).map Grid.toRows)
private def box30328_5_gram272_run0 : Option (Grid 12) := box30328_5_gram272_run0Rows.map Grid.ofRows
private theorem box30328_5_gram272_run0_eq : (box30328_5_gram271_left.bind (run row30328Orientation.signs 20 0x652060b8b0a765877083b0528052873082b6b285805282508230321082b6a0523180865081502150)) = box30328_5_gram272_run0 := by decide +kernel

private theorem box30328_5_gram272_run : box30328_5_gram271_left.bind (run row30328Orientation.signs 20 0x652060b8b0a765877083b0528052873082b6b285805282508230321082b6a0523180865081502150) = box30328_5_gram272_run0 :=
  box30328_5_gram272_run0_eq

def box30328_5_gram272 : Tree 12 := .close 20 0x652060b8b0a765877083b0528052873082b6b285805282508230321082b6a0523180865081502150
private theorem box30328_5_gram272_checked : box30328_5_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram271_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram272_run (by decide +kernel)

private def box30328_5_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram271_right.bind (run row30328Orientation.signs 12 0x87608730708380528250821082b680526052865081502150))).map Grid.toRows)
private def box30328_5_gram273_run0 : Option (Grid 12) := box30328_5_gram273_run0Rows.map Grid.ofRows
private theorem box30328_5_gram273_run0_eq : (box30328_5_gram271_right.bind (run row30328Orientation.signs 12 0x87608730708380528250821082b680526052865081502150)) = box30328_5_gram273_run0 := by decide +kernel

private theorem box30328_5_gram273_run : box30328_5_gram271_right.bind (run row30328Orientation.signs 12 0x87608730708380528250821082b680526052865081502150) = box30328_5_gram273_run0 :=
  box30328_5_gram273_run0_eq

def box30328_5_gram273 : Tree 12 := .close 12 0x87608730708380528250821082b680526052865081502150
private theorem box30328_5_gram273_checked : box30328_5_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram271_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram273_run (by decide +kernel)

def box30328_5_gram271 : Tree 12 := .split 12 0x823082b632708650b2a672a680736052a6b765b787b5ba75 0 5 (134169114948800) box30328_5_gram272 box30328_5_gram273
private theorem box30328_5_gram271_checked : box30328_5_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram270_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram271_run box30328_5_gram271_left_eq box30328_5_gram271_right_eq box30328_5_gram272_checked box30328_5_gram273_checked

private def box30328_5_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram270_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_5_gram274_run0 : Option (Grid 12) := box30328_5_gram274_run0Rows.map Grid.ofRows
private theorem box30328_5_gram274_run0_eq : (box30328_5_gram270_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_5_gram274_run0 := by decide +kernel

private theorem box30328_5_gram274_run : box30328_5_gram270_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_5_gram274_run0 :=
  box30328_5_gram274_run0_eq

def box30328_5_gram274 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_5_gram274_checked : box30328_5_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram270_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram274_run (by decide +kernel)

def box30328_5_gram270 : Tree 12 := .split 0 0x0 5 7 (-72219699625389) box30328_5_gram271 box30328_5_gram274
private theorem box30328_5_gram270_checked : box30328_5_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram269_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram270_run box30328_5_gram270_left_eq box30328_5_gram270_right_eq box30328_5_gram271_checked box30328_5_gram274_checked

private def box30328_5_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram269_right.bind (run row30328Orientation.signs 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230))).map Grid.toRows)
private def box30328_5_gram275_run0 : Option (Grid 12) := box30328_5_gram275_run0Rows.map Grid.ofRows
private theorem box30328_5_gram275_run0_eq : (box30328_5_gram269_right.bind (run row30328Orientation.signs 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230)) = box30328_5_gram275_run0 := by decide +kernel

private theorem box30328_5_gram275_run : box30328_5_gram269_right.bind (run row30328Orientation.signs 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230) = box30328_5_gram275_run0 :=
  box30328_5_gram275_run0_eq

def box30328_5_gram275 : Tree 12 := .close 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230
private theorem box30328_5_gram275_checked : box30328_5_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram269_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram275_run (by decide +kernel)

def box30328_5_gram269 : Tree 12 := .split 0 0x0 0 7 (157744806918971) box30328_5_gram270 box30328_5_gram275
private theorem box30328_5_gram269_checked : box30328_5_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram268_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram269_run box30328_5_gram269_left_eq box30328_5_gram269_right_eq box30328_5_gram270_checked box30328_5_gram275_checked

private def box30328_5_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram268_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_5_gram276_run0 : Option (Grid 12) := box30328_5_gram276_run0Rows.map Grid.ofRows
private theorem box30328_5_gram276_run0_eq : (box30328_5_gram268_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_5_gram276_run0 := by decide +kernel

private theorem box30328_5_gram276_run : box30328_5_gram268_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_5_gram276_run0 :=
  box30328_5_gram276_run0_eq

private def box30328_5_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram276_run0 0 0 0 7 (157744806918971) false).map Grid.toRows)
private def box30328_5_gram276_left : Option (Grid 12) := box30328_5_gram276_leftRows.map Grid.ofRows
private theorem box30328_5_gram276_left_eq : splitChild? row30328Orientation.signs box30328_5_gram276_run0 0 0 0 7 (157744806918971) false = box30328_5_gram276_left := by decide +kernel

private def box30328_5_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram276_run0 0 0 0 7 (157744806918971) true).map Grid.toRows)
private def box30328_5_gram276_right : Option (Grid 12) := box30328_5_gram276_rightRows.map Grid.ofRows
private theorem box30328_5_gram276_right_eq : splitChild? row30328Orientation.signs box30328_5_gram276_run0 0 0 0 7 (157744806918971) true = box30328_5_gram276_right := by decide +kernel

private theorem box30328_5_gram277_run : box30328_5_gram276_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram276_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram276_left

private def box30328_5_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram276_left 0 0 5 7 (-72219699625389) false).map Grid.toRows)
private def box30328_5_gram277_left : Option (Grid 12) := box30328_5_gram277_leftRows.map Grid.ofRows
private theorem box30328_5_gram277_left_eq : splitChild? row30328Orientation.signs box30328_5_gram276_left 0 0 5 7 (-72219699625389) false = box30328_5_gram277_left := by decide +kernel

private def box30328_5_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram276_left 0 0 5 7 (-72219699625389) true).map Grid.toRows)
private def box30328_5_gram277_right : Option (Grid 12) := box30328_5_gram277_rightRows.map Grid.ofRows
private theorem box30328_5_gram277_right_eq : splitChild? row30328Orientation.signs box30328_5_gram276_left 0 0 5 7 (-72219699625389) true = box30328_5_gram277_right := by decide +kernel

private def box30328_5_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram277_left.bind (run row30328Orientation.signs 7 0xb2a680736052a6b765b787b5ba75))).map Grid.toRows)
private def box30328_5_gram278_run0 : Option (Grid 12) := box30328_5_gram278_run0Rows.map Grid.ofRows
private theorem box30328_5_gram278_run0_eq : (box30328_5_gram277_left.bind (run row30328Orientation.signs 7 0xb2a680736052a6b765b787b5ba75)) = box30328_5_gram278_run0 := by decide +kernel

private theorem box30328_5_gram278_run : box30328_5_gram277_left.bind (run row30328Orientation.signs 7 0xb2a680736052a6b765b787b5ba75) = box30328_5_gram278_run0 :=
  box30328_5_gram278_run0_eq

private def box30328_5_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram278_run0 0 0 0 5 (181320498889141) false).map Grid.toRows)
private def box30328_5_gram278_left : Option (Grid 12) := box30328_5_gram278_leftRows.map Grid.ofRows
private theorem box30328_5_gram278_left_eq : splitChild? row30328Orientation.signs box30328_5_gram278_run0 0 0 0 5 (181320498889141) false = box30328_5_gram278_left := by decide +kernel

private def box30328_5_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram278_run0 0 0 0 5 (181320498889141) true).map Grid.toRows)
private def box30328_5_gram278_right : Option (Grid 12) := box30328_5_gram278_rightRows.map Grid.ofRows
private theorem box30328_5_gram278_right_eq : splitChild? row30328Orientation.signs box30328_5_gram278_run0 0 0 0 5 (181320498889141) true = box30328_5_gram278_right := by decide +kernel

private def box30328_5_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram278_left.bind (run row30328Orientation.signs 16 0x8260865082506520821060b882b6b076b0858073876060528650652060522150))).map Grid.toRows)
private def box30328_5_gram279_run0 : Option (Grid 12) := box30328_5_gram279_run0Rows.map Grid.ofRows
private theorem box30328_5_gram279_run0_eq : (box30328_5_gram278_left.bind (run row30328Orientation.signs 16 0x8260865082506520821060b882b6b076b0858073876060528650652060522150)) = box30328_5_gram279_run0 := by decide +kernel

private theorem box30328_5_gram279_run : box30328_5_gram278_left.bind (run row30328Orientation.signs 16 0x8260865082506520821060b882b6b076b0858073876060528650652060522150) = box30328_5_gram279_run0 :=
  box30328_5_gram279_run0_eq

def box30328_5_gram279 : Tree 12 := .close 16 0x8260865082506520821060b882b6b076b0858073876060528650652060522150
private theorem box30328_5_gram279_checked : box30328_5_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram278_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram279_run (by decide +kernel)

private def box30328_5_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram278_right.bind (run row30328Orientation.signs 13 0x60b8b076b0858073605287606520867587656052652060526520))).map Grid.toRows)
private def box30328_5_gram280_run0 : Option (Grid 12) := box30328_5_gram280_run0Rows.map Grid.ofRows
private theorem box30328_5_gram280_run0_eq : (box30328_5_gram278_right.bind (run row30328Orientation.signs 13 0x60b8b076b0858073605287606520867587656052652060526520)) = box30328_5_gram280_run0 := by decide +kernel

private theorem box30328_5_gram280_run : box30328_5_gram278_right.bind (run row30328Orientation.signs 13 0x60b8b076b0858073605287606520867587656052652060526520) = box30328_5_gram280_run0 :=
  box30328_5_gram280_run0_eq

def box30328_5_gram280 : Tree 12 := .close 13 0x60b8b076b0858073605287606520867587656052652060526520
private theorem box30328_5_gram280_checked : box30328_5_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram278_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram280_run (by decide +kernel)

def box30328_5_gram278 : Tree 12 := .split 7 0xb2a680736052a6b765b787b5ba75 0 5 (181320498889141) box30328_5_gram279 box30328_5_gram280
private theorem box30328_5_gram278_checked : box30328_5_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram277_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram278_run box30328_5_gram278_left_eq box30328_5_gram278_right_eq box30328_5_gram279_checked box30328_5_gram280_checked

private def box30328_5_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram277_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_5_gram281_run0 : Option (Grid 12) := box30328_5_gram281_run0Rows.map Grid.ofRows
private theorem box30328_5_gram281_run0_eq : (box30328_5_gram277_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_5_gram281_run0 := by decide +kernel

private theorem box30328_5_gram281_run : box30328_5_gram277_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_5_gram281_run0 :=
  box30328_5_gram281_run0_eq

def box30328_5_gram281 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_5_gram281_checked : box30328_5_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram277_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram281_run (by decide +kernel)

def box30328_5_gram277 : Tree 12 := .split 0 0x0 5 7 (-72219699625389) box30328_5_gram278 box30328_5_gram281
private theorem box30328_5_gram277_checked : box30328_5_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram276_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram277_run box30328_5_gram277_left_eq box30328_5_gram277_right_eq box30328_5_gram278_checked box30328_5_gram281_checked

private def box30328_5_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram276_right.bind (run row30328Orientation.signs 17 0xa23032a7a073a37232a0a32072a6a073a672a37232a072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_5_gram282_run0 : Option (Grid 12) := box30328_5_gram282_run0Rows.map Grid.ofRows
private theorem box30328_5_gram282_run0_eq : (box30328_5_gram276_right.bind (run row30328Orientation.signs 17 0xa23032a7a073a37232a0a32072a6a073a672a37232a072a6a073a672a37232707230)) = box30328_5_gram282_run0 := by decide +kernel

private theorem box30328_5_gram282_run : box30328_5_gram276_right.bind (run row30328Orientation.signs 17 0xa23032a7a073a37232a0a32072a6a073a672a37232a072a6a073a672a37232707230) = box30328_5_gram282_run0 :=
  box30328_5_gram282_run0_eq

def box30328_5_gram282 : Tree 12 := .close 17 0xa23032a7a073a37232a0a32072a6a073a672a37232a072a6a073a672a37232707230
private theorem box30328_5_gram282_checked : box30328_5_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram276_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram282_run (by decide +kernel)

def box30328_5_gram276 : Tree 12 := .split 1 0xa052 0 7 (157744806918971) box30328_5_gram277 box30328_5_gram282
private theorem box30328_5_gram276_checked : box30328_5_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram268_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram276_run box30328_5_gram276_left_eq box30328_5_gram276_right_eq box30328_5_gram277_checked box30328_5_gram282_checked

def box30328_5_gram268 : Tree 12 := .split 5 0x72a6a6b7ba7575a665a7 0 5 (157744806918971) box30328_5_gram269 box30328_5_gram276
theorem box30328_5_gram268_checked : box30328_5_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram210_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram268_run box30328_5_gram268_left_eq box30328_5_gram268_right_eq box30328_5_gram269_checked box30328_5_gram276_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
