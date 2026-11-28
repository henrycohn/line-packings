module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box01.Bounds

/-! # Gram checks for row 27785 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27785_1_gram10_run : box27785_1_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_1_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_1_gram0_right

private def box27785_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram0_right 0 0 3 4 (123017388743602) false).map Grid.toRows)
private def box27785_1_gram10_left : Option (Grid 12) := box27785_1_gram10_leftRows.map Grid.ofRows
private theorem box27785_1_gram10_left_eq : splitChild? row27785Orientation.signs box27785_1_gram0_right 0 0 3 4 (123017388743602) false = box27785_1_gram10_left := by decide +kernel

private def box27785_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram0_right 0 0 3 4 (123017388743602) true).map Grid.toRows)
private def box27785_1_gram10_right : Option (Grid 12) := box27785_1_gram10_rightRows.map Grid.ofRows
private theorem box27785_1_gram10_right_eq : splitChild? row27785Orientation.signs box27785_1_gram0_right 0 0 3 4 (123017388743602) true = box27785_1_gram10_right := by decide +kernel

private def box27785_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram10_left.bind (run row27785Orientation.signs 1 0x5431))).map Grid.toRows)
private def box27785_1_gram11_run0 : Option (Grid 12) := box27785_1_gram11_run0Rows.map Grid.ofRows
private theorem box27785_1_gram11_run0_eq : (box27785_1_gram10_left.bind (run row27785Orientation.signs 1 0x5431)) = box27785_1_gram11_run0 := by decide +kernel

private theorem box27785_1_gram11_run : box27785_1_gram10_left.bind (run row27785Orientation.signs 1 0x5431) = box27785_1_gram11_run0 :=
  box27785_1_gram11_run0_eq

private def box27785_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram11_run0 0 0 4 8 (-60344532835933) false).map Grid.toRows)
private def box27785_1_gram11_left : Option (Grid 12) := box27785_1_gram11_leftRows.map Grid.ofRows
private theorem box27785_1_gram11_left_eq : splitChild? row27785Orientation.signs box27785_1_gram11_run0 0 0 4 8 (-60344532835933) false = box27785_1_gram11_left := by decide +kernel

private def box27785_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram11_run0 0 0 4 8 (-60344532835933) true).map Grid.toRows)
private def box27785_1_gram11_right : Option (Grid 12) := box27785_1_gram11_rightRows.map Grid.ofRows
private theorem box27785_1_gram11_right_eq : splitChild? row27785Orientation.signs box27785_1_gram11_run0 0 0 4 8 (-60344532835933) true = box27785_1_gram11_right := by decide +kernel

private def box27785_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram11_left.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_1_gram12_run0 : Option (Grid 12) := box27785_1_gram12_run0Rows.map Grid.ofRows
private theorem box27785_1_gram12_run0_eq : (box27785_1_gram11_left.bind (run row27785Orientation.signs 1 0xa784)) = box27785_1_gram12_run0 := by decide +kernel

private theorem box27785_1_gram12_run : box27785_1_gram11_left.bind (run row27785Orientation.signs 1 0xa784) = box27785_1_gram12_run0 :=
  box27785_1_gram12_run0_eq

private def box27785_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram12_run0 0 0 3 4 (82262705639213) false).map Grid.toRows)
private def box27785_1_gram12_left : Option (Grid 12) := box27785_1_gram12_leftRows.map Grid.ofRows
private theorem box27785_1_gram12_left_eq : splitChild? row27785Orientation.signs box27785_1_gram12_run0 0 0 3 4 (82262705639213) false = box27785_1_gram12_left := by decide +kernel

private def box27785_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram12_run0 0 0 3 4 (82262705639213) true).map Grid.toRows)
private def box27785_1_gram12_right : Option (Grid 12) := box27785_1_gram12_rightRows.map Grid.ofRows
private theorem box27785_1_gram12_right_eq : splitChild? row27785Orientation.signs box27785_1_gram12_run0 0 0 3 4 (82262705639213) true = box27785_1_gram12_right := by decide +kernel

private def box27785_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram12_left.bind (run row27785Orientation.signs 24 0xa074a0837083a7438043403184a073a880a4a354a043804373514351a05140515341503175a453a4a15454a350435431))).map Grid.toRows)
private def box27785_1_gram13_run0 : Option (Grid 12) := box27785_1_gram13_run0Rows.map Grid.ofRows
private theorem box27785_1_gram13_run0_eq : (box27785_1_gram12_left.bind (run row27785Orientation.signs 24 0xa074a0837083a7438043403184a073a880a4a354a043804373514351a05140515341503175a453a4a15454a350435431)) = box27785_1_gram13_run0 := by decide +kernel

private theorem box27785_1_gram13_run : box27785_1_gram12_left.bind (run row27785Orientation.signs 24 0xa074a0837083a7438043403184a073a880a4a354a043804373514351a05140515341503175a453a4a15454a350435431) = box27785_1_gram13_run0 :=
  box27785_1_gram13_run0_eq

def box27785_1_gram13 : Tree 12 := .close 24 0xa074a0837083a7438043403184a073a880a4a354a043804373514351a05140515341503175a453a4a15454a350435431
private theorem box27785_1_gram13_checked : box27785_1_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram13_run (by decide +kernel)

private def box27785_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram12_right.bind (run row27785Orientation.signs 3 0xb384a1939143))).map Grid.toRows)
private def box27785_1_gram14_run0 : Option (Grid 12) := box27785_1_gram14_run0Rows.map Grid.ofRows
private theorem box27785_1_gram14_run0_eq : (box27785_1_gram12_right.bind (run row27785Orientation.signs 3 0xb384a1939143)) = box27785_1_gram14_run0 := by decide +kernel

private theorem box27785_1_gram14_run : box27785_1_gram12_right.bind (run row27785Orientation.signs 3 0xb384a1939143) = box27785_1_gram14_run0 :=
  box27785_1_gram14_run0_eq

private def box27785_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram14_run0 0 0 4 8 (-83176432139079) false).map Grid.toRows)
private def box27785_1_gram14_left : Option (Grid 12) := box27785_1_gram14_leftRows.map Grid.ofRows
private theorem box27785_1_gram14_left_eq : splitChild? row27785Orientation.signs box27785_1_gram14_run0 0 0 4 8 (-83176432139079) false = box27785_1_gram14_left := by decide +kernel

private def box27785_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram14_run0 0 0 4 8 (-83176432139079) true).map Grid.toRows)
private def box27785_1_gram14_right : Option (Grid 12) := box27785_1_gram14_rightRows.map Grid.ofRows
private theorem box27785_1_gram14_right_eq : splitChild? row27785Orientation.signs box27785_1_gram14_run0 0 0 4 8 (-83176432139079) true = box27785_1_gram14_right := by decide +kernel

private def box27785_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram14_left.bind (run row27785Orientation.signs 4 0xa784b384b184a184))).map Grid.toRows)
private def box27785_1_gram15_run0 : Option (Grid 12) := box27785_1_gram15_run0Rows.map Grid.ofRows
private theorem box27785_1_gram15_run0_eq : (box27785_1_gram14_left.bind (run row27785Orientation.signs 4 0xa784b384b184a184)) = box27785_1_gram15_run0 := by decide +kernel

private theorem box27785_1_gram15_run : box27785_1_gram14_left.bind (run row27785Orientation.signs 4 0xa784b384b184a184) = box27785_1_gram15_run0 :=
  box27785_1_gram15_run0_eq

private def box27785_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram15_run0 0 0 3 4 (102640047191407) false).map Grid.toRows)
private def box27785_1_gram15_left : Option (Grid 12) := box27785_1_gram15_leftRows.map Grid.ofRows
private theorem box27785_1_gram15_left_eq : splitChild? row27785Orientation.signs box27785_1_gram15_run0 0 0 3 4 (102640047191407) false = box27785_1_gram15_left := by decide +kernel

private def box27785_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram15_run0 0 0 3 4 (102640047191407) true).map Grid.toRows)
private def box27785_1_gram15_right : Option (Grid 12) := box27785_1_gram15_rightRows.map Grid.ofRows
private theorem box27785_1_gram15_right_eq : splitChild? row27785Orientation.signs box27785_1_gram15_run0 0 0 3 4 (102640047191407) true = box27785_1_gram15_right := by decide +kernel

private def box27785_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram15_left.bind (run row27785Orientation.signs 17 0xb0435031b4905341b08454a3b493b193b0839143a043904380435043a04154314031))).map Grid.toRows)
private def box27785_1_gram16_run0 : Option (Grid 12) := box27785_1_gram16_run0Rows.map Grid.ofRows
private theorem box27785_1_gram16_run0_eq : (box27785_1_gram15_left.bind (run row27785Orientation.signs 17 0xb0435031b4905341b08454a3b493b193b0839143a043904380435043a04154314031)) = box27785_1_gram16_run0 := by decide +kernel

private theorem box27785_1_gram16_run : box27785_1_gram15_left.bind (run row27785Orientation.signs 17 0xb0435031b4905341b08454a3b493b193b0839143a043904380435043a04154314031) = box27785_1_gram16_run0 :=
  box27785_1_gram16_run0_eq

private def box27785_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram16_run0 0 0 4 8 (-94592381790652) false).map Grid.toRows)
private def box27785_1_gram16_left : Option (Grid 12) := box27785_1_gram16_leftRows.map Grid.ofRows
private theorem box27785_1_gram16_left_eq : splitChild? row27785Orientation.signs box27785_1_gram16_run0 0 0 4 8 (-94592381790652) false = box27785_1_gram16_left := by decide +kernel

private def box27785_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram16_run0 0 0 4 8 (-94592381790652) true).map Grid.toRows)
private def box27785_1_gram16_right : Option (Grid 12) := box27785_1_gram16_rightRows.map Grid.ofRows
private theorem box27785_1_gram16_right_eq : splitChild? row27785Orientation.signs box27785_1_gram16_run0 0 0 4 8 (-94592381790652) true = box27785_1_gram16_right := by decide +kernel

private def box27785_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram16_left.bind (run row27785Orientation.signs 32 0x725175212150752021b752b6b27675a470a454a35273a04376b2b571b27132702130a3b8b7a870a4ba84ba74b193a051b490327075a473a471a470a4a784b384a184b0848043))).map Grid.toRows)
private def box27785_1_gram17_run0 : Option (Grid 12) := box27785_1_gram17_run0Rows.map Grid.ofRows
private theorem box27785_1_gram17_run0_eq : (box27785_1_gram16_left.bind (run row27785Orientation.signs 32 0x725175212150752021b752b6b27675a470a454a35273a04376b2b571b27132702130a3b8b7a870a4ba84ba74b193a051b490327075a473a471a470a4a784b384a184b0848043)) = box27785_1_gram17_run0 := by decide +kernel

private def box27785_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram17_run0.bind (run row27785Orientation.signs 3 0x725175212150))).map Grid.toRows)
private def box27785_1_gram17_run32 : Option (Grid 12) := box27785_1_gram17_run32Rows.map Grid.ofRows
private theorem box27785_1_gram17_run32_eq : (box27785_1_gram17_run0.bind (run row27785Orientation.signs 3 0x725175212150)) = box27785_1_gram17_run32 := by decide +kernel

private theorem box27785_1_gram17_run : box27785_1_gram16_left.bind (run row27785Orientation.signs 35 0x725175212150752021b752b6b27675a470a454a35273a04376b2b571b27132702130a3b8b7a870a4ba84ba74b193a051b490327075a473a471a470a4a784b384a184b0848043) = box27785_1_gram17_run32 :=
  run_from_eq row27785Orientation.signs 32 3 0x725175212150752021b752b6b27675a470a454a35273a04376b2b571b27132702130a3b8b7a870a4ba84ba74b193a051b490327075a473a471a470a4a784b384a184b0848043 box27785_1_gram17_run0_eq (box27785_1_gram17_run32_eq)

def box27785_1_gram17 : Tree 12 := .close 35 0x725175212150752021b752b6b27675a470a454a35273a04376b2b571b27132702130a3b8b7a870a4ba84ba74b193a051b490327075a473a471a470a4a784b384a184b0848043
private theorem box27785_1_gram17_checked : box27785_1_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram17_run (by decide +kernel)

private def box27785_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram16_right.bind (run row27785Orientation.signs 30 0x756276b1527176217520b7a852b6617575a450a454a3ba93527376b2b571b271218082703270a94061a575a473a471a470a4a784a384a184a0848043))).map Grid.toRows)
private def box27785_1_gram18_run0 : Option (Grid 12) := box27785_1_gram18_run0Rows.map Grid.ofRows
private theorem box27785_1_gram18_run0_eq : (box27785_1_gram16_right.bind (run row27785Orientation.signs 30 0x756276b1527176217520b7a852b6617575a450a454a3ba93527376b2b571b271218082703270a94061a575a473a471a470a4a784a384a184a0848043)) = box27785_1_gram18_run0 := by decide +kernel

private theorem box27785_1_gram18_run : box27785_1_gram16_right.bind (run row27785Orientation.signs 30 0x756276b1527176217520b7a852b6617575a450a454a3ba93527376b2b571b271218082703270a94061a575a473a471a470a4a784a384a184a0848043) = box27785_1_gram18_run0 :=
  box27785_1_gram18_run0_eq

def box27785_1_gram18 : Tree 12 := .close 30 0x756276b1527176217520b7a852b6617575a450a454a3ba93527376b2b571b271218082703270a94061a575a473a471a470a4a784a384a184a0848043
private theorem box27785_1_gram18_checked : box27785_1_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27785_1_gram18_run (by decide +kernel)

def box27785_1_gram16 : Tree 12 := .split 17 0xb0435031b4905341b08454a3b493b193b0839143a043904380435043a04154314031 4 8 (-94592381790652) box27785_1_gram17 box27785_1_gram18
private theorem box27785_1_gram16_checked : box27785_1_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box27785_1_gram16_run box27785_1_gram16_left_eq box27785_1_gram16_right_eq box27785_1_gram17_checked box27785_1_gram18_checked

private def box27785_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram15_right.bind (run row27785Orientation.signs 32 0x42b7b072b490b27676b2b072b24042b7b27654a376b2b490b240a3b8b7a842b7b072b490ba40b7a8b072ba40b7a8ba74b193b083b043b49070a4b384b084a084b0839143a04390438043a0414031))).map Grid.toRows)
private def box27785_1_gram19_run0 : Option (Grid 12) := box27785_1_gram19_run0Rows.map Grid.ofRows
private theorem box27785_1_gram19_run0_eq : (box27785_1_gram15_right.bind (run row27785Orientation.signs 32 0x42b7b072b490b27676b2b072b24042b7b27654a376b2b490b240a3b8b7a842b7b072b490ba40b7a8b072ba40b7a8ba74b193b083b043b49070a4b384b084a084b0839143a04390438043a0414031)) = box27785_1_gram19_run0 := by decide +kernel

private def box27785_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram19_run0.bind (run row27785Orientation.signs 7 0x42b7b072b490b27676b2b072b240))).map Grid.toRows)
private def box27785_1_gram19_run32 : Option (Grid 12) := box27785_1_gram19_run32Rows.map Grid.ofRows
private theorem box27785_1_gram19_run32_eq : (box27785_1_gram19_run0.bind (run row27785Orientation.signs 7 0x42b7b072b490b27676b2b072b240)) = box27785_1_gram19_run32 := by decide +kernel

private theorem box27785_1_gram19_run : box27785_1_gram15_right.bind (run row27785Orientation.signs 39 0x42b7b072b490b27676b2b072b24042b7b27654a376b2b490b240a3b8b7a842b7b072b490ba40b7a8b072ba40b7a8ba74b193b083b043b49070a4b384b084a084b0839143a04390438043a0414031) = box27785_1_gram19_run32 :=
  run_from_eq row27785Orientation.signs 32 7 0x42b7b072b490b27676b2b072b24042b7b27654a376b2b490b240a3b8b7a842b7b072b490ba40b7a8b072ba40b7a8ba74b193b083b043b49070a4b384b084a084b0839143a04390438043a0414031 box27785_1_gram19_run0_eq (box27785_1_gram19_run32_eq)

private def box27785_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram19_run32 0 0 4 8 (-94592381790652) false).map Grid.toRows)
private def box27785_1_gram19_left : Option (Grid 12) := box27785_1_gram19_leftRows.map Grid.ofRows
private theorem box27785_1_gram19_left_eq : splitChild? row27785Orientation.signs box27785_1_gram19_run32 0 0 4 8 (-94592381790652) false = box27785_1_gram19_left := by decide +kernel

private def box27785_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram19_run32 0 0 4 8 (-94592381790652) true).map Grid.toRows)
private def box27785_1_gram19_right : Option (Grid 12) := box27785_1_gram19_rightRows.map Grid.ofRows
private theorem box27785_1_gram19_right_eq : splitChild? row27785Orientation.signs box27785_1_gram19_run32 0 0 4 8 (-94592381790652) true = box27785_1_gram19_right := by decide +kernel

private def box27785_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram19_left.bind (run row27785Orientation.signs 28 0x21b721b621a5a175617575a352a3a27376b27532b271327021303210b7a873a821b7a28752b675a471a470a4a7847384a184a084b541b240))).map Grid.toRows)
private def box27785_1_gram20_run0 : Option (Grid 12) := box27785_1_gram20_run0Rows.map Grid.ofRows
private theorem box27785_1_gram20_run0_eq : (box27785_1_gram19_left.bind (run row27785Orientation.signs 28 0x21b721b621a5a175617575a352a3a27376b27532b271327021303210b7a873a821b7a28752b675a471a470a4a7847384a184a084b541b240)) = box27785_1_gram20_run0 := by decide +kernel

private theorem box27785_1_gram20_run : box27785_1_gram19_left.bind (run row27785Orientation.signs 28 0x21b721b621a5a175617575a352a3a27376b27532b271327021303210b7a873a821b7a28752b675a471a470a4a7847384a184a084b541b240) = box27785_1_gram20_run0 :=
  box27785_1_gram20_run0_eq

def box27785_1_gram20 : Tree 12 := .close 28 0x21b721b621a5a175617575a352a3a27376b27532b271327021303210b7a873a821b7a28752b675a471a470a4a7847384a184a084b541b240
private theorem box27785_1_gram20_checked : box27785_1_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram20_run (by decide +kernel)

private def box27785_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram19_right.bind (run row27785Orientation.signs 25 0x706276b1617560b471a475a3a19376b275323270a940b24064b742b752b661a575a470a4a7847384a184a084b541b490b240))).map Grid.toRows)
private def box27785_1_gram21_run0 : Option (Grid 12) := box27785_1_gram21_run0Rows.map Grid.ofRows
private theorem box27785_1_gram21_run0_eq : (box27785_1_gram19_right.bind (run row27785Orientation.signs 25 0x706276b1617560b471a475a3a19376b275323270a940b24064b742b752b661a575a470a4a7847384a184a084b541b490b240)) = box27785_1_gram21_run0 := by decide +kernel

private theorem box27785_1_gram21_run : box27785_1_gram19_right.bind (run row27785Orientation.signs 25 0x706276b1617560b471a475a3a19376b275323270a940b24064b742b752b661a575a470a4a7847384a184a084b541b490b240) = box27785_1_gram21_run0 :=
  box27785_1_gram21_run0_eq

def box27785_1_gram21 : Tree 12 := .close 25 0x706276b1617560b471a475a3a19376b275323270a940b24064b742b752b661a575a470a4a7847384a184a084b541b490b240
private theorem box27785_1_gram21_checked : box27785_1_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27785_1_gram21_run (by decide +kernel)

def box27785_1_gram19 : Tree 12 := .split 39 0x42b7b072b490b27676b2b072b24042b7b27654a376b2b490b240a3b8b7a842b7b072b490ba40b7a8b072ba40b7a8ba74b193b083b043b49070a4b384b084a084b0839143a04390438043a0414031 4 8 (-94592381790652) box27785_1_gram20 box27785_1_gram21
private theorem box27785_1_gram19_checked : box27785_1_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box27785_1_gram19_run box27785_1_gram19_left_eq box27785_1_gram19_right_eq box27785_1_gram20_checked box27785_1_gram21_checked

def box27785_1_gram15 : Tree 12 := .split 4 0xa784b384b184a184 3 4 (102640047191407) box27785_1_gram16 box27785_1_gram19
private theorem box27785_1_gram15_checked : box27785_1_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box27785_1_gram15_run box27785_1_gram15_left_eq box27785_1_gram15_right_eq box27785_1_gram16_checked box27785_1_gram19_checked

private def box27785_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram14_right.bind (run row27785Orientation.signs 6 0x867171a4a184a187a784b184))).map Grid.toRows)
private def box27785_1_gram22_run0 : Option (Grid 12) := box27785_1_gram22_run0Rows.map Grid.ofRows
private theorem box27785_1_gram22_run0_eq : (box27785_1_gram14_right.bind (run row27785Orientation.signs 6 0x867171a4a184a187a784b184)) = box27785_1_gram22_run0 := by decide +kernel

private theorem box27785_1_gram22_run : box27785_1_gram14_right.bind (run row27785Orientation.signs 6 0x867171a4a184a187a784b184) = box27785_1_gram22_run0 :=
  box27785_1_gram22_run0_eq

private def box27785_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram22_run0 0 0 3 4 (102640047191407) false).map Grid.toRows)
private def box27785_1_gram22_left : Option (Grid 12) := box27785_1_gram22_leftRows.map Grid.ofRows
private theorem box27785_1_gram22_left_eq : splitChild? row27785Orientation.signs box27785_1_gram22_run0 0 0 3 4 (102640047191407) false = box27785_1_gram22_left := by decide +kernel

private def box27785_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram22_run0 0 0 3 4 (102640047191407) true).map Grid.toRows)
private def box27785_1_gram22_right : Option (Grid 12) := box27785_1_gram22_rightRows.map Grid.ofRows
private theorem box27785_1_gram22_right_eq : splitChild? row27785Orientation.signs box27785_1_gram22_run0 0 0 3 4 (102640047191407) true = box27785_1_gram22_right := by decide +kernel

private def box27785_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram22_left.bind (run row27785Orientation.signs 32 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052b49052b6b08452a3b593b0626052b490321052b6b276a27495a376b2b0726072b28152818271503142802180a940b276648570a4b593854376b264726481b2818271a051954153414280218085a475a450a4a18454a381939843827121808270984073a470a4a3847384a084b493b193b0839143a04390438043a04154314031))).map Grid.toRows)
private def box27785_1_gram23_run0 : Option (Grid 12) := box27785_1_gram23_run0Rows.map Grid.ofRows
private theorem box27785_1_gram23_run0_eq : (box27785_1_gram22_left.bind (run row27785Orientation.signs 32 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052b49052b6b08452a3b593b0626052b490321052b6b276a27495a376b2b0726072b28152818271503142802180a940b276648570a4b593854376b264726481b2818271a051954153414280218085a475a450a4a18454a381939843827121808270984073a470a4a3847384a084b493b193b0839143a04390438043a04154314031)) = box27785_1_gram23_run0 := by decide +kernel

private def box27785_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram23_run0.bind (run row27785Orientation.signs 32 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052b49052b6b08452a3b593b0626052b490321052b6b276a27495a376b2b0726072b28152818271503142802180a940b276648570a4b593854376b264726481b281))).map Grid.toRows)
private def box27785_1_gram23_run32 : Option (Grid 12) := box27785_1_gram23_run32Rows.map Grid.ofRows
private theorem box27785_1_gram23_run32_eq : (box27785_1_gram23_run0.bind (run row27785Orientation.signs 32 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052b49052b6b08452a3b593b0626052b490321052b6b276a27495a376b2b0726072b28152818271503142802180a940b276648570a4b593854376b264726481b281)) = box27785_1_gram23_run32 := by decide +kernel

private def box27785_1_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram23_run32.bind (run row27785Orientation.signs 32 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052))).map Grid.toRows)
private def box27785_1_gram23_run64 : Option (Grid 12) := box27785_1_gram23_run64Rows.map Grid.ofRows
private theorem box27785_1_gram23_run64_eq : (box27785_1_gram23_run32.bind (run row27785Orientation.signs 32 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052)) = box27785_1_gram23_run64 := by decide +kernel

private def box27785_1_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram23_run64.bind (run row27785Orientation.signs 11 0x715252717521214042a752b6a274a2534253b543b562))).map Grid.toRows)
private def box27785_1_gram23_run96 : Option (Grid 12) := box27785_1_gram23_run96Rows.map Grid.ofRows
private theorem box27785_1_gram23_run96_eq : (box27785_1_gram23_run64.bind (run row27785Orientation.signs 11 0x715252717521214042a752b6a274a2534253b543b562)) = box27785_1_gram23_run96 := by decide +kernel

private theorem box27785_1_gram23_run : box27785_1_gram22_left.bind (run row27785Orientation.signs 107 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052b49052b6b08452a3b593b0626052b490321052b6b276a27495a376b2b0726072b28152818271503142802180a940b276648570a4b593854376b264726481b2818271a051954153414280218085a475a450a4a18454a381939843827121808270984073a470a4a3847384a084b493b193b0839143a04390438043a04154314031) = box27785_1_gram23_run96 :=
  run_from_eq row27785Orientation.signs 32 75 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052b49052b6b08452a3b593b0626052b490321052b6b276a27495a376b2b0726072b28152818271503142802180a940b276648570a4b593854376b264726481b2818271a051954153414280218085a475a450a4a18454a381939843827121808270984073a470a4a3847384a084b493b193b0839143a04390438043a04154314031 box27785_1_gram23_run0_eq (run_from_eq row27785Orientation.signs 32 43 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052b49052b6b08452a3b593b0626052b490321052b6b276a27495a376b2b0726072b28152818271503142802180a940b276648570a4b593854376b264726481b281 box27785_1_gram23_run32_eq (run_from_eq row27785Orientation.signs 32 11 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052 box27785_1_gram23_run64_eq (box27785_1_gram23_run96_eq)))

def box27785_1_gram23 : Tree 12 := .close 107 0x715252717521214042a752b6a274a2534253b543b5627532b2815271b490b3403275b3847384b184b062735260527532b49052b6b543b062b281b490b34060b4b384b184b084b062b281b49060b4b184b084b0626052b49052b6b08452a3b593b0626052b490321052b6b276a27495a376b2b0726072b28152818271503142802180a940b276648570a4b593854376b264726481b2818271a051954153414280218085a475a450a4a18454a381939843827121808270984073a470a4a3847384a084b493b193b0839143a04390438043a04154314031
private theorem box27785_1_gram23_checked : box27785_1_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram23_run (by decide +kernel)

private def box27785_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram22_right.bind (run row27785Orientation.signs 9 0xb193b384b0839143a04390438043a0414031))).map Grid.toRows)
private def box27785_1_gram24_run0 : Option (Grid 12) := box27785_1_gram24_run0Rows.map Grid.ofRows
private theorem box27785_1_gram24_run0_eq : (box27785_1_gram22_right.bind (run row27785Orientation.signs 9 0xb193b384b0839143a04390438043a0414031)) = box27785_1_gram24_run0 := by decide +kernel

private theorem box27785_1_gram24_run : box27785_1_gram22_right.bind (run row27785Orientation.signs 9 0xb193b384b0839143a04390438043a0414031) = box27785_1_gram24_run0 :=
  box27785_1_gram24_run0_eq

private def box27785_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram24_run0 0 0 4 8 (-71760482487506) false).map Grid.toRows)
private def box27785_1_gram24_left : Option (Grid 12) := box27785_1_gram24_leftRows.map Grid.ofRows
private theorem box27785_1_gram24_left_eq : splitChild? row27785Orientation.signs box27785_1_gram24_run0 0 0 4 8 (-71760482487506) false = box27785_1_gram24_left := by decide +kernel

private def box27785_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram24_run0 0 0 4 8 (-71760482487506) true).map Grid.toRows)
private def box27785_1_gram24_right : Option (Grid 12) := box27785_1_gram24_rightRows.map Grid.ofRows
private theorem box27785_1_gram24_right_eq : splitChild? row27785Orientation.signs box27785_1_gram24_run0 0 0 4 8 (-71760482487506) true = box27785_1_gram24_right := by decide +kernel

private def box27785_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram24_left.bind (run row27785Orientation.signs 10 0xb7a8ba84ba74b490a28775a4a784b384b0848043))).map Grid.toRows)
private def box27785_1_gram25_run0 : Option (Grid 12) := box27785_1_gram25_run0Rows.map Grid.ofRows
private theorem box27785_1_gram25_run0_eq : (box27785_1_gram24_left.bind (run row27785Orientation.signs 10 0xb7a8ba84ba74b490a28775a4a784b384b0848043)) = box27785_1_gram25_run0 := by decide +kernel

private theorem box27785_1_gram25_run : box27785_1_gram24_left.bind (run row27785Orientation.signs 10 0xb7a8ba84ba74b490a28775a4a784b384b0848043) = box27785_1_gram25_run0 :=
  box27785_1_gram25_run0_eq

private def box27785_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram25_run0 0 0 3 4 (112828717967504) false).map Grid.toRows)
private def box27785_1_gram25_left : Option (Grid 12) := box27785_1_gram25_leftRows.map Grid.ofRows
private theorem box27785_1_gram25_left_eq : splitChild? row27785Orientation.signs box27785_1_gram25_run0 0 0 3 4 (112828717967504) false = box27785_1_gram25_left := by decide +kernel

private def box27785_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram25_run0 0 0 3 4 (112828717967504) true).map Grid.toRows)
private def box27785_1_gram25_right : Option (Grid 12) := box27785_1_gram25_rightRows.map Grid.ofRows
private theorem box27785_1_gram25_right_eq : splitChild? row27785Orientation.signs box27785_1_gram25_run0 0 0 3 4 (112828717967504) true = box27785_1_gram25_right := by decide +kernel

private def box27785_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram25_left.bind (run row27785Orientation.signs 24 0x52b652a3a273b571b271534121808270327075a473a471a470a4a3847384a08454a3b193a1939143a043804354314031))).map Grid.toRows)
private def box27785_1_gram26_run0 : Option (Grid 12) := box27785_1_gram26_run0Rows.map Grid.ofRows
private theorem box27785_1_gram26_run0_eq : (box27785_1_gram25_left.bind (run row27785Orientation.signs 24 0x52b652a3a273b571b271534121808270327075a473a471a470a4a3847384a08454a3b193a1939143a043804354314031)) = box27785_1_gram26_run0 := by decide +kernel

private theorem box27785_1_gram26_run : box27785_1_gram25_left.bind (run row27785Orientation.signs 24 0x52b652a3a273b571b271534121808270327075a473a471a470a4a3847384a08454a3b193a1939143a043804354314031) = box27785_1_gram26_run0 :=
  box27785_1_gram26_run0_eq

def box27785_1_gram26 : Tree 12 := .close 24 0x52b652a3a273b571b271534121808270327075a473a471a470a4a3847384a08454a3b193a1939143a043804354314031
private theorem box27785_1_gram26_checked : box27785_1_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram26_run (by decide +kernel)

private def box27785_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram25_right.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b571b27132a0213052b675a352a3b193a273b57132a0a3b8b7a8b394a273b4903270ba4071a470a4b3847384b084a084b193a1939143b043a043904380434031))).map Grid.toRows)
private def box27785_1_gram27_run0 : Option (Grid 12) := box27785_1_gram27_run0Rows.map Grid.ofRows
private theorem box27785_1_gram27_run0_eq : (box27785_1_gram25_right.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b571b27132a0213052b675a352a3b193a273b57132a0a3b8b7a8b394a273b4903270ba4071a470a4b3847384b084a084b193a1939143b043a043904380434031)) = box27785_1_gram27_run0 := by decide +kernel

private def box27785_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram27_run0.bind (run row27785Orientation.signs 4 0x52b652a3a273a253))).map Grid.toRows)
private def box27785_1_gram27_run32 : Option (Grid 12) := box27785_1_gram27_run32Rows.map Grid.ofRows
private theorem box27785_1_gram27_run32_eq : (box27785_1_gram27_run0.bind (run row27785Orientation.signs 4 0x52b652a3a273a253)) = box27785_1_gram27_run32 := by decide +kernel

private theorem box27785_1_gram27_run : box27785_1_gram25_right.bind (run row27785Orientation.signs 36 0x52b652a3a273a253b571b27132a0213052b675a352a3b193a273b57132a0a3b8b7a8b394a273b4903270ba4071a470a4b3847384b084a084b193a1939143b043a043904380434031) = box27785_1_gram27_run32 :=
  run_from_eq row27785Orientation.signs 32 4 0x52b652a3a273a253b571b27132a0213052b675a352a3b193a273b57132a0a3b8b7a8b394a273b4903270ba4071a470a4b3847384b084a084b193a1939143b043a043904380434031 box27785_1_gram27_run0_eq (box27785_1_gram27_run32_eq)

def box27785_1_gram27 : Tree 12 := .close 36 0x52b652a3a273a253b571b27132a0213052b675a352a3b193a273b57132a0a3b8b7a8b394a273b4903270ba4071a470a4b3847384b084a084b193a1939143b043a043904380434031
private theorem box27785_1_gram27_checked : box27785_1_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27785_1_gram27_run (by decide +kernel)

def box27785_1_gram25 : Tree 12 := .split 10 0xb7a8ba84ba74b490a28775a4a784b384b0848043 3 4 (112828717967504) box27785_1_gram26 box27785_1_gram27
private theorem box27785_1_gram25_checked : box27785_1_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27785_1_gram25_run box27785_1_gram25_left_eq box27785_1_gram25_right_eq box27785_1_gram26_checked box27785_1_gram27_checked

private def box27785_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram24_right.bind (run row27785Orientation.signs 32 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b08475a352a3b19376b2b072b571b2715341b490b7a8b27671a4ba84b384b08475a354a3b193a193a27376b2b072b271b49021803270a287b27673a4b384a384b08476b2b2718271a341ba90b490218071a4a184b08481939843b0728271b49021808270a940984075a471a470a4a7847384b184a184b084a084b0838043))).map Grid.toRows)
private def box27785_1_gram28_run0 : Option (Grid 12) := box27785_1_gram28_run0Rows.map Grid.ofRows
private theorem box27785_1_gram28_run0_eq : (box27785_1_gram24_right.bind (run row27785Orientation.signs 32 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b08475a352a3b19376b2b072b571b2715341b490b7a8b27671a4ba84b384b08475a354a3b193a193a27376b2b072b271b49021803270a287b27673a4b384a384b08476b2b2718271a341ba90b490218071a4a184b08481939843b0728271b49021808270a940984075a471a470a4a7847384b184a184b084a084b0838043)) = box27785_1_gram28_run0 := by decide +kernel

private def box27785_1_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram28_run0.bind (run row27785Orientation.signs 32 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b08475a352a3b19376b2b072b571b2715341b490b7a8b27671a4ba84b384b08475a354a3b193a193a27376b2b072b271b49021803270a287b27673a4b384))).map Grid.toRows)
private def box27785_1_gram28_run32 : Option (Grid 12) := box27785_1_gram28_run32Rows.map Grid.ofRows
private theorem box27785_1_gram28_run32_eq : (box27785_1_gram28_run0.bind (run row27785Orientation.signs 32 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b08475a352a3b19376b2b072b571b2715341b490b7a8b27671a4ba84b384b08475a354a3b193a193a27376b2b072b271b49021803270a287b27673a4b384)) = box27785_1_gram28_run32 := by decide +kernel

private def box27785_1_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram28_run32.bind (run row27785Orientation.signs 32 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84))).map Grid.toRows)
private def box27785_1_gram28_run64 : Option (Grid 12) := box27785_1_gram28_run64Rows.map Grid.ofRows
private theorem box27785_1_gram28_run64_eq : (box27785_1_gram28_run32.bind (run row27785Orientation.signs 32 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84)) = box27785_1_gram28_run64 := by decide +kernel

private def box27785_1_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram28_run64.bind (run row27785Orientation.signs 32 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571))).map Grid.toRows)
private def box27785_1_gram28_run96 : Option (Grid 12) := box27785_1_gram28_run96Rows.map Grid.ofRows
private theorem box27785_1_gram28_run96_eq : (box27785_1_gram28_run64.bind (run row27785Orientation.signs 32 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571)) = box27785_1_gram28_run96 := by decide +kernel

private def box27785_1_gram28_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram28_run96.bind (run row27785Orientation.signs 6 0x42a7a28752b6a253b562b281))).map Grid.toRows)
private def box27785_1_gram28_run128 : Option (Grid 12) := box27785_1_gram28_run128Rows.map Grid.ofRows
private theorem box27785_1_gram28_run128_eq : (box27785_1_gram28_run96.bind (run row27785Orientation.signs 6 0x42a7a28752b6a253b562b281)) = box27785_1_gram28_run128 := by decide +kernel

private theorem box27785_1_gram28_run : box27785_1_gram24_right.bind (run row27785Orientation.signs 134 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b08475a352a3b19376b2b072b571b2715341b490b7a8b27671a4ba84b384b08475a354a3b193a193a27376b2b072b271b49021803270a287b27673a4b384a384b08476b2b2718271a341ba90b490218071a4a184b08481939843b0728271b49021808270a940984075a471a470a4a7847384b184a184b084a084b0838043) = box27785_1_gram28_run128 :=
  run_from_eq row27785Orientation.signs 32 102 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b08475a352a3b19376b2b072b571b2715341b490b7a8b27671a4ba84b384b08475a354a3b193a193a27376b2b072b271b49021803270a287b27673a4b384a384b08476b2b2718271a341ba90b490218071a4a184b08481939843b0728271b49021808270a940984075a471a470a4a7847384b184a184b084a084b0838043 box27785_1_gram28_run0_eq (run_from_eq row27785Orientation.signs 32 70 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b08475a352a3b19376b2b072b571b2715341b490b7a8b27671a4ba84b384b08475a354a3b193a193a27376b2b072b271b49021803270a287b27673a4b384 box27785_1_gram28_run32_eq (run_from_eq row27785Orientation.signs 32 38 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84 box27785_1_gram28_run64_eq (run_from_eq row27785Orientation.signs 32 6 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571 box27785_1_gram28_run96_eq (box27785_1_gram28_run128_eq))))

private def box27785_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram28_run128 0 0 3 4 (112828717967504) false).map Grid.toRows)
private def box27785_1_gram28_left : Option (Grid 12) := box27785_1_gram28_leftRows.map Grid.ofRows
private theorem box27785_1_gram28_left_eq : splitChild? row27785Orientation.signs box27785_1_gram28_run128 0 0 3 4 (112828717967504) false = box27785_1_gram28_left := by decide +kernel

private def box27785_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram28_run128 0 0 3 4 (112828717967504) true).map Grid.toRows)
private def box27785_1_gram28_right : Option (Grid 12) := box27785_1_gram28_rightRows.map Grid.ofRows
private theorem box27785_1_gram28_right_eq : splitChild? row27785Orientation.signs box27785_1_gram28_run128 0 0 3 4 (112828717967504) true = box27785_1_gram28_right := by decide +kernel

private def box27785_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram28_left.bind (run row27785Orientation.signs 2 0x75212140))).map Grid.toRows)
private def box27785_1_gram29_run0 : Option (Grid 12) := box27785_1_gram29_run0Rows.map Grid.ofRows
private theorem box27785_1_gram29_run0_eq : (box27785_1_gram28_left.bind (run row27785Orientation.signs 2 0x75212140)) = box27785_1_gram29_run0 := by decide +kernel

private theorem box27785_1_gram29_run : box27785_1_gram28_left.bind (run row27785Orientation.signs 2 0x75212140) = box27785_1_gram29_run0 :=
  box27785_1_gram29_run0_eq

def box27785_1_gram29 : Tree 12 := .close 2 0x75212140
private theorem box27785_1_gram29_checked : box27785_1_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram29_run (by decide +kernel)

private def box27785_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram28_right.bind (run row27785Orientation.signs 2 0x75212140))).map Grid.toRows)
private def box27785_1_gram30_run0 : Option (Grid 12) := box27785_1_gram30_run0Rows.map Grid.ofRows
private theorem box27785_1_gram30_run0_eq : (box27785_1_gram28_right.bind (run row27785Orientation.signs 2 0x75212140)) = box27785_1_gram30_run0 := by decide +kernel

private theorem box27785_1_gram30_run : box27785_1_gram28_right.bind (run row27785Orientation.signs 2 0x75212140) = box27785_1_gram30_run0 :=
  box27785_1_gram30_run0_eq

def box27785_1_gram30 : Tree 12 := .close 2 0x75212140
private theorem box27785_1_gram30_checked : box27785_1_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box27785_1_gram30_run (by decide +kernel)

def box27785_1_gram28 : Tree 12 := .split 134 0x42a7a28752b6a253b562b28142a882a752b6a253b571b27152b6b175b1937532b571b271b7a852b6b175ba84b384b1937532b571b271b490b7a852b6b175ba84b384b084b193b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b084b19376b2b0727532b571b271b490b7a852b6b276ba84b384b08475a352a3b19376b2b072b571b2715341b490b7a8b27671a4ba84b384b08475a354a3b193a193a27376b2b072b271b49021803270a287b27673a4b384a384b08476b2b2718271a341ba90b490218071a4a184b08481939843b0728271b49021808270a940984075a471a470a4a7847384b184a184b084a084b0838043 3 4 (112828717967504) box27785_1_gram29 box27785_1_gram30
private theorem box27785_1_gram28_checked : box27785_1_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27785_1_gram28_run box27785_1_gram28_left_eq box27785_1_gram28_right_eq box27785_1_gram29_checked box27785_1_gram30_checked

def box27785_1_gram24 : Tree 12 := .split 9 0xb193b384b0839143a04390438043a0414031 4 8 (-71760482487506) box27785_1_gram25 box27785_1_gram28
private theorem box27785_1_gram24_checked : box27785_1_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box27785_1_gram24_run box27785_1_gram24_left_eq box27785_1_gram24_right_eq box27785_1_gram25_checked box27785_1_gram28_checked

def box27785_1_gram22 : Tree 12 := .split 6 0x867171a4a184a187a784b184 3 4 (102640047191407) box27785_1_gram23 box27785_1_gram24
private theorem box27785_1_gram22_checked : box27785_1_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_1_gram22_run box27785_1_gram22_left_eq box27785_1_gram22_right_eq box27785_1_gram23_checked box27785_1_gram24_checked

def box27785_1_gram14 : Tree 12 := .split 3 0xb384a1939143 4 8 (-83176432139079) box27785_1_gram15 box27785_1_gram22
private theorem box27785_1_gram14_checked : box27785_1_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_1_gram14_run box27785_1_gram14_left_eq box27785_1_gram14_right_eq box27785_1_gram15_checked box27785_1_gram22_checked

def box27785_1_gram12 : Tree 12 := .split 1 0xa784 3 4 (82262705639213) box27785_1_gram13 box27785_1_gram14
private theorem box27785_1_gram12_checked : box27785_1_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_1_gram12_run box27785_1_gram12_left_eq box27785_1_gram12_right_eq box27785_1_gram13_checked box27785_1_gram14_checked

private def box27785_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram11_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784))).map Grid.toRows)
private def box27785_1_gram31_run0 : Option (Grid 12) := box27785_1_gram31_run0Rows.map Grid.ofRows
private theorem box27785_1_gram31_run0_eq : (box27785_1_gram11_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784)) = box27785_1_gram31_run0 := by decide +kernel

private theorem box27785_1_gram31_run : box27785_1_gram11_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784) = box27785_1_gram31_run0 :=
  box27785_1_gram31_run0_eq

def box27785_1_gram31 : Tree 12 := .close 4 0xa487a78484a7a784
private theorem box27785_1_gram31_checked : box27785_1_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box27785_1_gram31_run (by decide +kernel)

def box27785_1_gram11 : Tree 12 := .split 1 0x5431 4 8 (-60344532835933) box27785_1_gram12 box27785_1_gram31
private theorem box27785_1_gram11_checked : box27785_1_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_1_gram11_run box27785_1_gram11_left_eq box27785_1_gram11_right_eq box27785_1_gram12_checked box27785_1_gram31_checked

private def box27785_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram10_right.bind (run row27785Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box27785_1_gram32_run0 : Option (Grid 12) := box27785_1_gram32_run0Rows.map Grid.ofRows
private theorem box27785_1_gram32_run0_eq : (box27785_1_gram10_right.bind (run row27785Orientation.signs 1 0x54a3)) = box27785_1_gram32_run0 := by decide +kernel

private theorem box27785_1_gram32_run : box27785_1_gram10_right.bind (run row27785Orientation.signs 1 0x54a3) = box27785_1_gram32_run0 :=
  box27785_1_gram32_run0_eq

private def box27785_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram32_run0 0 0 4 8 (-60344532835933) false).map Grid.toRows)
private def box27785_1_gram32_left : Option (Grid 12) := box27785_1_gram32_leftRows.map Grid.ofRows
private theorem box27785_1_gram32_left_eq : splitChild? row27785Orientation.signs box27785_1_gram32_run0 0 0 4 8 (-60344532835933) false = box27785_1_gram32_left := by decide +kernel

private def box27785_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram32_run0 0 0 4 8 (-60344532835933) true).map Grid.toRows)
private def box27785_1_gram32_right : Option (Grid 12) := box27785_1_gram32_rightRows.map Grid.ofRows
private theorem box27785_1_gram32_right_eq : splitChild? row27785Orientation.signs box27785_1_gram32_run0 0 0 4 8 (-60344532835933) true = box27785_1_gram32_right := by decide +kernel

private def box27785_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram32_left.bind (run row27785Orientation.signs 2 0xa784b384))).map Grid.toRows)
private def box27785_1_gram33_run0 : Option (Grid 12) := box27785_1_gram33_run0Rows.map Grid.ofRows
private theorem box27785_1_gram33_run0_eq : (box27785_1_gram32_left.bind (run row27785Orientation.signs 2 0xa784b384)) = box27785_1_gram33_run0 := by decide +kernel

private theorem box27785_1_gram33_run : box27785_1_gram32_left.bind (run row27785Orientation.signs 2 0xa784b384) = box27785_1_gram33_run0 :=
  box27785_1_gram33_run0_eq

private def box27785_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram33_run0 0 0 3 4 (148018517259431) false).map Grid.toRows)
private def box27785_1_gram33_left : Option (Grid 12) := box27785_1_gram33_leftRows.map Grid.ofRows
private theorem box27785_1_gram33_left_eq : splitChild? row27785Orientation.signs box27785_1_gram33_run0 0 0 3 4 (148018517259431) false = box27785_1_gram33_left := by decide +kernel

private def box27785_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram33_run0 0 0 3 4 (148018517259431) true).map Grid.toRows)
private def box27785_1_gram33_right : Option (Grid 12) := box27785_1_gram33_rightRows.map Grid.ofRows
private theorem box27785_1_gram33_right_eq : splitChild? row27785Orientation.signs box27785_1_gram33_run0 0 0 3 4 (148018517259431) true = box27785_1_gram33_right := by decide +kernel

private def box27785_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram33_left.bind (run row27785Orientation.signs 11 0xa197719497b4b394b490a193b0839143904380434031))).map Grid.toRows)
private def box27785_1_gram34_run0 : Option (Grid 12) := box27785_1_gram34_run0Rows.map Grid.ofRows
private theorem box27785_1_gram34_run0_eq : (box27785_1_gram33_left.bind (run row27785Orientation.signs 11 0xa197719497b4b394b490a193b0839143904380434031)) = box27785_1_gram34_run0 := by decide +kernel

private theorem box27785_1_gram34_run : box27785_1_gram33_left.bind (run row27785Orientation.signs 11 0xa197719497b4b394b490a193b0839143904380434031) = box27785_1_gram34_run0 :=
  box27785_1_gram34_run0_eq

private def box27785_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram34_run0 0 0 4 8 (-83176432139079) false).map Grid.toRows)
private def box27785_1_gram34_left : Option (Grid 12) := box27785_1_gram34_leftRows.map Grid.ofRows
private theorem box27785_1_gram34_left_eq : splitChild? row27785Orientation.signs box27785_1_gram34_run0 0 0 4 8 (-83176432139079) false = box27785_1_gram34_left := by decide +kernel

private def box27785_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram34_run0 0 0 4 8 (-83176432139079) true).map Grid.toRows)
private def box27785_1_gram34_right : Option (Grid 12) := box27785_1_gram34_rightRows.map Grid.ofRows
private theorem box27785_1_gram34_right_eq : splitChild? row27785Orientation.signs box27785_1_gram34_run0 0 0 4 8 (-83176432139079) true = box27785_1_gram34_right := by decide +kernel

private def box27785_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram34_left.bind (run row27785Orientation.signs 4 0xb394b49343b9b384))).map Grid.toRows)
private def box27785_1_gram35_run0 : Option (Grid 12) := box27785_1_gram35_run0Rows.map Grid.ofRows
private theorem box27785_1_gram35_run0_eq : (box27785_1_gram34_left.bind (run row27785Orientation.signs 4 0xb394b49343b9b384)) = box27785_1_gram35_run0 := by decide +kernel

private theorem box27785_1_gram35_run : box27785_1_gram34_left.bind (run row27785Orientation.signs 4 0xb394b49343b9b384) = box27785_1_gram35_run0 :=
  box27785_1_gram35_run0_eq

def box27785_1_gram35 : Tree 12 := .close 4 0xb394b49343b9b384
private theorem box27785_1_gram35_checked : box27785_1_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram35_run (by decide +kernel)

private def box27785_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram34_right.bind (run row27785Orientation.signs 9 0x75a3ba74a041a28775a471a4a7847384a184))).map Grid.toRows)
private def box27785_1_gram36_run0 : Option (Grid 12) := box27785_1_gram36_run0Rows.map Grid.ofRows
private theorem box27785_1_gram36_run0_eq : (box27785_1_gram34_right.bind (run row27785Orientation.signs 9 0x75a3ba74a041a28775a471a4a7847384a184)) = box27785_1_gram36_run0 := by decide +kernel

private theorem box27785_1_gram36_run : box27785_1_gram34_right.bind (run row27785Orientation.signs 9 0x75a3ba74a041a28775a471a4a7847384a184) = box27785_1_gram36_run0 :=
  box27785_1_gram36_run0_eq

private def box27785_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram36_run0 0 0 3 4 (135517953001516) false).map Grid.toRows)
private def box27785_1_gram36_left : Option (Grid 12) := box27785_1_gram36_leftRows.map Grid.ofRows
private theorem box27785_1_gram36_left_eq : splitChild? row27785Orientation.signs box27785_1_gram36_run0 0 0 3 4 (135517953001516) false = box27785_1_gram36_left := by decide +kernel

private def box27785_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram36_run0 0 0 3 4 (135517953001516) true).map Grid.toRows)
private def box27785_1_gram36_right : Option (Grid 12) := box27785_1_gram36_rightRows.map Grid.ofRows
private theorem box27785_1_gram36_right_eq : splitChild? row27785Orientation.signs box27785_1_gram36_run0 0 0 3 4 (135517953001516) true = box27785_1_gram36_right := by decide +kernel

private def box27785_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram36_left.bind (run row27785Orientation.signs 32 0xa743a3527352a25152b675a352a3a273b571b27132a02130a3b8b7a8b394b193a273a253753232a0b490ba4052b6a2735273b043b5713270a3b8b394b194709475a39741b490a3b871a470a4b3947384b184a084a1938193b08398439143b043a043904380434031))).map Grid.toRows)
private def box27785_1_gram37_run0 : Option (Grid 12) := box27785_1_gram37_run0Rows.map Grid.ofRows
private theorem box27785_1_gram37_run0_eq : (box27785_1_gram36_left.bind (run row27785Orientation.signs 32 0xa743a3527352a25152b675a352a3a273b571b27132a02130a3b8b7a8b394b193a273a253753232a0b490ba4052b6a2735273b043b5713270a3b8b394b194709475a39741b490a3b871a470a4b3947384b184a084a1938193b08398439143b043a043904380434031)) = box27785_1_gram37_run0 := by decide +kernel

private def box27785_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram37_run0.bind (run row27785Orientation.signs 20 0xa743a3527352a25152b675a352a3a273b571b27132a02130a3b8b7a8b394b193a273a253753232a0))).map Grid.toRows)
private def box27785_1_gram37_run32 : Option (Grid 12) := box27785_1_gram37_run32Rows.map Grid.ofRows
private theorem box27785_1_gram37_run32_eq : (box27785_1_gram37_run0.bind (run row27785Orientation.signs 20 0xa743a3527352a25152b675a352a3a273b571b27132a02130a3b8b7a8b394b193a273a253753232a0)) = box27785_1_gram37_run32 := by decide +kernel

private theorem box27785_1_gram37_run : box27785_1_gram36_left.bind (run row27785Orientation.signs 52 0xa743a3527352a25152b675a352a3a273b571b27132a02130a3b8b7a8b394b193a273a253753232a0b490ba4052b6a2735273b043b5713270a3b8b394b194709475a39741b490a3b871a470a4b3947384b184a084a1938193b08398439143b043a043904380434031) = box27785_1_gram37_run32 :=
  run_from_eq row27785Orientation.signs 32 20 0xa743a3527352a25152b675a352a3a273b571b27132a02130a3b8b7a8b394b193a273a253753232a0b490ba4052b6a2735273b043b5713270a3b8b394b194709475a39741b490a3b871a470a4b3947384b184a084a1938193b08398439143b043a043904380434031 box27785_1_gram37_run0_eq (box27785_1_gram37_run32_eq)

def box27785_1_gram37 : Tree 12 := .close 52 0xa743a3527352a25152b675a352a3a273b571b27132a02130a3b8b7a8b394b193a273a253753232a0b490ba4052b6a2735273b043b5713270a3b8b394b194709475a39741b490a3b871a470a4b3947384b184a084a1938193b08398439143b043a043904380434031
private theorem box27785_1_gram37_checked : box27785_1_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram37_run (by decide +kernel)

private def box27785_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram36_right.bind (run row27785Orientation.signs 32 0xb562b571b271213052b6b19452a3b573b273a273a2537532534132a0b490a3b852b671a4b3947194b3847384b184b084a08475a354a3a1938193b083b573a27398439143a04390438043a341734153414031))).map Grid.toRows)
private def box27785_1_gram38_run0 : Option (Grid 12) := box27785_1_gram38_run0Rows.map Grid.ofRows
private theorem box27785_1_gram38_run0_eq : (box27785_1_gram36_right.bind (run row27785Orientation.signs 32 0xb562b571b271213052b6b19452a3b573b273a273a2537532534132a0b490a3b852b671a4b3947194b3847384b184b084a08475a354a3a1938193b083b573a27398439143a04390438043a341734153414031)) = box27785_1_gram38_run0 := by decide +kernel

private def box27785_1_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram38_run0.bind (run row27785Orientation.signs 9 0xb562b571b271213052b6b19452a3b573b273))).map Grid.toRows)
private def box27785_1_gram38_run32 : Option (Grid 12) := box27785_1_gram38_run32Rows.map Grid.ofRows
private theorem box27785_1_gram38_run32_eq : (box27785_1_gram38_run0.bind (run row27785Orientation.signs 9 0xb562b571b271213052b6b19452a3b573b273)) = box27785_1_gram38_run32 := by decide +kernel

private theorem box27785_1_gram38_run : box27785_1_gram36_right.bind (run row27785Orientation.signs 41 0xb562b571b271213052b6b19452a3b573b273a273a2537532534132a0b490a3b852b671a4b3947194b3847384b184b084a08475a354a3a1938193b083b573a27398439143a04390438043a341734153414031) = box27785_1_gram38_run32 :=
  run_from_eq row27785Orientation.signs 32 9 0xb562b571b271213052b6b19452a3b573b273a273a2537532534132a0b490a3b852b671a4b3947194b3847384b184b084a08475a354a3a1938193b083b573a27398439143a04390438043a341734153414031 box27785_1_gram38_run0_eq (box27785_1_gram38_run32_eq)

def box27785_1_gram38 : Tree 12 := .close 41 0xb562b571b271213052b6b19452a3b573b273a273a2537532534132a0b490a3b852b671a4b3947194b3847384b184b084a08475a354a3a1938193b083b573a27398439143a04390438043a341734153414031
private theorem box27785_1_gram38_checked : box27785_1_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box27785_1_gram38_run (by decide +kernel)

def box27785_1_gram36 : Tree 12 := .split 9 0x75a3ba74a041a28775a471a4a7847384a184 3 4 (135517953001516) box27785_1_gram37 box27785_1_gram38
private theorem box27785_1_gram36_checked : box27785_1_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box27785_1_gram36_run box27785_1_gram36_left_eq box27785_1_gram36_right_eq box27785_1_gram37_checked box27785_1_gram38_checked

def box27785_1_gram34 : Tree 12 := .split 11 0xa197719497b4b394b490a193b0839143904380434031 4 8 (-83176432139079) box27785_1_gram35 box27785_1_gram36
private theorem box27785_1_gram34_checked : box27785_1_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box27785_1_gram34_run box27785_1_gram34_left_eq box27785_1_gram34_right_eq box27785_1_gram35_checked box27785_1_gram36_checked

private def box27785_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram33_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_1_gram39_run0 : Option (Grid 12) := box27785_1_gram39_run0Rows.map Grid.ofRows
private theorem box27785_1_gram39_run0_eq : (box27785_1_gram33_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_1_gram39_run0 := by decide +kernel

private theorem box27785_1_gram39_run : box27785_1_gram33_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_1_gram39_run0 :=
  box27785_1_gram39_run0_eq

def box27785_1_gram39 : Tree 12 := .close 1 0x8043
private theorem box27785_1_gram39_checked : box27785_1_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box27785_1_gram39_run (by decide +kernel)

def box27785_1_gram33 : Tree 12 := .split 2 0xa784b384 3 4 (148018517259431) box27785_1_gram34 box27785_1_gram39
private theorem box27785_1_gram33_checked : box27785_1_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box27785_1_gram33_run box27785_1_gram33_left_eq box27785_1_gram33_right_eq box27785_1_gram34_checked box27785_1_gram39_checked

private def box27785_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram32_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784))).map Grid.toRows)
private def box27785_1_gram40_run0 : Option (Grid 12) := box27785_1_gram40_run0Rows.map Grid.ofRows
private theorem box27785_1_gram40_run0_eq : (box27785_1_gram32_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784)) = box27785_1_gram40_run0 := by decide +kernel

private theorem box27785_1_gram40_run : box27785_1_gram32_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784) = box27785_1_gram40_run0 :=
  box27785_1_gram40_run0_eq

def box27785_1_gram40 : Tree 12 := .close 4 0xa487a78484a7a784
private theorem box27785_1_gram40_checked : box27785_1_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box27785_1_gram40_run (by decide +kernel)

def box27785_1_gram32 : Tree 12 := .split 1 0x54a3 4 8 (-60344532835933) box27785_1_gram33 box27785_1_gram40
private theorem box27785_1_gram32_checked : box27785_1_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_1_gram32_run box27785_1_gram32_left_eq box27785_1_gram32_right_eq box27785_1_gram33_checked box27785_1_gram40_checked

def box27785_1_gram10 : Tree 12 := .split 0 0x0 3 4 (123017388743602) box27785_1_gram11 box27785_1_gram32
theorem box27785_1_gram10_checked : box27785_1_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_1_gram10_run box27785_1_gram10_left_eq box27785_1_gram10_right_eq box27785_1_gram11_checked box27785_1_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
