module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_13_gram584_run : box36653_13_gram583_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram583_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram583_left

private def box36653_13_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram583_left 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram584_left : Option (Grid 11) := box36653_13_gram584_leftRows.map Grid.ofRows
private theorem box36653_13_gram584_left_eq : splitChild? row36653Orientation.signs box36653_13_gram583_left 0 0 0 5 (175480232555112) false = box36653_13_gram584_left := by decide +kernel

private def box36653_13_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram583_left 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram584_right : Option (Grid 11) := box36653_13_gram584_rightRows.map Grid.ofRows
private theorem box36653_13_gram584_right_eq : splitChild? row36653Orientation.signs box36653_13_gram583_left 0 0 0 5 (175480232555112) true = box36653_13_gram584_right := by decide +kernel

private def box36653_13_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram584_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram585_run0 : Option (Grid 11) := box36653_13_gram585_run0Rows.map Grid.ofRows
private theorem box36653_13_gram585_run0_eq : (box36653_13_gram584_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram585_run0 := by decide +kernel

private theorem box36653_13_gram585_run : box36653_13_gram584_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram585_run0 :=
  box36653_13_gram585_run0_eq

private def box36653_13_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram585_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram585_left : Option (Grid 11) := box36653_13_gram585_leftRows.map Grid.ofRows
private theorem box36653_13_gram585_left_eq : splitChild? row36653Orientation.signs box36653_13_gram585_run0 0 0 0 8 (125969007956762) false = box36653_13_gram585_left := by decide +kernel

private def box36653_13_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram585_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram585_right : Option (Grid 11) := box36653_13_gram585_rightRows.map Grid.ofRows
private theorem box36653_13_gram585_right_eq : splitChild? row36653Orientation.signs box36653_13_gram585_run0 0 0 0 8 (125969007956762) true = box36653_13_gram585_right := by decide +kernel

private theorem box36653_13_gram586_run : box36653_13_gram585_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram585_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram585_left

private def box36653_13_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram585_left 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram586_left : Option (Grid 11) := box36653_13_gram586_leftRows.map Grid.ofRows
private theorem box36653_13_gram586_left_eq : splitChild? row36653Orientation.signs box36653_13_gram585_left 0 0 5 8 (-76457783358415) false = box36653_13_gram586_left := by decide +kernel

private def box36653_13_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram585_left 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram586_right : Option (Grid 11) := box36653_13_gram586_rightRows.map Grid.ofRows
private theorem box36653_13_gram586_right_eq : splitChild? row36653Orientation.signs box36653_13_gram585_left 0 0 5 8 (-76457783358415) true = box36653_13_gram586_right := by decide +kernel

private def box36653_13_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram586_left.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_13_gram587_run0 : Option (Grid 11) := box36653_13_gram587_run0Rows.map Grid.ofRows
private theorem box36653_13_gram587_run0_eq : (box36653_13_gram586_left.bind (run row36653Orientation.signs 1 0x4251)) = box36653_13_gram587_run0 := by decide +kernel

private theorem box36653_13_gram587_run : box36653_13_gram586_left.bind (run row36653Orientation.signs 1 0x4251) = box36653_13_gram587_run0 :=
  box36653_13_gram587_run0_eq

private def box36653_13_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram587_run0 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram587_left : Option (Grid 11) := box36653_13_gram587_leftRows.map Grid.ofRows
private theorem box36653_13_gram587_left_eq : splitChild? row36653Orientation.signs box36653_13_gram587_run0 0 0 0 5 (163102426405524) false = box36653_13_gram587_left := by decide +kernel

private def box36653_13_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram587_run0 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram587_right : Option (Grid 11) := box36653_13_gram587_rightRows.map Grid.ofRows
private theorem box36653_13_gram587_right_eq : splitChild? row36653Orientation.signs box36653_13_gram587_run0 0 0 0 5 (163102426405524) true = box36653_13_gram587_right := by decide +kernel

private def box36653_13_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram587_left.bind (run row36653Orientation.signs 8 0x61846483438061206032405153203210318081502150))).map Grid.toRows)
private def box36653_13_gram588_run0 : Option (Grid 11) := box36653_13_gram588_run0Rows.map Grid.ofRows
private theorem box36653_13_gram588_run0_eq : (box36653_13_gram587_left.bind (run row36653Orientation.signs 8 0x61846483438061206032405153203210318081502150)) = box36653_13_gram588_run0 := by decide +kernel

private def box36653_13_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram588_run0.bind (run row36653Orientation.signs 3 0x618464834380))).map Grid.toRows)
private def box36653_13_gram588_run8 : Option (Grid 11) := box36653_13_gram588_run8Rows.map Grid.ofRows
private theorem box36653_13_gram588_run8_eq : (box36653_13_gram588_run0.bind (run row36653Orientation.signs 3 0x618464834380)) = box36653_13_gram588_run8 := by decide +kernel

private theorem box36653_13_gram588_run : box36653_13_gram587_left.bind (run row36653Orientation.signs 11 0x61846483438061206032405153203210318081502150) = box36653_13_gram588_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61846483438061206032405153203210318081502150 box36653_13_gram588_run0_eq (box36653_13_gram588_run8_eq)

private def box36653_13_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram588_run8 0 0 0 8 (113591201807175) false).map Grid.toRows)
private def box36653_13_gram588_left : Option (Grid 11) := box36653_13_gram588_leftRows.map Grid.ofRows
private theorem box36653_13_gram588_left_eq : splitChild? row36653Orientation.signs box36653_13_gram588_run8 0 0 0 8 (113591201807175) false = box36653_13_gram588_left := by decide +kernel

private def box36653_13_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram588_run8 0 0 0 8 (113591201807175) true).map Grid.toRows)
private def box36653_13_gram588_right : Option (Grid 11) := box36653_13_gram588_rightRows.map Grid.ofRows
private theorem box36653_13_gram588_right_eq : splitChild? row36653Orientation.signs box36653_13_gram588_run8 0 0 0 8 (113591201807175) true = box36653_13_gram588_right := by decide +kernel

private def box36653_13_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram588_left.bind (run row36653Orientation.signs 8 0x10a5a085a154a054a08354636582a342a14282415431423143214380321053a84286a285a3844081643153804380318082508150))).map Grid.toRows)
private def box36653_13_gram589_run0 : Option (Grid 11) := box36653_13_gram589_run0Rows.map Grid.ofRows
private theorem box36653_13_gram589_run0_eq : (box36653_13_gram588_left.bind (run row36653Orientation.signs 8 0x10a5a085a154a054a08354636582a342a14282415431423143214380321053a84286a285a3844081643153804380318082508150)) = box36653_13_gram589_run0 := by decide +kernel

private def box36653_13_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram589_run0.bind (run row36653Orientation.signs 8 0x10a5a085a154a054a08354636582a342a14282415431423143214380321053a84286a285))).map Grid.toRows)
private def box36653_13_gram589_run8 : Option (Grid 11) := box36653_13_gram589_run8Rows.map Grid.ofRows
private theorem box36653_13_gram589_run8_eq : (box36653_13_gram589_run0.bind (run row36653Orientation.signs 8 0x10a5a085a154a054a08354636582a342a14282415431423143214380321053a84286a285)) = box36653_13_gram589_run8 := by decide +kernel

private def box36653_13_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram589_run8.bind (run row36653Orientation.signs 8 0x10a5a085a154a054a08354636582a342a1428241))).map Grid.toRows)
private def box36653_13_gram589_run16 : Option (Grid 11) := box36653_13_gram589_run16Rows.map Grid.ofRows
private theorem box36653_13_gram589_run16_eq : (box36653_13_gram589_run8.bind (run row36653Orientation.signs 8 0x10a5a085a154a054a08354636582a342a1428241)) = box36653_13_gram589_run16 := by decide +kernel

private def box36653_13_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram589_run16.bind (run row36653Orientation.signs 2 0x10a5a085))).map Grid.toRows)
private def box36653_13_gram589_run24 : Option (Grid 11) := box36653_13_gram589_run24Rows.map Grid.ofRows
private theorem box36653_13_gram589_run24_eq : (box36653_13_gram589_run16.bind (run row36653Orientation.signs 2 0x10a5a085)) = box36653_13_gram589_run24 := by decide +kernel

private theorem box36653_13_gram589_run : box36653_13_gram588_left.bind (run row36653Orientation.signs 26 0x10a5a085a154a054a08354636582a342a14282415431423143214380321053a84286a285a3844081643153804380318082508150) = box36653_13_gram589_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x10a5a085a154a054a08354636582a342a14282415431423143214380321053a84286a285a3844081643153804380318082508150 box36653_13_gram589_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x10a5a085a154a054a08354636582a342a14282415431423143214380321053a84286a285 box36653_13_gram589_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x10a5a085a154a054a08354636582a342a1428241 box36653_13_gram589_run16_eq (box36653_13_gram589_run24_eq)))

def box36653_13_gram589 : Tree 11 := .close 26 0x10a5a085a154a054a08354636582a342a14282415431423143214380321053a84286a285a3844081643153804380318082508150
private theorem box36653_13_gram589_checked : box36653_13_gram589.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram588_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram589_run (by decide +kernel)

private def box36653_13_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram588_right.bind (run row36653Orientation.signs 8 0x1065658461845463645361536582605282416531543142314321821053a84286a3846184643153804380318082508150))).map Grid.toRows)
private def box36653_13_gram590_run0 : Option (Grid 11) := box36653_13_gram590_run0Rows.map Grid.ofRows
private theorem box36653_13_gram590_run0_eq : (box36653_13_gram588_right.bind (run row36653Orientation.signs 8 0x1065658461845463645361536582605282416531543142314321821053a84286a3846184643153804380318082508150)) = box36653_13_gram590_run0 := by decide +kernel

private def box36653_13_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram590_run0.bind (run row36653Orientation.signs 8 0x1065658461845463645361536582605282416531543142314321821053a84286))).map Grid.toRows)
private def box36653_13_gram590_run8 : Option (Grid 11) := box36653_13_gram590_run8Rows.map Grid.ofRows
private theorem box36653_13_gram590_run8_eq : (box36653_13_gram590_run0.bind (run row36653Orientation.signs 8 0x1065658461845463645361536582605282416531543142314321821053a84286)) = box36653_13_gram590_run8 := by decide +kernel

private def box36653_13_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram590_run8.bind (run row36653Orientation.signs 8 0x10656584618454636453615365826052))).map Grid.toRows)
private def box36653_13_gram590_run16 : Option (Grid 11) := box36653_13_gram590_run16Rows.map Grid.ofRows
private theorem box36653_13_gram590_run16_eq : (box36653_13_gram590_run8.bind (run row36653Orientation.signs 8 0x10656584618454636453615365826052)) = box36653_13_gram590_run16 := by decide +kernel

private theorem box36653_13_gram590_run : box36653_13_gram588_right.bind (run row36653Orientation.signs 24 0x1065658461845463645361536582605282416531543142314321821053a84286a3846184643153804380318082508150) = box36653_13_gram590_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x1065658461845463645361536582605282416531543142314321821053a84286a3846184643153804380318082508150 box36653_13_gram590_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x1065658461845463645361536582605282416531543142314321821053a84286 box36653_13_gram590_run8_eq (box36653_13_gram590_run16_eq))

def box36653_13_gram590 : Tree 11 := .close 24 0x1065658461845463645361536582605282416531543142314321821053a84286a3846184643153804380318082508150
private theorem box36653_13_gram590_checked : box36653_13_gram590.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram588_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram590_run (by decide +kernel)

def box36653_13_gram588 : Tree 11 := .split 11 0x61846483438061206032405153203210318081502150 0 8 (113591201807175) box36653_13_gram589 box36653_13_gram590
private theorem box36653_13_gram588_checked : box36653_13_gram588.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram587_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram588_run box36653_13_gram588_left_eq box36653_13_gram588_right_eq box36653_13_gram589_checked box36653_13_gram590_checked

private def box36653_13_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram587_right.bind (run row36653Orientation.signs 8 0x61846483438053206120603240513210318081502150))).map Grid.toRows)
private def box36653_13_gram591_run0 : Option (Grid 11) := box36653_13_gram591_run0Rows.map Grid.ofRows
private theorem box36653_13_gram591_run0_eq : (box36653_13_gram587_right.bind (run row36653Orientation.signs 8 0x61846483438053206120603240513210318081502150)) = box36653_13_gram591_run0 := by decide +kernel

private def box36653_13_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram591_run0.bind (run row36653Orientation.signs 3 0x618464834380))).map Grid.toRows)
private def box36653_13_gram591_run8 : Option (Grid 11) := box36653_13_gram591_run8Rows.map Grid.ofRows
private theorem box36653_13_gram591_run8_eq : (box36653_13_gram591_run0.bind (run row36653Orientation.signs 3 0x618464834380)) = box36653_13_gram591_run8 := by decide +kernel

private theorem box36653_13_gram591_run : box36653_13_gram587_right.bind (run row36653Orientation.signs 11 0x61846483438053206120603240513210318081502150) = box36653_13_gram591_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61846483438053206120603240513210318081502150 box36653_13_gram591_run0_eq (box36653_13_gram591_run8_eq)

private def box36653_13_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram591_run8 0 0 0 8 (113591201807175) false).map Grid.toRows)
private def box36653_13_gram591_left : Option (Grid 11) := box36653_13_gram591_leftRows.map Grid.ofRows
private theorem box36653_13_gram591_left_eq : splitChild? row36653Orientation.signs box36653_13_gram591_run8 0 0 0 8 (113591201807175) false = box36653_13_gram591_left := by decide +kernel

private def box36653_13_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram591_run8 0 0 0 8 (113591201807175) true).map Grid.toRows)
private def box36653_13_gram591_right : Option (Grid 11) := box36653_13_gram591_rightRows.map Grid.ofRows
private theorem box36653_13_gram591_right_eq : splitChild? row36653Orientation.signs box36653_13_gram591_run8 0 0 0 8 (113591201807175) true = box36653_13_gram591_right := by decide +kernel

private def box36653_13_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram591_left.bind (run row36653Orientation.signs 8 0x4210428621864086618440836453615365826052314240518241653154314231432153a84286a3846184643153804380318082508150))).map Grid.toRows)
private def box36653_13_gram592_run0 : Option (Grid 11) := box36653_13_gram592_run0Rows.map Grid.ofRows
private theorem box36653_13_gram592_run0_eq : (box36653_13_gram591_left.bind (run row36653Orientation.signs 8 0x4210428621864086618440836453615365826052314240518241653154314231432153a84286a3846184643153804380318082508150)) = box36653_13_gram592_run0 := by decide +kernel

private def box36653_13_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram592_run0.bind (run row36653Orientation.signs 8 0x4210428621864086618440836453615365826052314240518241653154314231432153a84286))).map Grid.toRows)
private def box36653_13_gram592_run8 : Option (Grid 11) := box36653_13_gram592_run8Rows.map Grid.ofRows
private theorem box36653_13_gram592_run8_eq : (box36653_13_gram592_run0.bind (run row36653Orientation.signs 8 0x4210428621864086618440836453615365826052314240518241653154314231432153a84286)) = box36653_13_gram592_run8 := by decide +kernel

private def box36653_13_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram592_run8.bind (run row36653Orientation.signs 8 0x42104286218640866184408364536153658260523142))).map Grid.toRows)
private def box36653_13_gram592_run16 : Option (Grid 11) := box36653_13_gram592_run16Rows.map Grid.ofRows
private theorem box36653_13_gram592_run16_eq : (box36653_13_gram592_run8.bind (run row36653Orientation.signs 8 0x42104286218640866184408364536153658260523142)) = box36653_13_gram592_run16 := by decide +kernel

private def box36653_13_gram592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram592_run16.bind (run row36653Orientation.signs 3 0x421042862186))).map Grid.toRows)
private def box36653_13_gram592_run24 : Option (Grid 11) := box36653_13_gram592_run24Rows.map Grid.ofRows
private theorem box36653_13_gram592_run24_eq : (box36653_13_gram592_run16.bind (run row36653Orientation.signs 3 0x421042862186)) = box36653_13_gram592_run24 := by decide +kernel

private theorem box36653_13_gram592_run : box36653_13_gram591_left.bind (run row36653Orientation.signs 27 0x4210428621864086618440836453615365826052314240518241653154314231432153a84286a3846184643153804380318082508150) = box36653_13_gram592_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x4210428621864086618440836453615365826052314240518241653154314231432153a84286a3846184643153804380318082508150 box36653_13_gram592_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x4210428621864086618440836453615365826052314240518241653154314231432153a84286 box36653_13_gram592_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x42104286218640866184408364536153658260523142 box36653_13_gram592_run16_eq (box36653_13_gram592_run24_eq)))

def box36653_13_gram592 : Tree 11 := .close 27 0x4210428621864086618440836453615365826052314240518241653154314231432153a84286a3846184643153804380318082508150
private theorem box36653_13_gram592_checked : box36653_13_gram592.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram591_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram592_run (by decide +kernel)

private def box36653_13_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram591_right.bind (run row36653Orientation.signs 8 0x8460645065406430652054104086605240524051653164315431423143214380652053a842864085a38461846052405164315431658053804380318082508150))).map Grid.toRows)
private def box36653_13_gram593_run0 : Option (Grid 11) := box36653_13_gram593_run0Rows.map Grid.ofRows
private theorem box36653_13_gram593_run0_eq : (box36653_13_gram591_right.bind (run row36653Orientation.signs 8 0x8460645065406430652054104086605240524051653164315431423143214380652053a842864085a38461846052405164315431658053804380318082508150)) = box36653_13_gram593_run0 := by decide +kernel

private def box36653_13_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram593_run0.bind (run row36653Orientation.signs 8 0x8460645065406430652054104086605240524051653164315431423143214380652053a842864085a384618460524051))).map Grid.toRows)
private def box36653_13_gram593_run8 : Option (Grid 11) := box36653_13_gram593_run8Rows.map Grid.ofRows
private theorem box36653_13_gram593_run8_eq : (box36653_13_gram593_run0.bind (run row36653Orientation.signs 8 0x8460645065406430652054104086605240524051653164315431423143214380652053a842864085a384618460524051)) = box36653_13_gram593_run8 := by decide +kernel

private def box36653_13_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram593_run8.bind (run row36653Orientation.signs 8 0x8460645065406430652054104086605240524051653164315431423143214380))).map Grid.toRows)
private def box36653_13_gram593_run16 : Option (Grid 11) := box36653_13_gram593_run16Rows.map Grid.ofRows
private theorem box36653_13_gram593_run16_eq : (box36653_13_gram593_run8.bind (run row36653Orientation.signs 8 0x8460645065406430652054104086605240524051653164315431423143214380)) = box36653_13_gram593_run16 := by decide +kernel

private def box36653_13_gram593_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram593_run16.bind (run row36653Orientation.signs 8 0x84606450654064306520541040866052))).map Grid.toRows)
private def box36653_13_gram593_run24 : Option (Grid 11) := box36653_13_gram593_run24Rows.map Grid.ofRows
private theorem box36653_13_gram593_run24_eq : (box36653_13_gram593_run16.bind (run row36653Orientation.signs 8 0x84606450654064306520541040866052)) = box36653_13_gram593_run24 := by decide +kernel

private theorem box36653_13_gram593_run : box36653_13_gram591_right.bind (run row36653Orientation.signs 32 0x8460645065406430652054104086605240524051653164315431423143214380652053a842864085a38461846052405164315431658053804380318082508150) = box36653_13_gram593_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x8460645065406430652054104086605240524051653164315431423143214380652053a842864085a38461846052405164315431658053804380318082508150 box36653_13_gram593_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x8460645065406430652054104086605240524051653164315431423143214380652053a842864085a384618460524051 box36653_13_gram593_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x8460645065406430652054104086605240524051653164315431423143214380 box36653_13_gram593_run16_eq (box36653_13_gram593_run24_eq)))

def box36653_13_gram593 : Tree 11 := .close 32 0x8460645065406430652054104086605240524051653164315431423143214380652053a842864085a38461846052405164315431658053804380318082508150
private theorem box36653_13_gram593_checked : box36653_13_gram593.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram591_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram593_run (by decide +kernel)

def box36653_13_gram591 : Tree 11 := .split 11 0x61846483438053206120603240513210318081502150 0 8 (113591201807175) box36653_13_gram592 box36653_13_gram593
private theorem box36653_13_gram591_checked : box36653_13_gram591.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram587_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram591_run box36653_13_gram591_left_eq box36653_13_gram591_right_eq box36653_13_gram592_checked box36653_13_gram593_checked

def box36653_13_gram587 : Tree 11 := .split 1 0x4251 0 5 (163102426405524) box36653_13_gram588 box36653_13_gram591
private theorem box36653_13_gram587_checked : box36653_13_gram587.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram586_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram587_run box36653_13_gram587_left_eq box36653_13_gram587_right_eq box36653_13_gram588_checked box36653_13_gram591_checked

private def box36653_13_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram586_right.bind (run row36653Orientation.signs 4 0x4380405131808150))).map Grid.toRows)
private def box36653_13_gram594_run0 : Option (Grid 11) := box36653_13_gram594_run0Rows.map Grid.ofRows
private theorem box36653_13_gram594_run0_eq : (box36653_13_gram586_right.bind (run row36653Orientation.signs 4 0x4380405131808150)) = box36653_13_gram594_run0 := by decide +kernel

private theorem box36653_13_gram594_run : box36653_13_gram586_right.bind (run row36653Orientation.signs 4 0x4380405131808150) = box36653_13_gram594_run0 :=
  box36653_13_gram594_run0_eq

private def box36653_13_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram594_run0 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram594_left : Option (Grid 11) := box36653_13_gram594_leftRows.map Grid.ofRows
private theorem box36653_13_gram594_left_eq : splitChild? row36653Orientation.signs box36653_13_gram594_run0 0 0 0 5 (163102426405524) false = box36653_13_gram594_left := by decide +kernel

private def box36653_13_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram594_run0 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram594_right : Option (Grid 11) := box36653_13_gram594_rightRows.map Grid.ofRows
private theorem box36653_13_gram594_right_eq : splitChild? row36653Orientation.signs box36653_13_gram594_run0 0 0 0 5 (163102426405524) true = box36653_13_gram594_right := by decide +kernel

private def box36653_13_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram594_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_13_gram595_run0 : Option (Grid 11) := box36653_13_gram595_run0Rows.map Grid.ofRows
private theorem box36653_13_gram595_run0_eq : (box36653_13_gram594_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_13_gram595_run0 := by decide +kernel

private theorem box36653_13_gram595_run : box36653_13_gram594_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_13_gram595_run0 :=
  box36653_13_gram595_run0_eq

def box36653_13_gram595 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_13_gram595_checked : box36653_13_gram595.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram594_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram595_run (by decide +kernel)

private def box36653_13_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram594_right.bind (run row36653Orientation.signs 3 0x425121505310))).map Grid.toRows)
private def box36653_13_gram596_run0 : Option (Grid 11) := box36653_13_gram596_run0Rows.map Grid.ofRows
private theorem box36653_13_gram596_run0_eq : (box36653_13_gram594_right.bind (run row36653Orientation.signs 3 0x425121505310)) = box36653_13_gram596_run0 := by decide +kernel

private theorem box36653_13_gram596_run : box36653_13_gram594_right.bind (run row36653Orientation.signs 3 0x425121505310) = box36653_13_gram596_run0 :=
  box36653_13_gram596_run0_eq

private def box36653_13_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram596_run0 0 0 5 8 (-64079977208828) false).map Grid.toRows)
private def box36653_13_gram596_left : Option (Grid 11) := box36653_13_gram596_leftRows.map Grid.ofRows
private theorem box36653_13_gram596_left_eq : splitChild? row36653Orientation.signs box36653_13_gram596_run0 0 0 5 8 (-64079977208828) false = box36653_13_gram596_left := by decide +kernel

private def box36653_13_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram596_run0 0 0 5 8 (-64079977208828) true).map Grid.toRows)
private def box36653_13_gram596_right : Option (Grid 11) := box36653_13_gram596_rightRows.map Grid.ofRows
private theorem box36653_13_gram596_right_eq : splitChild? row36653Orientation.signs box36653_13_gram596_run0 0 0 5 8 (-64079977208828) true = box36653_13_gram596_right := by decide +kernel

private def box36653_13_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram596_left.bind (run row36653Orientation.signs 8 0x85a080a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_13_gram597_run0 : Option (Grid 11) := box36653_13_gram597_run0Rows.map Grid.ofRows
private theorem box36653_13_gram597_run0_eq : (box36653_13_gram596_left.bind (run row36653Orientation.signs 8 0x85a080a5a083a340a085a052a2858250)) = box36653_13_gram597_run0 := by decide +kernel

private theorem box36653_13_gram597_run : box36653_13_gram596_left.bind (run row36653Orientation.signs 8 0x85a080a5a083a340a085a052a2858250) = box36653_13_gram597_run0 :=
  box36653_13_gram597_run0_eq

def box36653_13_gram597 : Tree 11 := .close 8 0x85a080a5a083a340a085a052a2858250
private theorem box36653_13_gram597_checked : box36653_13_gram597.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram596_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram597_run (by decide +kernel)

private def box36653_13_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram596_right.bind (run row36653Orientation.signs 8 0x10a5a185a083a1428142a3404286a08564a2a05242a142314286a685a285a1856453658240815380318082508150))).map Grid.toRows)
private def box36653_13_gram598_run0 : Option (Grid 11) := box36653_13_gram598_run0Rows.map Grid.ofRows
private theorem box36653_13_gram598_run0_eq : (box36653_13_gram596_right.bind (run row36653Orientation.signs 8 0x10a5a185a083a1428142a3404286a08564a2a05242a142314286a685a285a1856453658240815380318082508150)) = box36653_13_gram598_run0 := by decide +kernel

private def box36653_13_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram598_run0.bind (run row36653Orientation.signs 8 0x10a5a185a083a1428142a3404286a08564a2a05242a142314286a685a285))).map Grid.toRows)
private def box36653_13_gram598_run8 : Option (Grid 11) := box36653_13_gram598_run8Rows.map Grid.ofRows
private theorem box36653_13_gram598_run8_eq : (box36653_13_gram598_run0.bind (run row36653Orientation.signs 8 0x10a5a185a083a1428142a3404286a08564a2a05242a142314286a685a285)) = box36653_13_gram598_run8 := by decide +kernel

private def box36653_13_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram598_run8.bind (run row36653Orientation.signs 7 0x10a5a185a083a1428142a3404286))).map Grid.toRows)
private def box36653_13_gram598_run16 : Option (Grid 11) := box36653_13_gram598_run16Rows.map Grid.ofRows
private theorem box36653_13_gram598_run16_eq : (box36653_13_gram598_run8.bind (run row36653Orientation.signs 7 0x10a5a185a083a1428142a3404286)) = box36653_13_gram598_run16 := by decide +kernel

private theorem box36653_13_gram598_run : box36653_13_gram596_right.bind (run row36653Orientation.signs 23 0x10a5a185a083a1428142a3404286a08564a2a05242a142314286a685a285a1856453658240815380318082508150) = box36653_13_gram598_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x10a5a185a083a1428142a3404286a08564a2a05242a142314286a685a285a1856453658240815380318082508150 box36653_13_gram598_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x10a5a185a083a1428142a3404286a08564a2a05242a142314286a685a285 box36653_13_gram598_run8_eq (box36653_13_gram598_run16_eq))

def box36653_13_gram598 : Tree 11 := .close 23 0x10a5a185a083a1428142a3404286a08564a2a05242a142314286a685a285a1856453658240815380318082508150
private theorem box36653_13_gram598_checked : box36653_13_gram598.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram596_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram598_run (by decide +kernel)

def box36653_13_gram596 : Tree 11 := .split 3 0x425121505310 5 8 (-64079977208828) box36653_13_gram597 box36653_13_gram598
private theorem box36653_13_gram596_checked : box36653_13_gram596.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram594_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram596_run box36653_13_gram596_left_eq box36653_13_gram596_right_eq box36653_13_gram597_checked box36653_13_gram598_checked

def box36653_13_gram594 : Tree 11 := .split 4 0x4380405131808150 0 5 (163102426405524) box36653_13_gram595 box36653_13_gram596
private theorem box36653_13_gram594_checked : box36653_13_gram594.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram586_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram594_run box36653_13_gram594_left_eq box36653_13_gram594_right_eq box36653_13_gram595_checked box36653_13_gram596_checked

def box36653_13_gram586 : Tree 11 := .split 0 0x0 5 8 (-76457783358415) box36653_13_gram587 box36653_13_gram594
private theorem box36653_13_gram586_checked : box36653_13_gram586.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram585_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram586_run box36653_13_gram586_left_eq box36653_13_gram586_right_eq box36653_13_gram587_checked box36653_13_gram594_checked

private def box36653_13_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram585_right.bind (run row36653Orientation.signs 3 0x321040833180))).map Grid.toRows)
private def box36653_13_gram599_run0 : Option (Grid 11) := box36653_13_gram599_run0Rows.map Grid.ofRows
private theorem box36653_13_gram599_run0_eq : (box36653_13_gram585_right.bind (run row36653Orientation.signs 3 0x321040833180)) = box36653_13_gram599_run0 := by decide +kernel

private theorem box36653_13_gram599_run : box36653_13_gram585_right.bind (run row36653Orientation.signs 3 0x321040833180) = box36653_13_gram599_run0 :=
  box36653_13_gram599_run0_eq

private def box36653_13_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram599_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram599_left : Option (Grid 11) := box36653_13_gram599_leftRows.map Grid.ofRows
private theorem box36653_13_gram599_left_eq : splitChild? row36653Orientation.signs box36653_13_gram599_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram599_left := by decide +kernel

private def box36653_13_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram599_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram599_right : Option (Grid 11) := box36653_13_gram599_rightRows.map Grid.ofRows
private theorem box36653_13_gram599_right_eq : splitChild? row36653Orientation.signs box36653_13_gram599_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram599_right := by decide +kernel

private def box36653_13_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram599_left.bind (run row36653Orientation.signs 8 0x8130312053a8a384438032605320605240516580))).map Grid.toRows)
private def box36653_13_gram600_run0 : Option (Grid 11) := box36653_13_gram600_run0Rows.map Grid.ofRows
private theorem box36653_13_gram600_run0_eq : (box36653_13_gram599_left.bind (run row36653Orientation.signs 8 0x8130312053a8a384438032605320605240516580)) = box36653_13_gram600_run0 := by decide +kernel

private def box36653_13_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram600_run0.bind (run row36653Orientation.signs 2 0x81303120))).map Grid.toRows)
private def box36653_13_gram600_run8 : Option (Grid 11) := box36653_13_gram600_run8Rows.map Grid.ofRows
private theorem box36653_13_gram600_run8_eq : (box36653_13_gram600_run0.bind (run row36653Orientation.signs 2 0x81303120)) = box36653_13_gram600_run8 := by decide +kernel

private theorem box36653_13_gram600_run : box36653_13_gram599_left.bind (run row36653Orientation.signs 10 0x8130312053a8a384438032605320605240516580) = box36653_13_gram600_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8130312053a8a384438032605320605240516580 box36653_13_gram600_run0_eq (box36653_13_gram600_run8_eq)

private def box36653_13_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram600_run8 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram600_left : Option (Grid 11) := box36653_13_gram600_leftRows.map Grid.ofRows
private theorem box36653_13_gram600_left_eq : splitChild? row36653Orientation.signs box36653_13_gram600_run8 0 0 0 5 (163102426405524) false = box36653_13_gram600_left := by decide +kernel

private def box36653_13_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram600_run8 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram600_right : Option (Grid 11) := box36653_13_gram600_rightRows.map Grid.ofRows
private theorem box36653_13_gram600_right_eq : splitChild? row36653Orientation.signs box36653_13_gram600_run8 0 0 0 5 (163102426405524) true = box36653_13_gram600_right := by decide +kernel

private def box36653_13_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram600_left.bind (run row36653Orientation.signs 8 0x614061204086406364536052405165315431315053a86184a35464535431318081508130532061203120321053a8a354543131805360815021506520))).map Grid.toRows)
private def box36653_13_gram601_run0 : Option (Grid 11) := box36653_13_gram601_run0Rows.map Grid.ofRows
private theorem box36653_13_gram601_run0_eq : (box36653_13_gram600_left.bind (run row36653Orientation.signs 8 0x614061204086406364536052405165315431315053a86184a35464535431318081508130532061203120321053a8a354543131805360815021506520)) = box36653_13_gram601_run0 := by decide +kernel

private def box36653_13_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram601_run0.bind (run row36653Orientation.signs 8 0x614061204086406364536052405165315431315053a86184a354645354313180815081305320612031203210))).map Grid.toRows)
private def box36653_13_gram601_run8 : Option (Grid 11) := box36653_13_gram601_run8Rows.map Grid.ofRows
private theorem box36653_13_gram601_run8_eq : (box36653_13_gram601_run0.bind (run row36653Orientation.signs 8 0x614061204086406364536052405165315431315053a86184a354645354313180815081305320612031203210)) = box36653_13_gram601_run8 := by decide +kernel

private def box36653_13_gram601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram601_run8.bind (run row36653Orientation.signs 8 0x614061204086406364536052405165315431315053a86184a3546453))).map Grid.toRows)
private def box36653_13_gram601_run16 : Option (Grid 11) := box36653_13_gram601_run16Rows.map Grid.ofRows
private theorem box36653_13_gram601_run16_eq : (box36653_13_gram601_run8.bind (run row36653Orientation.signs 8 0x614061204086406364536052405165315431315053a86184a3546453)) = box36653_13_gram601_run16 := by decide +kernel

private def box36653_13_gram601_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram601_run16.bind (run row36653Orientation.signs 6 0x614061204086406364536052))).map Grid.toRows)
private def box36653_13_gram601_run24 : Option (Grid 11) := box36653_13_gram601_run24Rows.map Grid.ofRows
private theorem box36653_13_gram601_run24_eq : (box36653_13_gram601_run16.bind (run row36653Orientation.signs 6 0x614061204086406364536052)) = box36653_13_gram601_run24 := by decide +kernel

private theorem box36653_13_gram601_run : box36653_13_gram600_left.bind (run row36653Orientation.signs 30 0x614061204086406364536052405165315431315053a86184a35464535431318081508130532061203120321053a8a354543131805360815021506520) = box36653_13_gram601_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x614061204086406364536052405165315431315053a86184a35464535431318081508130532061203120321053a8a354543131805360815021506520 box36653_13_gram601_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x614061204086406364536052405165315431315053a86184a354645354313180815081305320612031203210 box36653_13_gram601_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x614061204086406364536052405165315431315053a86184a3546453 box36653_13_gram601_run16_eq (box36653_13_gram601_run24_eq)))

def box36653_13_gram601 : Tree 11 := .close 30 0x614061204086406364536052405165315431315053a86184a35464535431318081508130532061203120321053a8a354543131805360815021506520
private theorem box36653_13_gram601_checked : box36653_13_gram601.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram600_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram601_run (by decide +kernel)

private def box36653_13_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram600_right.bind (run row36653Orientation.signs 8 0x4086406360526521651061436052405164315431438031808130652061203120408561846453605240515431658031805360815021506520))).map Grid.toRows)
private def box36653_13_gram602_run0 : Option (Grid 11) := box36653_13_gram602_run0Rows.map Grid.ofRows
private theorem box36653_13_gram602_run0_eq : (box36653_13_gram600_right.bind (run row36653Orientation.signs 8 0x4086406360526521651061436052405164315431438031808130652061203120408561846453605240515431658031805360815021506520)) = box36653_13_gram602_run0 := by decide +kernel

private def box36653_13_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram602_run0.bind (run row36653Orientation.signs 8 0x40864063605265216510614360524051643154314380318081306520612031204085618464536052))).map Grid.toRows)
private def box36653_13_gram602_run8 : Option (Grid 11) := box36653_13_gram602_run8Rows.map Grid.ofRows
private theorem box36653_13_gram602_run8_eq : (box36653_13_gram602_run0.bind (run row36653Orientation.signs 8 0x40864063605265216510614360524051643154314380318081306520612031204085618464536052)) = box36653_13_gram602_run8 := by decide +kernel

private def box36653_13_gram602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram602_run8.bind (run row36653Orientation.signs 8 0x408640636052652165106143605240516431543143803180))).map Grid.toRows)
private def box36653_13_gram602_run16 : Option (Grid 11) := box36653_13_gram602_run16Rows.map Grid.ofRows
private theorem box36653_13_gram602_run16_eq : (box36653_13_gram602_run8.bind (run row36653Orientation.signs 8 0x408640636052652165106143605240516431543143803180)) = box36653_13_gram602_run16 := by decide +kernel

private def box36653_13_gram602_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram602_run16.bind (run row36653Orientation.signs 4 0x4086406360526521))).map Grid.toRows)
private def box36653_13_gram602_run24 : Option (Grid 11) := box36653_13_gram602_run24Rows.map Grid.ofRows
private theorem box36653_13_gram602_run24_eq : (box36653_13_gram602_run16.bind (run row36653Orientation.signs 4 0x4086406360526521)) = box36653_13_gram602_run24 := by decide +kernel

private theorem box36653_13_gram602_run : box36653_13_gram600_right.bind (run row36653Orientation.signs 28 0x4086406360526521651061436052405164315431438031808130652061203120408561846453605240515431658031805360815021506520) = box36653_13_gram602_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x4086406360526521651061436052405164315431438031808130652061203120408561846453605240515431658031805360815021506520 box36653_13_gram602_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x40864063605265216510614360524051643154314380318081306520612031204085618464536052 box36653_13_gram602_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x408640636052652165106143605240516431543143803180 box36653_13_gram602_run16_eq (box36653_13_gram602_run24_eq)))

def box36653_13_gram602 : Tree 11 := .close 28 0x4086406360526521651061436052405164315431438031808130652061203120408561846453605240515431658031805360815021506520
private theorem box36653_13_gram602_checked : box36653_13_gram602.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram600_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram602_run (by decide +kernel)

def box36653_13_gram600 : Tree 11 := .split 10 0x8130312053a8a384438032605320605240516580 0 5 (163102426405524) box36653_13_gram601 box36653_13_gram602
private theorem box36653_13_gram600_checked : box36653_13_gram600.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram599_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram600_run box36653_13_gram600_left_eq box36653_13_gram600_right_eq box36653_13_gram601_checked box36653_13_gram602_checked

private theorem box36653_13_gram603_run : box36653_13_gram599_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram599_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram599_right

private def box36653_13_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram599_right 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram603_left : Option (Grid 11) := box36653_13_gram603_leftRows.map Grid.ofRows
private theorem box36653_13_gram603_left_eq : splitChild? row36653Orientation.signs box36653_13_gram599_right 0 0 0 5 (163102426405524) false = box36653_13_gram603_left := by decide +kernel

private def box36653_13_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram599_right 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram603_right : Option (Grid 11) := box36653_13_gram603_rightRows.map Grid.ofRows
private theorem box36653_13_gram603_right_eq : splitChild? row36653Orientation.signs box36653_13_gram599_right 0 0 0 5 (163102426405524) true = box36653_13_gram603_right := by decide +kernel

private def box36653_13_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram603_left.bind (run row36653Orientation.signs 5 0x53a8a384438040515320))).map Grid.toRows)
private def box36653_13_gram604_run0 : Option (Grid 11) := box36653_13_gram604_run0Rows.map Grid.ofRows
private theorem box36653_13_gram604_run0_eq : (box36653_13_gram603_left.bind (run row36653Orientation.signs 5 0x53a8a384438040515320)) = box36653_13_gram604_run0 := by decide +kernel

private theorem box36653_13_gram604_run : box36653_13_gram603_left.bind (run row36653Orientation.signs 5 0x53a8a384438040515320) = box36653_13_gram604_run0 :=
  box36653_13_gram604_run0_eq

private def box36653_13_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram604_run0 0 0 0 8 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram604_left : Option (Grid 11) := box36653_13_gram604_leftRows.map Grid.ofRows
private theorem box36653_13_gram604_left_eq : splitChild? row36653Orientation.signs box36653_13_gram604_run0 0 0 0 8 (138346814106349) false = box36653_13_gram604_left := by decide +kernel

private def box36653_13_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram604_run0 0 0 0 8 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram604_right : Option (Grid 11) := box36653_13_gram604_rightRows.map Grid.ofRows
private theorem box36653_13_gram604_right_eq : splitChild? row36653Orientation.signs box36653_13_gram604_run0 0 0 0 8 (138346814106349) true = box36653_13_gram604_right := by decide +kernel

private def box36653_13_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram604_left.bind (run row36653Orientation.signs 7 0x853053a8a3545431538031808150))).map Grid.toRows)
private def box36653_13_gram605_run0 : Option (Grid 11) := box36653_13_gram605_run0Rows.map Grid.ofRows
private theorem box36653_13_gram605_run0_eq : (box36653_13_gram604_left.bind (run row36653Orientation.signs 7 0x853053a8a3545431538031808150)) = box36653_13_gram605_run0 := by decide +kernel

private theorem box36653_13_gram605_run : box36653_13_gram604_left.bind (run row36653Orientation.signs 7 0x853053a8a3545431538031808150) = box36653_13_gram605_run0 :=
  box36653_13_gram605_run0_eq

def box36653_13_gram605 : Tree 11 := .close 7 0x853053a8a3545431538031808150
private theorem box36653_13_gram605_checked : box36653_13_gram605.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram604_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram605_run (by decide +kernel)

private def box36653_13_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram604_right.bind (run row36653Orientation.signs 7 0x835053a8a3545431538043803180))).map Grid.toRows)
private def box36653_13_gram606_run0 : Option (Grid 11) := box36653_13_gram606_run0Rows.map Grid.ofRows
private theorem box36653_13_gram606_run0_eq : (box36653_13_gram604_right.bind (run row36653Orientation.signs 7 0x835053a8a3545431538043803180)) = box36653_13_gram606_run0 := by decide +kernel

private theorem box36653_13_gram606_run : box36653_13_gram604_right.bind (run row36653Orientation.signs 7 0x835053a8a3545431538043803180) = box36653_13_gram606_run0 :=
  box36653_13_gram606_run0_eq

def box36653_13_gram606 : Tree 11 := .close 7 0x835053a8a3545431538043803180
private theorem box36653_13_gram606_checked : box36653_13_gram606.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram604_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram606_run (by decide +kernel)

def box36653_13_gram604 : Tree 11 := .split 5 0x53a8a384438040515320 0 8 (138346814106349) box36653_13_gram605 box36653_13_gram606
private theorem box36653_13_gram604_checked : box36653_13_gram604.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram603_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram604_run box36653_13_gram604_left_eq box36653_13_gram604_right_eq box36653_13_gram605_checked box36653_13_gram606_checked

private def box36653_13_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram603_right.bind (run row36653Orientation.signs 8 0x6184643153a8a3846184648343803180815081305320612031204210321040512150))).map Grid.toRows)
private def box36653_13_gram607_run0 : Option (Grid 11) := box36653_13_gram607_run0Rows.map Grid.ofRows
private theorem box36653_13_gram607_run0_eq : (box36653_13_gram603_right.bind (run row36653Orientation.signs 8 0x6184643153a8a3846184648343803180815081305320612031204210321040512150)) = box36653_13_gram607_run0 := by decide +kernel

private def box36653_13_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram607_run0.bind (run row36653Orientation.signs 8 0x6184643153a8a38461846483438031808150))).map Grid.toRows)
private def box36653_13_gram607_run8 : Option (Grid 11) := box36653_13_gram607_run8Rows.map Grid.ofRows
private theorem box36653_13_gram607_run8_eq : (box36653_13_gram607_run0.bind (run row36653Orientation.signs 8 0x6184643153a8a38461846483438031808150)) = box36653_13_gram607_run8 := by decide +kernel

private def box36653_13_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram607_run8.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_13_gram607_run16 : Option (Grid 11) := box36653_13_gram607_run16Rows.map Grid.ofRows
private theorem box36653_13_gram607_run16_eq : (box36653_13_gram607_run8.bind (run row36653Orientation.signs 1 0x6184)) = box36653_13_gram607_run16 := by decide +kernel

private theorem box36653_13_gram607_run : box36653_13_gram603_right.bind (run row36653Orientation.signs 17 0x6184643153a8a3846184648343803180815081305320612031204210321040512150) = box36653_13_gram607_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6184643153a8a3846184648343803180815081305320612031204210321040512150 box36653_13_gram607_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6184643153a8a38461846483438031808150 box36653_13_gram607_run8_eq (box36653_13_gram607_run16_eq))

private def box36653_13_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram607_run16 0 0 0 8 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram607_left : Option (Grid 11) := box36653_13_gram607_leftRows.map Grid.ofRows
private theorem box36653_13_gram607_left_eq : splitChild? row36653Orientation.signs box36653_13_gram607_run16 0 0 0 8 (138346814106349) false = box36653_13_gram607_left := by decide +kernel

private def box36653_13_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram607_run16 0 0 0 8 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram607_right : Option (Grid 11) := box36653_13_gram607_rightRows.map Grid.ofRows
private theorem box36653_13_gram607_right_eq : splitChild? row36653Orientation.signs box36653_13_gram607_run16 0 0 0 8 (138346814106349) true = box36653_13_gram607_right := by decide +kernel

private def box36653_13_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram607_left.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a3546431543153804380318082508150))).map Grid.toRows)
private def box36653_13_gram608_run0 : Option (Grid 11) := box36653_13_gram608_run0Rows.map Grid.ofRows
private theorem box36653_13_gram608_run0_eq : (box36653_13_gram607_left.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a3546431543153804380318082508150)) = box36653_13_gram608_run0 := by decide +kernel

private def box36653_13_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram608_run0.bind (run row36653Orientation.signs 7 0x856282416531423153a842866184))).map Grid.toRows)
private def box36653_13_gram608_run8 : Option (Grid 11) := box36653_13_gram608_run8Rows.map Grid.ofRows
private theorem box36653_13_gram608_run8_eq : (box36653_13_gram608_run0.bind (run row36653Orientation.signs 7 0x856282416531423153a842866184)) = box36653_13_gram608_run8 := by decide +kernel

private theorem box36653_13_gram608_run : box36653_13_gram607_left.bind (run row36653Orientation.signs 15 0x856282416531423153a842866184a3546431543153804380318082508150) = box36653_13_gram608_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x856282416531423153a842866184a3546431543153804380318082508150 box36653_13_gram608_run0_eq (box36653_13_gram608_run8_eq)

def box36653_13_gram608 : Tree 11 := .close 15 0x856282416531423153a842866184a3546431543153804380318082508150
private theorem box36653_13_gram608_checked : box36653_13_gram608.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram607_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram608_run (by decide +kernel)

private def box36653_13_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram607_right.bind (run row36653Orientation.signs 8 0x408660524051653164316520612053a8a3544083614360526431543165805380438031808150))).map Grid.toRows)
private def box36653_13_gram609_run0 : Option (Grid 11) := box36653_13_gram609_run0Rows.map Grid.ofRows
private theorem box36653_13_gram609_run0_eq : (box36653_13_gram607_right.bind (run row36653Orientation.signs 8 0x408660524051653164316520612053a8a3544083614360526431543165805380438031808150)) = box36653_13_gram609_run0 := by decide +kernel

private def box36653_13_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram609_run0.bind (run row36653Orientation.signs 8 0x408660524051653164316520612053a8a35440836143))).map Grid.toRows)
private def box36653_13_gram609_run8 : Option (Grid 11) := box36653_13_gram609_run8Rows.map Grid.ofRows
private theorem box36653_13_gram609_run8_eq : (box36653_13_gram609_run0.bind (run row36653Orientation.signs 8 0x408660524051653164316520612053a8a35440836143)) = box36653_13_gram609_run8 := by decide +kernel

private def box36653_13_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram609_run8.bind (run row36653Orientation.signs 3 0x408660524051))).map Grid.toRows)
private def box36653_13_gram609_run16 : Option (Grid 11) := box36653_13_gram609_run16Rows.map Grid.ofRows
private theorem box36653_13_gram609_run16_eq : (box36653_13_gram609_run8.bind (run row36653Orientation.signs 3 0x408660524051)) = box36653_13_gram609_run16 := by decide +kernel

private theorem box36653_13_gram609_run : box36653_13_gram607_right.bind (run row36653Orientation.signs 19 0x408660524051653164316520612053a8a3544083614360526431543165805380438031808150) = box36653_13_gram609_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x408660524051653164316520612053a8a3544083614360526431543165805380438031808150 box36653_13_gram609_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x408660524051653164316520612053a8a35440836143 box36653_13_gram609_run8_eq (box36653_13_gram609_run16_eq))

def box36653_13_gram609 : Tree 11 := .close 19 0x408660524051653164316520612053a8a3544083614360526431543165805380438031808150
private theorem box36653_13_gram609_checked : box36653_13_gram609.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram607_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram609_run (by decide +kernel)

def box36653_13_gram607 : Tree 11 := .split 17 0x6184643153a8a3846184648343803180815081305320612031204210321040512150 0 8 (138346814106349) box36653_13_gram608 box36653_13_gram609
private theorem box36653_13_gram607_checked : box36653_13_gram607.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram603_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram607_run box36653_13_gram607_left_eq box36653_13_gram607_right_eq box36653_13_gram608_checked box36653_13_gram609_checked

def box36653_13_gram603 : Tree 11 := .split 0 0x0 0 5 (163102426405524) box36653_13_gram604 box36653_13_gram607
private theorem box36653_13_gram603_checked : box36653_13_gram603.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram599_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram603_run box36653_13_gram603_left_eq box36653_13_gram603_right_eq box36653_13_gram604_checked box36653_13_gram607_checked

def box36653_13_gram599 : Tree 11 := .split 3 0x321040833180 5 8 (-76457783358415) box36653_13_gram600 box36653_13_gram603
private theorem box36653_13_gram599_checked : box36653_13_gram599.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram585_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram599_run box36653_13_gram599_left_eq box36653_13_gram599_right_eq box36653_13_gram600_checked box36653_13_gram603_checked

def box36653_13_gram585 : Tree 11 := .split 1 0x2150 0 8 (125969007956762) box36653_13_gram586 box36653_13_gram599
private theorem box36653_13_gram585_checked : box36653_13_gram585.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram584_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram585_run box36653_13_gram585_left_eq box36653_13_gram585_right_eq box36653_13_gram586_checked box36653_13_gram599_checked

private def box36653_13_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram584_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_13_gram610_run0 : Option (Grid 11) := box36653_13_gram610_run0Rows.map Grid.ofRows
private theorem box36653_13_gram610_run0_eq : (box36653_13_gram584_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_13_gram610_run0 := by decide +kernel

private theorem box36653_13_gram610_run : box36653_13_gram584_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_13_gram610_run0 :=
  box36653_13_gram610_run0_eq

private def box36653_13_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram610_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram610_left : Option (Grid 11) := box36653_13_gram610_leftRows.map Grid.ofRows
private theorem box36653_13_gram610_left_eq : splitChild? row36653Orientation.signs box36653_13_gram610_run0 0 0 0 8 (125969007956762) false = box36653_13_gram610_left := by decide +kernel

private def box36653_13_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram610_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram610_right : Option (Grid 11) := box36653_13_gram610_rightRows.map Grid.ofRows
private theorem box36653_13_gram610_right_eq : splitChild? row36653Orientation.signs box36653_13_gram610_run0 0 0 0 8 (125969007956762) true = box36653_13_gram610_right := by decide +kernel

private theorem box36653_13_gram611_run : box36653_13_gram610_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram610_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram610_left

private def box36653_13_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram610_left 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram611_left : Option (Grid 11) := box36653_13_gram611_leftRows.map Grid.ofRows
private theorem box36653_13_gram611_left_eq : splitChild? row36653Orientation.signs box36653_13_gram610_left 0 0 5 8 (-76457783358415) false = box36653_13_gram611_left := by decide +kernel

private def box36653_13_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram610_left 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram611_right : Option (Grid 11) := box36653_13_gram611_rightRows.map Grid.ofRows
private theorem box36653_13_gram611_right_eq : splitChild? row36653Orientation.signs box36653_13_gram610_left 0 0 5 8 (-76457783358415) true = box36653_13_gram611_right := by decide +kernel

private def box36653_13_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram611_left.bind (run row36653Orientation.signs 2 0x60526580))).map Grid.toRows)
private def box36653_13_gram612_run0 : Option (Grid 11) := box36653_13_gram612_run0Rows.map Grid.ofRows
private theorem box36653_13_gram612_run0_eq : (box36653_13_gram611_left.bind (run row36653Orientation.signs 2 0x60526580)) = box36653_13_gram612_run0 := by decide +kernel

private theorem box36653_13_gram612_run : box36653_13_gram611_left.bind (run row36653Orientation.signs 2 0x60526580) = box36653_13_gram612_run0 :=
  box36653_13_gram612_run0_eq

private def box36653_13_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram612_run0 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram612_left : Option (Grid 11) := box36653_13_gram612_leftRows.map Grid.ofRows
private theorem box36653_13_gram612_left_eq : splitChild? row36653Orientation.signs box36653_13_gram612_run0 0 0 0 5 (187858038704699) false = box36653_13_gram612_left := by decide +kernel

private def box36653_13_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram612_run0 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram612_right : Option (Grid 11) := box36653_13_gram612_rightRows.map Grid.ofRows
private theorem box36653_13_gram612_right_eq : splitChild? row36653Orientation.signs box36653_13_gram612_run0 0 0 0 5 (187858038704699) true = box36653_13_gram612_right := by decide +kernel

private def box36653_13_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram612_left.bind (run row36653Orientation.signs 8 0xa38461846483438081305320612031206052405154803260652032106052405154803180815021506520))).map Grid.toRows)
private def box36653_13_gram613_run0 : Option (Grid 11) := box36653_13_gram613_run0Rows.map Grid.ofRows
private theorem box36653_13_gram613_run0_eq : (box36653_13_gram612_left.bind (run row36653Orientation.signs 8 0xa38461846483438081305320612031206052405154803260652032106052405154803180815021506520)) = box36653_13_gram613_run0 := by decide +kernel

private def box36653_13_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram613_run0.bind (run row36653Orientation.signs 8 0xa384618464834380813053206120312060524051548032606520))).map Grid.toRows)
private def box36653_13_gram613_run8 : Option (Grid 11) := box36653_13_gram613_run8Rows.map Grid.ofRows
private theorem box36653_13_gram613_run8_eq : (box36653_13_gram613_run0.bind (run row36653Orientation.signs 8 0xa384618464834380813053206120312060524051548032606520)) = box36653_13_gram613_run8 := by decide +kernel

private def box36653_13_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram613_run8.bind (run row36653Orientation.signs 5 0xa3846184648343808130))).map Grid.toRows)
private def box36653_13_gram613_run16 : Option (Grid 11) := box36653_13_gram613_run16Rows.map Grid.ofRows
private theorem box36653_13_gram613_run16_eq : (box36653_13_gram613_run8.bind (run row36653Orientation.signs 5 0xa3846184648343808130)) = box36653_13_gram613_run16 := by decide +kernel

private theorem box36653_13_gram613_run : box36653_13_gram612_left.bind (run row36653Orientation.signs 21 0xa38461846483438081305320612031206052405154803260652032106052405154803180815021506520) = box36653_13_gram613_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa38461846483438081305320612031206052405154803260652032106052405154803180815021506520 box36653_13_gram613_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa384618464834380813053206120312060524051548032606520 box36653_13_gram613_run8_eq (box36653_13_gram613_run16_eq))

private def box36653_13_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram613_run16 0 0 0 8 (113591201807175) false).map Grid.toRows)
private def box36653_13_gram613_left : Option (Grid 11) := box36653_13_gram613_leftRows.map Grid.ofRows
private theorem box36653_13_gram613_left_eq : splitChild? row36653Orientation.signs box36653_13_gram613_run16 0 0 0 8 (113591201807175) false = box36653_13_gram613_left := by decide +kernel

private def box36653_13_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram613_run16 0 0 0 8 (113591201807175) true).map Grid.toRows)
private def box36653_13_gram613_right : Option (Grid 11) := box36653_13_gram613_rightRows.map Grid.ofRows
private theorem box36653_13_gram613_right_eq : splitChild? row36653Orientation.signs box36653_13_gram613_run16 0 0 0 8 (113591201807175) true = box36653_13_gram613_right := by decide +kernel

private def box36653_13_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram613_left.bind (run row36653Orientation.signs 8 0x5420541042104286408640636052405165316431543153a86184a35464536132543153804380318082508150))).map Grid.toRows)
private def box36653_13_gram614_run0 : Option (Grid 11) := box36653_13_gram614_run0Rows.map Grid.ofRows
private theorem box36653_13_gram614_run0_eq : (box36653_13_gram613_left.bind (run row36653Orientation.signs 8 0x5420541042104286408640636052405165316431543153a86184a35464536132543153804380318082508150)) = box36653_13_gram614_run0 := by decide +kernel

private def box36653_13_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram614_run0.bind (run row36653Orientation.signs 8 0x5420541042104286408640636052405165316431543153a86184a354))).map Grid.toRows)
private def box36653_13_gram614_run8 : Option (Grid 11) := box36653_13_gram614_run8Rows.map Grid.ofRows
private theorem box36653_13_gram614_run8_eq : (box36653_13_gram614_run0.bind (run row36653Orientation.signs 8 0x5420541042104286408640636052405165316431543153a86184a354)) = box36653_13_gram614_run8 := by decide +kernel

private def box36653_13_gram614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram614_run8.bind (run row36653Orientation.signs 6 0x542054104210428640864063))).map Grid.toRows)
private def box36653_13_gram614_run16 : Option (Grid 11) := box36653_13_gram614_run16Rows.map Grid.ofRows
private theorem box36653_13_gram614_run16_eq : (box36653_13_gram614_run8.bind (run row36653Orientation.signs 6 0x542054104210428640864063)) = box36653_13_gram614_run16 := by decide +kernel

private theorem box36653_13_gram614_run : box36653_13_gram613_left.bind (run row36653Orientation.signs 22 0x5420541042104286408640636052405165316431543153a86184a35464536132543153804380318082508150) = box36653_13_gram614_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x5420541042104286408640636052405165316431543153a86184a35464536132543153804380318082508150 box36653_13_gram614_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x5420541042104286408640636052405165316431543153a86184a354 box36653_13_gram614_run8_eq (box36653_13_gram614_run16_eq))

def box36653_13_gram614 : Tree 11 := .close 22 0x5420541042104286408640636052405165316431543153a86184a35464536132543153804380318082508150
private theorem box36653_13_gram614_checked : box36653_13_gram614.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram613_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram614_run (by decide +kernel)

private def box36653_13_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram613_right.bind (run row36653Orientation.signs 8 0x40864063605240516531643154315320321053a86184a3546431543153804380318081508130))).map Grid.toRows)
private def box36653_13_gram615_run0 : Option (Grid 11) := box36653_13_gram615_run0Rows.map Grid.ofRows
private theorem box36653_13_gram615_run0_eq : (box36653_13_gram613_right.bind (run row36653Orientation.signs 8 0x40864063605240516531643154315320321053a86184a3546431543153804380318081508130)) = box36653_13_gram615_run0 := by decide +kernel

private def box36653_13_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram615_run0.bind (run row36653Orientation.signs 8 0x40864063605240516531643154315320321053a86184))).map Grid.toRows)
private def box36653_13_gram615_run8 : Option (Grid 11) := box36653_13_gram615_run8Rows.map Grid.ofRows
private theorem box36653_13_gram615_run8_eq : (box36653_13_gram615_run0.bind (run row36653Orientation.signs 8 0x40864063605240516531643154315320321053a86184)) = box36653_13_gram615_run8 := by decide +kernel

private def box36653_13_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram615_run8.bind (run row36653Orientation.signs 3 0x408640636052))).map Grid.toRows)
private def box36653_13_gram615_run16 : Option (Grid 11) := box36653_13_gram615_run16Rows.map Grid.ofRows
private theorem box36653_13_gram615_run16_eq : (box36653_13_gram615_run8.bind (run row36653Orientation.signs 3 0x408640636052)) = box36653_13_gram615_run16 := by decide +kernel

private theorem box36653_13_gram615_run : box36653_13_gram613_right.bind (run row36653Orientation.signs 19 0x40864063605240516531643154315320321053a86184a3546431543153804380318081508130) = box36653_13_gram615_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x40864063605240516531643154315320321053a86184a3546431543153804380318081508130 box36653_13_gram615_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40864063605240516531643154315320321053a86184 box36653_13_gram615_run8_eq (box36653_13_gram615_run16_eq))

def box36653_13_gram615 : Tree 11 := .close 19 0x40864063605240516531643154315320321053a86184a3546431543153804380318081508130
private theorem box36653_13_gram615_checked : box36653_13_gram615.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram613_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram615_run (by decide +kernel)

def box36653_13_gram613 : Tree 11 := .split 21 0xa38461846483438081305320612031206052405154803260652032106052405154803180815021506520 0 8 (113591201807175) box36653_13_gram614 box36653_13_gram615
private theorem box36653_13_gram613_checked : box36653_13_gram613.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram612_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram613_run box36653_13_gram613_left_eq box36653_13_gram613_right_eq box36653_13_gram614_checked box36653_13_gram615_checked

private def box36653_13_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram612_right.bind (run row36653Orientation.signs 8 0x504140864063605264316520612065106143605243806520618464536052405154314380813065205320612031203210408560524051658054803180815021506520))).map Grid.toRows)
private def box36653_13_gram616_run0 : Option (Grid 11) := box36653_13_gram616_run0Rows.map Grid.ofRows
private theorem box36653_13_gram616_run0_eq : (box36653_13_gram612_right.bind (run row36653Orientation.signs 8 0x504140864063605264316520612065106143605243806520618464536052405154314380813065205320612031203210408560524051658054803180815021506520)) = box36653_13_gram616_run0 := by decide +kernel

private def box36653_13_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram616_run0.bind (run row36653Orientation.signs 8 0x5041408640636052643165206120651061436052438065206184645360524051543143808130652053206120312032104085))).map Grid.toRows)
private def box36653_13_gram616_run8 : Option (Grid 11) := box36653_13_gram616_run8Rows.map Grid.ofRows
private theorem box36653_13_gram616_run8_eq : (box36653_13_gram616_run0.bind (run row36653Orientation.signs 8 0x5041408640636052643165206120651061436052438065206184645360524051543143808130652053206120312032104085)) = box36653_13_gram616_run8 := by decide +kernel

private def box36653_13_gram616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram616_run8.bind (run row36653Orientation.signs 8 0x50414086406360526431652061206510614360524380652061846453605240515431))).map Grid.toRows)
private def box36653_13_gram616_run16 : Option (Grid 11) := box36653_13_gram616_run16Rows.map Grid.ofRows
private theorem box36653_13_gram616_run16_eq : (box36653_13_gram616_run8.bind (run row36653Orientation.signs 8 0x50414086406360526431652061206510614360524380652061846453605240515431)) = box36653_13_gram616_run16 := by decide +kernel

private def box36653_13_gram616_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram616_run16.bind (run row36653Orientation.signs 8 0x504140864063605264316520612065106143))).map Grid.toRows)
private def box36653_13_gram616_run24 : Option (Grid 11) := box36653_13_gram616_run24Rows.map Grid.ofRows
private theorem box36653_13_gram616_run24_eq : (box36653_13_gram616_run16.bind (run row36653Orientation.signs 8 0x504140864063605264316520612065106143)) = box36653_13_gram616_run24 := by decide +kernel

private def box36653_13_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram616_run24.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_13_gram616_run32 : Option (Grid 11) := box36653_13_gram616_run32Rows.map Grid.ofRows
private theorem box36653_13_gram616_run32_eq : (box36653_13_gram616_run24.bind (run row36653Orientation.signs 1 0x5041)) = box36653_13_gram616_run32 := by decide +kernel

private theorem box36653_13_gram616_run : box36653_13_gram612_right.bind (run row36653Orientation.signs 33 0x504140864063605264316520612065106143605243806520618464536052405154314380813065205320612031203210408560524051658054803180815021506520) = box36653_13_gram616_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x504140864063605264316520612065106143605243806520618464536052405154314380813065205320612031203210408560524051658054803180815021506520 box36653_13_gram616_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x5041408640636052643165206120651061436052438065206184645360524051543143808130652053206120312032104085 box36653_13_gram616_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x50414086406360526431652061206510614360524380652061846453605240515431 box36653_13_gram616_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x504140864063605264316520612065106143 box36653_13_gram616_run24_eq (box36653_13_gram616_run32_eq))))

def box36653_13_gram616 : Tree 11 := .close 33 0x504140864063605264316520612065106143605243806520618464536052405154314380813065205320612031203210408560524051658054803180815021506520
private theorem box36653_13_gram616_checked : box36653_13_gram616.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram612_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram616_run (by decide +kernel)

def box36653_13_gram612 : Tree 11 := .split 2 0x60526580 0 5 (187858038704699) box36653_13_gram613 box36653_13_gram616
private theorem box36653_13_gram612_checked : box36653_13_gram612.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram611_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram612_run box36653_13_gram612_left_eq box36653_13_gram612_right_eq box36653_13_gram613_checked box36653_13_gram616_checked

private theorem box36653_13_gram617_run : box36653_13_gram611_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram611_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram611_right

private def box36653_13_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram611_right 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram617_left : Option (Grid 11) := box36653_13_gram617_leftRows.map Grid.ofRows
private theorem box36653_13_gram617_left_eq : splitChild? row36653Orientation.signs box36653_13_gram611_right 0 0 0 5 (187858038704699) false = box36653_13_gram617_left := by decide +kernel

private def box36653_13_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram611_right 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram617_right : Option (Grid 11) := box36653_13_gram617_rightRows.map Grid.ofRows
private theorem box36653_13_gram617_right_eq : splitChild? row36653Orientation.signs box36653_13_gram611_right 0 0 0 5 (187858038704699) true = box36653_13_gram617_right := by decide +kernel

private def box36653_13_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram617_left.bind (run row36653Orientation.signs 5 0x53104251318081502150))).map Grid.toRows)
private def box36653_13_gram618_run0 : Option (Grid 11) := box36653_13_gram618_run0Rows.map Grid.ofRows
private theorem box36653_13_gram618_run0_eq : (box36653_13_gram617_left.bind (run row36653Orientation.signs 5 0x53104251318081502150)) = box36653_13_gram618_run0 := by decide +kernel

private theorem box36653_13_gram618_run : box36653_13_gram617_left.bind (run row36653Orientation.signs 5 0x53104251318081502150) = box36653_13_gram618_run0 :=
  box36653_13_gram618_run0_eq

private def box36653_13_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram618_run0 0 0 5 8 (-64079977208828) false).map Grid.toRows)
private def box36653_13_gram618_left : Option (Grid 11) := box36653_13_gram618_leftRows.map Grid.ofRows
private theorem box36653_13_gram618_left_eq : splitChild? row36653Orientation.signs box36653_13_gram618_run0 0 0 5 8 (-64079977208828) false = box36653_13_gram618_left := by decide +kernel

private def box36653_13_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram618_run0 0 0 5 8 (-64079977208828) true).map Grid.toRows)
private def box36653_13_gram618_right : Option (Grid 11) := box36653_13_gram618_rightRows.map Grid.ofRows
private theorem box36653_13_gram618_right_eq : splitChild? row36653Orientation.signs box36653_13_gram618_run0 0 0 5 8 (-64079977208828) true = box36653_13_gram618_right := by decide +kernel

private def box36653_13_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram618_left.bind (run row36653Orientation.signs 2 0xa3844380))).map Grid.toRows)
private def box36653_13_gram619_run0 : Option (Grid 11) := box36653_13_gram619_run0Rows.map Grid.ofRows
private theorem box36653_13_gram619_run0_eq : (box36653_13_gram618_left.bind (run row36653Orientation.signs 2 0xa3844380)) = box36653_13_gram619_run0 := by decide +kernel

private theorem box36653_13_gram619_run : box36653_13_gram618_left.bind (run row36653Orientation.signs 2 0xa3844380) = box36653_13_gram619_run0 :=
  box36653_13_gram619_run0_eq

private def box36653_13_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram619_run0 0 0 0 8 (113591201807175) false).map Grid.toRows)
private def box36653_13_gram619_left : Option (Grid 11) := box36653_13_gram619_leftRows.map Grid.ofRows
private theorem box36653_13_gram619_left_eq : splitChild? row36653Orientation.signs box36653_13_gram619_run0 0 0 0 8 (113591201807175) false = box36653_13_gram619_left := by decide +kernel

private def box36653_13_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram619_run0 0 0 0 8 (113591201807175) true).map Grid.toRows)
private def box36653_13_gram619_right : Option (Grid 11) := box36653_13_gram619_rightRows.map Grid.ofRows
private theorem box36653_13_gram619_right_eq : splitChild? row36653Orientation.signs box36653_13_gram619_run0 0 0 0 8 (113591201807175) true = box36653_13_gram619_right := by decide +kernel

private def box36653_13_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram619_left.bind (run row36653Orientation.signs 8 0x53414321542053a84286a3546453658240815431423153804380318082508150))).map Grid.toRows)
private def box36653_13_gram620_run0 : Option (Grid 11) := box36653_13_gram620_run0Rows.map Grid.ofRows
private theorem box36653_13_gram620_run0_eq : (box36653_13_gram619_left.bind (run row36653Orientation.signs 8 0x53414321542053a84286a3546453658240815431423153804380318082508150)) = box36653_13_gram620_run0 := by decide +kernel

private def box36653_13_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram620_run0.bind (run row36653Orientation.signs 8 0x53414321542053a84286a35464536582))).map Grid.toRows)
private def box36653_13_gram620_run8 : Option (Grid 11) := box36653_13_gram620_run8Rows.map Grid.ofRows
private theorem box36653_13_gram620_run8_eq : (box36653_13_gram620_run0.bind (run row36653Orientation.signs 8 0x53414321542053a84286a35464536582)) = box36653_13_gram620_run8 := by decide +kernel

private theorem box36653_13_gram620_run : box36653_13_gram619_left.bind (run row36653Orientation.signs 16 0x53414321542053a84286a3546453658240815431423153804380318082508150) = box36653_13_gram620_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x53414321542053a84286a3546453658240815431423153804380318082508150 box36653_13_gram620_run0_eq (box36653_13_gram620_run8_eq)

def box36653_13_gram620 : Tree 11 := .close 16 0x53414321542053a84286a3546453658240815431423153804380318082508150
private theorem box36653_13_gram620_checked : box36653_13_gram620.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram619_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram620_run (by decide +kernel)

private def box36653_13_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram619_right.bind (run row36653Orientation.signs 8 0x803282413241423143214380326042864085645365824051543153804380318082508150))).map Grid.toRows)
private def box36653_13_gram621_run0 : Option (Grid 11) := box36653_13_gram621_run0Rows.map Grid.ofRows
private theorem box36653_13_gram621_run0_eq : (box36653_13_gram619_right.bind (run row36653Orientation.signs 8 0x803282413241423143214380326042864085645365824051543153804380318082508150)) = box36653_13_gram621_run0 := by decide +kernel

private def box36653_13_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram621_run0.bind (run row36653Orientation.signs 8 0x8032824132414231432143803260428640856453))).map Grid.toRows)
private def box36653_13_gram621_run8 : Option (Grid 11) := box36653_13_gram621_run8Rows.map Grid.ofRows
private theorem box36653_13_gram621_run8_eq : (box36653_13_gram621_run0.bind (run row36653Orientation.signs 8 0x8032824132414231432143803260428640856453)) = box36653_13_gram621_run8 := by decide +kernel

private def box36653_13_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram621_run8.bind (run row36653Orientation.signs 2 0x80328241))).map Grid.toRows)
private def box36653_13_gram621_run16 : Option (Grid 11) := box36653_13_gram621_run16Rows.map Grid.ofRows
private theorem box36653_13_gram621_run16_eq : (box36653_13_gram621_run8.bind (run row36653Orientation.signs 2 0x80328241)) = box36653_13_gram621_run16 := by decide +kernel

private theorem box36653_13_gram621_run : box36653_13_gram619_right.bind (run row36653Orientation.signs 18 0x803282413241423143214380326042864085645365824051543153804380318082508150) = box36653_13_gram621_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x803282413241423143214380326042864085645365824051543153804380318082508150 box36653_13_gram621_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8032824132414231432143803260428640856453 box36653_13_gram621_run8_eq (box36653_13_gram621_run16_eq))

def box36653_13_gram621 : Tree 11 := .close 18 0x803282413241423143214380326042864085645365824051543153804380318082508150
private theorem box36653_13_gram621_checked : box36653_13_gram621.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram619_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram621_run (by decide +kernel)

def box36653_13_gram619 : Tree 11 := .split 2 0xa3844380 0 8 (113591201807175) box36653_13_gram620 box36653_13_gram621
private theorem box36653_13_gram619_checked : box36653_13_gram619.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram618_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram619_run box36653_13_gram619_left_eq box36653_13_gram619_right_eq box36653_13_gram620_checked box36653_13_gram621_checked

private theorem box36653_13_gram622_run : box36653_13_gram618_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram618_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram618_right

private def box36653_13_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram618_right 0 0 0 8 (113591201807175) false).map Grid.toRows)
private def box36653_13_gram622_left : Option (Grid 11) := box36653_13_gram622_leftRows.map Grid.ofRows
private theorem box36653_13_gram622_left_eq : splitChild? row36653Orientation.signs box36653_13_gram618_right 0 0 0 8 (113591201807175) false = box36653_13_gram622_left := by decide +kernel

private def box36653_13_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram618_right 0 0 0 8 (113591201807175) true).map Grid.toRows)
private def box36653_13_gram622_right : Option (Grid 11) := box36653_13_gram622_rightRows.map Grid.ofRows
private theorem box36653_13_gram622_right_eq : splitChild? row36653Orientation.signs box36653_13_gram618_right 0 0 0 8 (113591201807175) true = box36653_13_gram622_right := by decide +kernel

private def box36653_13_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram622_left.bind (run row36653Orientation.signs 8 0x432143803240428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_13_gram623_run0 : Option (Grid 11) := box36653_13_gram623_run0Rows.map Grid.ofRows
private theorem box36653_13_gram623_run0_eq : (box36653_13_gram622_left.bind (run row36653Orientation.signs 8 0x432143803240428664536582408153804380318082508150)) = box36653_13_gram623_run0 := by decide +kernel

private def box36653_13_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram623_run0.bind (run row36653Orientation.signs 4 0x4321438032404286))).map Grid.toRows)
private def box36653_13_gram623_run8 : Option (Grid 11) := box36653_13_gram623_run8Rows.map Grid.ofRows
private theorem box36653_13_gram623_run8_eq : (box36653_13_gram623_run0.bind (run row36653Orientation.signs 4 0x4321438032404286)) = box36653_13_gram623_run8 := by decide +kernel

private theorem box36653_13_gram623_run : box36653_13_gram622_left.bind (run row36653Orientation.signs 12 0x432143803240428664536582408153804380318082508150) = box36653_13_gram623_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x432143803240428664536582408153804380318082508150 box36653_13_gram623_run0_eq (box36653_13_gram623_run8_eq)

def box36653_13_gram623 : Tree 11 := .close 12 0x432143803240428664536582408153804380318082508150
private theorem box36653_13_gram623_checked : box36653_13_gram623.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram622_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram623_run (by decide +kernel)

private def box36653_13_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram622_right.bind (run row36653Orientation.signs 8 0x32414321324042864385645365824081543153804380318082508150))).map Grid.toRows)
private def box36653_13_gram624_run0 : Option (Grid 11) := box36653_13_gram624_run0Rows.map Grid.ofRows
private theorem box36653_13_gram624_run0_eq : (box36653_13_gram622_right.bind (run row36653Orientation.signs 8 0x32414321324042864385645365824081543153804380318082508150)) = box36653_13_gram624_run0 := by decide +kernel

private def box36653_13_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram624_run0.bind (run row36653Orientation.signs 6 0x324143213240428643856453))).map Grid.toRows)
private def box36653_13_gram624_run8 : Option (Grid 11) := box36653_13_gram624_run8Rows.map Grid.ofRows
private theorem box36653_13_gram624_run8_eq : (box36653_13_gram624_run0.bind (run row36653Orientation.signs 6 0x324143213240428643856453)) = box36653_13_gram624_run8 := by decide +kernel

private theorem box36653_13_gram624_run : box36653_13_gram622_right.bind (run row36653Orientation.signs 14 0x32414321324042864385645365824081543153804380318082508150) = box36653_13_gram624_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32414321324042864385645365824081543153804380318082508150 box36653_13_gram624_run0_eq (box36653_13_gram624_run8_eq)

def box36653_13_gram624 : Tree 11 := .close 14 0x32414321324042864385645365824081543153804380318082508150
private theorem box36653_13_gram624_checked : box36653_13_gram624.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram622_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram624_run (by decide +kernel)

def box36653_13_gram622 : Tree 11 := .split 0 0x0 0 8 (113591201807175) box36653_13_gram623 box36653_13_gram624
private theorem box36653_13_gram622_checked : box36653_13_gram622.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram618_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram622_run box36653_13_gram622_left_eq box36653_13_gram622_right_eq box36653_13_gram623_checked box36653_13_gram624_checked

def box36653_13_gram618 : Tree 11 := .split 5 0x53104251318081502150 5 8 (-64079977208828) box36653_13_gram619 box36653_13_gram622
private theorem box36653_13_gram618_checked : box36653_13_gram618.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram617_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram618_run box36653_13_gram618_left_eq box36653_13_gram618_right_eq box36653_13_gram619_checked box36653_13_gram622_checked

private def box36653_13_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram617_right.bind (run row36653Orientation.signs 5 0x53203210425131802150))).map Grid.toRows)
private def box36653_13_gram625_run0 : Option (Grid 11) := box36653_13_gram625_run0Rows.map Grid.ofRows
private theorem box36653_13_gram625_run0_eq : (box36653_13_gram617_right.bind (run row36653Orientation.signs 5 0x53203210425131802150)) = box36653_13_gram625_run0 := by decide +kernel

private theorem box36653_13_gram625_run : box36653_13_gram617_right.bind (run row36653Orientation.signs 5 0x53203210425131802150) = box36653_13_gram625_run0 :=
  box36653_13_gram625_run0_eq

private def box36653_13_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram625_run0 0 0 5 8 (-64079977208828) false).map Grid.toRows)
private def box36653_13_gram625_left : Option (Grid 11) := box36653_13_gram625_leftRows.map Grid.ofRows
private theorem box36653_13_gram625_left_eq : splitChild? row36653Orientation.signs box36653_13_gram625_run0 0 0 5 8 (-64079977208828) false = box36653_13_gram625_left := by decide +kernel

private def box36653_13_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram625_run0 0 0 5 8 (-64079977208828) true).map Grid.toRows)
private def box36653_13_gram625_right : Option (Grid 11) := box36653_13_gram625_rightRows.map Grid.ofRows
private theorem box36653_13_gram625_right_eq : splitChild? row36653Orientation.signs box36653_13_gram625_run0 0 0 5 8 (-64079977208828) true = box36653_13_gram625_right := by decide +kernel

private def box36653_13_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram625_left.bind (run row36653Orientation.signs 8 0x605265205320321040856052658031808150))).map Grid.toRows)
private def box36653_13_gram626_run0 : Option (Grid 11) := box36653_13_gram626_run0Rows.map Grid.ofRows
private theorem box36653_13_gram626_run0_eq : (box36653_13_gram625_left.bind (run row36653Orientation.signs 8 0x605265205320321040856052658031808150)) = box36653_13_gram626_run0 := by decide +kernel

private def box36653_13_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram626_run0.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_13_gram626_run8 : Option (Grid 11) := box36653_13_gram626_run8Rows.map Grid.ofRows
private theorem box36653_13_gram626_run8_eq : (box36653_13_gram626_run0.bind (run row36653Orientation.signs 1 0x6052)) = box36653_13_gram626_run8 := by decide +kernel

private theorem box36653_13_gram626_run : box36653_13_gram625_left.bind (run row36653Orientation.signs 9 0x605265205320321040856052658031808150) = box36653_13_gram626_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x605265205320321040856052658031808150 box36653_13_gram626_run0_eq (box36653_13_gram626_run8_eq)

private def box36653_13_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram626_run8 0 0 0 8 (113591201807175) false).map Grid.toRows)
private def box36653_13_gram626_left : Option (Grid 11) := box36653_13_gram626_leftRows.map Grid.ofRows
private theorem box36653_13_gram626_left_eq : splitChild? row36653Orientation.signs box36653_13_gram626_run8 0 0 0 8 (113591201807175) false = box36653_13_gram626_left := by decide +kernel

private def box36653_13_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram626_run8 0 0 0 8 (113591201807175) true).map Grid.toRows)
private def box36653_13_gram626_right : Option (Grid 11) := box36653_13_gram626_rightRows.map Grid.ofRows
private theorem box36653_13_gram626_right_eq : splitChild? row36653Orientation.signs box36653_13_gram626_run8 0 0 0 8 (113591201807175) true = box36653_13_gram626_right := by decide +kernel

private def box36653_13_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram626_left.bind (run row36653Orientation.signs 8 0x8032824132414231432143804286645340515431538043803180825081506520))).map Grid.toRows)
private def box36653_13_gram627_run0 : Option (Grid 11) := box36653_13_gram627_run0Rows.map Grid.ofRows
private theorem box36653_13_gram627_run0_eq : (box36653_13_gram626_left.bind (run row36653Orientation.signs 8 0x8032824132414231432143804286645340515431538043803180825081506520)) = box36653_13_gram627_run0 := by decide +kernel

private def box36653_13_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram627_run0.bind (run row36653Orientation.signs 8 0x80328241324142314321438042866453))).map Grid.toRows)
private def box36653_13_gram627_run8 : Option (Grid 11) := box36653_13_gram627_run8Rows.map Grid.ofRows
private theorem box36653_13_gram627_run8_eq : (box36653_13_gram627_run0.bind (run row36653Orientation.signs 8 0x80328241324142314321438042866453)) = box36653_13_gram627_run8 := by decide +kernel

private theorem box36653_13_gram627_run : box36653_13_gram626_left.bind (run row36653Orientation.signs 16 0x8032824132414231432143804286645340515431538043803180825081506520) = box36653_13_gram627_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8032824132414231432143804286645340515431538043803180825081506520 box36653_13_gram627_run0_eq (box36653_13_gram627_run8_eq)

def box36653_13_gram627 : Tree 11 := .close 16 0x8032824132414231432143804286645340515431538043803180825081506520
private theorem box36653_13_gram627_checked : box36653_13_gram627.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram626_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram627_run (by decide +kernel)

private def box36653_13_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram626_right.bind (run row36653Orientation.signs 8 0x50626531612053a86184a354645360525431658053804380318081506520))).map Grid.toRows)
private def box36653_13_gram628_run0 : Option (Grid 11) := box36653_13_gram628_run0Rows.map Grid.ofRows
private theorem box36653_13_gram628_run0_eq : (box36653_13_gram626_right.bind (run row36653Orientation.signs 8 0x50626531612053a86184a354645360525431658053804380318081506520)) = box36653_13_gram628_run0 := by decide +kernel

private def box36653_13_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram628_run0.bind (run row36653Orientation.signs 7 0x50626531612053a86184a3546453))).map Grid.toRows)
private def box36653_13_gram628_run8 : Option (Grid 11) := box36653_13_gram628_run8Rows.map Grid.ofRows
private theorem box36653_13_gram628_run8_eq : (box36653_13_gram628_run0.bind (run row36653Orientation.signs 7 0x50626531612053a86184a3546453)) = box36653_13_gram628_run8 := by decide +kernel

private theorem box36653_13_gram628_run : box36653_13_gram626_right.bind (run row36653Orientation.signs 15 0x50626531612053a86184a354645360525431658053804380318081506520) = box36653_13_gram628_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x50626531612053a86184a354645360525431658053804380318081506520 box36653_13_gram628_run0_eq (box36653_13_gram628_run8_eq)

def box36653_13_gram628 : Tree 11 := .close 15 0x50626531612053a86184a354645360525431658053804380318081506520
private theorem box36653_13_gram628_checked : box36653_13_gram628.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram626_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram628_run (by decide +kernel)

def box36653_13_gram626 : Tree 11 := .split 9 0x605265205320321040856052658031808150 0 8 (113591201807175) box36653_13_gram627 box36653_13_gram628
private theorem box36653_13_gram626_checked : box36653_13_gram626.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram625_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram626_run box36653_13_gram626_left_eq box36653_13_gram626_right_eq box36653_13_gram627_checked box36653_13_gram628_checked

private theorem box36653_13_gram629_run : box36653_13_gram625_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram625_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram625_right

private def box36653_13_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram625_right 0 0 0 8 (113591201807175) false).map Grid.toRows)
private def box36653_13_gram629_left : Option (Grid 11) := box36653_13_gram629_leftRows.map Grid.ofRows
private theorem box36653_13_gram629_left_eq : splitChild? row36653Orientation.signs box36653_13_gram625_right 0 0 0 8 (113591201807175) false = box36653_13_gram629_left := by decide +kernel

private def box36653_13_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram625_right 0 0 0 8 (113591201807175) true).map Grid.toRows)
private def box36653_13_gram629_right : Option (Grid 11) := box36653_13_gram629_rightRows.map Grid.ofRows
private theorem box36653_13_gram629_right_eq : splitChild? row36653Orientation.signs box36653_13_gram625_right 0 0 0 8 (113591201807175) true = box36653_13_gram629_right := by decide +kernel

private def box36653_13_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram629_left.bind (run row36653Orientation.signs 8 0x4032405132414321542042866453658240815431423153804380318082508150))).map Grid.toRows)
private def box36653_13_gram630_run0 : Option (Grid 11) := box36653_13_gram630_run0Rows.map Grid.ofRows
private theorem box36653_13_gram630_run0_eq : (box36653_13_gram629_left.bind (run row36653Orientation.signs 8 0x4032405132414321542042866453658240815431423153804380318082508150)) = box36653_13_gram630_run0 := by decide +kernel

private def box36653_13_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram630_run0.bind (run row36653Orientation.signs 8 0x40324051324143215420428664536582))).map Grid.toRows)
private def box36653_13_gram630_run8 : Option (Grid 11) := box36653_13_gram630_run8Rows.map Grid.ofRows
private theorem box36653_13_gram630_run8_eq : (box36653_13_gram630_run0.bind (run row36653Orientation.signs 8 0x40324051324143215420428664536582)) = box36653_13_gram630_run8 := by decide +kernel

private theorem box36653_13_gram630_run : box36653_13_gram629_left.bind (run row36653Orientation.signs 16 0x4032405132414321542042866453658240815431423153804380318082508150) = box36653_13_gram630_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4032405132414321542042866453658240815431423153804380318082508150 box36653_13_gram630_run0_eq (box36653_13_gram630_run8_eq)

def box36653_13_gram630 : Tree 11 := .close 16 0x4032405132414321542042866453658240815431423153804380318082508150
private theorem box36653_13_gram630_checked : box36653_13_gram630.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram629_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram630_run (by decide +kernel)

private def box36653_13_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram629_right.bind (run row36653Orientation.signs 8 0x803282413241423143214286438564536582543153804380318082508150))).map Grid.toRows)
private def box36653_13_gram631_run0 : Option (Grid 11) := box36653_13_gram631_run0Rows.map Grid.ofRows
private theorem box36653_13_gram631_run0_eq : (box36653_13_gram629_right.bind (run row36653Orientation.signs 8 0x803282413241423143214286438564536582543153804380318082508150)) = box36653_13_gram631_run0 := by decide +kernel

private def box36653_13_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram631_run0.bind (run row36653Orientation.signs 7 0x8032824132414231432142864385))).map Grid.toRows)
private def box36653_13_gram631_run8 : Option (Grid 11) := box36653_13_gram631_run8Rows.map Grid.ofRows
private theorem box36653_13_gram631_run8_eq : (box36653_13_gram631_run0.bind (run row36653Orientation.signs 7 0x8032824132414231432142864385)) = box36653_13_gram631_run8 := by decide +kernel

private theorem box36653_13_gram631_run : box36653_13_gram629_right.bind (run row36653Orientation.signs 15 0x803282413241423143214286438564536582543153804380318082508150) = box36653_13_gram631_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x803282413241423143214286438564536582543153804380318082508150 box36653_13_gram631_run0_eq (box36653_13_gram631_run8_eq)

def box36653_13_gram631 : Tree 11 := .close 15 0x803282413241423143214286438564536582543153804380318082508150
private theorem box36653_13_gram631_checked : box36653_13_gram631.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram629_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram631_run (by decide +kernel)

def box36653_13_gram629 : Tree 11 := .split 0 0x0 0 8 (113591201807175) box36653_13_gram630 box36653_13_gram631
private theorem box36653_13_gram629_checked : box36653_13_gram629.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram625_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram629_run box36653_13_gram629_left_eq box36653_13_gram629_right_eq box36653_13_gram630_checked box36653_13_gram631_checked

def box36653_13_gram625 : Tree 11 := .split 5 0x53203210425131802150 5 8 (-64079977208828) box36653_13_gram626 box36653_13_gram629
private theorem box36653_13_gram625_checked : box36653_13_gram625.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram617_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram625_run box36653_13_gram625_left_eq box36653_13_gram625_right_eq box36653_13_gram626_checked box36653_13_gram629_checked

def box36653_13_gram617 : Tree 11 := .split 0 0x0 0 5 (187858038704699) box36653_13_gram618 box36653_13_gram625
private theorem box36653_13_gram617_checked : box36653_13_gram617.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram611_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram617_run box36653_13_gram617_left_eq box36653_13_gram617_right_eq box36653_13_gram618_checked box36653_13_gram625_checked

def box36653_13_gram611 : Tree 11 := .split 0 0x0 5 8 (-76457783358415) box36653_13_gram612 box36653_13_gram617
private theorem box36653_13_gram611_checked : box36653_13_gram611.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram610_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram611_run box36653_13_gram611_left_eq box36653_13_gram611_right_eq box36653_13_gram612_checked box36653_13_gram617_checked

private def box36653_13_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram610_right.bind (run row36653Orientation.signs 8 0x6052813065203120605232606520a3846483605243803210408365803180))).map Grid.toRows)
private def box36653_13_gram632_run0 : Option (Grid 11) := box36653_13_gram632_run0Rows.map Grid.ofRows
private theorem box36653_13_gram632_run0_eq : (box36653_13_gram610_right.bind (run row36653Orientation.signs 8 0x6052813065203120605232606520a3846483605243803210408365803180)) = box36653_13_gram632_run0 := by decide +kernel

private def box36653_13_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram632_run0.bind (run row36653Orientation.signs 7 0x6052813065203120605232606520))).map Grid.toRows)
private def box36653_13_gram632_run8 : Option (Grid 11) := box36653_13_gram632_run8Rows.map Grid.ofRows
private theorem box36653_13_gram632_run8_eq : (box36653_13_gram632_run0.bind (run row36653Orientation.signs 7 0x6052813065203120605232606520)) = box36653_13_gram632_run8 := by decide +kernel

private theorem box36653_13_gram632_run : box36653_13_gram610_right.bind (run row36653Orientation.signs 15 0x6052813065203120605232606520a3846483605243803210408365803180) = box36653_13_gram632_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x6052813065203120605232606520a3846483605243803210408365803180 box36653_13_gram632_run0_eq (box36653_13_gram632_run8_eq)

private def box36653_13_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram632_run8 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram632_left : Option (Grid 11) := box36653_13_gram632_leftRows.map Grid.ofRows
private theorem box36653_13_gram632_left_eq : splitChild? row36653Orientation.signs box36653_13_gram632_run8 0 0 5 8 (-76457783358415) false = box36653_13_gram632_left := by decide +kernel

private def box36653_13_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram632_run8 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram632_right : Option (Grid 11) := box36653_13_gram632_rightRows.map Grid.ofRows
private theorem box36653_13_gram632_right_eq : splitChild? row36653Orientation.signs box36653_13_gram632_run8 0 0 5 8 (-76457783358415) true = box36653_13_gram632_right := by decide +kernel

private def box36653_13_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram632_left.bind (run row36653Orientation.signs 8 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a643614360524051643143805360652053206120541053a8408561846052405165805480318081506520))).map Grid.toRows)
private def box36653_13_gram633_run0 : Option (Grid 11) := box36653_13_gram633_run0Rows.map Grid.ofRows
private theorem box36653_13_gram633_run0_eq : (box36653_13_gram632_left.bind (run row36653Orientation.signs 8 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a643614360524051643143805360652053206120541053a8408561846052405165805480318081506520)) = box36653_13_gram633_run0 := by decide +kernel

private def box36653_13_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram633_run0.bind (run row36653Orientation.signs 8 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a643614360524051643143805360652053206120541053a84085))).map Grid.toRows)
private def box36653_13_gram633_run8 : Option (Grid 11) := box36653_13_gram633_run8Rows.map Grid.ofRows
private theorem box36653_13_gram633_run8_eq : (box36653_13_gram633_run0.bind (run row36653Orientation.signs 8 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a643614360524051643143805360652053206120541053a84085)) = box36653_13_gram633_run8 := by decide +kernel

private def box36653_13_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram633_run8.bind (run row36653Orientation.signs 8 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a6436143605240516431))).map Grid.toRows)
private def box36653_13_gram633_run16 : Option (Grid 11) := box36653_13_gram633_run16Rows.map Grid.ofRows
private theorem box36653_13_gram633_run16_eq : (box36653_13_gram633_run8.bind (run row36653Orientation.signs 8 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a6436143605240516431)) = box36653_13_gram633_run16 := by decide +kernel

private def box36653_13_gram633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram633_run16.bind (run row36653Orientation.signs 8 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685))).map Grid.toRows)
private def box36653_13_gram633_run24 : Option (Grid 11) := box36653_13_gram633_run24Rows.map Grid.ofRows
private theorem box36653_13_gram633_run24_eq : (box36653_13_gram633_run16.bind (run row36653Orientation.signs 8 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685)) = box36653_13_gram633_run24 := by decide +kernel

private def box36653_13_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram633_run24.bind (run row36653Orientation.signs 8 0xa0646054a083546340636453506260524051653154314380))).map Grid.toRows)
private def box36653_13_gram633_run32 : Option (Grid 11) := box36653_13_gram633_run32Rows.map Grid.ofRows
private theorem box36653_13_gram633_run32_eq : (box36653_13_gram633_run24.bind (run row36653Orientation.signs 8 0xa0646054a083546340636453506260524051653154314380)) = box36653_13_gram633_run32 := by decide +kernel

private def box36653_13_gram633_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram633_run32.bind (run row36653Orientation.signs 4 0xa0646054a0835463))).map Grid.toRows)
private def box36653_13_gram633_run40 : Option (Grid 11) := box36653_13_gram633_run40Rows.map Grid.ofRows
private theorem box36653_13_gram633_run40_eq : (box36653_13_gram633_run32.bind (run row36653Orientation.signs 4 0xa0646054a0835463)) = box36653_13_gram633_run40 := by decide +kernel

private theorem box36653_13_gram633_run : box36653_13_gram632_left.bind (run row36653Orientation.signs 44 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a643614360524051643143805360652053206120541053a8408561846052405165805480318081506520) = box36653_13_gram633_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a643614360524051643143805360652053206120541053a8408561846052405165805480318081506520 box36653_13_gram633_run0_eq (run_from_eq row36653Orientation.signs 8 28 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a643614360524051643143805360652053206120541053a84085 box36653_13_gram633_run8_eq (run_from_eq row36653Orientation.signs 8 20 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a6436143605240516431 box36653_13_gram633_run16_eq (run_from_eq row36653Orientation.signs 8 12 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685 box36653_13_gram633_run24_eq (run_from_eq row36653Orientation.signs 8 4 0xa0646054a083546340636453506260524051653154314380 box36653_13_gram633_run32_eq (box36653_13_gram633_run40_eq)))))

def box36653_13_gram633 : Tree 11 := .close 44 0xa0646054a083546340636453506260524051653154314380a360536031606520651053a8a086a685a354a0834063a643614360524051643143805360652053206120541053a8408561846052405165805480318081506520
private theorem box36653_13_gram633_checked : box36653_13_gram633.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram632_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram633_run (by decide +kernel)

private def box36653_13_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram632_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram634_run0 : Option (Grid 11) := box36653_13_gram634_run0Rows.map Grid.ofRows
private theorem box36653_13_gram634_run0_eq : (box36653_13_gram632_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram634_run0 := by decide +kernel

private theorem box36653_13_gram634_run : box36653_13_gram632_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_13_gram634_run0 :=
  box36653_13_gram634_run0_eq

private def box36653_13_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram634_run0 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram634_left : Option (Grid 11) := box36653_13_gram634_leftRows.map Grid.ofRows
private theorem box36653_13_gram634_left_eq : splitChild? row36653Orientation.signs box36653_13_gram634_run0 0 0 0 5 (187858038704699) false = box36653_13_gram634_left := by decide +kernel

private def box36653_13_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram634_run0 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram634_right : Option (Grid 11) := box36653_13_gram634_rightRows.map Grid.ofRows
private theorem box36653_13_gram634_right_eq : splitChild? row36653Orientation.signs box36653_13_gram634_run0 0 0 0 5 (187858038704699) true = box36653_13_gram634_right := by decide +kernel

private def box36653_13_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram634_left.bind (run row36653Orientation.signs 8 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a38461433261438061844051643154318130532061203120618460523180815021506520))).map Grid.toRows)
private def box36653_13_gram635_run0 : Option (Grid 11) := box36653_13_gram635_run0Rows.map Grid.ofRows
private theorem box36653_13_gram635_run0_eq : (box36653_13_gram634_left.bind (run row36653Orientation.signs 8 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a38461433261438061844051643154318130532061203120618460523180815021506520)) = box36653_13_gram635_run0 := by decide +kernel

private def box36653_13_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram635_run0.bind (run row36653Orientation.signs 8 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a384614332614380618440516431543181305320))).map Grid.toRows)
private def box36653_13_gram635_run8 : Option (Grid 11) := box36653_13_gram635_run8Rows.map Grid.ofRows
private theorem box36653_13_gram635_run8_eq : (box36653_13_gram635_run0.bind (run row36653Orientation.signs 8 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a384614332614380618440516431543181305320)) = box36653_13_gram635_run8 := by decide +kernel

private def box36653_13_gram635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram635_run8.bind (run row36653Orientation.signs 8 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a3846143))).map Grid.toRows)
private def box36653_13_gram635_run16 : Option (Grid 11) := box36653_13_gram635_run16Rows.map Grid.ofRows
private theorem box36653_13_gram635_run16_eq : (box36653_13_gram635_run8.bind (run row36653Orientation.signs 8 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a3846143)) = box36653_13_gram635_run16 := by decide +kernel

private def box36653_13_gram635_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram635_run16.bind (run row36653Orientation.signs 8 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8))).map Grid.toRows)
private def box36653_13_gram635_run24 : Option (Grid 11) := box36653_13_gram635_run24Rows.map Grid.ofRows
private theorem box36653_13_gram635_run24_eq : (box36653_13_gram635_run16.bind (run row36653Orientation.signs 8 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8)) = box36653_13_gram635_run24 := by decide +kernel

private def box36653_13_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram635_run24.bind (run row36653Orientation.signs 8 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354))).map Grid.toRows)
private def box36653_13_gram635_run32 : Option (Grid 11) := box36653_13_gram635_run32Rows.map Grid.ofRows
private theorem box36653_13_gram635_run32_eq : (box36653_13_gram635_run24.bind (run row36653Orientation.signs 8 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354)) = box36653_13_gram635_run32 := by decide +kernel

private def box36653_13_gram635_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram635_run32.bind (run row36653Orientation.signs 8 0x5410548640866485658454634063645360524051543131606520))).map Grid.toRows)
private def box36653_13_gram635_run40 : Option (Grid 11) := box36653_13_gram635_run40Rows.map Grid.ofRows
private theorem box36653_13_gram635_run40_eq : (box36653_13_gram635_run32.bind (run row36653Orientation.signs 8 0x5410548640866485658454634063645360524051543131606520)) = box36653_13_gram635_run40 := by decide +kernel

private def box36653_13_gram635_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram635_run40.bind (run row36653Orientation.signs 5 0x54105486408664856584))).map Grid.toRows)
private def box36653_13_gram635_run48 : Option (Grid 11) := box36653_13_gram635_run48Rows.map Grid.ofRows
private theorem box36653_13_gram635_run48_eq : (box36653_13_gram635_run40.bind (run row36653Orientation.signs 5 0x54105486408664856584)) = box36653_13_gram635_run48 := by decide +kernel

private theorem box36653_13_gram635_run : box36653_13_gram634_left.bind (run row36653Orientation.signs 53 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a38461433261438061844051643154318130532061203120618460523180815021506520) = box36653_13_gram635_run48 :=
  run_from_eq row36653Orientation.signs 8 45 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a38461433261438061844051643154318130532061203120618460523180815021506520 box36653_13_gram635_run0_eq (run_from_eq row36653Orientation.signs 8 37 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a384614332614380618440516431543181305320 box36653_13_gram635_run8_eq (run_from_eq row36653Orientation.signs 8 29 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a3846143 box36653_13_gram635_run16_eq (run_from_eq row36653Orientation.signs 8 21 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8 box36653_13_gram635_run24_eq (run_from_eq row36653Orientation.signs 8 13 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354 box36653_13_gram635_run32_eq (run_from_eq row36653Orientation.signs 8 5 0x5410548640866485658454634063645360524051543131606520 box36653_13_gram635_run40_eq (box36653_13_gram635_run48_eq))))))

def box36653_13_gram635 : Tree 11 := .close 53 0x541054864086648565845463406364536052405154313160652065106143605265314380652053a8a354614360524051653154314380532053a8a354326140515431532053a8a38461433261438061844051643154318130532061203120618460523180815021506520
private theorem box36653_13_gram635_checked : box36653_13_gram635.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram634_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram635_run (by decide +kernel)

private def box36653_13_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram634_right.bind (run row36653Orientation.signs 8 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a3546052405164315431438081306520532061203120321040856184605240515431658031808150215065205320))).map Grid.toRows)
private def box36653_13_gram636_run0 : Option (Grid 11) := box36653_13_gram636_run0Rows.map Grid.ofRows
private theorem box36653_13_gram636_run0_eq : (box36653_13_gram634_right.bind (run row36653Orientation.signs 8 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a3546052405164315431438081306520532061203120321040856184605240515431658031808150215065205320)) = box36653_13_gram636_run0 := by decide +kernel

private def box36653_13_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram636_run0.bind (run row36653Orientation.signs 8 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a35460524051643154314380813065205320612031203210408561846052))).map Grid.toRows)
private def box36653_13_gram636_run8 : Option (Grid 11) := box36653_13_gram636_run8Rows.map Grid.ofRows
private theorem box36653_13_gram636_run8_eq : (box36653_13_gram636_run0.bind (run row36653Orientation.signs 8 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a35460524051643154314380813065205320612031203210408561846052)) = box36653_13_gram636_run8 := by decide +kernel

private def box36653_13_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram636_run8.bind (run row36653Orientation.signs 8 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a354605240516431543143808130))).map Grid.toRows)
private def box36653_13_gram636_run16 : Option (Grid 11) := box36653_13_gram636_run16Rows.map Grid.ofRows
private theorem box36653_13_gram636_run16_eq : (box36653_13_gram636_run8.bind (run row36653Orientation.signs 8 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a354605240516431543143808130)) = box36653_13_gram636_run16 := by decide +kernel

private def box36653_13_gram636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram636_run16.bind (run row36653Orientation.signs 8 0x10a5a064a0546052405164315431438031606520651053a85486a68564856584))).map Grid.toRows)
private def box36653_13_gram636_run24 : Option (Grid 11) := box36653_13_gram636_run24Rows.map Grid.ofRows
private theorem box36653_13_gram636_run24_eq : (box36653_13_gram636_run16.bind (run row36653Orientation.signs 8 0x10a5a064a0546052405164315431438031606520651053a85486a68564856584)) = box36653_13_gram636_run24 := by decide +kernel

private def box36653_13_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram636_run24.bind (run row36653Orientation.signs 8 0x10a5a064a05460524051643154314380))).map Grid.toRows)
private def box36653_13_gram636_run32 : Option (Grid 11) := box36653_13_gram636_run32Rows.map Grid.ofRows
private theorem box36653_13_gram636_run32_eq : (box36653_13_gram636_run24.bind (run row36653Orientation.signs 8 0x10a5a064a05460524051643154314380)) = box36653_13_gram636_run32 := by decide +kernel

private theorem box36653_13_gram636_run : box36653_13_gram634_right.bind (run row36653Orientation.signs 40 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a3546052405164315431438081306520532061203120321040856184605240515431658031808150215065205320) = box36653_13_gram636_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a3546052405164315431438081306520532061203120321040856184605240515431658031808150215065205320 box36653_13_gram636_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a35460524051643154314380813065205320612031203210408561846052 box36653_13_gram636_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a354605240516431543143808130 box36653_13_gram636_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x10a5a064a0546052405164315431438031606520651053a85486a68564856584 box36653_13_gram636_run24_eq (box36653_13_gram636_run32_eq))))

def box36653_13_gram636 : Tree 11 := .close 40 0x10a5a064a0546052405164315431438031606520651053a85486a685648565846184a3546052405164315431438081306520532061203120321040856184605240515431658031808150215065205320
private theorem box36653_13_gram636_checked : box36653_13_gram636.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram634_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram636_run (by decide +kernel)

def box36653_13_gram634 : Tree 11 := .split 1 0x53a8 0 5 (187858038704699) box36653_13_gram635 box36653_13_gram636
private theorem box36653_13_gram634_checked : box36653_13_gram634.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram632_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram634_run box36653_13_gram634_left_eq box36653_13_gram634_right_eq box36653_13_gram635_checked box36653_13_gram636_checked

def box36653_13_gram632 : Tree 11 := .split 15 0x6052813065203120605232606520a3846483605243803210408365803180 5 8 (-76457783358415) box36653_13_gram633 box36653_13_gram634
private theorem box36653_13_gram632_checked : box36653_13_gram632.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram610_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram632_run box36653_13_gram632_left_eq box36653_13_gram632_right_eq box36653_13_gram633_checked box36653_13_gram634_checked

def box36653_13_gram610 : Tree 11 := .split 2 0x40512150 0 8 (125969007956762) box36653_13_gram611 box36653_13_gram632
private theorem box36653_13_gram610_checked : box36653_13_gram610.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram584_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram610_run box36653_13_gram610_left_eq box36653_13_gram610_right_eq box36653_13_gram611_checked box36653_13_gram632_checked

def box36653_13_gram584 : Tree 11 := .split 0 0x0 0 5 (175480232555112) box36653_13_gram585 box36653_13_gram610
theorem box36653_13_gram584_checked : box36653_13_gram584.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram583_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram584_run box36653_13_gram584_left_eq box36653_13_gram584_right_eq box36653_13_gram585_checked box36653_13_gram610_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
