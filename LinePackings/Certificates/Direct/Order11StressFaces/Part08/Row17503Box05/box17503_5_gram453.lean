module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram452_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a385))).map Grid.toRows)
private def box17503_5_gram453_run0 : Option (Grid 11) := box17503_5_gram453_run0Rows.map Grid.ofRows
private theorem box17503_5_gram453_run0_eq : (box17503_5_gram452_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a385)) = box17503_5_gram453_run0 := by decide +kernel

private theorem box17503_5_gram453_run : box17503_5_gram452_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a385) = box17503_5_gram453_run0 :=
  box17503_5_gram453_run0_eq

private def box17503_5_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram453_run0 0 0 1 8 (147342032273129) false).map Grid.toRows)
private def box17503_5_gram453_left : Option (Grid 11) := box17503_5_gram453_leftRows.map Grid.ofRows
private theorem box17503_5_gram453_left_eq : splitChild? row17503Orientation.signs box17503_5_gram453_run0 0 0 1 8 (147342032273129) false = box17503_5_gram453_left := by decide +kernel

private def box17503_5_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram453_run0 0 0 1 8 (147342032273129) true).map Grid.toRows)
private def box17503_5_gram453_right : Option (Grid 11) := box17503_5_gram453_rightRows.map Grid.ofRows
private theorem box17503_5_gram453_right_eq : splitChild? row17503Orientation.signs box17503_5_gram453_run0 0 0 1 8 (147342032273129) true = box17503_5_gram453_right := by decide +kernel

private theorem box17503_5_gram454_run : box17503_5_gram453_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram453_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram453_left

private def box17503_5_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram453_left 0 0 1 10 (120189499548353) false).map Grid.toRows)
private def box17503_5_gram454_left : Option (Grid 11) := box17503_5_gram454_leftRows.map Grid.ofRows
private theorem box17503_5_gram454_left_eq : splitChild? row17503Orientation.signs box17503_5_gram453_left 0 0 1 10 (120189499548353) false = box17503_5_gram454_left := by decide +kernel

private def box17503_5_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram453_left 0 0 1 10 (120189499548353) true).map Grid.toRows)
private def box17503_5_gram454_right : Option (Grid 11) := box17503_5_gram454_rightRows.map Grid.ofRows
private theorem box17503_5_gram454_right_eq : splitChild? row17503Orientation.signs box17503_5_gram453_left 0 0 1 10 (120189499548353) true = box17503_5_gram454_right := by decide +kernel

private theorem box17503_5_gram455_run : box17503_5_gram454_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram454_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram454_left

private def box17503_5_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram454_left 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram455_left : Option (Grid 11) := box17503_5_gram455_leftRows.map Grid.ofRows
private theorem box17503_5_gram455_left_eq : splitChild? row17503Orientation.signs box17503_5_gram454_left 0 0 8 10 (-171261116067001) false = box17503_5_gram455_left := by decide +kernel

private def box17503_5_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram454_left 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram455_right : Option (Grid 11) := box17503_5_gram455_rightRows.map Grid.ofRows
private theorem box17503_5_gram455_right_eq : splitChild? row17503Orientation.signs box17503_5_gram454_left 0 0 8 10 (-171261116067001) true = box17503_5_gram455_right := by decide +kernel

private def box17503_5_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram455_left.bind (run row17503Orientation.signs 2 0x91a884a1))).map Grid.toRows)
private def box17503_5_gram456_run0 : Option (Grid 11) := box17503_5_gram456_run0Rows.map Grid.ofRows
private theorem box17503_5_gram456_run0_eq : (box17503_5_gram455_left.bind (run row17503Orientation.signs 2 0x91a884a1)) = box17503_5_gram456_run0 := by decide +kernel

private theorem box17503_5_gram456_run : box17503_5_gram455_left.bind (run row17503Orientation.signs 2 0x91a884a1) = box17503_5_gram456_run0 :=
  box17503_5_gram456_run0_eq

private def box17503_5_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram456_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram456_left : Option (Grid 11) := box17503_5_gram456_leftRows.map Grid.ofRows
private theorem box17503_5_gram456_left_eq : splitChild? row17503Orientation.signs box17503_5_gram456_run0 0 0 1 8 (122614586246532) false = box17503_5_gram456_left := by decide +kernel

private def box17503_5_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram456_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram456_right : Option (Grid 11) := box17503_5_gram456_rightRows.map Grid.ofRows
private theorem box17503_5_gram456_right_eq : splitChild? row17503Orientation.signs box17503_5_gram456_run0 0 0 1 8 (122614586246532) true = box17503_5_gram456_right := by decide +kernel

private def box17503_5_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram456_left.bind (run row17503Orientation.signs 8 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a172a132818231a980218082a5a28582313210a0412180908384a1938140818031))).map Grid.toRows)
private def box17503_5_gram457_run0 : Option (Grid 11) := box17503_5_gram457_run0Rows.map Grid.ofRows
private theorem box17503_5_gram457_run0_eq : (box17503_5_gram456_left.bind (run row17503Orientation.signs 8 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a172a132818231a980218082a5a28582313210a0412180908384a1938140818031)) = box17503_5_gram457_run0 := by decide +kernel

private def box17503_5_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram457_run0.bind (run row17503Orientation.signs 8 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a172a132818231a980218082a5a2858231))).map Grid.toRows)
private def box17503_5_gram457_run8 : Option (Grid 11) := box17503_5_gram457_run8Rows.map Grid.ofRows
private theorem box17503_5_gram457_run8_eq : (box17503_5_gram457_run0.bind (run row17503Orientation.signs 8 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a172a132818231a980218082a5a2858231)) = box17503_5_gram457_run8 := by decide +kernel

private def box17503_5_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram457_run8.bind (run row17503Orientation.signs 8 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a1))).map Grid.toRows)
private def box17503_5_gram457_run16 : Option (Grid 11) := box17503_5_gram457_run16Rows.map Grid.ofRows
private theorem box17503_5_gram457_run16_eq : (box17503_5_gram457_run8.bind (run row17503Orientation.signs 8 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a1)) = box17503_5_gram457_run16 := by decide +kernel

private def box17503_5_gram457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram457_run16.bind (run row17503Orientation.signs 8 0x8064869260826072703292a172a13281a94182312130))).map Grid.toRows)
private def box17503_5_gram457_run24 : Option (Grid 11) := box17503_5_gram457_run24Rows.map Grid.ofRows
private theorem box17503_5_gram457_run24_eq : (box17503_5_gram457_run16.bind (run row17503Orientation.signs 8 0x8064869260826072703292a172a13281a94182312130)) = box17503_5_gram457_run24 := by decide +kernel

private def box17503_5_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram457_run24.bind (run row17503Orientation.signs 3 0x806486926082))).map Grid.toRows)
private def box17503_5_gram457_run32 : Option (Grid 11) := box17503_5_gram457_run32Rows.map Grid.ofRows
private theorem box17503_5_gram457_run32_eq : (box17503_5_gram457_run24.bind (run row17503Orientation.signs 3 0x806486926082)) = box17503_5_gram457_run32 := by decide +kernel

private theorem box17503_5_gram457_run : box17503_5_gram456_left.bind (run row17503Orientation.signs 35 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a172a132818231a980218082a5a28582313210a0412180908384a1938140818031) = box17503_5_gram457_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a172a132818231a980218082a5a28582313210a0412180908384a1938140818031 box17503_5_gram457_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a172a132818231a980218082a5a2858231 box17503_5_gram457_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a1 box17503_5_gram457_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x8064869260826072703292a172a13281a94182312130 box17503_5_gram457_run24_eq (box17503_5_gram457_run32_eq))))

def box17503_5_gram457 : Tree 11 := .close 35 0x8064869260826072703292a172a13281a941823121303210729682a5a28591a28692976292a172a132818231a980218082a5a28582313210a0412180908384a1938140818031
private theorem box17503_5_gram457_checked : box17503_5_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram456_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram457_run (by decide +kernel)

private def box17503_5_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram456_right.bind (run row17503Orientation.signs 8 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a864a7a38574a193814381a371a94191a851a87483718387a184a14381a0818031))).map Grid.toRows)
private def box17503_5_gram458_run0 : Option (Grid 11) := box17503_5_gram458_run0Rows.map Grid.ofRows
private theorem box17503_5_gram458_run0_eq : (box17503_5_gram456_right.bind (run row17503Orientation.signs 8 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a864a7a38574a193814381a371a94191a851a87483718387a184a14381a0818031)) = box17503_5_gram458_run0 := by decide +kernel

private def box17503_5_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram458_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a864a7a38574a193814381a371a94191a8))).map Grid.toRows)
private def box17503_5_gram458_run8 : Option (Grid 11) := box17503_5_gram458_run8Rows.map Grid.ofRows
private theorem box17503_5_gram458_run8_eq : (box17503_5_gram458_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a864a7a38574a193814381a371a94191a8)) = box17503_5_gram458_run8 := by decide +kernel

private def box17503_5_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram458_run8.bind (run row17503Orientation.signs 8 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a8))).map Grid.toRows)
private def box17503_5_gram458_run16 : Option (Grid 11) := box17503_5_gram458_run16Rows.map Grid.ofRows
private theorem box17503_5_gram458_run16_eq : (box17503_5_gram458_run8.bind (run row17503Orientation.signs 8 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a8)) = box17503_5_gram458_run16 := by decide +kernel

private def box17503_5_gram458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram458_run16.bind (run row17503Orientation.signs 8 0x61a9a67161a975a1a6715198a697a385))).map Grid.toRows)
private def box17503_5_gram458_run24 : Option (Grid 11) := box17503_5_gram458_run24Rows.map Grid.ofRows
private theorem box17503_5_gram458_run24_eq : (box17503_5_gram458_run16.bind (run row17503Orientation.signs 8 0x61a9a67161a975a1a6715198a697a385)) = box17503_5_gram458_run24 := by decide +kernel

private theorem box17503_5_gram458_run : box17503_5_gram456_right.bind (run row17503Orientation.signs 32 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a864a7a38574a193814381a371a94191a851a87483718387a184a14381a0818031) = box17503_5_gram458_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a864a7a38574a193814381a371a94191a851a87483718387a184a14381a0818031 box17503_5_gram458_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a864a7a38574a193814381a371a94191a8 box17503_5_gram458_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a8 box17503_5_gram458_run16_eq (box17503_5_gram458_run24_eq)))

private def box17503_5_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram458_run24 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram458_left : Option (Grid 11) := box17503_5_gram458_leftRows.map Grid.ofRows
private theorem box17503_5_gram458_left_eq : splitChild? row17503Orientation.signs box17503_5_gram458_run24 0 0 1 10 (107421595418691) false = box17503_5_gram458_left := by decide +kernel

private def box17503_5_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram458_run24 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram458_right : Option (Grid 11) := box17503_5_gram458_rightRows.map Grid.ofRows
private theorem box17503_5_gram458_right_eq : splitChild? row17503Orientation.signs box17503_5_gram458_run24 0 0 1 10 (107421595418691) true = box17503_5_gram458_right := by decide +kernel

private def box17503_5_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram458_left.bind (run row17503Orientation.signs 8 0x40854075508454a37053506275a160a1a6716571a3714371703161a953a851a8519871a495a375a184a174a154a1a671a371a941a041))).map Grid.toRows)
private def box17503_5_gram459_run0 : Option (Grid 11) := box17503_5_gram459_run0Rows.map Grid.ofRows
private theorem box17503_5_gram459_run0_eq : (box17503_5_gram458_left.bind (run row17503Orientation.signs 8 0x40854075508454a37053506275a160a1a6716571a3714371703161a953a851a8519871a495a375a184a174a154a1a671a371a941a041)) = box17503_5_gram459_run0 := by decide +kernel

private def box17503_5_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram459_run0.bind (run row17503Orientation.signs 8 0x40854075508454a37053506275a160a1a6716571a3714371703161a953a851a8519871a495a3))).map Grid.toRows)
private def box17503_5_gram459_run8 : Option (Grid 11) := box17503_5_gram459_run8Rows.map Grid.ofRows
private theorem box17503_5_gram459_run8_eq : (box17503_5_gram459_run0.bind (run row17503Orientation.signs 8 0x40854075508454a37053506275a160a1a6716571a3714371703161a953a851a8519871a495a3)) = box17503_5_gram459_run8 := by decide +kernel

private def box17503_5_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram459_run8.bind (run row17503Orientation.signs 8 0x40854075508454a37053506275a160a1a6716571a371))).map Grid.toRows)
private def box17503_5_gram459_run16 : Option (Grid 11) := box17503_5_gram459_run16Rows.map Grid.ofRows
private theorem box17503_5_gram459_run16_eq : (box17503_5_gram459_run8.bind (run row17503Orientation.signs 8 0x40854075508454a37053506275a160a1a6716571a371)) = box17503_5_gram459_run16 := by decide +kernel

private def box17503_5_gram459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram459_run16.bind (run row17503Orientation.signs 3 0x408540755084))).map Grid.toRows)
private def box17503_5_gram459_run24 : Option (Grid 11) := box17503_5_gram459_run24Rows.map Grid.ofRows
private theorem box17503_5_gram459_run24_eq : (box17503_5_gram459_run16.bind (run row17503Orientation.signs 3 0x408540755084)) = box17503_5_gram459_run24 := by decide +kernel

private theorem box17503_5_gram459_run : box17503_5_gram458_left.bind (run row17503Orientation.signs 27 0x40854075508454a37053506275a160a1a6716571a3714371703161a953a851a8519871a495a375a184a174a154a1a671a371a941a041) = box17503_5_gram459_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x40854075508454a37053506275a160a1a6716571a3714371703161a953a851a8519871a495a375a184a174a154a1a671a371a941a041 box17503_5_gram459_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x40854075508454a37053506275a160a1a6716571a3714371703161a953a851a8519871a495a3 box17503_5_gram459_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x40854075508454a37053506275a160a1a6716571a371 box17503_5_gram459_run16_eq (box17503_5_gram459_run24_eq)))

def box17503_5_gram459 : Tree 11 := .close 27 0x40854075508454a37053506275a160a1a6716571a3714371703161a953a851a8519871a495a375a184a174a154a1a671a371a941a041
private theorem box17503_5_gram459_checked : box17503_5_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram458_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram459_run (by decide +kernel)

private def box17503_5_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram458_right.bind (run row17503Orientation.signs 8 0x605260a1a6716571a03161a991a851a8a38591a45384508454a384a154a1a371a941))).map Grid.toRows)
private def box17503_5_gram460_run0 : Option (Grid 11) := box17503_5_gram460_run0Rows.map Grid.ofRows
private theorem box17503_5_gram460_run0_eq : (box17503_5_gram458_right.bind (run row17503Orientation.signs 8 0x605260a1a6716571a03161a991a851a8a38591a45384508454a384a154a1a371a941)) = box17503_5_gram460_run0 := by decide +kernel

private def box17503_5_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram460_run0.bind (run row17503Orientation.signs 8 0x605260a1a6716571a03161a991a851a8a385))).map Grid.toRows)
private def box17503_5_gram460_run8 : Option (Grid 11) := box17503_5_gram460_run8Rows.map Grid.ofRows
private theorem box17503_5_gram460_run8_eq : (box17503_5_gram460_run0.bind (run row17503Orientation.signs 8 0x605260a1a6716571a03161a991a851a8a385)) = box17503_5_gram460_run8 := by decide +kernel

private def box17503_5_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram460_run8.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_5_gram460_run16 : Option (Grid 11) := box17503_5_gram460_run16Rows.map Grid.ofRows
private theorem box17503_5_gram460_run16_eq : (box17503_5_gram460_run8.bind (run row17503Orientation.signs 1 0x6052)) = box17503_5_gram460_run16 := by decide +kernel

private theorem box17503_5_gram460_run : box17503_5_gram458_right.bind (run row17503Orientation.signs 17 0x605260a1a6716571a03161a991a851a8a38591a45384508454a384a154a1a371a941) = box17503_5_gram460_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x605260a1a6716571a03161a991a851a8a38591a45384508454a384a154a1a371a941 box17503_5_gram460_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x605260a1a6716571a03161a991a851a8a385 box17503_5_gram460_run8_eq (box17503_5_gram460_run16_eq))

def box17503_5_gram460 : Tree 11 := .close 17 0x605260a1a6716571a03161a991a851a8a38591a45384508454a384a154a1a371a941
private theorem box17503_5_gram460_checked : box17503_5_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram458_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram460_run (by decide +kernel)

def box17503_5_gram458 : Tree 11 := .split 32 0x61a9a67161a975a1a6715198a697a385619495a397a19781403161a975a853a864a7a38574a193814381a371a94191a851a87483718387a184a14381a0818031 1 10 (107421595418691) box17503_5_gram459 box17503_5_gram460
private theorem box17503_5_gram458_checked : box17503_5_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram456_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram458_run box17503_5_gram458_left_eq box17503_5_gram458_right_eq box17503_5_gram459_checked box17503_5_gram460_checked

def box17503_5_gram456 : Tree 11 := .split 2 0x91a884a1 1 8 (122614586246532) box17503_5_gram457 box17503_5_gram458
private theorem box17503_5_gram456_checked : box17503_5_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram455_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram456_run box17503_5_gram456_left_eq box17503_5_gram456_right_eq box17503_5_gram457_checked box17503_5_gram458_checked

private def box17503_5_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram455_right.bind (run row17503Orientation.signs 3 0x82a5a28582a5))).map Grid.toRows)
private def box17503_5_gram461_run0 : Option (Grid 11) := box17503_5_gram461_run0Rows.map Grid.ofRows
private theorem box17503_5_gram461_run0_eq : (box17503_5_gram455_right.bind (run row17503Orientation.signs 3 0x82a5a28582a5)) = box17503_5_gram461_run0 := by decide +kernel

private theorem box17503_5_gram461_run : box17503_5_gram455_right.bind (run row17503Orientation.signs 3 0x82a5a28582a5) = box17503_5_gram461_run0 :=
  box17503_5_gram461_run0_eq

private def box17503_5_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram461_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram461_left : Option (Grid 11) := box17503_5_gram461_leftRows.map Grid.ofRows
private theorem box17503_5_gram461_left_eq : splitChild? row17503Orientation.signs box17503_5_gram461_run0 0 0 1 8 (122614586246532) false = box17503_5_gram461_left := by decide +kernel

private def box17503_5_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram461_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram461_right : Option (Grid 11) := box17503_5_gram461_rightRows.map Grid.ofRows
private theorem box17503_5_gram461_right_eq : splitChild? row17503Orientation.signs box17503_5_gram461_run0 0 0 1 8 (122614586246532) true = box17503_5_gram461_right := by decide +kernel

private def box17503_5_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram461_left.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210927682a5a28591a272a18231218082a5a28582313210218084a1a98140818031))).map Grid.toRows)
private def box17503_5_gram462_run0 : Option (Grid 11) := box17503_5_gram462_run0Rows.map Grid.ofRows
private theorem box17503_5_gram462_run0_eq : (box17503_5_gram461_left.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210927682a5a28591a272a18231218082a5a28582313210218084a1a98140818031)) = box17503_5_gram462_run0 := by decide +kernel

private def box17503_5_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram462_run0.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210927682a5a28591a272a18231218082a5))).map Grid.toRows)
private def box17503_5_gram462_run8 : Option (Grid 11) := box17503_5_gram462_run8Rows.map Grid.ofRows
private theorem box17503_5_gram462_run8_eq : (box17503_5_gram462_run0.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210927682a5a28591a272a18231218082a5)) = box17503_5_gram462_run8 := by decide +kernel

private def box17503_5_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram462_run8.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210))).map Grid.toRows)
private def box17503_5_gram462_run16 : Option (Grid 11) := box17503_5_gram462_run16Rows.map Grid.ofRows
private theorem box17503_5_gram462_run16_eq : (box17503_5_gram462_run8.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210)) = box17503_5_gram462_run16 := by decide +kernel

private def box17503_5_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram462_run16.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164802180729682a5a285))).map Grid.toRows)
private def box17503_5_gram462_run24 : Option (Grid 11) := box17503_5_gram462_run24Rows.map Grid.ofRows
private theorem box17503_5_gram462_run24_eq : (box17503_5_gram462_run16.bind (run row17503Orientation.signs 8 0x21766194718387a291a272a1872164802180729682a5a285)) = box17503_5_gram462_run24 := by decide +kernel

private def box17503_5_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram462_run24.bind (run row17503Orientation.signs 4 0x21766194718387a2))).map Grid.toRows)
private def box17503_5_gram462_run32 : Option (Grid 11) := box17503_5_gram462_run32Rows.map Grid.ofRows
private theorem box17503_5_gram462_run32_eq : (box17503_5_gram462_run24.bind (run row17503Orientation.signs 4 0x21766194718387a2)) = box17503_5_gram462_run32 := by decide +kernel

private theorem box17503_5_gram462_run : box17503_5_gram461_left.bind (run row17503Orientation.signs 36 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210927682a5a28591a272a18231218082a5a28582313210218084a1a98140818031) = box17503_5_gram462_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210927682a5a28591a272a18231218082a5a28582313210218084a1a98140818031 box17503_5_gram462_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210927682a5a28591a272a18231218082a5 box17503_5_gram462_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210 box17503_5_gram462_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21766194718387a291a272a1872164802180729682a5a285 box17503_5_gram462_run24_eq (box17503_5_gram462_run32_eq))))

def box17503_5_gram462 : Tree 11 := .close 36 0x21766194718387a291a272a1872164802180729682a5a2858692976292a1a9418231218061203210927682a5a28591a272a18231218082a5a28582313210218084a1a98140818031
private theorem box17503_5_gram462_checked : box17503_5_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram461_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram462_run (by decide +kernel)

private def box17503_5_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram461_right.bind (run row17503Orientation.signs 3 0x9381438184a1))).map Grid.toRows)
private def box17503_5_gram463_run0 : Option (Grid 11) := box17503_5_gram463_run0Rows.map Grid.ofRows
private theorem box17503_5_gram463_run0_eq : (box17503_5_gram461_right.bind (run row17503Orientation.signs 3 0x9381438184a1)) = box17503_5_gram463_run0 := by decide +kernel

private theorem box17503_5_gram463_run : box17503_5_gram461_right.bind (run row17503Orientation.signs 3 0x9381438184a1) = box17503_5_gram463_run0 :=
  box17503_5_gram463_run0_eq

private def box17503_5_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram463_run0 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram463_left : Option (Grid 11) := box17503_5_gram463_leftRows.map Grid.ofRows
private theorem box17503_5_gram463_left_eq : splitChild? row17503Orientation.signs box17503_5_gram463_run0 0 0 8 10 (-158493211937339) false = box17503_5_gram463_left := by decide +kernel

private def box17503_5_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram463_run0 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram463_right : Option (Grid 11) := box17503_5_gram463_rightRows.map Grid.ofRows
private theorem box17503_5_gram463_right_eq : splitChild? row17503Orientation.signs box17503_5_gram463_run0 0 0 8 10 (-158493211937339) true = box17503_5_gram463_right := by decide +kernel

private def box17503_5_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram463_left.bind (run row17503Orientation.signs 8 0x90a1a941903175a891a87483718387a1a081))).map Grid.toRows)
private def box17503_5_gram464_run0 : Option (Grid 11) := box17503_5_gram464_run0Rows.map Grid.ofRows
private theorem box17503_5_gram464_run0_eq : (box17503_5_gram463_left.bind (run row17503Orientation.signs 8 0x90a1a941903175a891a87483718387a1a081)) = box17503_5_gram464_run0 := by decide +kernel

private def box17503_5_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram464_run0.bind (run row17503Orientation.signs 1 0x90a1))).map Grid.toRows)
private def box17503_5_gram464_run8 : Option (Grid 11) := box17503_5_gram464_run8Rows.map Grid.ofRows
private theorem box17503_5_gram464_run8_eq : (box17503_5_gram464_run0.bind (run row17503Orientation.signs 1 0x90a1)) = box17503_5_gram464_run8 := by decide +kernel

private theorem box17503_5_gram464_run : box17503_5_gram463_left.bind (run row17503Orientation.signs 9 0x90a1a941903175a891a87483718387a1a081) = box17503_5_gram464_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90a1a941903175a891a87483718387a1a081 box17503_5_gram464_run0_eq (box17503_5_gram464_run8_eq)

private def box17503_5_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram464_run8 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram464_left : Option (Grid 11) := box17503_5_gram464_leftRows.map Grid.ofRows
private theorem box17503_5_gram464_left_eq : splitChild? row17503Orientation.signs box17503_5_gram464_run8 0 0 1 10 (107421595418691) false = box17503_5_gram464_left := by decide +kernel

private def box17503_5_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram464_run8 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram464_right : Option (Grid 11) := box17503_5_gram464_rightRows.map Grid.ofRows
private theorem box17503_5_gram464_right_eq : splitChild? row17503Orientation.signs box17503_5_gram464_run8 0 0 1 10 (107421595418691) true = box17503_5_gram464_right := by decide +kernel

private def box17503_5_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram464_left.bind (run row17503Orientation.signs 8 0x75a154a1a674518353a864a7a38574a1a37153a8718387a1a37171a474a1))).map Grid.toRows)
private def box17503_5_gram465_run0 : Option (Grid 11) := box17503_5_gram465_run0Rows.map Grid.ofRows
private theorem box17503_5_gram465_run0_eq : (box17503_5_gram464_left.bind (run row17503Orientation.signs 8 0x75a154a1a674518353a864a7a38574a1a37153a8718387a1a37171a474a1)) = box17503_5_gram465_run0 := by decide +kernel

private def box17503_5_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram465_run0.bind (run row17503Orientation.signs 7 0x75a154a1a674518353a864a7a385))).map Grid.toRows)
private def box17503_5_gram465_run8 : Option (Grid 11) := box17503_5_gram465_run8Rows.map Grid.ofRows
private theorem box17503_5_gram465_run8_eq : (box17503_5_gram465_run0.bind (run row17503Orientation.signs 7 0x75a154a1a674518353a864a7a385)) = box17503_5_gram465_run8 := by decide +kernel

private theorem box17503_5_gram465_run : box17503_5_gram464_left.bind (run row17503Orientation.signs 15 0x75a154a1a674518353a864a7a38574a1a37153a8718387a1a37171a474a1) = box17503_5_gram465_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x75a154a1a674518353a864a7a38574a1a37153a8718387a1a37171a474a1 box17503_5_gram465_run0_eq (box17503_5_gram465_run8_eq)

private def box17503_5_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram465_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram465_left : Option (Grid 11) := box17503_5_gram465_leftRows.map Grid.ofRows
private theorem box17503_5_gram465_left_eq : splitChild? row17503Orientation.signs box17503_5_gram465_run8 0 0 1 8 (134978309259830) false = box17503_5_gram465_left := by decide +kernel

private def box17503_5_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram465_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram465_right : Option (Grid 11) := box17503_5_gram465_rightRows.map Grid.ofRows
private theorem box17503_5_gram465_right_eq : splitChild? row17503Orientation.signs box17503_5_gram465_run8 0 0 1 8 (134978309259830) true = box17503_5_gram465_right := by decide +kernel

private def box17503_5_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram465_left.bind (run row17503Orientation.signs 8 0x821021a9927682a5a271a251725121a051a851987296954397a175a154a192a14381a041a98051a8518384a19381a081908140818031))).map Grid.toRows)
private def box17503_5_gram466_run0 : Option (Grid 11) := box17503_5_gram466_run0Rows.map Grid.ofRows
private theorem box17503_5_gram466_run0_eq : (box17503_5_gram465_left.bind (run row17503Orientation.signs 8 0x821021a9927682a5a271a251725121a051a851987296954397a175a154a192a14381a041a98051a8518384a19381a081908140818031)) = box17503_5_gram466_run0 := by decide +kernel

private def box17503_5_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram466_run0.bind (run row17503Orientation.signs 8 0x821021a9927682a5a271a251725121a051a851987296954397a175a154a192a14381a041a980))).map Grid.toRows)
private def box17503_5_gram466_run8 : Option (Grid 11) := box17503_5_gram466_run8Rows.map Grid.ofRows
private theorem box17503_5_gram466_run8_eq : (box17503_5_gram466_run0.bind (run row17503Orientation.signs 8 0x821021a9927682a5a271a251725121a051a851987296954397a175a154a192a14381a041a980)) = box17503_5_gram466_run8 := by decide +kernel

private def box17503_5_gram466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram466_run8.bind (run row17503Orientation.signs 8 0x821021a9927682a5a271a251725121a051a851987296))).map Grid.toRows)
private def box17503_5_gram466_run16 : Option (Grid 11) := box17503_5_gram466_run16Rows.map Grid.ofRows
private theorem box17503_5_gram466_run16_eq : (box17503_5_gram466_run8.bind (run row17503Orientation.signs 8 0x821021a9927682a5a271a251725121a051a851987296)) = box17503_5_gram466_run16 := by decide +kernel

private def box17503_5_gram466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram466_run16.bind (run row17503Orientation.signs 3 0x821021a99276))).map Grid.toRows)
private def box17503_5_gram466_run24 : Option (Grid 11) := box17503_5_gram466_run24Rows.map Grid.ofRows
private theorem box17503_5_gram466_run24_eq : (box17503_5_gram466_run16.bind (run row17503Orientation.signs 3 0x821021a99276)) = box17503_5_gram466_run24 := by decide +kernel

private theorem box17503_5_gram466_run : box17503_5_gram465_left.bind (run row17503Orientation.signs 27 0x821021a9927682a5a271a251725121a051a851987296954397a175a154a192a14381a041a98051a8518384a19381a081908140818031) = box17503_5_gram466_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x821021a9927682a5a271a251725121a051a851987296954397a175a154a192a14381a041a98051a8518384a19381a081908140818031 box17503_5_gram466_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x821021a9927682a5a271a251725121a051a851987296954397a175a154a192a14381a041a980 box17503_5_gram466_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x821021a9927682a5a271a251725121a051a851987296 box17503_5_gram466_run16_eq (box17503_5_gram466_run24_eq)))

def box17503_5_gram466 : Tree 11 := .close 27 0x821021a9927682a5a271a251725121a051a851987296954397a175a154a192a14381a041a98051a8518384a19381a081908140818031
private theorem box17503_5_gram466_checked : box17503_5_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram465_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram466_run (by decide +kernel)

private def box17503_5_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram465_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183504387a184a1a981a081908140818031))).map Grid.toRows)
private def box17503_5_gram467_run0 : Option (Grid 11) := box17503_5_gram467_run0Rows.map Grid.ofRows
private theorem box17503_5_gram467_run0_eq : (box17503_5_gram465_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183504387a184a1a981a081908140818031)) = box17503_5_gram467_run0 := by decide +kernel

private def box17503_5_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram467_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183))).map Grid.toRows)
private def box17503_5_gram467_run8 : Option (Grid 11) := box17503_5_gram467_run8Rows.map Grid.ofRows
private theorem box17503_5_gram467_run8_eq : (box17503_5_gram467_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183)) = box17503_5_gram467_run8 := by decide +kernel

private def box17503_5_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram467_run8.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a67165717031))).map Grid.toRows)
private def box17503_5_gram467_run16 : Option (Grid 11) := box17503_5_gram467_run16Rows.map Grid.ofRows
private theorem box17503_5_gram467_run16_eq : (box17503_5_gram467_run8.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a19781a67165717031)) = box17503_5_gram467_run16 := by decide +kernel

private def box17503_5_gram467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram467_run16.bind (run row17503Orientation.signs 2 0x10a7a096))).map Grid.toRows)
private def box17503_5_gram467_run24 : Option (Grid 11) := box17503_5_gram467_run24Rows.map Grid.ofRows
private theorem box17503_5_gram467_run24_eq : (box17503_5_gram467_run16.bind (run row17503Orientation.signs 2 0x10a7a096)) = box17503_5_gram467_run24 := by decide +kernel

private theorem box17503_5_gram467_run : box17503_5_gram465_right.bind (run row17503Orientation.signs 26 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183504387a184a1a981a081908140818031) = box17503_5_gram467_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183504387a184a1a981a081908140818031 box17503_5_gram467_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183 box17503_5_gram467_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x10a7a09670969076605297a19781a67165717031 box17503_5_gram467_run16_eq (box17503_5_gram467_run24_eq)))

def box17503_5_gram467 : Tree 11 := .close 26 0x10a7a09670969076605297a19781a6716571703161a991a851a850a8a098619491847183504387a184a1a981a081908140818031
private theorem box17503_5_gram467_checked : box17503_5_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram465_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram467_run (by decide +kernel)

def box17503_5_gram465 : Tree 11 := .split 15 0x75a154a1a674518353a864a7a38574a1a37153a8718387a1a37171a474a1 1 8 (134978309259830) box17503_5_gram466 box17503_5_gram467
private theorem box17503_5_gram465_checked : box17503_5_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram464_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram465_run box17503_5_gram465_left_eq box17503_5_gram465_right_eq box17503_5_gram466_checked box17503_5_gram467_checked

private def box17503_5_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram464_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a851a891a471a451a4718387a174a1a371))).map Grid.toRows)
private def box17503_5_gram468_run0 : Option (Grid 11) := box17503_5_gram468_run0Rows.map Grid.ofRows
private theorem box17503_5_gram468_run0_eq : (box17503_5_gram464_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a851a891a471a451a4718387a174a1a371)) = box17503_5_gram468_run0 := by decide +kernel

private def box17503_5_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram468_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a8))).map Grid.toRows)
private def box17503_5_gram468_run8 : Option (Grid 11) := box17503_5_gram468_run8Rows.map Grid.ofRows
private theorem box17503_5_gram468_run8_eq : (box17503_5_gram468_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a8)) = box17503_5_gram468_run8 := by decide +kernel

private def box17503_5_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram468_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271725151987296a38595a3))).map Grid.toRows)
private def box17503_5_gram468_run16 : Option (Grid 11) := box17503_5_gram468_run16Rows.map Grid.ofRows
private theorem box17503_5_gram468_run16_eq : (box17503_5_gram468_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a271725151987296a38595a3)) = box17503_5_gram468_run16 := by decide +kernel

private def box17503_5_gram468_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram468_run16.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_5_gram468_run24 : Option (Grid 11) := box17503_5_gram468_run24Rows.map Grid.ofRows
private theorem box17503_5_gram468_run24_eq : (box17503_5_gram468_run16.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_5_gram468_run24 := by decide +kernel

private theorem box17503_5_gram468_run : box17503_5_gram464_right.bind (run row17503Orientation.signs 27 0x312021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a851a891a471a451a4718387a174a1a371) = box17503_5_gram468_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a851a891a471a451a4718387a174a1a371 box17503_5_gram468_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a8 box17503_5_gram468_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a8927682a5a271725151987296a38595a3 box17503_5_gram468_run16_eq (box17503_5_gram468_run24_eq)))

def box17503_5_gram468 : Tree 11 := .close 27 0x312021a932a8927682a5a271725151987296a38595a397a175a192a19381a371a94153a891a851a891a471a451a4718387a174a1a371
private theorem box17503_5_gram468_checked : box17503_5_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram464_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram468_run (by decide +kernel)

def box17503_5_gram464 : Tree 11 := .split 9 0x90a1a941903175a891a87483718387a1a081 1 10 (107421595418691) box17503_5_gram465 box17503_5_gram468
private theorem box17503_5_gram464_checked : box17503_5_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram463_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram464_run box17503_5_gram464_left_eq box17503_5_gram464_right_eq box17503_5_gram465_checked box17503_5_gram468_checked

private def box17503_5_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram463_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_5_gram469_run0 : Option (Grid 11) := box17503_5_gram469_run0Rows.map Grid.ofRows
private theorem box17503_5_gram469_run0_eq : (box17503_5_gram463_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_5_gram469_run0 := by decide +kernel

private theorem box17503_5_gram469_run : box17503_5_gram463_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_5_gram469_run0 :=
  box17503_5_gram469_run0_eq

private def box17503_5_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram469_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram469_left : Option (Grid 11) := box17503_5_gram469_leftRows.map Grid.ofRows
private theorem box17503_5_gram469_left_eq : splitChild? row17503Orientation.signs box17503_5_gram469_run0 0 0 1 10 (107421595418691) false = box17503_5_gram469_left := by decide +kernel

private def box17503_5_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram469_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram469_right : Option (Grid 11) := box17503_5_gram469_rightRows.map Grid.ofRows
private theorem box17503_5_gram469_right_eq : splitChild? row17503Orientation.signs box17503_5_gram469_run0 0 0 1 10 (107421595418691) true = box17503_5_gram469_right := by decide +kernel

private def box17503_5_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram469_left.bind (run row17503Orientation.signs 5 0x53a8748387a184a1a381))).map Grid.toRows)
private def box17503_5_gram470_run0 : Option (Grid 11) := box17503_5_gram470_run0Rows.map Grid.ofRows
private theorem box17503_5_gram470_run0_eq : (box17503_5_gram469_left.bind (run row17503Orientation.signs 5 0x53a8748387a184a1a381)) = box17503_5_gram470_run0 := by decide +kernel

private theorem box17503_5_gram470_run : box17503_5_gram469_left.bind (run row17503Orientation.signs 5 0x53a8748387a184a1a381) = box17503_5_gram470_run0 :=
  box17503_5_gram470_run0_eq

private def box17503_5_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram470_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram470_left : Option (Grid 11) := box17503_5_gram470_leftRows.map Grid.ofRows
private theorem box17503_5_gram470_left_eq : splitChild? row17503Orientation.signs box17503_5_gram470_run0 0 0 1 8 (134978309259830) false = box17503_5_gram470_left := by decide +kernel

private def box17503_5_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram470_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram470_right : Option (Grid 11) := box17503_5_gram470_rightRows.map Grid.ofRows
private theorem box17503_5_gram470_right_eq : splitChild? row17503Orientation.signs box17503_5_gram470_run0 0 0 1 8 (134978309259830) true = box17503_5_gram470_right := by decide +kernel

private def box17503_5_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram470_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a2512180215051a850a85183a083a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram471_run0 : Option (Grid 11) := box17503_5_gram471_run0Rows.map Grid.ofRows
private theorem box17503_5_gram471_run0_eq : (box17503_5_gram470_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a2512180215051a850a85183a083a981a381a0818031)) = box17503_5_gram471_run0 := by decide +kernel

private def box17503_5_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram471_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a25121802150))).map Grid.toRows)
private def box17503_5_gram471_run8 : Option (Grid 11) := box17503_5_gram471_run8Rows.map Grid.ofRows
private theorem box17503_5_gram471_run8_eq : (box17503_5_gram471_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a25121802150)) = box17503_5_gram471_run8 := by decide +kernel

private def box17503_5_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram471_run8.bind (run row17503Orientation.signs 3 0x21a772969276))).map Grid.toRows)
private def box17503_5_gram471_run16 : Option (Grid 11) := box17503_5_gram471_run16Rows.map Grid.ofRows
private theorem box17503_5_gram471_run16_eq : (box17503_5_gram471_run8.bind (run row17503Orientation.signs 3 0x21a772969276)) = box17503_5_gram471_run16 := by decide +kernel

private theorem box17503_5_gram471_run : box17503_5_gram470_left.bind (run row17503Orientation.signs 19 0x21a772969276a28597a192a182a172a1a2512180215051a850a85183a083a981a381a0818031) = box17503_5_gram471_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a772969276a28597a192a182a172a1a2512180215051a850a85183a083a981a381a0818031 box17503_5_gram471_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a772969276a28597a192a182a172a1a25121802150 box17503_5_gram471_run8_eq (box17503_5_gram471_run16_eq))

def box17503_5_gram471 : Tree 11 := .close 19 0x21a772969276a28597a192a182a172a1a2512180215051a850a85183a083a981a381a0818031
private theorem box17503_5_gram471_checked : box17503_5_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram470_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram471_run (by decide +kernel)

private def box17503_5_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram470_right.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081408175a853a891a851a871a47183908387a184a174a17481a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram472_run0 : Option (Grid 11) := box17503_5_gram472_run0Rows.map Grid.ofRows
private theorem box17503_5_gram472_run0_eq : (box17503_5_gram470_right.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081408175a853a891a851a871a47183908387a184a174a17481a3819381a0818031)) = box17503_5_gram472_run0 := by decide +kernel

private def box17503_5_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram472_run0.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081408175a853a891a851a871a471839083))).map Grid.toRows)
private def box17503_5_gram472_run8 : Option (Grid 11) := box17503_5_gram472_run8Rows.map Grid.ofRows
private theorem box17503_5_gram472_run8_eq : (box17503_5_gram472_run0.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081408175a853a891a851a871a471839083)) = box17503_5_gram472_run8 := by decide +kernel

private def box17503_5_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram472_run8.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081))).map Grid.toRows)
private def box17503_5_gram472_run16 : Option (Grid 11) := box17503_5_gram472_run16Rows.map Grid.ofRows
private theorem box17503_5_gram472_run16_eq : (box17503_5_gram472_run8.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081)) = box17503_5_gram472_run16 := by decide +kernel

private def box17503_5_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram472_run16.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183))).map Grid.toRows)
private def box17503_5_gram472_run24 : Option (Grid 11) := box17503_5_gram472_run24Rows.map Grid.ofRows
private theorem box17503_5_gram472_run24_eq : (box17503_5_gram472_run16.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183)) = box17503_5_gram472_run24 := by decide +kernel

private def box17503_5_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram472_run24.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1))).map Grid.toRows)
private def box17503_5_gram472_run32 : Option (Grid 11) := box17503_5_gram472_run32Rows.map Grid.ofRows
private theorem box17503_5_gram472_run32_eq : (box17503_5_gram472_run24.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1)) = box17503_5_gram472_run32 := by decide +kernel

private def box17503_5_gram472_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram472_run32.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276))).map Grid.toRows)
private def box17503_5_gram472_run40 : Option (Grid 11) := box17503_5_gram472_run40Rows.map Grid.ofRows
private theorem box17503_5_gram472_run40_eq : (box17503_5_gram472_run32.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276)) = box17503_5_gram472_run40 := by decide +kernel

private def box17503_5_gram472_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram472_run40.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571))).map Grid.toRows)
private def box17503_5_gram472_run48 : Option (Grid 11) := box17503_5_gram472_run48Rows.map Grid.ofRows
private theorem box17503_5_gram472_run48_eq : (box17503_5_gram472_run40.bind (run row17503Orientation.signs 8 0x20989276907682a5a285708382439762605297a192a142a16571)) = box17503_5_gram472_run48 := by decide +kernel

private def box17503_5_gram472_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram472_run48.bind (run row17503Orientation.signs 5 0x20989276907682a5a285))).map Grid.toRows)
private def box17503_5_gram472_run56 : Option (Grid 11) := box17503_5_gram472_run56Rows.map Grid.ofRows
private theorem box17503_5_gram472_run56_eq : (box17503_5_gram472_run48.bind (run row17503Orientation.signs 5 0x20989276907682a5a285)) = box17503_5_gram472_run56 := by decide +kernel

private theorem box17503_5_gram472_run : box17503_5_gram470_right.bind (run row17503Orientation.signs 61 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081408175a853a891a851a871a47183908387a184a174a17481a3819381a0818031) = box17503_5_gram472_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081408175a853a891a851a871a47183908387a184a174a17481a3819381a0818031 box17503_5_gram472_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081408175a853a891a851a871a471839083 box17503_5_gram472_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081 box17503_5_gram472_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183 box17503_5_gram472_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1 box17503_5_gram472_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276 box17503_5_gram472_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x20989276907682a5a285708382439762605297a192a142a16571 box17503_5_gram472_run48_eq (box17503_5_gram472_run56_eq)))))))

def box17503_5_gram472 : Tree 11 := .close 61 0x20989276907682a5a285708382439762605297a192a142a16571a25172514251703121a0729642969276619450847183875397a175a154a192a1a2517251a041a98051a8519864a77183954387a175a174a154a1938143819081408175a853a891a851a871a47183908387a184a174a17481a3819381a0818031
private theorem box17503_5_gram472_checked : box17503_5_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram470_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram472_run (by decide +kernel)

def box17503_5_gram470 : Tree 11 := .split 5 0x53a8748387a184a1a381 1 8 (134978309259830) box17503_5_gram471 box17503_5_gram472
private theorem box17503_5_gram470_checked : box17503_5_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram469_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram470_run box17503_5_gram470_left_eq box17503_5_gram470_right_eq box17503_5_gram471_checked box17503_5_gram472_checked

private def box17503_5_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram469_right.bind (run row17503Orientation.signs 8 0x53a8a38564a771a474a154a190a1a371a941903153a891a851a891a451a47483718387a1a381a081))).map Grid.toRows)
private def box17503_5_gram473_run0 : Option (Grid 11) := box17503_5_gram473_run0Rows.map Grid.ofRows
private theorem box17503_5_gram473_run0_eq : (box17503_5_gram469_right.bind (run row17503Orientation.signs 8 0x53a8a38564a771a474a154a190a1a371a941903153a891a851a891a451a47483718387a1a381a081)) = box17503_5_gram473_run0 := by decide +kernel

private def box17503_5_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram473_run0.bind (run row17503Orientation.signs 8 0x53a8a38564a771a474a154a190a1a371a941903153a891a8))).map Grid.toRows)
private def box17503_5_gram473_run8 : Option (Grid 11) := box17503_5_gram473_run8Rows.map Grid.ofRows
private theorem box17503_5_gram473_run8_eq : (box17503_5_gram473_run0.bind (run row17503Orientation.signs 8 0x53a8a38564a771a474a154a190a1a371a941903153a891a8)) = box17503_5_gram473_run8 := by decide +kernel

private def box17503_5_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram473_run8.bind (run row17503Orientation.signs 4 0x53a8a38564a771a4))).map Grid.toRows)
private def box17503_5_gram473_run16 : Option (Grid 11) := box17503_5_gram473_run16Rows.map Grid.ofRows
private theorem box17503_5_gram473_run16_eq : (box17503_5_gram473_run8.bind (run row17503Orientation.signs 4 0x53a8a38564a771a4)) = box17503_5_gram473_run16 := by decide +kernel

private theorem box17503_5_gram473_run : box17503_5_gram469_right.bind (run row17503Orientation.signs 20 0x53a8a38564a771a474a154a190a1a371a941903153a891a851a891a451a47483718387a1a381a081) = box17503_5_gram473_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x53a8a38564a771a474a154a190a1a371a941903153a891a851a891a451a47483718387a1a381a081 box17503_5_gram473_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x53a8a38564a771a474a154a190a1a371a941903153a891a8 box17503_5_gram473_run8_eq (box17503_5_gram473_run16_eq))

private def box17503_5_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram473_run16 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram473_left : Option (Grid 11) := box17503_5_gram473_leftRows.map Grid.ofRows
private theorem box17503_5_gram473_left_eq : splitChild? row17503Orientation.signs box17503_5_gram473_run16 0 0 1 8 (134978309259830) false = box17503_5_gram473_left := by decide +kernel

private def box17503_5_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram473_run16 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram473_right : Option (Grid 11) := box17503_5_gram473_rightRows.map Grid.ofRows
private theorem box17503_5_gram473_right_eq : splitChild? row17503Orientation.signs box17503_5_gram473_run16 0 0 1 8 (134978309259830) true = box17503_5_gram473_right := by decide +kernel

private def box17503_5_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram473_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121802150504397a175a154a1438153a851a85198954384a1a3819381438140818031))).map Grid.toRows)
private def box17503_5_gram474_run0 : Option (Grid 11) := box17503_5_gram474_run0Rows.map Grid.ofRows
private theorem box17503_5_gram474_run0_eq : (box17503_5_gram473_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121802150504397a175a154a1438153a851a85198954384a1a3819381438140818031)) = box17503_5_gram474_run0 := by decide +kernel

private def box17503_5_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram474_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121802150504397a175a154a1438153a851a8))).map Grid.toRows)
private def box17503_5_gram474_run8 : Option (Grid 11) := box17503_5_gram474_run8Rows.map Grid.ofRows
private theorem box17503_5_gram474_run8_eq : (box17503_5_gram474_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121802150504397a175a154a1438153a851a8)) = box17503_5_gram474_run8 := by decide +kernel

private def box17503_5_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram474_run8.bind (run row17503Orientation.signs 5 0x927692a1a25172512180))).map Grid.toRows)
private def box17503_5_gram474_run16 : Option (Grid 11) := box17503_5_gram474_run16Rows.map Grid.ofRows
private theorem box17503_5_gram474_run16_eq : (box17503_5_gram474_run8.bind (run row17503Orientation.signs 5 0x927692a1a25172512180)) = box17503_5_gram474_run16 := by decide +kernel

private theorem box17503_5_gram474_run : box17503_5_gram473_left.bind (run row17503Orientation.signs 21 0x927692a1a251725121802150504397a175a154a1438153a851a85198954384a1a3819381438140818031) = box17503_5_gram474_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x927692a1a251725121802150504397a175a154a1438153a851a85198954384a1a3819381438140818031 box17503_5_gram474_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x927692a1a251725121802150504397a175a154a1438153a851a8 box17503_5_gram474_run8_eq (box17503_5_gram474_run16_eq))

def box17503_5_gram474 : Tree 11 := .close 21 0x927692a1a251725121802150504397a175a154a1438153a851a85198954384a1a3819381438140818031
private theorem box17503_5_gram474_checked : box17503_5_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram473_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram474_run (by decide +kernel)

private def box17503_5_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram473_right.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781703151a850a85198a098619471839543504387a193814381a081908140818031))).map Grid.toRows)
private def box17503_5_gram475_run0 : Option (Grid 11) := box17503_5_gram475_run0Rows.map Grid.ofRows
private theorem box17503_5_gram475_run0_eq : (box17503_5_gram473_right.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781703151a850a85198a098619471839543504387a193814381a081908140818031)) = box17503_5_gram475_run0 := by decide +kernel

private def box17503_5_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram475_run0.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781703151a850a85198a098619471839543))).map Grid.toRows)
private def box17503_5_gram475_run8 : Option (Grid 11) := box17503_5_gram475_run8Rows.map Grid.ofRows
private theorem box17503_5_gram475_run8_eq : (box17503_5_gram475_run0.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781703151a850a85198a098619471839543)) = box17503_5_gram475_run8 := by decide +kernel

private def box17503_5_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram475_run8.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781))).map Grid.toRows)
private def box17503_5_gram475_run16 : Option (Grid 11) := box17503_5_gram475_run16Rows.map Grid.ofRows
private theorem box17503_5_gram475_run16_eq : (box17503_5_gram475_run8.bind (run row17503Orientation.signs 8 0x9076605265716120605297a175a19781)) = box17503_5_gram475_run16 := by decide +kernel

private theorem box17503_5_gram475_run : box17503_5_gram473_right.bind (run row17503Orientation.signs 24 0x9076605265716120605297a175a19781703151a850a85198a098619471839543504387a193814381a081908140818031) = box17503_5_gram475_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9076605265716120605297a175a19781703151a850a85198a098619471839543504387a193814381a081908140818031 box17503_5_gram475_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9076605265716120605297a175a19781703151a850a85198a098619471839543 box17503_5_gram475_run8_eq (box17503_5_gram475_run16_eq))

def box17503_5_gram475 : Tree 11 := .close 24 0x9076605265716120605297a175a19781703151a850a85198a098619471839543504387a193814381a081908140818031
private theorem box17503_5_gram475_checked : box17503_5_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram473_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram475_run (by decide +kernel)

def box17503_5_gram473 : Tree 11 := .split 20 0x53a8a38564a771a474a154a190a1a371a941903153a891a851a891a451a47483718387a1a381a081 1 8 (134978309259830) box17503_5_gram474 box17503_5_gram475
private theorem box17503_5_gram473_checked : box17503_5_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram469_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram473_run box17503_5_gram473_left_eq box17503_5_gram473_right_eq box17503_5_gram474_checked box17503_5_gram475_checked

def box17503_5_gram469 : Tree 11 := .split 1 0x91a8 1 10 (107421595418691) box17503_5_gram470 box17503_5_gram473
private theorem box17503_5_gram469_checked : box17503_5_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram463_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram469_run box17503_5_gram469_left_eq box17503_5_gram469_right_eq box17503_5_gram470_checked box17503_5_gram473_checked

def box17503_5_gram463 : Tree 11 := .split 3 0x9381438184a1 8 10 (-158493211937339) box17503_5_gram464 box17503_5_gram469
private theorem box17503_5_gram463_checked : box17503_5_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram461_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram463_run box17503_5_gram463_left_eq box17503_5_gram463_right_eq box17503_5_gram464_checked box17503_5_gram469_checked

def box17503_5_gram461 : Tree 11 := .split 3 0x82a5a28582a5 1 8 (122614586246532) box17503_5_gram462 box17503_5_gram463
private theorem box17503_5_gram461_checked : box17503_5_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram455_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram461_run box17503_5_gram461_left_eq box17503_5_gram461_right_eq box17503_5_gram462_checked box17503_5_gram463_checked

def box17503_5_gram455 : Tree 11 := .split 0 0x0 8 10 (-171261116067001) box17503_5_gram456 box17503_5_gram461
private theorem box17503_5_gram455_checked : box17503_5_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram454_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram455_run box17503_5_gram455_left_eq box17503_5_gram455_right_eq box17503_5_gram456_checked box17503_5_gram461_checked

private def box17503_5_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram454_right.bind (run row17503Orientation.signs 2 0x91a484a1))).map Grid.toRows)
private def box17503_5_gram476_run0 : Option (Grid 11) := box17503_5_gram476_run0Rows.map Grid.ofRows
private theorem box17503_5_gram476_run0_eq : (box17503_5_gram454_right.bind (run row17503Orientation.signs 2 0x91a484a1)) = box17503_5_gram476_run0 := by decide +kernel

private theorem box17503_5_gram476_run : box17503_5_gram454_right.bind (run row17503Orientation.signs 2 0x91a484a1) = box17503_5_gram476_run0 :=
  box17503_5_gram476_run0_eq

private def box17503_5_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram476_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram476_left : Option (Grid 11) := box17503_5_gram476_leftRows.map Grid.ofRows
private theorem box17503_5_gram476_left_eq : splitChild? row17503Orientation.signs box17503_5_gram476_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram476_left := by decide +kernel

private def box17503_5_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram476_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram476_right : Option (Grid 11) := box17503_5_gram476_rightRows.map Grid.ofRows
private theorem box17503_5_gram476_right_eq : splitChild? row17503Orientation.signs box17503_5_gram476_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram476_right := by decide +kernel

private def box17503_5_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram476_left.bind (run row17503Orientation.signs 5 0x619464a961a9a94191a8))).map Grid.toRows)
private def box17503_5_gram477_run0 : Option (Grid 11) := box17503_5_gram477_run0Rows.map Grid.ofRows
private theorem box17503_5_gram477_run0_eq : (box17503_5_gram476_left.bind (run row17503Orientation.signs 5 0x619464a961a9a94191a8)) = box17503_5_gram477_run0 := by decide +kernel

private theorem box17503_5_gram477_run : box17503_5_gram476_left.bind (run row17503Orientation.signs 5 0x619464a961a9a94191a8) = box17503_5_gram477_run0 :=
  box17503_5_gram477_run0_eq

private def box17503_5_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram477_run0 0 0 1 8 (121269164463429) false).map Grid.toRows)
private def box17503_5_gram477_left : Option (Grid 11) := box17503_5_gram477_leftRows.map Grid.ofRows
private theorem box17503_5_gram477_left_eq : splitChild? row17503Orientation.signs box17503_5_gram477_run0 0 0 1 8 (121269164463429) false = box17503_5_gram477_left := by decide +kernel

private def box17503_5_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram477_run0 0 0 1 8 (121269164463429) true).map Grid.toRows)
private def box17503_5_gram477_right : Option (Grid 11) := box17503_5_gram477_rightRows.map Grid.ofRows
private theorem box17503_5_gram477_right_eq : splitChild? row17503Orientation.signs box17503_5_gram477_run0 0 0 1 8 (121269164463429) true = box17503_5_gram477_right := by decide +kernel

private def box17503_5_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram477_left.bind (run row17503Orientation.signs 8 0xa852a271827172612180718387a18031))).map Grid.toRows)
private def box17503_5_gram478_run0 : Option (Grid 11) := box17503_5_gram478_run0Rows.map Grid.ofRows
private theorem box17503_5_gram478_run0_eq : (box17503_5_gram477_left.bind (run row17503Orientation.signs 8 0xa852a271827172612180718387a18031)) = box17503_5_gram478_run0 := by decide +kernel

private theorem box17503_5_gram478_run : box17503_5_gram477_left.bind (run row17503Orientation.signs 8 0xa852a271827172612180718387a18031) = box17503_5_gram478_run0 :=
  box17503_5_gram478_run0_eq

def box17503_5_gram478 : Tree 11 := .close 8 0xa852a271827172612180718387a18031
private theorem box17503_5_gram478_checked : box17503_5_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram477_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram478_run (by decide +kernel)

private def box17503_5_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram477_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_5_gram479_run0 : Option (Grid 11) := box17503_5_gram479_run0Rows.map Grid.ofRows
private theorem box17503_5_gram479_run0_eq : (box17503_5_gram477_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_5_gram479_run0 := by decide +kernel

private theorem box17503_5_gram479_run : box17503_5_gram477_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_5_gram479_run0 :=
  box17503_5_gram479_run0_eq

def box17503_5_gram479 : Tree 11 := .close 1 0x91a8
private theorem box17503_5_gram479_checked : box17503_5_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram477_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram479_run (by decide +kernel)

def box17503_5_gram477 : Tree 11 := .split 5 0x619464a961a9a94191a8 1 8 (121269164463429) box17503_5_gram478 box17503_5_gram479
private theorem box17503_5_gram477_checked : box17503_5_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram476_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram477_run box17503_5_gram477_left_eq box17503_5_gram477_right_eq box17503_5_gram478_checked box17503_5_gram479_checked

private def box17503_5_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram476_right.bind (run row17503Orientation.signs 3 0x82a591a8a285))).map Grid.toRows)
private def box17503_5_gram480_run0 : Option (Grid 11) := box17503_5_gram480_run0Rows.map Grid.ofRows
private theorem box17503_5_gram480_run0_eq : (box17503_5_gram476_right.bind (run row17503Orientation.signs 3 0x82a591a8a285)) = box17503_5_gram480_run0 := by decide +kernel

private theorem box17503_5_gram480_run : box17503_5_gram476_right.bind (run row17503Orientation.signs 3 0x82a591a8a285) = box17503_5_gram480_run0 :=
  box17503_5_gram480_run0_eq

private def box17503_5_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram480_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram480_left : Option (Grid 11) := box17503_5_gram480_leftRows.map Grid.ofRows
private theorem box17503_5_gram480_left_eq : splitChild? row17503Orientation.signs box17503_5_gram480_run0 0 0 1 8 (122614586246532) false = box17503_5_gram480_left := by decide +kernel

private def box17503_5_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram480_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram480_right : Option (Grid 11) := box17503_5_gram480_rightRows.map Grid.ofRows
private theorem box17503_5_gram480_right_eq : splitChild? row17503Orientation.signs box17503_5_gram480_run0 0 0 1 8 (122614586246532) true = box17503_5_gram480_right := by decide +kernel

private def box17503_5_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram480_left.bind (run row17503Orientation.signs 8 0x21766194718391a272a1a94187216480218061207296a28591a28692976292a172a182312180729682a5a28592818231321092a12180a98140818031))).map Grid.toRows)
private def box17503_5_gram481_run0 : Option (Grid 11) := box17503_5_gram481_run0Rows.map Grid.ofRows
private theorem box17503_5_gram481_run0_eq : (box17503_5_gram480_left.bind (run row17503Orientation.signs 8 0x21766194718391a272a1a94187216480218061207296a28591a28692976292a172a182312180729682a5a28592818231321092a12180a98140818031)) = box17503_5_gram481_run0 := by decide +kernel

private def box17503_5_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram481_run0.bind (run row17503Orientation.signs 8 0x21766194718391a272a1a94187216480218061207296a28591a28692976292a172a182312180729682a5a285))).map Grid.toRows)
private def box17503_5_gram481_run8 : Option (Grid 11) := box17503_5_gram481_run8Rows.map Grid.ofRows
private theorem box17503_5_gram481_run8_eq : (box17503_5_gram481_run0.bind (run row17503Orientation.signs 8 0x21766194718391a272a1a94187216480218061207296a28591a28692976292a172a182312180729682a5a285)) = box17503_5_gram481_run8 := by decide +kernel

private def box17503_5_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram481_run8.bind (run row17503Orientation.signs 8 0x21766194718391a272a1a94187216480218061207296a28591a28692))).map Grid.toRows)
private def box17503_5_gram481_run16 : Option (Grid 11) := box17503_5_gram481_run16Rows.map Grid.ofRows
private theorem box17503_5_gram481_run16_eq : (box17503_5_gram481_run8.bind (run row17503Orientation.signs 8 0x21766194718391a272a1a94187216480218061207296a28591a28692)) = box17503_5_gram481_run16 := by decide +kernel

private def box17503_5_gram481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram481_run16.bind (run row17503Orientation.signs 6 0x21766194718391a272a1a941))).map Grid.toRows)
private def box17503_5_gram481_run24 : Option (Grid 11) := box17503_5_gram481_run24Rows.map Grid.ofRows
private theorem box17503_5_gram481_run24_eq : (box17503_5_gram481_run16.bind (run row17503Orientation.signs 6 0x21766194718391a272a1a941)) = box17503_5_gram481_run24 := by decide +kernel

private theorem box17503_5_gram481_run : box17503_5_gram480_left.bind (run row17503Orientation.signs 30 0x21766194718391a272a1a94187216480218061207296a28591a28692976292a172a182312180729682a5a28592818231321092a12180a98140818031) = box17503_5_gram481_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21766194718391a272a1a94187216480218061207296a28591a28692976292a172a182312180729682a5a28592818231321092a12180a98140818031 box17503_5_gram481_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21766194718391a272a1a94187216480218061207296a28591a28692976292a172a182312180729682a5a285 box17503_5_gram481_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194718391a272a1a94187216480218061207296a28591a28692 box17503_5_gram481_run16_eq (box17503_5_gram481_run24_eq)))

def box17503_5_gram481 : Tree 11 := .close 30 0x21766194718391a272a1a94187216480218061207296a28591a28692976292a172a182312180729682a5a28592818231321092a12180a98140818031
private theorem box17503_5_gram481_checked : box17503_5_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram480_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram481_run (by decide +kernel)

private def box17503_5_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram480_right.bind (run row17503Orientation.signs 8 0x519895a353a89381a371a94175a891a8718387a1))).map Grid.toRows)
private def box17503_5_gram482_run0 : Option (Grid 11) := box17503_5_gram482_run0Rows.map Grid.ofRows
private theorem box17503_5_gram482_run0_eq : (box17503_5_gram480_right.bind (run row17503Orientation.signs 8 0x519895a353a89381a371a94175a891a8718387a1)) = box17503_5_gram482_run0 := by decide +kernel

private def box17503_5_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram482_run0.bind (run row17503Orientation.signs 2 0x519895a3))).map Grid.toRows)
private def box17503_5_gram482_run8 : Option (Grid 11) := box17503_5_gram482_run8Rows.map Grid.ofRows
private theorem box17503_5_gram482_run8_eq : (box17503_5_gram482_run0.bind (run row17503Orientation.signs 2 0x519895a3)) = box17503_5_gram482_run8 := by decide +kernel

private theorem box17503_5_gram482_run : box17503_5_gram480_right.bind (run row17503Orientation.signs 10 0x519895a353a89381a371a94175a891a8718387a1) = box17503_5_gram482_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x519895a353a89381a371a94175a891a8718387a1 box17503_5_gram482_run0_eq (box17503_5_gram482_run8_eq)

private def box17503_5_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram482_run8 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram482_left : Option (Grid 11) := box17503_5_gram482_leftRows.map Grid.ofRows
private theorem box17503_5_gram482_left_eq : splitChild? row17503Orientation.signs box17503_5_gram482_run8 0 0 1 10 (132957403678015) false = box17503_5_gram482_left := by decide +kernel

private def box17503_5_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram482_run8 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram482_right : Option (Grid 11) := box17503_5_gram482_rightRows.map Grid.ofRows
private theorem box17503_5_gram482_right_eq : splitChild? row17503Orientation.signs box17503_5_gram482_run8 0 0 1 10 (132957403678015) true = box17503_5_gram482_right := by decide +kernel

private def box17503_5_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram482_left.bind (run row17503Orientation.signs 7 0x312032a921a99276725197a175a1))).map Grid.toRows)
private def box17503_5_gram483_run0 : Option (Grid 11) := box17503_5_gram483_run0Rows.map Grid.ofRows
private theorem box17503_5_gram483_run0_eq : (box17503_5_gram482_left.bind (run row17503Orientation.signs 7 0x312032a921a99276725197a175a1)) = box17503_5_gram483_run0 := by decide +kernel

private theorem box17503_5_gram483_run : box17503_5_gram482_left.bind (run row17503Orientation.signs 7 0x312032a921a99276725197a175a1) = box17503_5_gram483_run0 :=
  box17503_5_gram483_run0_eq

def box17503_5_gram483 : Tree 11 := .close 7 0x312032a921a99276725197a175a1
private theorem box17503_5_gram483_checked : box17503_5_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram482_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram483_run (by decide +kernel)

private def box17503_5_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram482_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a94191a8519891a495a3718387a175a1a371))).map Grid.toRows)
private def box17503_5_gram484_run0 : Option (Grid 11) := box17503_5_gram484_run0Rows.map Grid.ofRows
private theorem box17503_5_gram484_run0_eq : (box17503_5_gram482_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a94191a8519891a495a3718387a175a1a371)) = box17503_5_gram484_run0 := by decide +kernel

private def box17503_5_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram484_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a941))).map Grid.toRows)
private def box17503_5_gram484_run8 : Option (Grid 11) := box17503_5_gram484_run8Rows.map Grid.ofRows
private theorem box17503_5_gram484_run8_eq : (box17503_5_gram484_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a941)) = box17503_5_gram484_run8 := by decide +kernel

private theorem box17503_5_gram484_run : box17503_5_gram482_right.bind (run row17503Orientation.signs 16 0x321032a921a9927697a193817251a94191a8519891a495a3718387a175a1a371) = box17503_5_gram484_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321032a921a9927697a193817251a94191a8519891a495a3718387a175a1a371 box17503_5_gram484_run0_eq (box17503_5_gram484_run8_eq)

def box17503_5_gram484 : Tree 11 := .close 16 0x321032a921a9927697a193817251a94191a8519891a495a3718387a175a1a371
private theorem box17503_5_gram484_checked : box17503_5_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram482_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram484_run (by decide +kernel)

def box17503_5_gram482 : Tree 11 := .split 10 0x519895a353a89381a371a94175a891a8718387a1 1 10 (132957403678015) box17503_5_gram483 box17503_5_gram484
private theorem box17503_5_gram482_checked : box17503_5_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram480_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram482_run box17503_5_gram482_left_eq box17503_5_gram482_right_eq box17503_5_gram483_checked box17503_5_gram484_checked

def box17503_5_gram480 : Tree 11 := .split 3 0x82a591a8a285 1 8 (122614586246532) box17503_5_gram481 box17503_5_gram482
private theorem box17503_5_gram480_checked : box17503_5_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram476_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram480_run box17503_5_gram480_left_eq box17503_5_gram480_right_eq box17503_5_gram481_checked box17503_5_gram482_checked

def box17503_5_gram476 : Tree 11 := .split 2 0x91a484a1 8 10 (-171261116067001) box17503_5_gram477 box17503_5_gram480
private theorem box17503_5_gram476_checked : box17503_5_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram454_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram476_run box17503_5_gram476_left_eq box17503_5_gram476_right_eq box17503_5_gram477_checked box17503_5_gram480_checked

def box17503_5_gram454 : Tree 11 := .split 0 0x0 1 10 (120189499548353) box17503_5_gram455 box17503_5_gram476
private theorem box17503_5_gram454_checked : box17503_5_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram453_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram454_run box17503_5_gram454_left_eq box17503_5_gram454_right_eq box17503_5_gram455_checked box17503_5_gram476_checked

private def box17503_5_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram453_right.bind (run row17503Orientation.signs 2 0x91a88431))).map Grid.toRows)
private def box17503_5_gram485_run0 : Option (Grid 11) := box17503_5_gram485_run0Rows.map Grid.ofRows
private theorem box17503_5_gram485_run0_eq : (box17503_5_gram453_right.bind (run row17503Orientation.signs 2 0x91a88431)) = box17503_5_gram485_run0 := by decide +kernel

private theorem box17503_5_gram485_run : box17503_5_gram453_right.bind (run row17503Orientation.signs 2 0x91a88431) = box17503_5_gram485_run0 :=
  box17503_5_gram485_run0_eq

private def box17503_5_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram485_run0 0 0 1 10 (120189499548353) false).map Grid.toRows)
private def box17503_5_gram485_left : Option (Grid 11) := box17503_5_gram485_leftRows.map Grid.ofRows
private theorem box17503_5_gram485_left_eq : splitChild? row17503Orientation.signs box17503_5_gram485_run0 0 0 1 10 (120189499548353) false = box17503_5_gram485_left := by decide +kernel

private def box17503_5_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram485_run0 0 0 1 10 (120189499548353) true).map Grid.toRows)
private def box17503_5_gram485_right : Option (Grid 11) := box17503_5_gram485_rightRows.map Grid.ofRows
private theorem box17503_5_gram485_right_eq : splitChild? row17503Orientation.signs box17503_5_gram485_run0 0 0 1 10 (120189499548353) true = box17503_5_gram485_right := by decide +kernel

private def box17503_5_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram485_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_5_gram486_run0 : Option (Grid 11) := box17503_5_gram486_run0Rows.map Grid.ofRows
private theorem box17503_5_gram486_run0_eq : (box17503_5_gram485_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_5_gram486_run0 := by decide +kernel

private theorem box17503_5_gram486_run : box17503_5_gram485_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_5_gram486_run0 :=
  box17503_5_gram486_run0_eq

private def box17503_5_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram486_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram486_left : Option (Grid 11) := box17503_5_gram486_leftRows.map Grid.ofRows
private theorem box17503_5_gram486_left_eq : splitChild? row17503Orientation.signs box17503_5_gram486_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram486_left := by decide +kernel

private def box17503_5_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram486_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram486_right : Option (Grid 11) := box17503_5_gram486_rightRows.map Grid.ofRows
private theorem box17503_5_gram486_right_eq : splitChild? row17503Orientation.signs box17503_5_gram486_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram486_right := by decide +kernel

private def box17503_5_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram486_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_5_gram487_run0 : Option (Grid 11) := box17503_5_gram487_run0Rows.map Grid.ofRows
private theorem box17503_5_gram487_run0_eq : (box17503_5_gram486_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_5_gram487_run0 := by decide +kernel

private theorem box17503_5_gram487_run : box17503_5_gram486_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_5_gram487_run0 :=
  box17503_5_gram487_run0_eq

def box17503_5_gram487 : Tree 11 := .close 1 0x91a8
private theorem box17503_5_gram487_checked : box17503_5_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram486_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram487_run (by decide +kernel)

private def box17503_5_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram486_right.bind (run row17503Orientation.signs 2 0xa9419031))).map Grid.toRows)
private def box17503_5_gram488_run0 : Option (Grid 11) := box17503_5_gram488_run0Rows.map Grid.ofRows
private theorem box17503_5_gram488_run0_eq : (box17503_5_gram486_right.bind (run row17503Orientation.signs 2 0xa9419031)) = box17503_5_gram488_run0 := by decide +kernel

private theorem box17503_5_gram488_run : box17503_5_gram486_right.bind (run row17503Orientation.signs 2 0xa9419031) = box17503_5_gram488_run0 :=
  box17503_5_gram488_run0_eq

private def box17503_5_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram488_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram488_left : Option (Grid 11) := box17503_5_gram488_leftRows.map Grid.ofRows
private theorem box17503_5_gram488_left_eq : splitChild? row17503Orientation.signs box17503_5_gram488_run0 0 0 1 8 (172069478299726) false = box17503_5_gram488_left := by decide +kernel

private def box17503_5_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram488_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram488_right : Option (Grid 11) := box17503_5_gram488_rightRows.map Grid.ofRows
private theorem box17503_5_gram488_right_eq : splitChild? row17503Orientation.signs box17503_5_gram488_run0 0 0 1 8 (172069478299726) true = box17503_5_gram488_right := by decide +kernel

private def box17503_5_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram488_left.bind (run row17503Orientation.signs 8 0x403143819081a3717483718387a184a190a14381a0818031))).map Grid.toRows)
private def box17503_5_gram489_run0 : Option (Grid 11) := box17503_5_gram489_run0Rows.map Grid.ofRows
private theorem box17503_5_gram489_run0_eq : (box17503_5_gram488_left.bind (run row17503Orientation.signs 8 0x403143819081a3717483718387a184a190a14381a0818031)) = box17503_5_gram489_run0 := by decide +kernel

private def box17503_5_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram489_run0.bind (run row17503Orientation.signs 4 0x403143819081a371))).map Grid.toRows)
private def box17503_5_gram489_run8 : Option (Grid 11) := box17503_5_gram489_run8Rows.map Grid.ofRows
private theorem box17503_5_gram489_run8_eq : (box17503_5_gram489_run0.bind (run row17503Orientation.signs 4 0x403143819081a371)) = box17503_5_gram489_run8 := by decide +kernel

private theorem box17503_5_gram489_run : box17503_5_gram488_left.bind (run row17503Orientation.signs 12 0x403143819081a3717483718387a184a190a14381a0818031) = box17503_5_gram489_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x403143819081a3717483718387a184a190a14381a0818031 box17503_5_gram489_run0_eq (box17503_5_gram489_run8_eq)

private def box17503_5_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram489_run8 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram489_left : Option (Grid 11) := box17503_5_gram489_leftRows.map Grid.ofRows
private theorem box17503_5_gram489_left_eq : splitChild? row17503Orientation.signs box17503_5_gram489_run8 0 0 8 10 (-158493211937339) false = box17503_5_gram489_left := by decide +kernel

private def box17503_5_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram489_run8 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram489_right : Option (Grid 11) := box17503_5_gram489_rightRows.map Grid.ofRows
private theorem box17503_5_gram489_right_eq : splitChild? row17503Orientation.signs box17503_5_gram489_run8 0 0 8 10 (-158493211937339) true = box17503_5_gram489_right := by decide +kernel

private def box17503_5_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram489_left.bind (run row17503Orientation.signs 8 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a38595a397a170a193814381a94175a853a891a851a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram490_run0 : Option (Grid 11) := box17503_5_gram490_run0Rows.map Grid.ofRows
private theorem box17503_5_gram490_run0_eq : (box17503_5_gram489_left.bind (run row17503Orientation.signs 8 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a38595a397a170a193814381a94175a853a891a851a8718387a184a140a1a381a081)) = box17503_5_gram490_run0 := by decide +kernel

private def box17503_5_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram490_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a38595a397a170a193814381a94175a853a8))).map Grid.toRows)
private def box17503_5_gram490_run8 : Option (Grid 11) := box17503_5_gram490_run8Rows.map Grid.ofRows
private theorem box17503_5_gram490_run8_eq : (box17503_5_gram490_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a38595a397a170a193814381a94175a853a8)) = box17503_5_gram490_run8 := by decide +kernel

private def box17503_5_gram490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram490_run8.bind (run row17503Orientation.signs 8 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a385))).map Grid.toRows)
private def box17503_5_gram490_run16 : Option (Grid 11) := box17503_5_gram490_run16Rows.map Grid.ofRows
private theorem box17503_5_gram490_run16_eq : (box17503_5_gram490_run8.bind (run row17503Orientation.signs 8 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a385)) = box17503_5_gram490_run16 := by decide +kernel

private def box17503_5_gram490_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram490_run16.bind (run row17503Orientation.signs 8 0x80646052657186906480612061a990766052a6718671657161945043))).map Grid.toRows)
private def box17503_5_gram490_run24 : Option (Grid 11) := box17503_5_gram490_run24Rows.map Grid.ofRows
private theorem box17503_5_gram490_run24_eq : (box17503_5_gram490_run16.bind (run row17503Orientation.signs 8 0x80646052657186906480612061a990766052a6718671657161945043)) = box17503_5_gram490_run24 := by decide +kernel

private def box17503_5_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram490_run24.bind (run row17503Orientation.signs 6 0x806460526571869064806120))).map Grid.toRows)
private def box17503_5_gram490_run32 : Option (Grid 11) := box17503_5_gram490_run32Rows.map Grid.ofRows
private theorem box17503_5_gram490_run32_eq : (box17503_5_gram490_run24.bind (run row17503Orientation.signs 6 0x806460526571869064806120)) = box17503_5_gram490_run32 := by decide +kernel

private theorem box17503_5_gram490_run : box17503_5_gram489_left.bind (run row17503Orientation.signs 38 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a38595a397a170a193814381a94175a853a891a851a8718387a184a140a1a381a081) = box17503_5_gram490_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a38595a397a170a193814381a94175a853a891a851a8718387a184a140a1a381a081 box17503_5_gram490_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a38595a397a170a193814381a94175a853a8 box17503_5_gram490_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a385 box17503_5_gram490_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80646052657186906480612061a990766052a6718671657161945043 box17503_5_gram490_run24_eq (box17503_5_gram490_run32_eq))))

def box17503_5_gram490 : Tree 11 := .close 38 0x80646052657186906480612061a990766052a671867165716194504354a1403164a961a953a85198a697a38595a397a170a193814381a94175a853a891a851a8718387a184a140a1a381a081
private theorem box17503_5_gram490_checked : box17503_5_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram489_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram490_run (by decide +kernel)

private def box17503_5_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram489_right.bind (run row17503Orientation.signs 5 0x53a8a385938153a851a8))).map Grid.toRows)
private def box17503_5_gram491_run0 : Option (Grid 11) := box17503_5_gram491_run0Rows.map Grid.ofRows
private theorem box17503_5_gram491_run0_eq : (box17503_5_gram489_right.bind (run row17503Orientation.signs 5 0x53a8a385938153a851a8)) = box17503_5_gram491_run0 := by decide +kernel

private theorem box17503_5_gram491_run : box17503_5_gram489_right.bind (run row17503Orientation.signs 5 0x53a8a385938153a851a8) = box17503_5_gram491_run0 :=
  box17503_5_gram491_run0_eq

private def box17503_5_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram491_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram491_left : Option (Grid 11) := box17503_5_gram491_leftRows.map Grid.ofRows
private theorem box17503_5_gram491_left_eq : splitChild? row17503Orientation.signs box17503_5_gram491_run0 0 0 1 10 (107421595418691) false = box17503_5_gram491_left := by decide +kernel

private def box17503_5_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram491_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram491_right : Option (Grid 11) := box17503_5_gram491_rightRows.map Grid.ofRows
private theorem box17503_5_gram491_right_eq : splitChild? row17503Orientation.signs box17503_5_gram491_run0 0 0 1 10 (107421595418691) true = box17503_5_gram491_right := by decide +kernel

private def box17503_5_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram491_left.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37153a851a8519871a4954384a174a154a140a1a371a941))).map Grid.toRows)
private def box17503_5_gram492_run0 : Option (Grid 11) := box17503_5_gram492_run0Rows.map Grid.ofRows
private theorem box17503_5_gram492_run0_eq : (box17503_5_gram491_left.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37153a851a8519871a4954384a174a154a140a1a371a941)) = box17503_5_gram492_run0 := by decide +kernel

private def box17503_5_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram492_run0.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37153a851a85198))).map Grid.toRows)
private def box17503_5_gram492_run8 : Option (Grid 11) := box17503_5_gram492_run8Rows.map Grid.ofRows
private theorem box17503_5_gram492_run8_eq : (box17503_5_gram492_run0.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37153a851a85198)) = box17503_5_gram492_run8 := by decide +kernel

private def box17503_5_gram492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram492_run8.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a771839543))).map Grid.toRows)
private def box17503_5_gram492_run16 : Option (Grid 11) := box17503_5_gram492_run16Rows.map Grid.ofRows
private theorem box17503_5_gram492_run16_eq : (box17503_5_gram492_run8.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a771839543)) = box17503_5_gram492_run16 := by decide +kernel

private def box17503_5_gram492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram492_run16.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1))).map Grid.toRows)
private def box17503_5_gram492_run24 : Option (Grid 11) := box17503_5_gram492_run24Rows.map Grid.ofRows
private theorem box17503_5_gram492_run24_eq : (box17503_5_gram492_run16.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1)) = box17503_5_gram492_run24 := by decide +kernel

private def box17503_5_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram492_run24.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697))).map Grid.toRows)
private def box17503_5_gram492_run32 : Option (Grid 11) := box17503_5_gram492_run32Rows.map Grid.ofRows
private theorem box17503_5_gram492_run32_eq : (box17503_5_gram492_run24.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697)) = box17503_5_gram492_run32 := by decide +kernel

private def box17503_5_gram492_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram492_run32.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043))).map Grid.toRows)
private def box17503_5_gram492_run40 : Option (Grid 11) := box17503_5_gram492_run40Rows.map Grid.ofRows
private theorem box17503_5_gram492_run40_eq : (box17503_5_gram492_run32.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043)) = box17503_5_gram492_run40 := by decide +kernel

private def box17503_5_gram492_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram492_run40.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a6716571648061205198954350436052))).map Grid.toRows)
private def box17503_5_gram492_run48 : Option (Grid 11) := box17503_5_gram492_run48Rows.map Grid.ofRows
private theorem box17503_5_gram492_run48_eq : (box17503_5_gram492_run40.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1a6716571648061205198954350436052)) = box17503_5_gram492_run48 := by decide +kernel

private def box17503_5_gram492_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram492_run48.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1))).map Grid.toRows)
private def box17503_5_gram492_run56 : Option (Grid 11) := box17503_5_gram492_run56Rows.map Grid.ofRows
private theorem box17503_5_gram492_run56_eq : (box17503_5_gram492_run48.bind (run row17503Orientation.signs 8 0x907670a5a0855062605260a1a6716571612097a66194605275a1)) = box17503_5_gram492_run56 := by decide +kernel

private def box17503_5_gram492_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram492_run56.bind (run row17503Orientation.signs 5 0x907670a5a08550626052))).map Grid.toRows)
private def box17503_5_gram492_run64 : Option (Grid 11) := box17503_5_gram492_run64Rows.map Grid.ofRows
private theorem box17503_5_gram492_run64_eq : (box17503_5_gram492_run56.bind (run row17503Orientation.signs 5 0x907670a5a08550626052)) = box17503_5_gram492_run64 := by decide +kernel

private theorem box17503_5_gram492_run : box17503_5_gram491_left.bind (run row17503Orientation.signs 69 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37153a851a8519871a4954384a174a154a140a1a371a941) = box17503_5_gram492_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37153a851a8519871a4954384a174a154a140a1a371a941 box17503_5_gram492_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37153a851a85198 box17503_5_gram492_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a771839543 box17503_5_gram492_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1 box17503_5_gram492_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697 box17503_5_gram492_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043 box17503_5_gram492_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x907670a5a0855062605260a1a6716571612097a66194605275a1a6716571648061205198954350436052 box17503_5_gram492_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x907670a5a0855062605260a1a6716571612097a66194605275a1 box17503_5_gram492_run56_eq (box17503_5_gram492_run64_eq))))))))

def box17503_5_gram492 : Tree 11 := .close 69 0x907670a5a0855062605260a1a6716571612097a66194605275a1a671657164806120519895435043605275a154a1657161205198619495435043605275a154a1657153a8519864a7a697a38561949543504397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37153a851a8519871a4954384a174a154a140a1a371a941
private theorem box17503_5_gram492_checked : box17503_5_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram491_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram492_run (by decide +kernel)

private def box17503_5_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram491_right.bind (run row17503Orientation.signs 8 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a94164a975a853a891a851a891a471a451a495a3718387a184a174a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram493_run0 : Option (Grid 11) := box17503_5_gram493_run0Rows.map Grid.ofRows
private theorem box17503_5_gram493_run0_eq : (box17503_5_gram491_right.bind (run row17503Orientation.signs 8 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a94164a975a853a891a851a891a471a451a495a3718387a184a174a140a1a381a081)) = box17503_5_gram493_run0 := by decide +kernel

private def box17503_5_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram493_run0.bind (run row17503Orientation.signs 8 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a94164a975a853a891a851a891a471a451a4))).map Grid.toRows)
private def box17503_5_gram493_run8 : Option (Grid 11) := box17503_5_gram493_run8Rows.map Grid.ofRows
private theorem box17503_5_gram493_run8_eq : (box17503_5_gram493_run0.bind (run row17503Orientation.signs 8 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a94164a975a853a891a851a891a471a451a4)) = box17503_5_gram493_run8 := by decide +kernel

private def box17503_5_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram493_run8.bind (run row17503Orientation.signs 8 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a941))).map Grid.toRows)
private def box17503_5_gram493_run16 : Option (Grid 11) := box17503_5_gram493_run16Rows.map Grid.ofRows
private theorem box17503_5_gram493_run16_eq : (box17503_5_gram493_run8.bind (run row17503Orientation.signs 8 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a941)) = box17503_5_gram493_run16 := by decide +kernel

private def box17503_5_gram493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram493_run16.bind (run row17503Orientation.signs 8 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194))).map Grid.toRows)
private def box17503_5_gram493_run24 : Option (Grid 11) := box17503_5_gram493_run24Rows.map Grid.ofRows
private theorem box17503_5_gram493_run24_eq : (box17503_5_gram493_run16.bind (run row17503Orientation.signs 8 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194)) = box17503_5_gram493_run24 := by decide +kernel

private def box17503_5_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram493_run24.bind (run row17503Orientation.signs 8 0x7261725121a061205120a21061a951985098a09690766052))).map Grid.toRows)
private def box17503_5_gram493_run32 : Option (Grid 11) := box17503_5_gram493_run32Rows.map Grid.ofRows
private theorem box17503_5_gram493_run32_eq : (box17503_5_gram493_run24.bind (run row17503Orientation.signs 8 0x7261725121a061205120a21061a951985098a09690766052)) = box17503_5_gram493_run32 := by decide +kernel

private def box17503_5_gram493_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram493_run32.bind (run row17503Orientation.signs 4 0x7261725121a06120))).map Grid.toRows)
private def box17503_5_gram493_run40 : Option (Grid 11) := box17503_5_gram493_run40Rows.map Grid.ofRows
private theorem box17503_5_gram493_run40_eq : (box17503_5_gram493_run32.bind (run row17503Orientation.signs 4 0x7261725121a06120)) = box17503_5_gram493_run40 := by decide +kernel

private theorem box17503_5_gram493_run : box17503_5_gram491_right.bind (run row17503Orientation.signs 44 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a94164a975a853a891a851a891a471a451a495a3718387a184a174a140a1a381a081) = box17503_5_gram493_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a94164a975a853a891a851a891a471a451a495a3718387a184a174a140a1a381a081 box17503_5_gram493_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a94164a975a853a891a851a891a471a451a4 box17503_5_gram493_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a941 box17503_5_gram493_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194 box17503_5_gram493_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x7261725121a061205120a21061a951985098a09690766052 box17503_5_gram493_run32_eq (box17503_5_gram493_run40_eq)))))

def box17503_5_gram493 : Tree 11 := .close 44 0x7261725121a061205120a21061a951985098a0969076605275a1a671657161a995a85198a6976194504397a195a154a170a143819081a94164a975a853a891a851a891a471a451a495a3718387a184a174a140a1a381a081
private theorem box17503_5_gram493_checked : box17503_5_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram491_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram493_run (by decide +kernel)

def box17503_5_gram491 : Tree 11 := .split 5 0x53a8a385938153a851a8 1 10 (107421595418691) box17503_5_gram492 box17503_5_gram493
private theorem box17503_5_gram491_checked : box17503_5_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram489_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram491_run box17503_5_gram491_left_eq box17503_5_gram491_right_eq box17503_5_gram492_checked box17503_5_gram493_checked

def box17503_5_gram489 : Tree 11 := .split 12 0x403143819081a3717483718387a184a190a14381a0818031 8 10 (-158493211937339) box17503_5_gram490 box17503_5_gram491
private theorem box17503_5_gram489_checked : box17503_5_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram488_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram489_run box17503_5_gram489_left_eq box17503_5_gram489_right_eq box17503_5_gram490_checked box17503_5_gram491_checked

private def box17503_5_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram488_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_5_gram494_run0 : Option (Grid 11) := box17503_5_gram494_run0Rows.map Grid.ofRows
private theorem box17503_5_gram494_run0_eq : (box17503_5_gram488_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_5_gram494_run0 := by decide +kernel

private theorem box17503_5_gram494_run : box17503_5_gram488_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_5_gram494_run0 :=
  box17503_5_gram494_run0_eq

def box17503_5_gram494 : Tree 11 := .close 2 0x41a88431
private theorem box17503_5_gram494_checked : box17503_5_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram488_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram494_run (by decide +kernel)

def box17503_5_gram488 : Tree 11 := .split 2 0xa9419031 1 8 (172069478299726) box17503_5_gram489 box17503_5_gram494
private theorem box17503_5_gram488_checked : box17503_5_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram486_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram488_run box17503_5_gram488_left_eq box17503_5_gram488_right_eq box17503_5_gram489_checked box17503_5_gram494_checked

def box17503_5_gram486 : Tree 11 := .split 1 0x84a1 8 10 (-171261116067001) box17503_5_gram487 box17503_5_gram488
private theorem box17503_5_gram486_checked : box17503_5_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram485_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram486_run box17503_5_gram486_left_eq box17503_5_gram486_right_eq box17503_5_gram487_checked box17503_5_gram488_checked

private def box17503_5_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram485_right.bind (run row17503Orientation.signs 8 0x715275a17261213032a961a951a85198a697a285a19495a3718397a187a1a891a3919381a94181a953a891a891a461a4a371a941))).map Grid.toRows)
private def box17503_5_gram495_run0 : Option (Grid 11) := box17503_5_gram495_run0Rows.map Grid.ofRows
private theorem box17503_5_gram495_run0_eq : (box17503_5_gram485_right.bind (run row17503Orientation.signs 8 0x715275a17261213032a961a951a85198a697a285a19495a3718397a187a1a891a3919381a94181a953a891a891a461a4a371a941)) = box17503_5_gram495_run0 := by decide +kernel

private def box17503_5_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram495_run0.bind (run row17503Orientation.signs 8 0x715275a17261213032a961a951a85198a697a285a19495a3718397a187a1a891a3919381))).map Grid.toRows)
private def box17503_5_gram495_run8 : Option (Grid 11) := box17503_5_gram495_run8Rows.map Grid.ofRows
private theorem box17503_5_gram495_run8_eq : (box17503_5_gram495_run0.bind (run row17503Orientation.signs 8 0x715275a17261213032a961a951a85198a697a285a19495a3718397a187a1a891a3919381)) = box17503_5_gram495_run8 := by decide +kernel

private def box17503_5_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram495_run8.bind (run row17503Orientation.signs 8 0x715275a17261213032a961a951a85198a697a285))).map Grid.toRows)
private def box17503_5_gram495_run16 : Option (Grid 11) := box17503_5_gram495_run16Rows.map Grid.ofRows
private theorem box17503_5_gram495_run16_eq : (box17503_5_gram495_run8.bind (run row17503Orientation.signs 8 0x715275a17261213032a961a951a85198a697a285)) = box17503_5_gram495_run16 := by decide +kernel

private def box17503_5_gram495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram495_run16.bind (run row17503Orientation.signs 2 0x715275a1))).map Grid.toRows)
private def box17503_5_gram495_run24 : Option (Grid 11) := box17503_5_gram495_run24Rows.map Grid.ofRows
private theorem box17503_5_gram495_run24_eq : (box17503_5_gram495_run16.bind (run row17503Orientation.signs 2 0x715275a1)) = box17503_5_gram495_run24 := by decide +kernel

private theorem box17503_5_gram495_run : box17503_5_gram485_right.bind (run row17503Orientation.signs 26 0x715275a17261213032a961a951a85198a697a285a19495a3718397a187a1a891a3919381a94181a953a891a891a461a4a371a941) = box17503_5_gram495_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x715275a17261213032a961a951a85198a697a285a19495a3718397a187a1a891a3919381a94181a953a891a891a461a4a371a941 box17503_5_gram495_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x715275a17261213032a961a951a85198a697a285a19495a3718397a187a1a891a3919381 box17503_5_gram495_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x715275a17261213032a961a951a85198a697a285 box17503_5_gram495_run16_eq (box17503_5_gram495_run24_eq)))

def box17503_5_gram495 : Tree 11 := .close 26 0x715275a17261213032a961a951a85198a697a285a19495a3718397a187a1a891a3919381a94181a953a891a891a461a4a371a941
private theorem box17503_5_gram495_checked : box17503_5_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram485_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram495_run (by decide +kernel)

def box17503_5_gram485 : Tree 11 := .split 2 0x91a88431 1 10 (120189499548353) box17503_5_gram486 box17503_5_gram495
private theorem box17503_5_gram485_checked : box17503_5_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram453_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram485_run box17503_5_gram485_left_eq box17503_5_gram485_right_eq box17503_5_gram486_checked box17503_5_gram495_checked

def box17503_5_gram453 : Tree 11 := .split 4 0x82a5a28582a5a385 1 8 (147342032273129) box17503_5_gram454 box17503_5_gram485
theorem box17503_5_gram453_checked : box17503_5_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram452_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram453_run box17503_5_gram453_left_eq box17503_5_gram453_right_eq box17503_5_gram454_checked box17503_5_gram485_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
