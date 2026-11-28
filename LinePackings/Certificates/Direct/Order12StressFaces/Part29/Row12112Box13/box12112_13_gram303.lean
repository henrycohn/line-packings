module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_13_gram303_run : box12112_13_gram297_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram297_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram297_right

private def box12112_13_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram297_right 0 0 3 6 (-9263717389197) false).map Grid.toRows)
private def box12112_13_gram303_left : Option (Grid 12) := box12112_13_gram303_leftRows.map Grid.ofRows
private theorem box12112_13_gram303_left_eq : splitChild? row12112Orientation.signs box12112_13_gram297_right 0 0 3 6 (-9263717389197) false = box12112_13_gram303_left := by decide +kernel

private def box12112_13_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram297_right 0 0 3 6 (-9263717389197) true).map Grid.toRows)
private def box12112_13_gram303_right : Option (Grid 12) := box12112_13_gram303_rightRows.map Grid.ofRows
private theorem box12112_13_gram303_right_eq : splitChild? row12112Orientation.signs box12112_13_gram297_right 0 0 3 6 (-9263717389197) true = box12112_13_gram303_right := by decide +kernel

private def box12112_13_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram303_left.bind (run row12112Orientation.signs 5 0x51207263506365326032))).map Grid.toRows)
private def box12112_13_gram304_run0 : Option (Grid 12) := box12112_13_gram304_run0Rows.map Grid.ofRows
private theorem box12112_13_gram304_run0_eq : (box12112_13_gram303_left.bind (run row12112Orientation.signs 5 0x51207263506365326032)) = box12112_13_gram304_run0 := by decide +kernel

private theorem box12112_13_gram304_run : box12112_13_gram303_left.bind (run row12112Orientation.signs 5 0x51207263506365326032) = box12112_13_gram304_run0 :=
  box12112_13_gram304_run0_eq

private def box12112_13_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram304_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram304_left : Option (Grid 12) := box12112_13_gram304_leftRows.map Grid.ofRows
private theorem box12112_13_gram304_left_eq : splitChild? row12112Orientation.signs box12112_13_gram304_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram304_left := by decide +kernel

private def box12112_13_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram304_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram304_right : Option (Grid 12) := box12112_13_gram304_rightRows.map Grid.ofRows
private theorem box12112_13_gram304_right_eq : splitChild? row12112Orientation.signs box12112_13_gram304_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram304_right := by decide +kernel

private theorem box12112_13_gram305_run : box12112_13_gram304_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram304_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram304_left

private def box12112_13_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram304_left 0 0 2 3 (69568927439072) false).map Grid.toRows)
private def box12112_13_gram305_left : Option (Grid 12) := box12112_13_gram305_leftRows.map Grid.ofRows
private theorem box12112_13_gram305_left_eq : splitChild? row12112Orientation.signs box12112_13_gram304_left 0 0 2 3 (69568927439072) false = box12112_13_gram305_left := by decide +kernel

private def box12112_13_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram304_left 0 0 2 3 (69568927439072) true).map Grid.toRows)
private def box12112_13_gram305_right : Option (Grid 12) := box12112_13_gram305_rightRows.map Grid.ofRows
private theorem box12112_13_gram305_right_eq : splitChild? row12112Orientation.signs box12112_13_gram304_left 0 0 2 3 (69568927439072) true = box12112_13_gram305_right := by decide +kernel

private def box12112_13_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram305_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b276b1657683863281327283865281526532613251322130))).map Grid.toRows)
private def box12112_13_gram306_run0 : Option (Grid 12) := box12112_13_gram306_run0Rows.map Grid.ofRows
private theorem box12112_13_gram306_run0_eq : (box12112_13_gram305_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b276b1657683863281327283865281526532613251322130)) = box12112_13_gram306_run0 := by decide +kernel

private theorem box12112_13_gram306_run : box12112_13_gram305_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b276b1657683863281327283865281526532613251322130) = box12112_13_gram306_run0 :=
  box12112_13_gram306_run0_eq

private def box12112_13_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram306_run0 0 0 3 6 (-21243586937877) false).map Grid.toRows)
private def box12112_13_gram306_left : Option (Grid 12) := box12112_13_gram306_leftRows.map Grid.ofRows
private theorem box12112_13_gram306_left_eq : splitChild? row12112Orientation.signs box12112_13_gram306_run0 0 0 3 6 (-21243586937877) false = box12112_13_gram306_left := by decide +kernel

private def box12112_13_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram306_run0 0 0 3 6 (-21243586937877) true).map Grid.toRows)
private def box12112_13_gram306_right : Option (Grid 12) := box12112_13_gram306_rightRows.map Grid.ofRows
private theorem box12112_13_gram306_right_eq : splitChild? row12112Orientation.signs box12112_13_gram306_run0 0 0 3 6 (-21243586937877) true = box12112_13_gram306_right := by decide +kernel

private def box12112_13_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram306_left.bind (run row12112Orientation.signs 5 0x867376b3b263b3726532))).map Grid.toRows)
private def box12112_13_gram307_run0 : Option (Grid 12) := box12112_13_gram307_run0Rows.map Grid.ofRows
private theorem box12112_13_gram307_run0_eq : (box12112_13_gram306_left.bind (run row12112Orientation.signs 5 0x867376b3b263b3726532)) = box12112_13_gram307_run0 := by decide +kernel

private theorem box12112_13_gram307_run : box12112_13_gram306_left.bind (run row12112Orientation.signs 5 0x867376b3b263b3726532) = box12112_13_gram307_run0 :=
  box12112_13_gram307_run0_eq

private def box12112_13_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram307_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram307_left : Option (Grid 12) := box12112_13_gram307_leftRows.map Grid.ofRows
private theorem box12112_13_gram307_left_eq : splitChild? row12112Orientation.signs box12112_13_gram307_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram307_left := by decide +kernel

private def box12112_13_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram307_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram307_right : Option (Grid 12) := box12112_13_gram307_rightRows.map Grid.ofRows
private theorem box12112_13_gram307_right_eq : splitChild? row12112Orientation.signs box12112_13_gram307_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram307_right := by decide +kernel

private def box12112_13_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram307_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a1829182b372b172a2519286a8b5a19472837183b873b563658253829182518286328132))).map Grid.toRows)
private def box12112_13_gram308_run0 : Option (Grid 12) := box12112_13_gram308_run0Rows.map Grid.ofRows
private theorem box12112_13_gram308_run0_eq : (box12112_13_gram307_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a1829182b372b172a2519286a8b5a19472837183b873b563658253829182518286328132)) = box12112_13_gram308_run0 := by decide +kernel

private theorem box12112_13_gram308_run : box12112_13_gram307_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a1829182b372b172a2519286a8b5a19472837183b873b563658253829182518286328132) = box12112_13_gram308_run0 :=
  box12112_13_gram308_run0_eq

def box12112_13_gram308 : Tree 12 := .close 21 0xb1a5a194b563a1829182b372b172a2519286a8b5a19472837183b873b563658253829182518286328132
private theorem box12112_13_gram308_checked : box12112_13_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram308_run (by decide +kernel)

private def box12112_13_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram307_right.bind (run row12112Orientation.signs 20 0xb273b263b321b387b1a5a1947283b873b863b563b2636582538291825182b3728632b13281327281))).map Grid.toRows)
private def box12112_13_gram309_run0 : Option (Grid 12) := box12112_13_gram309_run0Rows.map Grid.ofRows
private theorem box12112_13_gram309_run0_eq : (box12112_13_gram307_right.bind (run row12112Orientation.signs 20 0xb273b263b321b387b1a5a1947283b873b863b563b2636582538291825182b3728632b13281327281)) = box12112_13_gram309_run0 := by decide +kernel

private theorem box12112_13_gram309_run : box12112_13_gram307_right.bind (run row12112Orientation.signs 20 0xb273b263b321b387b1a5a1947283b873b863b563b2636582538291825182b3728632b13281327281) = box12112_13_gram309_run0 :=
  box12112_13_gram309_run0_eq

def box12112_13_gram309 : Tree 12 := .close 20 0xb273b263b321b387b1a5a1947283b873b863b563b2636582538291825182b3728632b13281327281
private theorem box12112_13_gram309_checked : box12112_13_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram307_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram309_run (by decide +kernel)

def box12112_13_gram307 : Tree 12 := .split 5 0x867376b3b263b3726532 2 8 (-101878972027680) box12112_13_gram308 box12112_13_gram309
private theorem box12112_13_gram307_checked : box12112_13_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram306_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram307_run box12112_13_gram307_left_eq box12112_13_gram307_right_eq box12112_13_gram308_checked box12112_13_gram309_checked

private def box12112_13_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram306_right.bind (run row12112Orientation.signs 32 0x758375817521532151ba5386b1a5a1948673b5639182a1526532b13271325132a251b38753869286a285a19476b3b8738673b2639182b372a152b83265325132b38753869286a8b5a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263b3726532538676b38673b26372636532b387538676b3b8738673b863b38776b3b873b863b387b873b863b3728632))).map Grid.toRows)
private def box12112_13_gram310_run0 : Option (Grid 12) := box12112_13_gram310_run0Rows.map Grid.ofRows
private theorem box12112_13_gram310_run0_eq : (box12112_13_gram306_right.bind (run row12112Orientation.signs 32 0x758375817521532151ba5386b1a5a1948673b5639182a1526532b13271325132a251b38753869286a285a19476b3b8738673b2639182b372a152b83265325132b38753869286a8b5a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263b3726532538676b38673b26372636532b387538676b3b8738673b863b38776b3b873b863b387b873b863b3728632)) = box12112_13_gram310_run0 := by decide +kernel

private def box12112_13_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram310_run0.bind (run row12112Orientation.signs 32 0x758375817521532151ba5386b1a5a1948673b5639182a1526532b13271325132a251b38753869286a285a19476b3b8738673b2639182b372a152b83265325132b38753869286a8b5a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b8738673b563b2637263b372b8326532538676b38673))).map Grid.toRows)
private def box12112_13_gram310_run32 : Option (Grid 12) := box12112_13_gram310_run32Rows.map Grid.ofRows
private theorem box12112_13_gram310_run32_eq : (box12112_13_gram310_run0.bind (run row12112Orientation.signs 32 0x758375817521532151ba5386b1a5a1948673b5639182a1526532b13271325132a251b38753869286a285a19476b3b8738673b2639182b372a152b83265325132b38753869286a8b5a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b8738673b563b2637263b372b8326532538676b38673)) = box12112_13_gram310_run32 := by decide +kernel

private def box12112_13_gram310_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram310_run32.bind (run row12112Orientation.signs 29 0x758375817521532151ba5386b1a5a1948673b5639182a1526532b13271325132a251b38753869286a285a19476b3b8738673b2639182b372a152))).map Grid.toRows)
private def box12112_13_gram310_run64 : Option (Grid 12) := box12112_13_gram310_run64Rows.map Grid.ofRows
private theorem box12112_13_gram310_run64_eq : (box12112_13_gram310_run32.bind (run row12112Orientation.signs 29 0x758375817521532151ba5386b1a5a1948673b5639182a1526532b13271325132a251b38753869286a285a19476b3b8738673b2639182b372a152)) = box12112_13_gram310_run64 := by decide +kernel

private theorem box12112_13_gram310_run : box12112_13_gram306_right.bind (run row12112Orientation.signs 93 0x758375817521532151ba5386b1a5a1948673b5639182a1526532b13271325132a251b38753869286a285a19476b3b8738673b2639182b372a152b83265325132b38753869286a8b5a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263b3726532538676b38673b26372636532b387538676b3b8738673b863b38776b3b873b863b387b873b863b3728632) = box12112_13_gram310_run64 :=
  run_from_eq row12112Orientation.signs 32 61 0x758375817521532151ba5386b1a5a1948673b5639182a1526532b13271325132a251b38753869286a285a19476b3b8738673b2639182b372a152b83265325132b38753869286a8b5a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263b3726532538676b38673b26372636532b387538676b3b8738673b863b38776b3b873b863b387b873b863b3728632 box12112_13_gram310_run0_eq (run_from_eq row12112Orientation.signs 32 29 0x758375817521532151ba5386b1a5a1948673b5639182a1526532b13271325132a251b38753869286a285a19476b3b8738673b2639182b372a152b83265325132b38753869286a8b5a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b8738673b563b2637263b372b8326532538676b38673 box12112_13_gram310_run32_eq (box12112_13_gram310_run64_eq))

def box12112_13_gram310 : Tree 12 := .close 93 0x758375817521532151ba5386b1a5a1948673b5639182a1526532b13271325132a251b38753869286a285a19476b3b8738673b2639182b372a152b83265325132b38753869286a8b5a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263b3726532538676b38673b26372636532b387538676b3b8738673b863b38776b3b873b863b387b873b863b3728632
private theorem box12112_13_gram310_checked : box12112_13_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram306_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram310_run (by decide +kernel)

def box12112_13_gram306 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b276b1657683863281327283865281526532613251322130 3 6 (-21243586937877) box12112_13_gram307 box12112_13_gram310
private theorem box12112_13_gram306_checked : box12112_13_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram305_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram306_run box12112_13_gram306_left_eq box12112_13_gram306_right_eq box12112_13_gram307_checked box12112_13_gram310_checked

private def box12112_13_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram305_right.bind (run row12112Orientation.signs 4 0x9271728351322130))).map Grid.toRows)
private def box12112_13_gram311_run0 : Option (Grid 12) := box12112_13_gram311_run0Rows.map Grid.ofRows
private theorem box12112_13_gram311_run0_eq : (box12112_13_gram305_right.bind (run row12112Orientation.signs 4 0x9271728351322130)) = box12112_13_gram311_run0 := by decide +kernel

private theorem box12112_13_gram311_run : box12112_13_gram305_right.bind (run row12112Orientation.signs 4 0x9271728351322130) = box12112_13_gram311_run0 :=
  box12112_13_gram311_run0_eq

private def box12112_13_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram311_run0 0 0 3 6 (-21243586937877) false).map Grid.toRows)
private def box12112_13_gram311_left : Option (Grid 12) := box12112_13_gram311_leftRows.map Grid.ofRows
private theorem box12112_13_gram311_left_eq : splitChild? row12112Orientation.signs box12112_13_gram311_run0 0 0 3 6 (-21243586937877) false = box12112_13_gram311_left := by decide +kernel

private def box12112_13_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram311_run0 0 0 3 6 (-21243586937877) true).map Grid.toRows)
private def box12112_13_gram311_right : Option (Grid 12) := box12112_13_gram311_rightRows.map Grid.ofRows
private theorem box12112_13_gram311_right_eq : splitChild? row12112Orientation.signs box12112_13_gram311_run0 0 0 3 6 (-21243586937877) true = box12112_13_gram311_right := by decide +kernel

private def box12112_13_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram311_left.bind (run row12112Orientation.signs 10 0x9021867381737632713270327283726361326032))).map Grid.toRows)
private def box12112_13_gram312_run0 : Option (Grid 12) := box12112_13_gram312_run0Rows.map Grid.ofRows
private theorem box12112_13_gram312_run0_eq : (box12112_13_gram311_left.bind (run row12112Orientation.signs 10 0x9021867381737632713270327283726361326032)) = box12112_13_gram312_run0 := by decide +kernel

private theorem box12112_13_gram312_run : box12112_13_gram311_left.bind (run row12112Orientation.signs 10 0x9021867381737632713270327283726361326032) = box12112_13_gram312_run0 :=
  box12112_13_gram312_run0_eq

private def box12112_13_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram312_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram312_left : Option (Grid 12) := box12112_13_gram312_leftRows.map Grid.ofRows
private theorem box12112_13_gram312_left_eq : splitChild? row12112Orientation.signs box12112_13_gram312_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram312_left := by decide +kernel

private def box12112_13_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram312_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram312_right : Option (Grid 12) := box12112_13_gram312_rightRows.map Grid.ofRows
private theorem box12112_13_gram312_right_eq : splitChild? row12112Orientation.signs box12112_13_gram312_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram312_right := by decide +kernel

private def box12112_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram312_left.bind (run row12112Orientation.signs 26 0x80969065806395826582508295628632907190318296928686739362763265327032503292719286728371835382918286328132))).map Grid.toRows)
private def box12112_13_gram313_run0 : Option (Grid 12) := box12112_13_gram313_run0Rows.map Grid.ofRows
private theorem box12112_13_gram313_run0_eq : (box12112_13_gram312_left.bind (run row12112Orientation.signs 26 0x80969065806395826582508295628632907190318296928686739362763265327032503292719286728371835382918286328132)) = box12112_13_gram313_run0 := by decide +kernel

private theorem box12112_13_gram313_run : box12112_13_gram312_left.bind (run row12112Orientation.signs 26 0x80969065806395826582508295628632907190318296928686739362763265327032503292719286728371835382918286328132) = box12112_13_gram313_run0 :=
  box12112_13_gram313_run0_eq

def box12112_13_gram313 : Tree 12 := .close 26 0x80969065806395826582508295628632907190318296928686739362763265327032503292719286728371835382918286328132
private theorem box12112_13_gram313_checked : box12112_13_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram312_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram313_run (by decide +kernel)

private def box12112_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram312_right.bind (run row12112Orientation.signs 19 0x6194648384914391869091829082936290529271907195869286658291825082863281328032))).map Grid.toRows)
private def box12112_13_gram314_run0 : Option (Grid 12) := box12112_13_gram314_run0Rows.map Grid.ofRows
private theorem box12112_13_gram314_run0_eq : (box12112_13_gram312_right.bind (run row12112Orientation.signs 19 0x6194648384914391869091829082936290529271907195869286658291825082863281328032)) = box12112_13_gram314_run0 := by decide +kernel

private theorem box12112_13_gram314_run : box12112_13_gram312_right.bind (run row12112Orientation.signs 19 0x6194648384914391869091829082936290529271907195869286658291825082863281328032) = box12112_13_gram314_run0 :=
  box12112_13_gram314_run0_eq

def box12112_13_gram314 : Tree 12 := .close 19 0x6194648384914391869091829082936290529271907195869286658291825082863281328032
private theorem box12112_13_gram314_checked : box12112_13_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram312_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram314_run (by decide +kernel)

def box12112_13_gram312 : Tree 12 := .split 10 0x9021867381737632713270327283726361326032 2 8 (-101878972027680) box12112_13_gram313 box12112_13_gram314
private theorem box12112_13_gram312_checked : box12112_13_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram311_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram312_run box12112_13_gram312_left_eq box12112_13_gram312_right_eq box12112_13_gram313_checked box12112_13_gram314_checked

private def box12112_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram311_right.bind (run row12112Orientation.signs 6 0x902190639362653261326032))).map Grid.toRows)
private def box12112_13_gram315_run0 : Option (Grid 12) := box12112_13_gram315_run0Rows.map Grid.ofRows
private theorem box12112_13_gram315_run0_eq : (box12112_13_gram311_right.bind (run row12112Orientation.signs 6 0x902190639362653261326032)) = box12112_13_gram315_run0 := by decide +kernel

private theorem box12112_13_gram315_run : box12112_13_gram311_right.bind (run row12112Orientation.signs 6 0x902190639362653261326032) = box12112_13_gram315_run0 :=
  box12112_13_gram315_run0_eq

private def box12112_13_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram315_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram315_left : Option (Grid 12) := box12112_13_gram315_leftRows.map Grid.ofRows
private theorem box12112_13_gram315_left_eq : splitChild? row12112Orientation.signs box12112_13_gram315_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram315_left := by decide +kernel

private def box12112_13_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram315_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram315_right : Option (Grid 12) := box12112_13_gram315_rightRows.map Grid.ofRows
private theorem box12112_13_gram315_right_eq : splitChild? row12112Orientation.signs box12112_13_gram315_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram315_right := by decide +kernel

private def box12112_13_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram315_left.bind (run row12112Orientation.signs 32 0x8641869084906198609890868063849190718690906591837183958295629362905281328032927190719286718381638063658286328690907170638652653250327683728391835382508286328132))).map Grid.toRows)
private def box12112_13_gram316_run0 : Option (Grid 12) := box12112_13_gram316_run0Rows.map Grid.ofRows
private theorem box12112_13_gram316_run0_eq : (box12112_13_gram315_left.bind (run row12112Orientation.signs 32 0x8641869084906198609890868063849190718690906591837183958295629362905281328032927190719286718381638063658286328690907170638652653250327683728391835382508286328132)) = box12112_13_gram316_run0 := by decide +kernel

private def box12112_13_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram316_run0.bind (run row12112Orientation.signs 8 0x86418690849061986098908680638491))).map Grid.toRows)
private def box12112_13_gram316_run32 : Option (Grid 12) := box12112_13_gram316_run32Rows.map Grid.ofRows
private theorem box12112_13_gram316_run32_eq : (box12112_13_gram316_run0.bind (run row12112Orientation.signs 8 0x86418690849061986098908680638491)) = box12112_13_gram316_run32 := by decide +kernel

private theorem box12112_13_gram316_run : box12112_13_gram315_left.bind (run row12112Orientation.signs 40 0x8641869084906198609890868063849190718690906591837183958295629362905281328032927190719286718381638063658286328690907170638652653250327683728391835382508286328132) = box12112_13_gram316_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x8641869084906198609890868063849190718690906591837183958295629362905281328032927190719286718381638063658286328690907170638652653250327683728391835382508286328132 box12112_13_gram316_run0_eq (box12112_13_gram316_run32_eq)

def box12112_13_gram316 : Tree 12 := .close 40 0x8641869084906198609890868063849190718690906591837183958295629362905281328032927190719286718381638063658286328690907170638652653250327683728391835382508286328132
private theorem box12112_13_gram316_checked : box12112_13_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram316_run (by decide +kernel)

private def box12112_13_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram315_right.bind (run row12112Orientation.signs 31 0x71b2713272b1b271b1a5b563b263b372b172b321b1a5b563b263b372b172b263b372b2767683b26365828632b165a1947283718353829182518286528132))).map Grid.toRows)
private def box12112_13_gram317_run0 : Option (Grid 12) := box12112_13_gram317_run0Rows.map Grid.ofRows
private theorem box12112_13_gram317_run0_eq : (box12112_13_gram315_right.bind (run row12112Orientation.signs 31 0x71b2713272b1b271b1a5b563b263b372b172b321b1a5b563b263b372b172b263b372b2767683b26365828632b165a1947283718353829182518286528132)) = box12112_13_gram317_run0 := by decide +kernel

private theorem box12112_13_gram317_run : box12112_13_gram315_right.bind (run row12112Orientation.signs 31 0x71b2713272b1b271b1a5b563b263b372b172b321b1a5b563b263b372b172b263b372b2767683b26365828632b165a1947283718353829182518286528132) = box12112_13_gram317_run0 :=
  box12112_13_gram317_run0_eq

def box12112_13_gram317 : Tree 12 := .close 31 0x71b2713272b1b271b1a5b563b263b372b172b321b1a5b563b263b372b172b263b372b2767683b26365828632b165a1947283718353829182518286528132
private theorem box12112_13_gram317_checked : box12112_13_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram317_run (by decide +kernel)

def box12112_13_gram315 : Tree 12 := .split 6 0x902190639362653261326032 2 8 (-101878972027680) box12112_13_gram316 box12112_13_gram317
private theorem box12112_13_gram315_checked : box12112_13_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram311_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram315_run box12112_13_gram315_left_eq box12112_13_gram315_right_eq box12112_13_gram316_checked box12112_13_gram317_checked

def box12112_13_gram311 : Tree 12 := .split 4 0x9271728351322130 3 6 (-21243586937877) box12112_13_gram312 box12112_13_gram315
private theorem box12112_13_gram311_checked : box12112_13_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram305_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram311_run box12112_13_gram311_left_eq box12112_13_gram311_right_eq box12112_13_gram312_checked box12112_13_gram315_checked

def box12112_13_gram305 : Tree 12 := .split 0 0x0 2 3 (69568927439072) box12112_13_gram306 box12112_13_gram311
private theorem box12112_13_gram305_checked : box12112_13_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram304_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram305_run box12112_13_gram305_left_eq box12112_13_gram305_right_eq box12112_13_gram306_checked box12112_13_gram311_checked

private def box12112_13_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram304_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_13_gram318_run0 : Option (Grid 12) := box12112_13_gram318_run0Rows.map Grid.ofRows
private theorem box12112_13_gram318_run0_eq : (box12112_13_gram304_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_13_gram318_run0 := by decide +kernel

private theorem box12112_13_gram318_run : box12112_13_gram304_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_13_gram318_run0 :=
  box12112_13_gram318_run0_eq

private def box12112_13_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram318_run0 0 0 2 3 (69568927439072) false).map Grid.toRows)
private def box12112_13_gram318_left : Option (Grid 12) := box12112_13_gram318_leftRows.map Grid.ofRows
private theorem box12112_13_gram318_left_eq : splitChild? row12112Orientation.signs box12112_13_gram318_run0 0 0 2 3 (69568927439072) false = box12112_13_gram318_left := by decide +kernel

private def box12112_13_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram318_run0 0 0 2 3 (69568927439072) true).map Grid.toRows)
private def box12112_13_gram318_right : Option (Grid 12) := box12112_13_gram318_rightRows.map Grid.ofRows
private theorem box12112_13_gram318_right_eq : splitChild? row12112Orientation.signs box12112_13_gram318_run0 0 0 2 3 (69568927439072) true = box12112_13_gram318_right := by decide +kernel

private def box12112_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram318_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130))).map Grid.toRows)
private def box12112_13_gram319_run0 : Option (Grid 12) := box12112_13_gram319_run0Rows.map Grid.ofRows
private theorem box12112_13_gram319_run0_eq : (box12112_13_gram318_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130)) = box12112_13_gram319_run0 := by decide +kernel

private theorem box12112_13_gram319_run : box12112_13_gram318_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130) = box12112_13_gram319_run0 :=
  box12112_13_gram319_run0_eq

def box12112_13_gram319 : Tree 12 := .close 11 0x43214398428593628461421092868632813261322130
private theorem box12112_13_gram319_checked : box12112_13_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram319_run (by decide +kernel)

private def box12112_13_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram318_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b276b165768372835382518286328132613251322130))).map Grid.toRows)
private def box12112_13_gram320_run0 : Option (Grid 12) := box12112_13_gram320_run0Rows.map Grid.ofRows
private theorem box12112_13_gram320_run0_eq : (box12112_13_gram318_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b276b165768372835382518286328132613251322130)) = box12112_13_gram320_run0 := by decide +kernel

private theorem box12112_13_gram320_run : box12112_13_gram318_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b276b165768372835382518286328132613251322130) = box12112_13_gram320_run0 :=
  box12112_13_gram320_run0_eq

private def box12112_13_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram320_run0 0 0 3 6 (-21243586937877) false).map Grid.toRows)
private def box12112_13_gram320_left : Option (Grid 12) := box12112_13_gram320_leftRows.map Grid.ofRows
private theorem box12112_13_gram320_left_eq : splitChild? row12112Orientation.signs box12112_13_gram320_run0 0 0 3 6 (-21243586937877) false = box12112_13_gram320_left := by decide +kernel

private def box12112_13_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram320_run0 0 0 3 6 (-21243586937877) true).map Grid.toRows)
private def box12112_13_gram320_right : Option (Grid 12) := box12112_13_gram320_rightRows.map Grid.ofRows
private theorem box12112_13_gram320_right_eq : splitChild? row12112Orientation.signs box12112_13_gram320_run0 0 0 3 6 (-21243586937877) true = box12112_13_gram320_right := by decide +kernel

private def box12112_13_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram320_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a194a982918271329271a251a8219286a1948673b563b26372639182a251b3879286a19476b3b87386739182b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b3726532))).map Grid.toRows)
private def box12112_13_gram321_run0 : Option (Grid 12) := box12112_13_gram321_run0Rows.map Grid.ofRows
private theorem box12112_13_gram321_run0_eq : (box12112_13_gram320_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a194a982918271329271a251a8219286a1948673b563b26372639182a251b3879286a19476b3b87386739182b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b3726532)) = box12112_13_gram321_run0 := by decide +kernel

private def box12112_13_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram321_run0.bind (run row12112Orientation.signs 13 0x21b7b1a5a194a982918271329271a251a8219286a1948673b563))).map Grid.toRows)
private def box12112_13_gram321_run32 : Option (Grid 12) := box12112_13_gram321_run32Rows.map Grid.ofRows
private theorem box12112_13_gram321_run32_eq : (box12112_13_gram321_run0.bind (run row12112Orientation.signs 13 0x21b7b1a5a194a982918271329271a251a8219286a1948673b563)) = box12112_13_gram321_run32 := by decide +kernel

private theorem box12112_13_gram321_run : box12112_13_gram320_left.bind (run row12112Orientation.signs 45 0x21b7b1a5a194a982918271329271a251a8219286a1948673b563b26372639182a251b3879286a19476b3b87386739182b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b3726532) = box12112_13_gram321_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x21b7b1a5a194a982918271329271a251a8219286a1948673b563b26372639182a251b3879286a19476b3b87386739182b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b3726532 box12112_13_gram321_run0_eq (box12112_13_gram321_run32_eq)

def box12112_13_gram321 : Tree 12 := .close 45 0x21b7b1a5a194a982918271329271a251a8219286a1948673b563b26372639182a251b3879286a19476b3b87386739182b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b3726532
private theorem box12112_13_gram321_checked : box12112_13_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram320_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram321_run (by decide +kernel)

private def box12112_13_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram320_right.bind (run row12112Orientation.signs 22 0xb1a5a194b56391826532b132b38753869286b873867376b3b863b387b873b863b263b387b873b86386326532))).map Grid.toRows)
private def box12112_13_gram322_run0 : Option (Grid 12) := box12112_13_gram322_run0Rows.map Grid.ofRows
private theorem box12112_13_gram322_run0_eq : (box12112_13_gram320_right.bind (run row12112Orientation.signs 22 0xb1a5a194b56391826532b132b38753869286b873867376b3b863b387b873b863b263b387b873b86386326532)) = box12112_13_gram322_run0 := by decide +kernel

private theorem box12112_13_gram322_run : box12112_13_gram320_right.bind (run row12112Orientation.signs 22 0xb1a5a194b56391826532b132b38753869286b873867376b3b863b387b873b863b263b387b873b86386326532) = box12112_13_gram322_run0 :=
  box12112_13_gram322_run0_eq

def box12112_13_gram322 : Tree 12 := .close 22 0xb1a5a194b56391826532b132b38753869286b873867376b3b863b387b873b863b263b387b873b86386326532
private theorem box12112_13_gram322_checked : box12112_13_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram320_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram322_run (by decide +kernel)

def box12112_13_gram320 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b276b165768372835382518286328132613251322130 3 6 (-21243586937877) box12112_13_gram321 box12112_13_gram322
private theorem box12112_13_gram320_checked : box12112_13_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram318_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram320_run box12112_13_gram320_left_eq box12112_13_gram320_right_eq box12112_13_gram321_checked box12112_13_gram322_checked

def box12112_13_gram318 : Tree 12 := .split 1 0x8652 2 3 (69568927439072) box12112_13_gram319 box12112_13_gram320
private theorem box12112_13_gram318_checked : box12112_13_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram304_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram318_run box12112_13_gram318_left_eq box12112_13_gram318_right_eq box12112_13_gram319_checked box12112_13_gram320_checked

def box12112_13_gram304 : Tree 12 := .split 5 0x51207263506365326032 2 8 (-90268420643306) box12112_13_gram305 box12112_13_gram318
private theorem box12112_13_gram304_checked : box12112_13_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram303_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram304_run box12112_13_gram304_left_eq box12112_13_gram304_right_eq box12112_13_gram305_checked box12112_13_gram318_checked

private def box12112_13_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram303_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_13_gram323_run0 : Option (Grid 12) := box12112_13_gram323_run0Rows.map Grid.ofRows
private theorem box12112_13_gram323_run0_eq : (box12112_13_gram303_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_13_gram323_run0 := by decide +kernel

private theorem box12112_13_gram323_run : box12112_13_gram303_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_13_gram323_run0 :=
  box12112_13_gram323_run0_eq

private def box12112_13_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram323_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram323_left : Option (Grid 12) := box12112_13_gram323_leftRows.map Grid.ofRows
private theorem box12112_13_gram323_left_eq : splitChild? row12112Orientation.signs box12112_13_gram323_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram323_left := by decide +kernel

private def box12112_13_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram323_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram323_right : Option (Grid 12) := box12112_13_gram323_rightRows.map Grid.ofRows
private theorem box12112_13_gram323_right_eq : splitChild? row12112Orientation.signs box12112_13_gram323_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram323_right := by decide +kernel

private theorem box12112_13_gram324_run : box12112_13_gram323_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram323_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram323_left

private def box12112_13_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram323_left 0 0 2 3 (69568927439072) false).map Grid.toRows)
private def box12112_13_gram324_left : Option (Grid 12) := box12112_13_gram324_leftRows.map Grid.ofRows
private theorem box12112_13_gram324_left_eq : splitChild? row12112Orientation.signs box12112_13_gram323_left 0 0 2 3 (69568927439072) false = box12112_13_gram324_left := by decide +kernel

private def box12112_13_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram323_left 0 0 2 3 (69568927439072) true).map Grid.toRows)
private def box12112_13_gram324_right : Option (Grid 12) := box12112_13_gram324_rightRows.map Grid.ofRows
private theorem box12112_13_gram324_right_eq : splitChild? row12112Orientation.signs box12112_13_gram323_left 0 0 2 3 (69568927439072) true = box12112_13_gram324_right := by decide +kernel

private def box12112_13_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram324_left.bind (run row12112Orientation.signs 32 0x81535382815281328251532151bab1a5b563a152b132a25151baa2b8b387a8b5b1a5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b863b263b372b263b372b276768372837263b162863281327683865281526532613251322130))).map Grid.toRows)
private def box12112_13_gram325_run0 : Option (Grid 12) := box12112_13_gram325_run0Rows.map Grid.ofRows
private theorem box12112_13_gram325_run0_eq : (box12112_13_gram324_left.bind (run row12112Orientation.signs 32 0x81535382815281328251532151bab1a5b563a152b132a25151baa2b8b387a8b5b1a5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b863b263b372b263b372b276768372837263b162863281327683865281526532613251322130)) = box12112_13_gram325_run0 := by decide +kernel

private def box12112_13_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram325_run0.bind (run row12112Orientation.signs 32 0x81535382815281328251532151bab1a5b563a152b132a25151baa2b8b387a8b5b1a5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532))).map Grid.toRows)
private def box12112_13_gram325_run32 : Option (Grid 12) := box12112_13_gram325_run32Rows.map Grid.ofRows
private theorem box12112_13_gram325_run32_eq : (box12112_13_gram325_run0.bind (run row12112Orientation.signs 32 0x81535382815281328251532151bab1a5b563a152b132a25151baa2b8b387a8b5b1a5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532)) = box12112_13_gram325_run32 := by decide +kernel

private def box12112_13_gram325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram325_run32.bind (run row12112Orientation.signs 2 0x81535382))).map Grid.toRows)
private def box12112_13_gram325_run64 : Option (Grid 12) := box12112_13_gram325_run64Rows.map Grid.ofRows
private theorem box12112_13_gram325_run64_eq : (box12112_13_gram325_run32.bind (run row12112Orientation.signs 2 0x81535382)) = box12112_13_gram325_run64 := by decide +kernel

private theorem box12112_13_gram325_run : box12112_13_gram324_left.bind (run row12112Orientation.signs 66 0x81535382815281328251532151bab1a5b563a152b132a25151baa2b8b387a8b5b1a5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b863b263b372b263b372b276768372837263b162863281327683865281526532613251322130) = box12112_13_gram325_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x81535382815281328251532151bab1a5b563a152b132a25151baa2b8b387a8b5b1a5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b863b263b372b263b372b276768372837263b162863281327683865281526532613251322130 box12112_13_gram325_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x81535382815281328251532151bab1a5b563a152b132a25151baa2b8b387a8b5b1a5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532 box12112_13_gram325_run32_eq (box12112_13_gram325_run64_eq))

def box12112_13_gram325 : Tree 12 := .close 66 0x81535382815281328251532151bab1a5b563a152b132a25151baa2b8b387a8b5b1a5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b863b263b372b263b372b276768372837263b162863281327683865281526532613251322130
private theorem box12112_13_gram325_checked : box12112_13_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram325_run (by decide +kernel)

private def box12112_13_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram324_right.bind (run row12112Orientation.signs 5 0x92717283513272302130))).map Grid.toRows)
private def box12112_13_gram326_run0 : Option (Grid 12) := box12112_13_gram326_run0Rows.map Grid.ofRows
private theorem box12112_13_gram326_run0_eq : (box12112_13_gram324_right.bind (run row12112Orientation.signs 5 0x92717283513272302130)) = box12112_13_gram326_run0 := by decide +kernel

private theorem box12112_13_gram326_run : box12112_13_gram324_right.bind (run row12112Orientation.signs 5 0x92717283513272302130) = box12112_13_gram326_run0 :=
  box12112_13_gram326_run0_eq

private def box12112_13_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram326_run0 0 0 3 6 (2716152159483) false).map Grid.toRows)
private def box12112_13_gram326_left : Option (Grid 12) := box12112_13_gram326_leftRows.map Grid.ofRows
private theorem box12112_13_gram326_left_eq : splitChild? row12112Orientation.signs box12112_13_gram326_run0 0 0 3 6 (2716152159483) false = box12112_13_gram326_left := by decide +kernel

private def box12112_13_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram326_run0 0 0 3 6 (2716152159483) true).map Grid.toRows)
private def box12112_13_gram326_right : Option (Grid 12) := box12112_13_gram326_rightRows.map Grid.ofRows
private theorem box12112_13_gram326_right_eq : splitChild? row12112Orientation.signs box12112_13_gram326_run0 0 0 3 6 (2716152159483) true = box12112_13_gram326_right := by decide +kernel

private def box12112_13_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram326_left.bind (run row12112Orientation.signs 10 0x7063b16290217683726390639362863261326032))).map Grid.toRows)
private def box12112_13_gram327_run0 : Option (Grid 12) := box12112_13_gram327_run0Rows.map Grid.ofRows
private theorem box12112_13_gram327_run0_eq : (box12112_13_gram326_left.bind (run row12112Orientation.signs 10 0x7063b16290217683726390639362863261326032)) = box12112_13_gram327_run0 := by decide +kernel

private theorem box12112_13_gram327_run : box12112_13_gram326_left.bind (run row12112Orientation.signs 10 0x7063b16290217683726390639362863261326032) = box12112_13_gram327_run0 :=
  box12112_13_gram327_run0_eq

private def box12112_13_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram327_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram327_left : Option (Grid 12) := box12112_13_gram327_leftRows.map Grid.ofRows
private theorem box12112_13_gram327_left_eq : splitChild? row12112Orientation.signs box12112_13_gram327_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram327_left := by decide +kernel

private def box12112_13_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram327_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram327_right : Option (Grid 12) := box12112_13_gram327_rightRows.map Grid.ofRows
private theorem box12112_13_gram327_right_eq : splitChild? row12112Orientation.signs box12112_13_gram327_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram327_right := by decide +kernel

private def box12112_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram327_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b3767683728372638632869076839071869070638652815265325132907176839183538286328132))).map Grid.toRows)
private def box12112_13_gram328_run0 : Option (Grid 12) := box12112_13_gram328_run0Rows.map Grid.ofRows
private theorem box12112_13_gram328_run0_eq : (box12112_13_gram327_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b3767683728372638632869076839071869070638652815265325132907176839183538286328132)) = box12112_13_gram328_run0 := by decide +kernel

private theorem box12112_13_gram328_run : box12112_13_gram327_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b3767683728372638632869076839071869070638652815265325132907176839183538286328132) = box12112_13_gram328_run0 :=
  box12112_13_gram328_run0_eq

private def box12112_13_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram328_run0 0 0 2 3 (77729563289407) false).map Grid.toRows)
private def box12112_13_gram328_left : Option (Grid 12) := box12112_13_gram328_leftRows.map Grid.ofRows
private theorem box12112_13_gram328_left_eq : splitChild? row12112Orientation.signs box12112_13_gram328_run0 0 0 2 3 (77729563289407) false = box12112_13_gram328_left := by decide +kernel

private def box12112_13_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram328_run0 0 0 2 3 (77729563289407) true).map Grid.toRows)
private def box12112_13_gram328_right : Option (Grid 12) := box12112_13_gram328_rightRows.map Grid.ofRows
private theorem box12112_13_gram328_right_eq : splitChild? row12112Orientation.signs box12112_13_gram328_run0 0 0 2 3 (77729563289407) true = box12112_13_gram328_right := by decide +kernel

private def box12112_13_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram328_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b5635182b372b1729362653281327132))).map Grid.toRows)
private def box12112_13_gram329_run0 : Option (Grid 12) := box12112_13_gram329_run0Rows.map Grid.ofRows
private theorem box12112_13_gram329_run0_eq : (box12112_13_gram328_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b5635182b372b1729362653281327132)) = box12112_13_gram329_run0 := by decide +kernel

private theorem box12112_13_gram329_run : box12112_13_gram328_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b5635182b372b1729362653281327132) = box12112_13_gram329_run0 :=
  box12112_13_gram329_run0_eq

def box12112_13_gram329 : Tree 12 := .close 11 0xb1a5a1949183b5635182b372b1729362653281327132
private theorem box12112_13_gram329_checked : box12112_13_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram328_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram329_run (by decide +kernel)

private def box12112_13_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram328_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19491837183b563b26365825182b372813251322130))).map Grid.toRows)
private def box12112_13_gram330_run0 : Option (Grid 12) := box12112_13_gram330_run0Rows.map Grid.ofRows
private theorem box12112_13_gram330_run0_eq : (box12112_13_gram328_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19491837183b563b26365825182b372813251322130)) = box12112_13_gram330_run0 := by decide +kernel

private theorem box12112_13_gram330_run : box12112_13_gram328_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19491837183b563b26365825182b372813251322130) = box12112_13_gram330_run0 :=
  box12112_13_gram330_run0_eq

def box12112_13_gram330 : Tree 12 := .close 13 0x21b7b1a5a19491837183b563b26365825182b372813251322130
private theorem box12112_13_gram330_checked : box12112_13_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram328_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram330_run (by decide +kernel)

def box12112_13_gram328 : Tree 12 := .split 25 0xb263b372b263b372b263b3767683728372638632869076839071869070638652815265325132907176839183538286328132 2 3 (77729563289407) box12112_13_gram329 box12112_13_gram330
private theorem box12112_13_gram328_checked : box12112_13_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram327_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram328_run box12112_13_gram328_left_eq box12112_13_gram328_right_eq box12112_13_gram329_checked box12112_13_gram330_checked

private def box12112_13_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram327_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372b263b372b276768365828632a1947283718353829182518286528132))).map Grid.toRows)
private def box12112_13_gram331_run0 : Option (Grid 12) := box12112_13_gram331_run0Rows.map Grid.ofRows
private theorem box12112_13_gram331_run0_eq : (box12112_13_gram327_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372b263b372b276768365828632a1947283718353829182518286528132)) = box12112_13_gram331_run0 := by decide +kernel

private theorem box12112_13_gram331_run : box12112_13_gram327_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372b263b372b276768365828632a1947283718353829182518286528132) = box12112_13_gram331_run0 :=
  box12112_13_gram331_run0_eq

def box12112_13_gram331 : Tree 12 := .close 19 0x21b7b1a5b563b263b372b263b372b276768365828632a1947283718353829182518286528132
private theorem box12112_13_gram331_checked : box12112_13_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram331_run (by decide +kernel)

def box12112_13_gram327 : Tree 12 := .split 10 0x7063b16290217683726390639362863261326032 2 8 (-101878972027680) box12112_13_gram328 box12112_13_gram331
private theorem box12112_13_gram327_checked : box12112_13_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram327_run box12112_13_gram327_left_eq box12112_13_gram327_right_eq box12112_13_gram328_checked box12112_13_gram331_checked

private def box12112_13_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram326_right.bind (run row12112Orientation.signs 8 0x72639362b16290628652653261326032))).map Grid.toRows)
private def box12112_13_gram332_run0 : Option (Grid 12) := box12112_13_gram332_run0Rows.map Grid.ofRows
private theorem box12112_13_gram332_run0_eq : (box12112_13_gram326_right.bind (run row12112Orientation.signs 8 0x72639362b16290628652653261326032)) = box12112_13_gram332_run0 := by decide +kernel

private theorem box12112_13_gram332_run : box12112_13_gram326_right.bind (run row12112Orientation.signs 8 0x72639362b16290628652653261326032) = box12112_13_gram332_run0 :=
  box12112_13_gram332_run0_eq

private def box12112_13_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram332_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram332_left : Option (Grid 12) := box12112_13_gram332_leftRows.map Grid.ofRows
private theorem box12112_13_gram332_left_eq : splitChild? row12112Orientation.signs box12112_13_gram332_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram332_left := by decide +kernel

private def box12112_13_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram332_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram332_right : Option (Grid 12) := box12112_13_gram332_rightRows.map Grid.ofRows
private theorem box12112_13_gram332_right_eq : splitChild? row12112Orientation.signs box12112_13_gram332_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram332_right := by decide +kernel

private def box12112_13_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram332_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152a2b1b1a5b563b263b372b172b263b372b263b372a19472837183b2637263918251828132b376768381636582863286909071706376839183538286328132))).map Grid.toRows)
private def box12112_13_gram333_run0 : Option (Grid 12) := box12112_13_gram333_run0Rows.map Grid.ofRows
private theorem box12112_13_gram333_run0_eq : (box12112_13_gram332_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152a2b1b1a5b563b263b372b172b263b372b263b372a19472837183b2637263918251828132b376768381636582863286909071706376839183538286328132)) = box12112_13_gram333_run0 := by decide +kernel

private def box12112_13_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram333_run0.bind (run row12112Orientation.signs 5 0xb1a5a1949183815251ba))).map Grid.toRows)
private def box12112_13_gram333_run32 : Option (Grid 12) := box12112_13_gram333_run32Rows.map Grid.ofRows
private theorem box12112_13_gram333_run32_eq : (box12112_13_gram333_run0.bind (run row12112Orientation.signs 5 0xb1a5a1949183815251ba)) = box12112_13_gram333_run32 := by decide +kernel

private theorem box12112_13_gram333_run : box12112_13_gram332_left.bind (run row12112Orientation.signs 37 0xb1a5a1949183815251baa152a2b1b1a5b563b263b372b172b263b372b263b372a19472837183b2637263918251828132b376768381636582863286909071706376839183538286328132) = box12112_13_gram333_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5a1949183815251baa152a2b1b1a5b563b263b372b172b263b372b263b372a19472837183b2637263918251828132b376768381636582863286909071706376839183538286328132 box12112_13_gram333_run0_eq (box12112_13_gram333_run32_eq)

def box12112_13_gram333 : Tree 12 := .close 37 0xb1a5a1949183815251baa152a2b1b1a5b563b263b372b172b263b372b263b372a19472837183b2637263918251828132b376768381636582863286909071706376839183538286328132
private theorem box12112_13_gram333_checked : box12112_13_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram333_run (by decide +kernel)

private def box12112_13_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram332_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b276a194768372837183658253829182518286328132))).map Grid.toRows)
private def box12112_13_gram334_run0 : Option (Grid 12) := box12112_13_gram334_run0Rows.map Grid.ofRows
private theorem box12112_13_gram334_run0_eq : (box12112_13_gram332_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b276a194768372837183658253829182518286328132)) = box12112_13_gram334_run0 := by decide +kernel

private theorem box12112_13_gram334_run : box12112_13_gram332_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b276a194768372837183658253829182518286328132) = box12112_13_gram334_run0 :=
  box12112_13_gram334_run0_eq

def box12112_13_gram334 : Tree 12 := .close 16 0x21b7b1a5b563b263b372b276a194768372837183658253829182518286328132
private theorem box12112_13_gram334_checked : box12112_13_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram332_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram334_run (by decide +kernel)

def box12112_13_gram332 : Tree 12 := .split 8 0x72639362b16290628652653261326032 2 8 (-101878972027680) box12112_13_gram333 box12112_13_gram334
private theorem box12112_13_gram332_checked : box12112_13_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram332_run box12112_13_gram332_left_eq box12112_13_gram332_right_eq box12112_13_gram333_checked box12112_13_gram334_checked

def box12112_13_gram326 : Tree 12 := .split 5 0x92717283513272302130 3 6 (2716152159483) box12112_13_gram327 box12112_13_gram332
private theorem box12112_13_gram326_checked : box12112_13_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram326_run box12112_13_gram326_left_eq box12112_13_gram326_right_eq box12112_13_gram327_checked box12112_13_gram332_checked

def box12112_13_gram324 : Tree 12 := .split 0 0x0 2 3 (69568927439072) box12112_13_gram325 box12112_13_gram326
private theorem box12112_13_gram324_checked : box12112_13_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram323_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram324_run box12112_13_gram324_left_eq box12112_13_gram324_right_eq box12112_13_gram325_checked box12112_13_gram326_checked

private def box12112_13_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram323_right.bind (run row12112Orientation.signs 32 0x864184318421432181702130421032b8619842a591a4a19486b370b3b873b263b063918261826082a152b83281325132708181702130a2b832b8b3879286a8b586b382b370b3b873b563b263b0638063658251826082b83265328132213032b8b387538686b382b3b873b26380636082b8326532b3875386b873b26380636082b8326532b387b873b2638063b832b3875386b873b863b263b387b873b863b387b873b8636532b3875386b873b863b3767683863265828652))).map Grid.toRows)
private def box12112_13_gram335_run0 : Option (Grid 12) := box12112_13_gram335_run0Rows.map Grid.ofRows
private theorem box12112_13_gram335_run0_eq : (box12112_13_gram323_right.bind (run row12112Orientation.signs 32 0x864184318421432181702130421032b8619842a591a4a19486b370b3b873b263b063918261826082a152b83281325132708181702130a2b832b8b3879286a8b586b382b370b3b873b563b263b0638063658251826082b83265328132213032b8b387538686b382b3b873b26380636082b8326532b3875386b873b26380636082b8326532b387b873b2638063b832b3875386b873b863b263b387b873b863b387b873b8636532b3875386b873b863b3767683863265828652)) = box12112_13_gram335_run0 := by decide +kernel

private def box12112_13_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram335_run0.bind (run row12112Orientation.signs 32 0x864184318421432181702130421032b8619842a591a4a19486b370b3b873b263b063918261826082a152b83281325132708181702130a2b832b8b3879286a8b586b382b370b3b873b563b263b0638063658251826082b83265328132213032b8b387538686b382b3b873b26380636082b8326532b3875386))).map Grid.toRows)
private def box12112_13_gram335_run32 : Option (Grid 12) := box12112_13_gram335_run32Rows.map Grid.ofRows
private theorem box12112_13_gram335_run32_eq : (box12112_13_gram335_run0.bind (run row12112Orientation.signs 32 0x864184318421432181702130421032b8619842a591a4a19486b370b3b873b263b063918261826082a152b83281325132708181702130a2b832b8b3879286a8b586b382b370b3b873b563b263b0638063658251826082b83265328132213032b8b387538686b382b3b873b26380636082b8326532b3875386)) = box12112_13_gram335_run32 := by decide +kernel

private def box12112_13_gram335_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram335_run32.bind (run row12112Orientation.signs 28 0x864184318421432181702130421032b8619842a591a4a19486b370b3b873b263b063918261826082a152b83281325132708181702130a2b8))).map Grid.toRows)
private def box12112_13_gram335_run64 : Option (Grid 12) := box12112_13_gram335_run64Rows.map Grid.ofRows
private theorem box12112_13_gram335_run64_eq : (box12112_13_gram335_run32.bind (run row12112Orientation.signs 28 0x864184318421432181702130421032b8619842a591a4a19486b370b3b873b263b063918261826082a152b83281325132708181702130a2b8)) = box12112_13_gram335_run64 := by decide +kernel

private theorem box12112_13_gram335_run : box12112_13_gram323_right.bind (run row12112Orientation.signs 92 0x864184318421432181702130421032b8619842a591a4a19486b370b3b873b263b063918261826082a152b83281325132708181702130a2b832b8b3879286a8b586b382b370b3b873b563b263b0638063658251826082b83265328132213032b8b387538686b382b3b873b26380636082b8326532b3875386b873b26380636082b8326532b387b873b2638063b832b3875386b873b863b263b387b873b863b387b873b8636532b3875386b873b863b3767683863265828652) = box12112_13_gram335_run64 :=
  run_from_eq row12112Orientation.signs 32 60 0x864184318421432181702130421032b8619842a591a4a19486b370b3b873b263b063918261826082a152b83281325132708181702130a2b832b8b3879286a8b586b382b370b3b873b563b263b0638063658251826082b83265328132213032b8b387538686b382b3b873b26380636082b8326532b3875386b873b26380636082b8326532b387b873b2638063b832b3875386b873b863b263b387b873b863b387b873b8636532b3875386b873b863b3767683863265828652 box12112_13_gram335_run0_eq (run_from_eq row12112Orientation.signs 32 28 0x864184318421432181702130421032b8619842a591a4a19486b370b3b873b263b063918261826082a152b83281325132708181702130a2b832b8b3879286a8b586b382b370b3b873b563b263b0638063658251826082b83265328132213032b8b387538686b382b3b873b26380636082b8326532b3875386 box12112_13_gram335_run32_eq (box12112_13_gram335_run64_eq))

def box12112_13_gram335 : Tree 12 := .close 92 0x864184318421432181702130421032b8619842a591a4a19486b370b3b873b263b063918261826082a152b83281325132708181702130a2b832b8b3879286a8b586b382b370b3b873b563b263b0638063658251826082b83265328132213032b8b387538686b382b3b873b26380636082b8326532b3875386b873b26380636082b8326532b387b873b2638063b832b3875386b873b863b263b387b873b863b387b873b8636532b3875386b873b863b3767683863265828652
private theorem box12112_13_gram335_checked : box12112_13_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram323_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram335_run (by decide +kernel)

def box12112_13_gram323 : Tree 12 := .split 4 0x5120506365326032 2 8 (-90268420643306) box12112_13_gram324 box12112_13_gram335
private theorem box12112_13_gram323_checked : box12112_13_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram303_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram323_run box12112_13_gram323_left_eq box12112_13_gram323_right_eq box12112_13_gram324_checked box12112_13_gram335_checked

def box12112_13_gram303 : Tree 12 := .split 0 0x0 3 6 (-9263717389197) box12112_13_gram304 box12112_13_gram323
theorem box12112_13_gram303_checked : box12112_13_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram297_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram303_run box12112_13_gram303_left_eq box12112_13_gram303_right_eq box12112_13_gram304_checked box12112_13_gram323_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
