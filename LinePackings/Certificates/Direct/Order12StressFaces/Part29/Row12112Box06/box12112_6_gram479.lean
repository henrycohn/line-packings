module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_6_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram478_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
private def box12112_6_gram479_run0 : Option (Grid 12) := box12112_6_gram479_run0Rows.map Grid.ofRows
private theorem box12112_6_gram479_run0_eq : (box12112_6_gram478_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_6_gram479_run0 := by decide +kernel

private theorem box12112_6_gram479_run : box12112_6_gram478_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_6_gram479_run0 :=
  box12112_6_gram479_run0_eq

private def box12112_6_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram479_run0 0 0 2 3 (77487757679896) false).map Grid.toRows)
private def box12112_6_gram479_left : Option (Grid 12) := box12112_6_gram479_leftRows.map Grid.ofRows
private theorem box12112_6_gram479_left_eq : splitChild? row12112Orientation.signs box12112_6_gram479_run0 0 0 2 3 (77487757679896) false = box12112_6_gram479_left := by decide +kernel

private def box12112_6_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram479_run0 0 0 2 3 (77487757679896) true).map Grid.toRows)
private def box12112_6_gram479_right : Option (Grid 12) := box12112_6_gram479_rightRows.map Grid.ofRows
private theorem box12112_6_gram479_right_eq : splitChild? row12112Orientation.signs box12112_6_gram479_run0 0 0 2 3 (77487757679896) true = box12112_6_gram479_right := by decide +kernel

private def box12112_6_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram479_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b387b873b362))).map Grid.toRows)
private def box12112_6_gram480_run0 : Option (Grid 12) := box12112_6_gram480_run0Rows.map Grid.ofRows
private theorem box12112_6_gram480_run0_eq : (box12112_6_gram479_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b387b873b362)) = box12112_6_gram480_run0 := by decide +kernel

private theorem box12112_6_gram480_run : box12112_6_gram479_left.bind (run row12112Orientation.signs 7 0xb387b873b387b873b387b873b362) = box12112_6_gram480_run0 :=
  box12112_6_gram480_run0_eq

private def box12112_6_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram480_run0 0 0 3 6 (156774944456248) false).map Grid.toRows)
private def box12112_6_gram480_left : Option (Grid 12) := box12112_6_gram480_leftRows.map Grid.ofRows
private theorem box12112_6_gram480_left_eq : splitChild? row12112Orientation.signs box12112_6_gram480_run0 0 0 3 6 (156774944456248) false = box12112_6_gram480_left := by decide +kernel

private def box12112_6_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram480_run0 0 0 3 6 (156774944456248) true).map Grid.toRows)
private def box12112_6_gram480_right : Option (Grid 12) := box12112_6_gram480_rightRows.map Grid.ofRows
private theorem box12112_6_gram480_right_eq : splitChild? row12112Orientation.signs box12112_6_gram480_run0 0 0 3 6 (156774944456248) true = box12112_6_gram480_right := by decide +kernel

private def box12112_6_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram480_left.bind (run row12112Orientation.signs 10 0xb38732b6b8738673b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_6_gram481_run0 : Option (Grid 12) := box12112_6_gram481_run0Rows.map Grid.ofRows
private theorem box12112_6_gram481_run0_eq : (box12112_6_gram480_left.bind (run row12112Orientation.signs 10 0xb38732b6b8738673b362b387b873b263b362b263)) = box12112_6_gram481_run0 := by decide +kernel

private theorem box12112_6_gram481_run : box12112_6_gram480_left.bind (run row12112Orientation.signs 10 0xb38732b6b8738673b362b387b873b263b362b263) = box12112_6_gram481_run0 :=
  box12112_6_gram481_run0_eq

private def box12112_6_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram481_run0 0 0 2 8 (-153587640842020) false).map Grid.toRows)
private def box12112_6_gram481_left : Option (Grid 12) := box12112_6_gram481_leftRows.map Grid.ofRows
private theorem box12112_6_gram481_left_eq : splitChild? row12112Orientation.signs box12112_6_gram481_run0 0 0 2 8 (-153587640842020) false = box12112_6_gram481_left := by decide +kernel

private def box12112_6_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram481_run0 0 0 2 8 (-153587640842020) true).map Grid.toRows)
private def box12112_6_gram481_right : Option (Grid 12) := box12112_6_gram481_rightRows.map Grid.ofRows
private theorem box12112_6_gram481_right_eq : splitChild? row12112Orientation.signs box12112_6_gram481_run0 0 0 2 8 (-153587640842020) true = box12112_6_gram481_right := by decide +kernel

private def box12112_6_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram481_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b3628652))).map Grid.toRows)
private def box12112_6_gram482_run0 : Option (Grid 12) := box12112_6_gram482_run0Rows.map Grid.ofRows
private theorem box12112_6_gram482_run0_eq : (box12112_6_gram481_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b3628652)) = box12112_6_gram482_run0 := by decide +kernel

private def box12112_6_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram482_run0.bind (run row12112Orientation.signs 30 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_6_gram482_run32 : Option (Grid 12) := box12112_6_gram482_run32Rows.map Grid.ofRows
private theorem box12112_6_gram482_run32_eq : (box12112_6_gram482_run0.bind (run row12112Orientation.signs 30 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_6_gram482_run32 := by decide +kernel

private theorem box12112_6_gram482_run : box12112_6_gram481_left.bind (run row12112Orientation.signs 62 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b3628652) = box12112_6_gram482_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b3628652 box12112_6_gram482_run0_eq (box12112_6_gram482_run32_eq)

private def box12112_6_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram482_run32 0 0 3 6 (132621962277983) false).map Grid.toRows)
private def box12112_6_gram482_left : Option (Grid 12) := box12112_6_gram482_leftRows.map Grid.ofRows
private theorem box12112_6_gram482_left_eq : splitChild? row12112Orientation.signs box12112_6_gram482_run32 0 0 3 6 (132621962277983) false = box12112_6_gram482_left := by decide +kernel

private def box12112_6_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram482_run32 0 0 3 6 (132621962277983) true).map Grid.toRows)
private def box12112_6_gram482_right : Option (Grid 12) := box12112_6_gram482_rightRows.map Grid.ofRows
private theorem box12112_6_gram482_right_eq : splitChild? row12112Orientation.signs box12112_6_gram482_run32 0 0 3 6 (132621962277983) true = box12112_6_gram482_right := by decide +kernel

private def box12112_6_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram482_left.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a13281328231a7212130a3b853b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b362653281328231a7212130b38732b6a8b5a285728576b372b3b5837283b873b5637563b263b3626532813282312130b38732b6a8b57683b873b563b263b3626532813282312130))).map Grid.toRows)
private def box12112_6_gram483_run0 : Option (Grid 12) := box12112_6_gram483_run0Rows.map Grid.ofRows
private theorem box12112_6_gram483_run0_eq : (box12112_6_gram482_left.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a13281328231a7212130a3b853b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b362653281328231a7212130b38732b6a8b5a285728576b372b3b5837283b873b5637563b263b3626532813282312130b38732b6a8b57683b873b563b263b3626532813282312130)) = box12112_6_gram483_run0 := by decide +kernel

private def box12112_6_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram483_run0.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a13281328231a7212130a3b853b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b362653281328231))).map Grid.toRows)
private def box12112_6_gram483_run32 : Option (Grid 12) := box12112_6_gram483_run32Rows.map Grid.ofRows
private theorem box12112_6_gram483_run32_eq : (box12112_6_gram483_run0.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a13281328231a7212130a3b853b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b362653281328231)) = box12112_6_gram483_run32 := by decide +kernel

private def box12112_6_gram483_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram483_run32.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873))).map Grid.toRows)
private def box12112_6_gram483_run64 : Option (Grid 12) := box12112_6_gram483_run64Rows.map Grid.ofRows
private theorem box12112_6_gram483_run64_eq : (box12112_6_gram483_run32.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873)) = box12112_6_gram483_run64 := by decide +kernel

private def box12112_6_gram483_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram483_run64.bind (run row12112Orientation.signs 8 0x32b6b285b5a3b873b563b36265328231))).map Grid.toRows)
private def box12112_6_gram483_run96 : Option (Grid 12) := box12112_6_gram483_run96Rows.map Grid.ofRows
private theorem box12112_6_gram483_run96_eq : (box12112_6_gram483_run64.bind (run row12112Orientation.signs 8 0x32b6b285b5a3b873b563b36265328231)) = box12112_6_gram483_run96 := by decide +kernel

private theorem box12112_6_gram483_run : box12112_6_gram482_left.bind (run row12112Orientation.signs 104 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a13281328231a7212130a3b853b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b362653281328231a7212130b38732b6a8b5a285728576b372b3b5837283b873b5637563b263b3626532813282312130b38732b6a8b57683b873b563b263b3626532813282312130) = box12112_6_gram483_run96 :=
  run_from_eq row12112Orientation.signs 32 72 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a13281328231a7212130a3b853b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b362653281328231a7212130b38732b6a8b5a285728576b372b3b5837283b873b5637563b263b3626532813282312130b38732b6a8b57683b873b563b263b3626532813282312130 box12112_6_gram483_run0_eq (run_from_eq row12112Orientation.signs 32 40 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a13281328231a7212130a3b853b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b362653281328231 box12112_6_gram483_run32_eq (run_from_eq row12112Orientation.signs 32 8 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873 box12112_6_gram483_run64_eq (box12112_6_gram483_run96_eq)))

def box12112_6_gram483 : Tree 12 := .close 104 0x32b6b285b5a3b873b563b36265328231a321213053b8a3b7b38732b6a194b873b563b263a2539172b3626532a13281328231a721a321213053b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a13281328231a7212130a3b853b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b362653281328231a7212130b38732b6a8b5a285728576b372b3b5837283b873b5637563b263b3626532813282312130b38732b6a8b57683b873b563b263b3626532813282312130
private theorem box12112_6_gram483_checked : box12112_6_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram482_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram483_run (by decide +kernel)

private def box12112_6_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram482_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_6_gram484_run0 : Option (Grid 12) := box12112_6_gram484_run0Rows.map Grid.ofRows
private theorem box12112_6_gram484_run0_eq : (box12112_6_gram482_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_6_gram484_run0 := by decide +kernel

private theorem box12112_6_gram484_run : box12112_6_gram482_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_6_gram484_run0 :=
  box12112_6_gram484_run0_eq

def box12112_6_gram484 : Tree 12 := .close 2 0x803232b6
private theorem box12112_6_gram484_checked : box12112_6_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram482_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram484_run (by decide +kernel)

def box12112_6_gram482 : Tree 12 := .split 62 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b3628652 3 6 (132621962277983) box12112_6_gram483 box12112_6_gram484
private theorem box12112_6_gram482_checked : box12112_6_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram481_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram482_run box12112_6_gram482_left_eq box12112_6_gram482_right_eq box12112_6_gram483_checked box12112_6_gram484_checked

private def box12112_6_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram481_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b263b362b38732b6b873b2636582))).map Grid.toRows)
private def box12112_6_gram485_run0 : Option (Grid 12) := box12112_6_gram485_run0Rows.map Grid.ofRows
private theorem box12112_6_gram485_run0_eq : (box12112_6_gram481_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b263b362b38732b6b873b2636582)) = box12112_6_gram485_run0 := by decide +kernel

private def box12112_6_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram485_run0.bind (run row12112Orientation.signs 15 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_6_gram485_run32 : Option (Grid 12) := box12112_6_gram485_run32Rows.map Grid.ofRows
private theorem box12112_6_gram485_run32_eq : (box12112_6_gram485_run0.bind (run row12112Orientation.signs 15 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_6_gram485_run32 := by decide +kernel

private theorem box12112_6_gram485_run : box12112_6_gram481_right.bind (run row12112Orientation.signs 47 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b263b362b38732b6b873b2636582) = box12112_6_gram485_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b263b362b38732b6b873b2636582 box12112_6_gram485_run0_eq (box12112_6_gram485_run32_eq)

private def box12112_6_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram485_run32 0 0 3 6 (132621962277983) false).map Grid.toRows)
private def box12112_6_gram485_left : Option (Grid 12) := box12112_6_gram485_leftRows.map Grid.ofRows
private theorem box12112_6_gram485_left_eq : splitChild? row12112Orientation.signs box12112_6_gram485_run32 0 0 3 6 (132621962277983) false = box12112_6_gram485_left := by decide +kernel

private def box12112_6_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram485_run32 0 0 3 6 (132621962277983) true).map Grid.toRows)
private def box12112_6_gram485_right : Option (Grid 12) := box12112_6_gram485_rightRows.map Grid.ofRows
private theorem box12112_6_gram485_right_eq : splitChild? row12112Orientation.signs box12112_6_gram485_run32 0 0 3 6 (132621962277983) true = box12112_6_gram485_right := by decide +kernel

private def box12112_6_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram485_left.bind (run row12112Orientation.signs 17 0x32b6b273b36232b672857563b263b372728576b372b375637263b36265327683b263))).map Grid.toRows)
private def box12112_6_gram486_run0 : Option (Grid 12) := box12112_6_gram486_run0Rows.map Grid.ofRows
private theorem box12112_6_gram486_run0_eq : (box12112_6_gram485_left.bind (run row12112Orientation.signs 17 0x32b6b273b36232b672857563b263b372728576b372b375637263b36265327683b263)) = box12112_6_gram486_run0 := by decide +kernel

private theorem box12112_6_gram486_run : box12112_6_gram485_left.bind (run row12112Orientation.signs 17 0x32b6b273b36232b672857563b263b372728576b372b375637263b36265327683b263) = box12112_6_gram486_run0 :=
  box12112_6_gram486_run0_eq

def box12112_6_gram486 : Tree 12 := .close 17 0x32b6b273b36232b672857563b263b372728576b372b375637263b36265327683b263
private theorem box12112_6_gram486_checked : box12112_6_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram485_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram486_run (by decide +kernel)

private def box12112_6_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram485_right.bind (run row12112Orientation.signs 14 0xb365b583b873b362653253b8b38732b6b286b873b5638653b3626532))).map Grid.toRows)
private def box12112_6_gram487_run0 : Option (Grid 12) := box12112_6_gram487_run0Rows.map Grid.ofRows
private theorem box12112_6_gram487_run0_eq : (box12112_6_gram485_right.bind (run row12112Orientation.signs 14 0xb365b583b873b362653253b8b38732b6b286b873b5638653b3626532)) = box12112_6_gram487_run0 := by decide +kernel

private theorem box12112_6_gram487_run : box12112_6_gram485_right.bind (run row12112Orientation.signs 14 0xb365b583b873b362653253b8b38732b6b286b873b5638653b3626532) = box12112_6_gram487_run0 :=
  box12112_6_gram487_run0_eq

def box12112_6_gram487 : Tree 12 := .close 14 0xb365b583b873b362653253b8b38732b6b286b873b5638653b3626532
private theorem box12112_6_gram487_checked : box12112_6_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram485_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram487_run (by decide +kernel)

def box12112_6_gram485 : Tree 12 := .split 47 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b263b362b38732b6b873b2636582 3 6 (132621962277983) box12112_6_gram486 box12112_6_gram487
private theorem box12112_6_gram485_checked : box12112_6_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram481_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram485_run box12112_6_gram485_left_eq box12112_6_gram485_right_eq box12112_6_gram486_checked box12112_6_gram487_checked

def box12112_6_gram481 : Tree 12 := .split 10 0xb38732b6b8738673b362b387b873b263b362b263 2 8 (-153587640842020) box12112_6_gram482 box12112_6_gram485
private theorem box12112_6_gram481_checked : box12112_6_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram481_run box12112_6_gram481_left_eq box12112_6_gram481_right_eq box12112_6_gram482_checked box12112_6_gram485_checked

private def box12112_6_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram480_right.bind (run row12112Orientation.signs 12 0x816361828652613282316130213032b6b386658386736032))).map Grid.toRows)
private def box12112_6_gram488_run0 : Option (Grid 12) := box12112_6_gram488_run0Rows.map Grid.ofRows
private theorem box12112_6_gram488_run0_eq : (box12112_6_gram480_right.bind (run row12112Orientation.signs 12 0x816361828652613282316130213032b6b386658386736032)) = box12112_6_gram488_run0 := by decide +kernel

private theorem box12112_6_gram488_run : box12112_6_gram480_right.bind (run row12112Orientation.signs 12 0x816361828652613282316130213032b6b386658386736032) = box12112_6_gram488_run0 :=
  box12112_6_gram488_run0_eq

def box12112_6_gram488 : Tree 12 := .close 12 0x816361828652613282316130213032b6b386658386736032
private theorem box12112_6_gram488_checked : box12112_6_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram480_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram488_run (by decide +kernel)

def box12112_6_gram480 : Tree 12 := .split 7 0xb387b873b387b873b387b873b362 3 6 (156774944456248) box12112_6_gram481 box12112_6_gram488
private theorem box12112_6_gram480_checked : box12112_6_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram479_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram480_run box12112_6_gram480_left_eq box12112_6_gram480_right_eq box12112_6_gram481_checked box12112_6_gram488_checked

private def box12112_6_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram479_right.bind (run row12112Orientation.signs 32 0x3210b387b873b362b0626032823121303210b3877283b873b387b8736582b36221303210b387b29686739271823176212130612032107283b873b3628132613221303210823172302130))).map Grid.toRows)
private def box12112_6_gram489_run0 : Option (Grid 12) := box12112_6_gram489_run0Rows.map Grid.ofRows
private theorem box12112_6_gram489_run0_eq : (box12112_6_gram479_right.bind (run row12112Orientation.signs 32 0x3210b387b873b362b0626032823121303210b3877283b873b387b8736582b36221303210b387b29686739271823176212130612032107283b873b3628132613221303210823172302130)) = box12112_6_gram489_run0 := by decide +kernel

private def box12112_6_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram489_run0.bind (run row12112Orientation.signs 5 0x3210b387b873b362b062))).map Grid.toRows)
private def box12112_6_gram489_run32 : Option (Grid 12) := box12112_6_gram489_run32Rows.map Grid.ofRows
private theorem box12112_6_gram489_run32_eq : (box12112_6_gram489_run0.bind (run row12112Orientation.signs 5 0x3210b387b873b362b062)) = box12112_6_gram489_run32 := by decide +kernel

private theorem box12112_6_gram489_run : box12112_6_gram479_right.bind (run row12112Orientation.signs 37 0x3210b387b873b362b0626032823121303210b3877283b873b387b8736582b36221303210b387b29686739271823176212130612032107283b873b3628132613221303210823172302130) = box12112_6_gram489_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x3210b387b873b362b0626032823121303210b3877283b873b387b8736582b36221303210b387b29686739271823176212130612032107283b873b3628132613221303210823172302130 box12112_6_gram489_run0_eq (box12112_6_gram489_run32_eq)

private def box12112_6_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram489_run32 0 0 3 6 (156774944456248) false).map Grid.toRows)
private def box12112_6_gram489_left : Option (Grid 12) := box12112_6_gram489_leftRows.map Grid.ofRows
private theorem box12112_6_gram489_left_eq : splitChild? row12112Orientation.signs box12112_6_gram489_run32 0 0 3 6 (156774944456248) false = box12112_6_gram489_left := by decide +kernel

private def box12112_6_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram489_run32 0 0 3 6 (156774944456248) true).map Grid.toRows)
private def box12112_6_gram489_right : Option (Grid 12) := box12112_6_gram489_rightRows.map Grid.ofRows
private theorem box12112_6_gram489_right_eq : splitChild? row12112Orientation.signs box12112_6_gram489_run32 0 0 3 6 (156774944456248) true = box12112_6_gram489_right := by decide +kernel

private def box12112_6_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram489_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3624031b3877285b873b26343917521b362936251325186b173b26386539162516265326132))).map Grid.toRows)
private def box12112_6_gram490_run0 : Option (Grid 12) := box12112_6_gram490_run0Rows.map Grid.ofRows
private theorem box12112_6_gram490_run0_eq : (box12112_6_gram489_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3624031b3877285b873b26343917521b362936251325186b173b26386539162516265326132)) = box12112_6_gram490_run0 := by decide +kernel

private def box12112_6_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram490_run0.bind (run row12112Orientation.signs 4 0xb387b873b263b362))).map Grid.toRows)
private def box12112_6_gram490_run32 : Option (Grid 12) := box12112_6_gram490_run32Rows.map Grid.ofRows
private theorem box12112_6_gram490_run32_eq : (box12112_6_gram490_run0.bind (run row12112Orientation.signs 4 0xb387b873b263b362)) = box12112_6_gram490_run32 := by decide +kernel

private theorem box12112_6_gram490_run : box12112_6_gram489_left.bind (run row12112Orientation.signs 36 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3624031b3877285b873b26343917521b362936251325186b173b26386539162516265326132) = box12112_6_gram490_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3624031b3877285b873b26343917521b362936251325186b173b26386539162516265326132 box12112_6_gram490_run0_eq (box12112_6_gram490_run32_eq)

private def box12112_6_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram490_run32 0 0 3 6 (132621962277983) false).map Grid.toRows)
private def box12112_6_gram490_left : Option (Grid 12) := box12112_6_gram490_leftRows.map Grid.ofRows
private theorem box12112_6_gram490_left_eq : splitChild? row12112Orientation.signs box12112_6_gram490_run32 0 0 3 6 (132621962277983) false = box12112_6_gram490_left := by decide +kernel

private def box12112_6_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram490_run32 0 0 3 6 (132621962277983) true).map Grid.toRows)
private def box12112_6_gram490_right : Option (Grid 12) := box12112_6_gram490_rightRows.map Grid.ofRows
private theorem box12112_6_gram490_right_eq : splitChild? row12112Orientation.signs box12112_6_gram490_run32 0 0 3 6 (132621962277983) true = box12112_6_gram490_right := by decide +kernel

private def box12112_6_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram490_left.bind (run row12112Orientation.signs 32 0x93b6728572b3b263b372b3627521b98072b3b873b263b063b372b36272b3b263b372b362728572b3b263b372b3627521728572b3b263b372b362752172b3b263b372b36272b3b263b372b362b263b372b3627285b263b372b36290717521b26372637063b372b362a1947683b26391629062653261326032))).map Grid.toRows)
private def box12112_6_gram491_run0 : Option (Grid 12) := box12112_6_gram491_run0Rows.map Grid.ofRows
private theorem box12112_6_gram491_run0_eq : (box12112_6_gram490_left.bind (run row12112Orientation.signs 32 0x93b6728572b3b263b372b3627521b98072b3b873b263b063b372b36272b3b263b372b362728572b3b263b372b3627521728572b3b263b372b362752172b3b263b372b36272b3b263b372b362b263b372b3627285b263b372b36290717521b26372637063b372b362a1947683b26391629062653261326032)) = box12112_6_gram491_run0 := by decide +kernel

private def box12112_6_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram491_run0.bind (run row12112Orientation.signs 28 0x93b6728572b3b263b372b3627521b98072b3b873b263b063b372b36272b3b263b372b362728572b3b263b372b3627521728572b3b263b372))).map Grid.toRows)
private def box12112_6_gram491_run32 : Option (Grid 12) := box12112_6_gram491_run32Rows.map Grid.ofRows
private theorem box12112_6_gram491_run32_eq : (box12112_6_gram491_run0.bind (run row12112Orientation.signs 28 0x93b6728572b3b263b372b3627521b98072b3b873b263b063b372b36272b3b263b372b362728572b3b263b372b3627521728572b3b263b372)) = box12112_6_gram491_run32 := by decide +kernel

private theorem box12112_6_gram491_run : box12112_6_gram490_left.bind (run row12112Orientation.signs 60 0x93b6728572b3b263b372b3627521b98072b3b873b263b063b372b36272b3b263b372b362728572b3b263b372b3627521728572b3b263b372b362752172b3b263b372b36272b3b263b372b362b263b372b3627285b263b372b36290717521b26372637063b372b362a1947683b26391629062653261326032) = box12112_6_gram491_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x93b6728572b3b263b372b3627521b98072b3b873b263b063b372b36272b3b263b372b362728572b3b263b372b3627521728572b3b263b372b362752172b3b263b372b36272b3b263b372b362b263b372b3627285b263b372b36290717521b26372637063b372b362a1947683b26391629062653261326032 box12112_6_gram491_run0_eq (box12112_6_gram491_run32_eq)

private def box12112_6_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram491_run32 0 0 2 8 (-132251167909161) false).map Grid.toRows)
private def box12112_6_gram491_left : Option (Grid 12) := box12112_6_gram491_leftRows.map Grid.ofRows
private theorem box12112_6_gram491_left_eq : splitChild? row12112Orientation.signs box12112_6_gram491_run32 0 0 2 8 (-132251167909161) false = box12112_6_gram491_left := by decide +kernel

private def box12112_6_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram491_run32 0 0 2 8 (-132251167909161) true).map Grid.toRows)
private def box12112_6_gram491_right : Option (Grid 12) := box12112_6_gram491_rightRows.map Grid.ofRows
private theorem box12112_6_gram491_right_eq : splitChild? row12112Orientation.signs box12112_6_gram491_run32 0 0 2 8 (-132251167909161) true = box12112_6_gram491_right := by decide +kernel

private def box12112_6_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram491_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_6_gram492_run0 : Option (Grid 12) := box12112_6_gram492_run0Rows.map Grid.ofRows
private theorem box12112_6_gram492_run0_eq : (box12112_6_gram491_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_6_gram492_run0 := by decide +kernel

private theorem box12112_6_gram492_run : box12112_6_gram491_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_6_gram492_run0 :=
  box12112_6_gram492_run0_eq

def box12112_6_gram492 : Tree 12 := .close 1 0x8032
private theorem box12112_6_gram492_checked : box12112_6_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram491_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram492_run (by decide +kernel)

private def box12112_6_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram491_right.bind (run row12112Orientation.signs 32 0xb194b172b962b43242b19271435142514321b980b480421054ba51ba42a5b1a472b3b583b873b563b263b372b172b362a1524391b480a2b893b6a8b572b3b873b563b263b063b372b3624031728572b3b263b372b3624391))).map Grid.toRows)
private def box12112_6_gram493_run0 : Option (Grid 12) := box12112_6_gram493_run0Rows.map Grid.ofRows
private theorem box12112_6_gram493_run0_eq : (box12112_6_gram491_right.bind (run row12112Orientation.signs 32 0xb194b172b962b43242b19271435142514321b980b480421054ba51ba42a5b1a472b3b583b873b563b263b372b172b362a1524391b480a2b893b6a8b572b3b873b563b263b063b372b3624031728572b3b263b372b3624391)) = box12112_6_gram493_run0 := by decide +kernel

private def box12112_6_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram493_run0.bind (run row12112Orientation.signs 12 0xb194b172b962b43242b19271435142514321b980b4804210))).map Grid.toRows)
private def box12112_6_gram493_run32 : Option (Grid 12) := box12112_6_gram493_run32Rows.map Grid.ofRows
private theorem box12112_6_gram493_run32_eq : (box12112_6_gram493_run0.bind (run row12112Orientation.signs 12 0xb194b172b962b43242b19271435142514321b980b4804210)) = box12112_6_gram493_run32 := by decide +kernel

private theorem box12112_6_gram493_run : box12112_6_gram491_right.bind (run row12112Orientation.signs 44 0xb194b172b962b43242b19271435142514321b980b480421054ba51ba42a5b1a472b3b583b873b563b263b372b172b362a1524391b480a2b893b6a8b572b3b873b563b263b063b372b3624031728572b3b263b372b3624391) = box12112_6_gram493_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb194b172b962b43242b19271435142514321b980b480421054ba51ba42a5b1a472b3b583b873b563b263b372b172b362a1524391b480a2b893b6a8b572b3b873b563b263b063b372b3624031728572b3b263b372b3624391 box12112_6_gram493_run0_eq (box12112_6_gram493_run32_eq)

def box12112_6_gram493 : Tree 12 := .close 44 0xb194b172b962b43242b19271435142514321b980b480421054ba51ba42a5b1a472b3b583b873b563b263b372b172b362a1524391b480a2b893b6a8b572b3b873b563b263b063b372b3624031728572b3b263b372b3624391
private theorem box12112_6_gram493_checked : box12112_6_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram491_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram493_run (by decide +kernel)

def box12112_6_gram491 : Tree 12 := .split 60 0x93b6728572b3b263b372b3627521b98072b3b873b263b063b372b36272b3b263b372b362728572b3b263b372b3627521728572b3b263b372b362752172b3b263b372b36272b3b263b372b362b263b372b3627285b263b372b36290717521b26372637063b372b362a1947683b26391629062653261326032 2 8 (-132251167909161) box12112_6_gram492 box12112_6_gram493
private theorem box12112_6_gram491_checked : box12112_6_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram490_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram491_run box12112_6_gram491_left_eq box12112_6_gram491_right_eq box12112_6_gram492_checked box12112_6_gram493_checked

private def box12112_6_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram490_right.bind (run row12112Orientation.signs 32 0xb241b4212130421032b642a5b1a4a194b263a953b372b172b362a15251324031b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b5839583b8738673b073b563b263b36243918231762175216521b980a7b8b38793b6538672b3b973b8738673b2638163b063b3629362916290627632653261326032))).map Grid.toRows)
private def box12112_6_gram494_run0 : Option (Grid 12) := box12112_6_gram494_run0Rows.map Grid.ofRows
private theorem box12112_6_gram494_run0_eq : (box12112_6_gram490_right.bind (run row12112Orientation.signs 32 0xb241b4212130421032b642a5b1a4a194b263a953b372b172b362a15251324031b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b5839583b8738673b073b563b263b36243918231762175216521b980a7b8b38793b6538672b3b973b8738673b2638163b063b3629362916290627632653261326032)) = box12112_6_gram494_run0 := by decide +kernel

private def box12112_6_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram494_run0.bind (run row12112Orientation.signs 28 0xb241b4212130421032b642a5b1a4a194b263a953b372b172b362a15251324031b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b583))).map Grid.toRows)
private def box12112_6_gram494_run32 : Option (Grid 12) := box12112_6_gram494_run32Rows.map Grid.ofRows
private theorem box12112_6_gram494_run32_eq : (box12112_6_gram494_run0.bind (run row12112Orientation.signs 28 0xb241b4212130421032b642a5b1a4a194b263a953b372b172b362a15251324031b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b583)) = box12112_6_gram494_run32 := by decide +kernel

private theorem box12112_6_gram494_run : box12112_6_gram490_right.bind (run row12112Orientation.signs 60 0xb241b4212130421032b642a5b1a4a194b263a953b372b172b362a15251324031b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b5839583b8738673b073b563b263b36243918231762175216521b980a7b8b38793b6538672b3b973b8738673b2638163b063b3629362916290627632653261326032) = box12112_6_gram494_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb241b4212130421032b642a5b1a4a194b263a953b372b172b362a15251324031b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b5839583b8738673b073b563b263b36243918231762175216521b980a7b8b38793b6538672b3b973b8738673b2638163b063b3629362916290627632653261326032 box12112_6_gram494_run0_eq (box12112_6_gram494_run32_eq)

def box12112_6_gram494 : Tree 12 := .close 60 0xb241b4212130421032b642a5b1a4a194b263a953b372b172b362a15251324031b480a3b8a2b8a3b7b38793b65386b086a8b5728572b3b5839583b8738673b073b563b263b36243918231762175216521b980a7b8b38793b6538672b3b973b8738673b2638163b063b3629362916290627632653261326032
private theorem box12112_6_gram494_checked : box12112_6_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram490_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram494_run (by decide +kernel)

def box12112_6_gram490 : Tree 12 := .split 36 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3624031b3877285b873b26343917521b362936251325186b173b26386539162516265326132 3 6 (132621962277983) box12112_6_gram491 box12112_6_gram494
private theorem box12112_6_gram490_checked : box12112_6_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram489_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram490_run box12112_6_gram490_left_eq box12112_6_gram490_right_eq box12112_6_gram491_checked box12112_6_gram494_checked

private def box12112_6_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram489_right.bind (run row12112Orientation.signs 18 0x60536582638253625062865263526532603232b663858265658360838673653276216130))).map Grid.toRows)
private def box12112_6_gram495_run0 : Option (Grid 12) := box12112_6_gram495_run0Rows.map Grid.ofRows
private theorem box12112_6_gram495_run0_eq : (box12112_6_gram489_right.bind (run row12112Orientation.signs 18 0x60536582638253625062865263526532603232b663858265658360838673653276216130)) = box12112_6_gram495_run0 := by decide +kernel

private theorem box12112_6_gram495_run : box12112_6_gram489_right.bind (run row12112Orientation.signs 18 0x60536582638253625062865263526532603232b663858265658360838673653276216130) = box12112_6_gram495_run0 :=
  box12112_6_gram495_run0_eq

def box12112_6_gram495 : Tree 12 := .close 18 0x60536582638253625062865263526532603232b663858265658360838673653276216130
private theorem box12112_6_gram495_checked : box12112_6_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram489_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram495_run (by decide +kernel)

def box12112_6_gram489 : Tree 12 := .split 37 0x3210b387b873b362b0626032823121303210b3877283b873b387b8736582b36221303210b387b29686739271823176212130612032107283b873b3628132613221303210823172302130 3 6 (156774944456248) box12112_6_gram490 box12112_6_gram495
private theorem box12112_6_gram489_checked : box12112_6_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram479_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram489_run box12112_6_gram489_left_eq box12112_6_gram489_right_eq box12112_6_gram490_checked box12112_6_gram495_checked

def box12112_6_gram479 : Tree 12 := .split 1 0x3280 2 3 (77487757679896) box12112_6_gram480 box12112_6_gram489
theorem box12112_6_gram479_checked : box12112_6_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram478_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram479_run box12112_6_gram479_left_eq box12112_6_gram479_right_eq box12112_6_gram480_checked box12112_6_gram489_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
