module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1580_right.bind (run row27686Orientation.signs 7 0x9541543143a775a154a1a471a351))).map Grid.toRows)
private def box27686_21_gram1632_run0 : Option (Grid 12) := box27686_21_gram1632_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1632_run0_eq : (box27686_21_gram1580_right.bind (run row27686Orientation.signs 7 0x9541543143a775a154a1a471a351)) = box27686_21_gram1632_run0 := by decide +kernel

private theorem box27686_21_gram1632_run : box27686_21_gram1580_right.bind (run row27686Orientation.signs 7 0x9541543143a775a154a1a471a351) = box27686_21_gram1632_run0 :=
  box27686_21_gram1632_run0_eq

private def box27686_21_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1632_run0 0 0 3 7 (89197175071735) false).map Grid.toRows)
private def box27686_21_gram1632_left : Option (Grid 12) := box27686_21_gram1632_leftRows.map Grid.ofRows
private theorem box27686_21_gram1632_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1632_run0 0 0 3 7 (89197175071735) false = box27686_21_gram1632_left := by decide +kernel

private def box27686_21_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1632_run0 0 0 3 7 (89197175071735) true).map Grid.toRows)
private def box27686_21_gram1632_right : Option (Grid 12) := box27686_21_gram1632_rightRows.map Grid.ofRows
private theorem box27686_21_gram1632_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1632_run0 0 0 3 7 (89197175071735) true = box27686_21_gram1632_right := by decide +kernel

private theorem box27686_21_gram1633_run : box27686_21_gram1632_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1632_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1632_left

private def box27686_21_gram1633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1632_left 0 0 1 10 (184989043624472) false).map Grid.toRows)
private def box27686_21_gram1633_left : Option (Grid 12) := box27686_21_gram1633_leftRows.map Grid.ofRows
private theorem box27686_21_gram1633_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1632_left 0 0 1 10 (184989043624472) false = box27686_21_gram1633_left := by decide +kernel

private def box27686_21_gram1633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1632_left 0 0 1 10 (184989043624472) true).map Grid.toRows)
private def box27686_21_gram1633_right : Option (Grid 12) := box27686_21_gram1633_rightRows.map Grid.ofRows
private theorem box27686_21_gram1633_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1632_left 0 0 1 10 (184989043624472) true = box27686_21_gram1633_right := by decide +kernel

private theorem box27686_21_gram1634_run : box27686_21_gram1633_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1633_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1633_left

private def box27686_21_gram1634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1633_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram1634_left : Option (Grid 12) := box27686_21_gram1634_leftRows.map Grid.ofRows
private theorem box27686_21_gram1634_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1633_left 0 0 1 7 (-93538505663266) false = box27686_21_gram1634_left := by decide +kernel

private def box27686_21_gram1634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1633_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram1634_right : Option (Grid 12) := box27686_21_gram1634_rightRows.map Grid.ofRows
private theorem box27686_21_gram1634_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1633_left 0 0 1 7 (-93538505663266) true = box27686_21_gram1634_right := by decide +kernel

private def box27686_21_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1634_left.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_21_gram1635_run0 : Option (Grid 12) := box27686_21_gram1635_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1635_run0_eq : (box27686_21_gram1634_left.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_21_gram1635_run0 := by decide +kernel

private theorem box27686_21_gram1635_run : box27686_21_gram1634_left.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_21_gram1635_run0 :=
  box27686_21_gram1635_run0_eq

def box27686_21_gram1635 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_21_gram1635_checked : box27686_21_gram1635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1634_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1635_run (by decide +kernel)

private def box27686_21_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1634_right.bind (run row27686Orientation.signs 20 0x75a3537175a3a351537175a35371a35175a35371a35175a3537175a3a35197535371507375a17031))).map Grid.toRows)
private def box27686_21_gram1636_run0 : Option (Grid 12) := box27686_21_gram1636_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1636_run0_eq : (box27686_21_gram1634_right.bind (run row27686Orientation.signs 20 0x75a3537175a3a351537175a35371a35175a35371a35175a3537175a3a35197535371507375a17031)) = box27686_21_gram1636_run0 := by decide +kernel

private theorem box27686_21_gram1636_run : box27686_21_gram1634_right.bind (run row27686Orientation.signs 20 0x75a3537175a3a351537175a35371a35175a35371a35175a3537175a3a35197535371507375a17031) = box27686_21_gram1636_run0 :=
  box27686_21_gram1636_run0_eq

private def box27686_21_gram1636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1636_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram1636_left : Option (Grid 12) := box27686_21_gram1636_leftRows.map Grid.ofRows
private theorem box27686_21_gram1636_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1636_run0 0 0 3 7 (77331724767431) false = box27686_21_gram1636_left := by decide +kernel

private def box27686_21_gram1636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1636_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram1636_right : Option (Grid 12) := box27686_21_gram1636_rightRows.map Grid.ofRows
private theorem box27686_21_gram1636_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1636_run0 0 0 3 7 (77331724767431) true = box27686_21_gram1636_right := by decide +kernel

private def box27686_21_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1636_left.bind (run row27686Orientation.signs 7 0x75a35371a35175a35371a35175a3))).map Grid.toRows)
private def box27686_21_gram1637_run0 : Option (Grid 12) := box27686_21_gram1637_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1637_run0_eq : (box27686_21_gram1636_left.bind (run row27686Orientation.signs 7 0x75a35371a35175a35371a35175a3)) = box27686_21_gram1637_run0 := by decide +kernel

private theorem box27686_21_gram1637_run : box27686_21_gram1636_left.bind (run row27686Orientation.signs 7 0x75a35371a35175a35371a35175a3) = box27686_21_gram1637_run0 :=
  box27686_21_gram1637_run0_eq

private def box27686_21_gram1637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1637_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1637_left : Option (Grid 12) := box27686_21_gram1637_leftRows.map Grid.ofRows
private theorem box27686_21_gram1637_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1637_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1637_left := by decide +kernel

private def box27686_21_gram1637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1637_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1637_right : Option (Grid 12) := box27686_21_gram1637_rightRows.map Grid.ofRows
private theorem box27686_21_gram1637_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1637_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1637_right := by decide +kernel

private def box27686_21_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1637_left.bind (run row27686Orientation.signs 4 0xa17575a353717531))).map Grid.toRows)
private def box27686_21_gram1638_run0 : Option (Grid 12) := box27686_21_gram1638_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1638_run0_eq : (box27686_21_gram1637_left.bind (run row27686Orientation.signs 4 0xa17575a353717531)) = box27686_21_gram1638_run0 := by decide +kernel

private theorem box27686_21_gram1638_run : box27686_21_gram1637_left.bind (run row27686Orientation.signs 4 0xa17575a353717531) = box27686_21_gram1638_run0 :=
  box27686_21_gram1638_run0_eq

def box27686_21_gram1638 : Tree 12 := .close 4 0xa17575a353717531
private theorem box27686_21_gram1638_checked : box27686_21_gram1638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1637_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1638_run (by decide +kernel)

private def box27686_21_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1637_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a380a184715371a351a05170515031a621327061a587a375a381a3a273a6537653a07263525371a35170513270213084a732a7a67587a375a35273914363725371a351705154314031327043a732a775a3a273a471637153714371a351705170315031))).map Grid.toRows)
private def box27686_21_gram1639_run0 : Option (Grid 12) := box27686_21_gram1639_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1639_run0_eq : (box27686_21_gram1637_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a380a184715371a351a05170515031a621327061a587a375a381a3a273a6537653a07263525371a35170513270213084a732a7a67587a375a35273914363725371a351705154314031327043a732a775a3a273a471637153714371a351705170315031)) = box27686_21_gram1639_run0 := by decide +kernel

private def box27686_21_gram1639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1639_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a380a184715371a351a05170515031a621327061a587a375a381a3a273a6537653a072))).map Grid.toRows)
private def box27686_21_gram1639_run32 : Option (Grid 12) := box27686_21_gram1639_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1639_run32_eq : (box27686_21_gram1639_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a380a184715371a351a05170515031a621327061a587a375a381a3a273a6537653a072)) = box27686_21_gram1639_run32 := by decide +kernel

private def box27686_21_gram1639_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1639_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351))).map Grid.toRows)
private def box27686_21_gram1639_run64 : Option (Grid 12) := box27686_21_gram1639_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1639_run64_eq : (box27686_21_gram1639_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351)) = box27686_21_gram1639_run64 := by decide +kernel

private def box27686_21_gram1639_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1639_run64.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6637575a3967153718621762198402130))).map Grid.toRows)
private def box27686_21_gram1639_run96 : Option (Grid 12) := box27686_21_gram1639_run96Rows.map Grid.ofRows
private theorem box27686_21_gram1639_run96_eq : (box27686_21_gram1639_run64.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6637575a3967153718621762198402130)) = box27686_21_gram1639_run96 := by decide +kernel

private theorem box27686_21_gram1639_run : box27686_21_gram1637_right.bind (run row27686Orientation.signs 108 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a380a184715371a351a05170515031a621327061a587a375a381a3a273a6537653a07263525371a35170513270213084a732a7a67587a375a35273914363725371a351705154314031327043a732a775a3a273a471637153714371a351705170315031) = box27686_21_gram1639_run96 :=
  run_from_eq row27686Orientation.signs 32 76 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a380a184715371a351a05170515031a621327061a587a375a381a3a273a6537653a07263525371a35170513270213084a732a7a67587a375a35273914363725371a351705154314031327043a732a775a3a273a471637153714371a351705170315031 box27686_21_gram1639_run0_eq (run_from_eq row27686Orientation.signs 32 44 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a380a184715371a351a05170515031a621327061a587a375a381a3a273a6537653a072 box27686_21_gram1639_run32_eq (run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351 box27686_21_gram1639_run64_eq (box27686_21_gram1639_run96_eq)))

def box27686_21_gram1639 : Tree 12 := .close 108 0x63b996b8b39898b6637575a396715371862176219840213086b996b832a798b6617580a3827396718471a351a05150318621762132709840213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a380a184715371a351a05170515031a621327061a587a375a381a3a273a6537653a07263525371a35170513270213084a732a7a67587a375a35273914363725371a351705154314031327043a732a775a3a273a471637153714371a351705170315031
private theorem box27686_21_gram1639_checked : box27686_21_gram1639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1637_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1639_run (by decide +kernel)

def box27686_21_gram1637 : Tree 12 := .split 7 0x75a35371a35175a35371a35175a3 1 7 (-82107188418115) box27686_21_gram1638 box27686_21_gram1639
private theorem box27686_21_gram1637_checked : box27686_21_gram1637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1636_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1637_run box27686_21_gram1637_left_eq box27686_21_gram1637_right_eq box27686_21_gram1638_checked box27686_21_gram1639_checked

private def box27686_21_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1636_right.bind (run row27686Orientation.signs 8 0xa751753171a5a17575a35371a3517531))).map Grid.toRows)
private def box27686_21_gram1640_run0 : Option (Grid 12) := box27686_21_gram1640_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1640_run0_eq : (box27686_21_gram1636_right.bind (run row27686Orientation.signs 8 0xa751753171a5a17575a35371a3517531)) = box27686_21_gram1640_run0 := by decide +kernel

private theorem box27686_21_gram1640_run : box27686_21_gram1636_right.bind (run row27686Orientation.signs 8 0xa751753171a5a17575a35371a3517531) = box27686_21_gram1640_run0 :=
  box27686_21_gram1640_run0_eq

def box27686_21_gram1640 : Tree 12 := .close 8 0xa751753171a5a17575a35371a3517531
private theorem box27686_21_gram1640_checked : box27686_21_gram1640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1636_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1640_run (by decide +kernel)

def box27686_21_gram1636 : Tree 12 := .split 20 0x75a3537175a3a351537175a35371a35175a35371a35175a3537175a3a35197535371507375a17031 3 7 (77331724767431) box27686_21_gram1637 box27686_21_gram1640
private theorem box27686_21_gram1636_checked : box27686_21_gram1636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1634_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1636_run box27686_21_gram1636_left_eq box27686_21_gram1636_right_eq box27686_21_gram1637_checked box27686_21_gram1640_checked

def box27686_21_gram1634 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram1635 box27686_21_gram1636
private theorem box27686_21_gram1634_checked : box27686_21_gram1634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1633_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1634_run box27686_21_gram1634_left_eq box27686_21_gram1634_right_eq box27686_21_gram1635_checked box27686_21_gram1636_checked

private def box27686_21_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1633_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1641_run0 : Option (Grid 12) := box27686_21_gram1641_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1641_run0_eq : (box27686_21_gram1633_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1641_run0 := by decide +kernel

private theorem box27686_21_gram1641_run : box27686_21_gram1633_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1641_run0 :=
  box27686_21_gram1641_run0_eq

def box27686_21_gram1641 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1641_checked : box27686_21_gram1641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1633_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1641_run (by decide +kernel)

def box27686_21_gram1633 : Tree 12 := .split 0 0x0 1 10 (184989043624472) box27686_21_gram1634 box27686_21_gram1641
private theorem box27686_21_gram1633_checked : box27686_21_gram1633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1632_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1633_run box27686_21_gram1633_left_eq box27686_21_gram1633_right_eq box27686_21_gram1634_checked box27686_21_gram1641_checked

private def box27686_21_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1632_right.bind (run row27686Orientation.signs 3 0x71a575a37531))).map Grid.toRows)
private def box27686_21_gram1642_run0 : Option (Grid 12) := box27686_21_gram1642_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1642_run0_eq : (box27686_21_gram1632_right.bind (run row27686Orientation.signs 3 0x71a575a37531)) = box27686_21_gram1642_run0 := by decide +kernel

private theorem box27686_21_gram1642_run : box27686_21_gram1632_right.bind (run row27686Orientation.signs 3 0x71a575a37531) = box27686_21_gram1642_run0 :=
  box27686_21_gram1642_run0_eq

def box27686_21_gram1642 : Tree 12 := .close 3 0x71a575a37531
private theorem box27686_21_gram1642_checked : box27686_21_gram1642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1632_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1642_run (by decide +kernel)

def box27686_21_gram1632 : Tree 12 := .split 7 0x9541543143a775a154a1a471a351 3 7 (89197175071735) box27686_21_gram1633 box27686_21_gram1642
theorem box27686_21_gram1632_checked : box27686_21_gram1632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1580_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1632_run box27686_21_gram1632_left_eq box27686_21_gram1632_right_eq box27686_21_gram1633_checked box27686_21_gram1642_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
