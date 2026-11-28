module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1490_right.bind (run row27686Orientation.signs 7 0x9541543143a775a154a1a471a351))).map Grid.toRows)
private def box27686_20_gram1542_run0 : Option (Grid 12) := box27686_20_gram1542_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1542_run0_eq : (box27686_20_gram1490_right.bind (run row27686Orientation.signs 7 0x9541543143a775a154a1a471a351)) = box27686_20_gram1542_run0 := by decide +kernel

private theorem box27686_20_gram1542_run : box27686_20_gram1490_right.bind (run row27686Orientation.signs 7 0x9541543143a775a154a1a471a351) = box27686_20_gram1542_run0 :=
  box27686_20_gram1542_run0_eq

private def box27686_20_gram1542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1542_run0 0 0 3 7 (88867093120948) false).map Grid.toRows)
private def box27686_20_gram1542_left : Option (Grid 12) := box27686_20_gram1542_leftRows.map Grid.ofRows
private theorem box27686_20_gram1542_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1542_run0 0 0 3 7 (88867093120948) false = box27686_20_gram1542_left := by decide +kernel

private def box27686_20_gram1542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1542_run0 0 0 3 7 (88867093120948) true).map Grid.toRows)
private def box27686_20_gram1542_right : Option (Grid 12) := box27686_20_gram1542_rightRows.map Grid.ofRows
private theorem box27686_20_gram1542_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1542_run0 0 0 3 7 (88867093120948) true = box27686_20_gram1542_right := by decide +kernel

private theorem box27686_20_gram1543_run : box27686_20_gram1542_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1542_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1542_left

private def box27686_20_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1542_left 0 0 1 10 (184759304999174) false).map Grid.toRows)
private def box27686_20_gram1543_left : Option (Grid 12) := box27686_20_gram1543_leftRows.map Grid.ofRows
private theorem box27686_20_gram1543_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1542_left 0 0 1 10 (184759304999174) false = box27686_20_gram1543_left := by decide +kernel

private def box27686_20_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1542_left 0 0 1 10 (184759304999174) true).map Grid.toRows)
private def box27686_20_gram1543_right : Option (Grid 12) := box27686_20_gram1543_rightRows.map Grid.ofRows
private theorem box27686_20_gram1543_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1542_left 0 0 1 10 (184759304999174) true = box27686_20_gram1543_right := by decide +kernel

private theorem box27686_20_gram1544_run : box27686_20_gram1543_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1543_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1543_left

private def box27686_20_gram1544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1543_left 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram1544_left : Option (Grid 12) := box27686_20_gram1544_leftRows.map Grid.ofRows
private theorem box27686_20_gram1544_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1543_left 0 0 1 7 (-93128684350647) false = box27686_20_gram1544_left := by decide +kernel

private def box27686_20_gram1544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1543_left 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram1544_right : Option (Grid 12) := box27686_20_gram1544_rightRows.map Grid.ofRows
private theorem box27686_20_gram1544_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1543_left 0 0 1 7 (-93128684350647) true = box27686_20_gram1544_right := by decide +kernel

private def box27686_20_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1544_left.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_20_gram1545_run0 : Option (Grid 12) := box27686_20_gram1545_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1545_run0_eq : (box27686_20_gram1544_left.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_20_gram1545_run0 := by decide +kernel

private theorem box27686_20_gram1545_run : box27686_20_gram1544_left.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_20_gram1545_run0 :=
  box27686_20_gram1545_run0_eq

def box27686_20_gram1545 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_20_gram1545_checked : box27686_20_gram1545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1544_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1545_run (by decide +kernel)

private def box27686_20_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1544_right.bind (run row27686Orientation.signs 10 0x75a39753a351537175a3a3515371507375a17031))).map Grid.toRows)
private def box27686_20_gram1546_run0 : Option (Grid 12) := box27686_20_gram1546_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1546_run0_eq : (box27686_20_gram1544_right.bind (run row27686Orientation.signs 10 0x75a39753a351537175a3a3515371507375a17031)) = box27686_20_gram1546_run0 := by decide +kernel

private theorem box27686_20_gram1546_run : box27686_20_gram1544_right.bind (run row27686Orientation.signs 10 0x75a39753a351537175a3a3515371507375a17031) = box27686_20_gram1546_run0 :=
  box27686_20_gram1546_run0_eq

private def box27686_20_gram1546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1546_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram1546_left : Option (Grid 12) := box27686_20_gram1546_leftRows.map Grid.ofRows
private theorem box27686_20_gram1546_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1546_run0 0 0 3 7 (76987106416912) false = box27686_20_gram1546_left := by decide +kernel

private def box27686_20_gram1546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1546_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram1546_right : Option (Grid 12) := box27686_20_gram1546_rightRows.map Grid.ofRows
private theorem box27686_20_gram1546_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1546_run0 0 0 3 7 (76987106416912) true = box27686_20_gram1546_right := by decide +kernel

private def box27686_20_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1546_left.bind (run row27686Orientation.signs 32 0x75a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a35175a35371a35175a35371a35132a075a3a2735371a351a05175a35371a35175a35371a35175a35371a35175a35371a35175a35371))).map Grid.toRows)
private def box27686_20_gram1547_run0 : Option (Grid 12) := box27686_20_gram1547_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1547_run0_eq : (box27686_20_gram1546_left.bind (run row27686Orientation.signs 32 0x75a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a35175a35371a35175a35371a35132a075a3a2735371a351a05175a35371a35175a35371a35175a35371a35175a35371a35175a35371)) = box27686_20_gram1547_run0 := by decide +kernel

private def box27686_20_gram1547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1547_run0.bind (run row27686Orientation.signs 11 0x75a3a2735371a35132a075a3a2735371a35132a075a3))).map Grid.toRows)
private def box27686_20_gram1547_run32 : Option (Grid 12) := box27686_20_gram1547_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1547_run32_eq : (box27686_20_gram1547_run0.bind (run row27686Orientation.signs 11 0x75a3a2735371a35132a075a3a2735371a35132a075a3)) = box27686_20_gram1547_run32 := by decide +kernel

private theorem box27686_20_gram1547_run : box27686_20_gram1546_left.bind (run row27686Orientation.signs 43 0x75a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a35175a35371a35175a35371a35132a075a3a2735371a351a05175a35371a35175a35371a35175a35371a35175a35371a35175a35371) = box27686_20_gram1547_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x75a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a35175a35371a35175a35371a35132a075a3a2735371a351a05175a35371a35175a35371a35175a35371a35175a35371a35175a35371 box27686_20_gram1547_run0_eq (box27686_20_gram1547_run32_eq)

private def box27686_20_gram1547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1547_run32 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1547_left : Option (Grid 12) := box27686_20_gram1547_leftRows.map Grid.ofRows
private theorem box27686_20_gram1547_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1547_run32 0 0 1 7 (-81674856769581) false = box27686_20_gram1547_left := by decide +kernel

private def box27686_20_gram1547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1547_run32 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1547_right : Option (Grid 12) := box27686_20_gram1547_rightRows.map Grid.ofRows
private theorem box27686_20_gram1547_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1547_run32 0 0 1 7 (-81674856769581) true = box27686_20_gram1547_right := by decide +kernel

private def box27686_20_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1547_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_20_gram1548_run0 : Option (Grid 12) := box27686_20_gram1548_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1548_run0_eq : (box27686_20_gram1547_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_20_gram1548_run0 := by decide +kernel

private theorem box27686_20_gram1548_run : box27686_20_gram1547_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_20_gram1548_run0 :=
  box27686_20_gram1548_run0_eq

def box27686_20_gram1548 : Tree 12 := .close 2 0x71a57531
private theorem box27686_20_gram1548_checked : box27686_20_gram1548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1547_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1548_run (by decide +kernel)

private def box27686_20_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1547_right.bind (run row27686Orientation.signs 32 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a384715371a351a05170515031a6213270213032a761a587a375a381a3a2738073a6537653635287a15371a3517051327084a732a7a67587a375a35273914363725371a351705154314031327043a732a775a376a2a471637153714371a351705170315031))).map Grid.toRows)
private def box27686_20_gram1549_run0 : Option (Grid 12) := box27686_20_gram1549_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1549_run0_eq : (box27686_20_gram1547_right.bind (run row27686Orientation.signs 32 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a384715371a351a05170515031a6213270213032a761a587a375a381a3a2738073a6537653635287a15371a3517051327084a732a7a67587a375a35273914363725371a351705154314031327043a732a775a376a2a471637153714371a351705170315031)) = box27686_20_gram1549_run0 := by decide +kernel

private def box27686_20_gram1549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1549_run0.bind (run row27686Orientation.signs 32 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a384715371a351a05170515031a6213270213032a761a587a375a381a3a2738073a6537653))).map Grid.toRows)
private def box27686_20_gram1549_run32 : Option (Grid 12) := box27686_20_gram1549_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1549_run32_eq : (box27686_20_gram1549_run0.bind (run row27686Orientation.signs 32 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a384715371a351a05170515031a6213270213032a761a587a375a381a3a2738073a6537653)) = box27686_20_gram1549_run32 := by decide +kernel

private def box27686_20_gram1549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1549_run32.bind (run row27686Orientation.signs 32 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a051))).map Grid.toRows)
private def box27686_20_gram1549_run64 : Option (Grid 12) := box27686_20_gram1549_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1549_run64_eq : (box27686_20_gram1549_run32.bind (run row27686Orientation.signs 32 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a051)) = box27686_20_gram1549_run64 := by decide +kernel

private def box27686_20_gram1549_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1549_run64.bind (run row27686Orientation.signs 22 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a3))).map Grid.toRows)
private def box27686_20_gram1549_run96 : Option (Grid 12) := box27686_20_gram1549_run96Rows.map Grid.ofRows
private theorem box27686_20_gram1549_run96_eq : (box27686_20_gram1549_run64.bind (run row27686Orientation.signs 22 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a3)) = box27686_20_gram1549_run96 := by decide +kernel

private theorem box27686_20_gram1549_run : box27686_20_gram1547_right.bind (run row27686Orientation.signs 118 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a384715371a351a05170515031a6213270213032a761a587a375a381a3a2738073a6537653635287a15371a3517051327084a732a7a67587a375a35273914363725371a351705154314031327043a732a775a376a2a471637153714371a351705170315031) = box27686_20_gram1549_run96 :=
  run_from_eq row27686Orientation.signs 32 86 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a384715371a351a05170515031a6213270213032a761a587a375a381a3a2738073a6537653635287a15371a3517051327084a732a7a67587a375a35273914363725371a351705154314031327043a732a775a376a2a471637153714371a351705170315031 box27686_20_gram1549_run0_eq (run_from_eq row27686Orientation.signs 32 54 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a384715371a351a05170515031a6213270213032a761a587a375a381a3a2738073a6537653 box27686_20_gram1549_run32_eq (run_from_eq row27686Orientation.signs 32 22 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a051 box27686_20_gram1549_run64_eq (box27686_20_gram1549_run96_eq)))

def box27686_20_gram1549 : Tree 12 := .close 118 0x956363b996b8b39898b69576637575a39543967154715371862176219840213086b996b832a798b6617575a381a380a38273807387a196718471a351a051503186217621327098409740213086b932a79675617587a375a381a380a3827395439671847154715371a351a0517051503176213270984097409540213032a761a587a375a381a380a384715371a351a05170515031a6213270213032a761a587a375a381a3a2738073a6537653635287a15371a3517051327084a732a7a67587a375a35273914363725371a351705154314031327043a732a775a376a2a471637153714371a351705170315031
private theorem box27686_20_gram1549_checked : box27686_20_gram1549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1547_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1549_run (by decide +kernel)

def box27686_20_gram1547 : Tree 12 := .split 43 0x75a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a35371a35175a35371a35175a35371a35132a075a3a2735371a351a05175a35371a35175a35371a35175a35371a35175a35371a35175a35371 1 7 (-81674856769581) box27686_20_gram1548 box27686_20_gram1549
private theorem box27686_20_gram1547_checked : box27686_20_gram1547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1546_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1547_run box27686_20_gram1547_left_eq box27686_20_gram1547_right_eq box27686_20_gram1548_checked box27686_20_gram1549_checked

private def box27686_20_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1546_right.bind (run row27686Orientation.signs 4 0xa175753171a57531))).map Grid.toRows)
private def box27686_20_gram1550_run0 : Option (Grid 12) := box27686_20_gram1550_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1550_run0_eq : (box27686_20_gram1546_right.bind (run row27686Orientation.signs 4 0xa175753171a57531)) = box27686_20_gram1550_run0 := by decide +kernel

private theorem box27686_20_gram1550_run : box27686_20_gram1546_right.bind (run row27686Orientation.signs 4 0xa175753171a57531) = box27686_20_gram1550_run0 :=
  box27686_20_gram1550_run0_eq

def box27686_20_gram1550 : Tree 12 := .close 4 0xa175753171a57531
private theorem box27686_20_gram1550_checked : box27686_20_gram1550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1546_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1550_run (by decide +kernel)

def box27686_20_gram1546 : Tree 12 := .split 10 0x75a39753a351537175a3a3515371507375a17031 3 7 (76987106416912) box27686_20_gram1547 box27686_20_gram1550
private theorem box27686_20_gram1546_checked : box27686_20_gram1546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1544_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1546_run box27686_20_gram1546_left_eq box27686_20_gram1546_right_eq box27686_20_gram1547_checked box27686_20_gram1550_checked

def box27686_20_gram1544 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram1545 box27686_20_gram1546
private theorem box27686_20_gram1544_checked : box27686_20_gram1544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1543_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1544_run box27686_20_gram1544_left_eq box27686_20_gram1544_right_eq box27686_20_gram1545_checked box27686_20_gram1546_checked

private def box27686_20_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1543_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram1551_run0 : Option (Grid 12) := box27686_20_gram1551_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1551_run0_eq : (box27686_20_gram1543_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram1551_run0 := by decide +kernel

private theorem box27686_20_gram1551_run : box27686_20_gram1543_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram1551_run0 :=
  box27686_20_gram1551_run0_eq

def box27686_20_gram1551 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram1551_checked : box27686_20_gram1551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1543_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1551_run (by decide +kernel)

def box27686_20_gram1543 : Tree 12 := .split 0 0x0 1 10 (184759304999174) box27686_20_gram1544 box27686_20_gram1551
private theorem box27686_20_gram1543_checked : box27686_20_gram1543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1542_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1543_run box27686_20_gram1543_left_eq box27686_20_gram1543_right_eq box27686_20_gram1544_checked box27686_20_gram1551_checked

private def box27686_20_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1542_right.bind (run row27686Orientation.signs 4 0x71a5a17575a37531))).map Grid.toRows)
private def box27686_20_gram1552_run0 : Option (Grid 12) := box27686_20_gram1552_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1552_run0_eq : (box27686_20_gram1542_right.bind (run row27686Orientation.signs 4 0x71a5a17575a37531)) = box27686_20_gram1552_run0 := by decide +kernel

private theorem box27686_20_gram1552_run : box27686_20_gram1542_right.bind (run row27686Orientation.signs 4 0x71a5a17575a37531) = box27686_20_gram1552_run0 :=
  box27686_20_gram1552_run0_eq

def box27686_20_gram1552 : Tree 12 := .close 4 0x71a5a17575a37531
private theorem box27686_20_gram1552_checked : box27686_20_gram1552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1542_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1552_run (by decide +kernel)

def box27686_20_gram1542 : Tree 12 := .split 7 0x9541543143a775a154a1a471a351 3 7 (88867093120948) box27686_20_gram1543 box27686_20_gram1552
theorem box27686_20_gram1542_checked : box27686_20_gram1542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1490_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1542_run box27686_20_gram1542_left_eq box27686_20_gram1542_right_eq box27686_20_gram1543_checked box27686_20_gram1552_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
