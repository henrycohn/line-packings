module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box14.Bounds

/-! # Gram checks for row 7225 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box7225_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram28_left.bind (run row7225Orientation.signs 2 0x75835163))).map Grid.toRows)
private def box7225_14_gram29_run0 : Option (Grid 12) := box7225_14_gram29_run0Rows.map Grid.ofRows
private theorem box7225_14_gram29_run0_eq : (box7225_14_gram28_left.bind (run row7225Orientation.signs 2 0x75835163)) = box7225_14_gram29_run0 := by decide +kernel

private theorem box7225_14_gram29_run : box7225_14_gram28_left.bind (run row7225Orientation.signs 2 0x75835163) = box7225_14_gram29_run0 :=
  box7225_14_gram29_run0_eq

private def box7225_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram29_run0 0 0 3 10 (-69601080167935) false).map Grid.toRows)
private def box7225_14_gram29_left : Option (Grid 12) := box7225_14_gram29_leftRows.map Grid.ofRows
private theorem box7225_14_gram29_left_eq : splitChild? row7225Orientation.signs box7225_14_gram29_run0 0 0 3 10 (-69601080167935) false = box7225_14_gram29_left := by decide +kernel

private def box7225_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram29_run0 0 0 3 10 (-69601080167935) true).map Grid.toRows)
private def box7225_14_gram29_right : Option (Grid 12) := box7225_14_gram29_rightRows.map Grid.ofRows
private theorem box7225_14_gram29_right_eq : splitChild? row7225Orientation.signs box7225_14_gram29_run0 0 0 3 10 (-69601080167935) true = box7225_14_gram29_right := by decide +kernel

private def box7225_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram29_left.bind (run row7225Orientation.signs 5 0x605353a7a38575a3a873))).map Grid.toRows)
private def box7225_14_gram30_run0 : Option (Grid 12) := box7225_14_gram30_run0Rows.map Grid.ofRows
private theorem box7225_14_gram30_run0_eq : (box7225_14_gram29_left.bind (run row7225Orientation.signs 5 0x605353a7a38575a3a873)) = box7225_14_gram30_run0 := by decide +kernel

private theorem box7225_14_gram30_run : box7225_14_gram29_left.bind (run row7225Orientation.signs 5 0x605353a7a38575a3a873) = box7225_14_gram30_run0 :=
  box7225_14_gram30_run0_eq

def box7225_14_gram30 : Tree 12 := .close 5 0x605353a7a38575a3a873
private theorem box7225_14_gram30_checked : box7225_14_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram30_run (by decide +kernel)

private theorem box7225_14_gram31_run : box7225_14_gram29_right.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram29_right :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram29_right

private def box7225_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram29_right 0 0 0 5 (132230643585567) false).map Grid.toRows)
private def box7225_14_gram31_left : Option (Grid 12) := box7225_14_gram31_leftRows.map Grid.ofRows
private theorem box7225_14_gram31_left_eq : splitChild? row7225Orientation.signs box7225_14_gram29_right 0 0 0 5 (132230643585567) false = box7225_14_gram31_left := by decide +kernel

private def box7225_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram29_right 0 0 0 5 (132230643585567) true).map Grid.toRows)
private def box7225_14_gram31_right : Option (Grid 12) := box7225_14_gram31_rightRows.map Grid.ofRows
private theorem box7225_14_gram31_right_eq : splitChild? row7225Orientation.signs box7225_14_gram29_right 0 0 0 5 (132230643585567) true = box7225_14_gram31_right := by decide +kernel

private theorem box7225_14_gram32_run : box7225_14_gram31_left.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram31_left :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram31_left

private def box7225_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram31_left 0 0 3 5 (-96485009565134) false).map Grid.toRows)
private def box7225_14_gram32_left : Option (Grid 12) := box7225_14_gram32_leftRows.map Grid.ofRows
private theorem box7225_14_gram32_left_eq : splitChild? row7225Orientation.signs box7225_14_gram31_left 0 0 3 5 (-96485009565134) false = box7225_14_gram32_left := by decide +kernel

private def box7225_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram31_left 0 0 3 5 (-96485009565134) true).map Grid.toRows)
private def box7225_14_gram32_right : Option (Grid 12) := box7225_14_gram32_rightRows.map Grid.ofRows
private theorem box7225_14_gram32_right_eq : splitChild? row7225Orientation.signs box7225_14_gram31_left 0 0 3 5 (-96485009565134) true = box7225_14_gram32_right := by decide +kernel

private def box7225_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram32_left.bind (run row7225Orientation.signs 1 0x6053))).map Grid.toRows)
private def box7225_14_gram33_run0 : Option (Grid 12) := box7225_14_gram33_run0Rows.map Grid.ofRows
private theorem box7225_14_gram33_run0_eq : (box7225_14_gram32_left.bind (run row7225Orientation.signs 1 0x6053)) = box7225_14_gram33_run0 := by decide +kernel

private theorem box7225_14_gram33_run : box7225_14_gram32_left.bind (run row7225Orientation.signs 1 0x6053) = box7225_14_gram33_run0 :=
  box7225_14_gram33_run0_eq

def box7225_14_gram33 : Tree 12 := .close 1 0x6053
private theorem box7225_14_gram33_checked : box7225_14_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram33_run (by decide +kernel)

private def box7225_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram32_right.bind (run row7225Orientation.signs 14 0x40314310403143104031431040314310403143104051b18751838153))).map Grid.toRows)
private def box7225_14_gram34_run0 : Option (Grid 12) := box7225_14_gram34_run0Rows.map Grid.ofRows
private theorem box7225_14_gram34_run0_eq : (box7225_14_gram32_right.bind (run row7225Orientation.signs 14 0x40314310403143104031431040314310403143104051b18751838153)) = box7225_14_gram34_run0 := by decide +kernel

private theorem box7225_14_gram34_run : box7225_14_gram32_right.bind (run row7225Orientation.signs 14 0x40314310403143104031431040314310403143104051b18751838153) = box7225_14_gram34_run0 :=
  box7225_14_gram34_run0_eq

private def box7225_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram34_run0 0 0 3 10 (-49189721213323) false).map Grid.toRows)
private def box7225_14_gram34_left : Option (Grid 12) := box7225_14_gram34_leftRows.map Grid.ofRows
private theorem box7225_14_gram34_left_eq : splitChild? row7225Orientation.signs box7225_14_gram34_run0 0 0 3 10 (-49189721213323) false = box7225_14_gram34_left := by decide +kernel

private def box7225_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram34_run0 0 0 3 10 (-49189721213323) true).map Grid.toRows)
private def box7225_14_gram34_right : Option (Grid 12) := box7225_14_gram34_rightRows.map Grid.ofRows
private theorem box7225_14_gram34_right_eq : splitChild? row7225Orientation.signs box7225_14_gram34_run0 0 0 3 10 (-49189721213323) true = box7225_14_gram34_right := by decide +kernel

private def box7225_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram34_left.bind (run row7225Orientation.signs 32 0x705272b1b26172517521217061b7b2868265b165b1947261725176212170b45091a6b586a96454a3b07172614351725140317621652143212170645042503210b194b08454a3725140314321b480217042504210321084a691a6b086b16564a354a3a98370838073a65372514251843140316521432154a021704210321081738163a063a653b062725142516521217096b8b8a7b18793a6b286718370836083a8738673b5738073a1637251a631643187a375a3a183a673a853a053))).map Grid.toRows)
private def box7225_14_gram35_run0 : Option (Grid 12) := box7225_14_gram35_run0Rows.map Grid.ofRows
private theorem box7225_14_gram35_run0_eq : (box7225_14_gram34_left.bind (run row7225Orientation.signs 32 0x705272b1b26172517521217061b7b2868265b165b1947261725176212170b45091a6b586a96454a3b07172614351725140317621652143212170645042503210b194b08454a3725140314321b480217042504210321084a691a6b086b16564a354a3a98370838073a65372514251843140316521432154a021704210321081738163a063a653b062725142516521217096b8b8a7b18793a6b286718370836083a8738673b5738073a1637251a631643187a375a3a183a673a853a053)) = box7225_14_gram35_run0 := by decide +kernel

private def box7225_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram35_run0.bind (run row7225Orientation.signs 32 0x705272b1b26172517521217061b7b2868265b165b1947261725176212170b45091a6b586a96454a3b07172614351725140317621652143212170645042503210b194b08454a3725140314321b480217042504210321084a691a6b086b16564a354a3a98370838073a65372514251843140316521432154a021704210))).map Grid.toRows)
private def box7225_14_gram35_run32 : Option (Grid 12) := box7225_14_gram35_run32Rows.map Grid.ofRows
private theorem box7225_14_gram35_run32_eq : (box7225_14_gram35_run0.bind (run row7225Orientation.signs 32 0x705272b1b26172517521217061b7b2868265b165b1947261725176212170b45091a6b586a96454a3b07172614351725140317621652143212170645042503210b194b08454a3725140314321b480217042504210321084a691a6b086b16564a354a3a98370838073a65372514251843140316521432154a021704210)) = box7225_14_gram35_run32 := by decide +kernel

private def box7225_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram35_run32.bind (run row7225Orientation.signs 30 0x705272b1b26172517521217061b7b2868265b165b1947261725176212170b45091a6b586a96454a3b071726143517251403176216521432121706450))).map Grid.toRows)
private def box7225_14_gram35_run64 : Option (Grid 12) := box7225_14_gram35_run64Rows.map Grid.ofRows
private theorem box7225_14_gram35_run64_eq : (box7225_14_gram35_run32.bind (run row7225Orientation.signs 30 0x705272b1b26172517521217061b7b2868265b165b1947261725176212170b45091a6b586a96454a3b071726143517251403176216521432121706450)) = box7225_14_gram35_run64 := by decide +kernel

private theorem box7225_14_gram35_run : box7225_14_gram34_left.bind (run row7225Orientation.signs 94 0x705272b1b26172517521217061b7b2868265b165b1947261725176212170b45091a6b586a96454a3b07172614351725140317621652143212170645042503210b194b08454a3725140314321b480217042504210321084a691a6b086b16564a354a3a98370838073a65372514251843140316521432154a021704210321081738163a063a653b062725142516521217096b8b8a7b18793a6b286718370836083a8738673b5738073a1637251a631643187a375a3a183a673a853a053) = box7225_14_gram35_run64 :=
  run_from_eq row7225Orientation.signs 32 62 0x705272b1b26172517521217061b7b2868265b165b1947261725176212170b45091a6b586a96454a3b07172614351725140317621652143212170645042503210b194b08454a3725140314321b480217042504210321084a691a6b086b16564a354a3a98370838073a65372514251843140316521432154a021704210321081738163a063a653b062725142516521217096b8b8a7b18793a6b286718370836083a8738673b5738073a1637251a631643187a375a3a183a673a853a053 box7225_14_gram35_run0_eq (run_from_eq row7225Orientation.signs 32 30 0x705272b1b26172517521217061b7b2868265b165b1947261725176212170b45091a6b586a96454a3b07172614351725140317621652143212170645042503210b194b08454a3725140314321b480217042504210321084a691a6b086b16564a354a3a98370838073a65372514251843140316521432154a021704210 box7225_14_gram35_run32_eq (box7225_14_gram35_run64_eq))

def box7225_14_gram35 : Tree 12 := .close 94 0x705272b1b26172517521217061b7b2868265b165b1947261725176212170b45091a6b586a96454a3b07172614351725140317621652143212170645042503210b194b08454a3725140314321b480217042504210321084a691a6b086b16564a354a3a98370838073a65372514251843140316521432154a021704210321081738163a063a653b062725142516521217096b8b8a7b18793a6b286718370836083a8738673b5738073a1637251a631643187a375a3a183a673a853a053
private theorem box7225_14_gram35_checked : box7225_14_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram35_run (by decide +kernel)

private def box7225_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram34_right.bind (run row7225Orientation.signs 5 0x4310a673643140314310))).map Grid.toRows)
private def box7225_14_gram36_run0 : Option (Grid 12) := box7225_14_gram36_run0Rows.map Grid.ofRows
private theorem box7225_14_gram36_run0_eq : (box7225_14_gram34_right.bind (run row7225Orientation.signs 5 0x4310a673643140314310)) = box7225_14_gram36_run0 := by decide +kernel

private theorem box7225_14_gram36_run : box7225_14_gram34_right.bind (run row7225Orientation.signs 5 0x4310a673643140314310) = box7225_14_gram36_run0 :=
  box7225_14_gram36_run0_eq

private def box7225_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram36_run0 0 0 0 5 (118378092201204) false).map Grid.toRows)
private def box7225_14_gram36_left : Option (Grid 12) := box7225_14_gram36_leftRows.map Grid.ofRows
private theorem box7225_14_gram36_left_eq : splitChild? row7225Orientation.signs box7225_14_gram36_run0 0 0 0 5 (118378092201204) false = box7225_14_gram36_left := by decide +kernel

private def box7225_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram36_run0 0 0 0 5 (118378092201204) true).map Grid.toRows)
private def box7225_14_gram36_right : Option (Grid 12) := box7225_14_gram36_rightRows.map Grid.ofRows
private theorem box7225_14_gram36_right_eq : splitChild? row7225Orientation.signs box7225_14_gram36_run0 0 0 0 5 (118378092201204) true = box7225_14_gram36_right := by decide +kernel

private theorem box7225_14_gram37_run : box7225_14_gram36_left.bind (run row7225Orientation.signs 0 0x0) = box7225_14_gram36_left :=
  run_from_zero row7225Orientation.signs 0 box7225_14_gram36_left

private def box7225_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram36_left 0 0 3 5 (-85200568347397) false).map Grid.toRows)
private def box7225_14_gram37_left : Option (Grid 12) := box7225_14_gram37_leftRows.map Grid.ofRows
private theorem box7225_14_gram37_left_eq : splitChild? row7225Orientation.signs box7225_14_gram36_left 0 0 3 5 (-85200568347397) false = box7225_14_gram37_left := by decide +kernel

private def box7225_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram36_left 0 0 3 5 (-85200568347397) true).map Grid.toRows)
private def box7225_14_gram37_right : Option (Grid 12) := box7225_14_gram37_rightRows.map Grid.ofRows
private theorem box7225_14_gram37_right_eq : splitChild? row7225Orientation.signs box7225_14_gram36_left 0 0 3 5 (-85200568347397) true = box7225_14_gram37_right := by decide +kernel

private def box7225_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram37_left.bind (run row7225Orientation.signs 32 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b06554a3ba71b571b071326143516521b586b16586a354a3a653615354a1b57165212150b187b586a15487a386a375a3a18351835163a853a6536153b05332506530))).map Grid.toRows)
private def box7225_14_gram38_run0 : Option (Grid 12) := box7225_14_gram38_run0Rows.map Grid.ofRows
private theorem box7225_14_gram38_run0_eq : (box7225_14_gram37_left.bind (run row7225Orientation.signs 32 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b06554a3ba71b571b071326143516521b586b16586a354a3a653615354a1b57165212150b187b586a15487a386a375a3a18351835163a853a6536153b05332506530)) = box7225_14_gram38_run0 := by decide +kernel

private def box7225_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram38_run0.bind (run row7225Orientation.signs 18 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b065))).map Grid.toRows)
private def box7225_14_gram38_run32 : Option (Grid 12) := box7225_14_gram38_run32Rows.map Grid.ofRows
private theorem box7225_14_gram38_run32_eq : (box7225_14_gram38_run0.bind (run row7225Orientation.signs 18 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b065)) = box7225_14_gram38_run32 := by decide +kernel

private theorem box7225_14_gram38_run : box7225_14_gram37_left.bind (run row7225Orientation.signs 50 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b06554a3ba71b571b071326143516521b586b16586a354a3a653615354a1b57165212150b187b586a15487a386a375a3a18351835163a853a6536153b05332506530) = box7225_14_gram38_run32 :=
  run_from_eq row7225Orientation.signs 32 18 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b06554a3ba71b571b071326143516521b586b16586a354a3a653615354a1b57165212150b187b586a15487a386a375a3a18351835163a853a6536153b05332506530 box7225_14_gram38_run0_eq (box7225_14_gram38_run32_eq)

def box7225_14_gram38 : Tree 12 := .close 50 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b06554a3ba71b571b071326143516521b586b16586a354a3a653615354a1b57165212150b187b586a15487a386a375a3a18351835163a853a6536153b05332506530
private theorem box7225_14_gram38_checked : box7225_14_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram38_run (by decide +kernel)

private def box7225_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram37_right.bind (run row7225Orientation.signs 12 0xb1656153b57140516521b18787a375a35183a85381536153))).map Grid.toRows)
private def box7225_14_gram39_run0 : Option (Grid 12) := box7225_14_gram39_run0Rows.map Grid.ofRows
private theorem box7225_14_gram39_run0_eq : (box7225_14_gram37_right.bind (run row7225Orientation.signs 12 0xb1656153b57140516521b18787a375a35183a85381536153)) = box7225_14_gram39_run0 := by decide +kernel

private theorem box7225_14_gram39_run : box7225_14_gram37_right.bind (run row7225Orientation.signs 12 0xb1656153b57140516521b18787a375a35183a85381536153) = box7225_14_gram39_run0 :=
  box7225_14_gram39_run0_eq

private def box7225_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram39_run0 0 0 3 10 (-38984041736017) false).map Grid.toRows)
private def box7225_14_gram39_left : Option (Grid 12) := box7225_14_gram39_leftRows.map Grid.ofRows
private theorem box7225_14_gram39_left_eq : splitChild? row7225Orientation.signs box7225_14_gram39_run0 0 0 3 10 (-38984041736017) false = box7225_14_gram39_left := by decide +kernel

private def box7225_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_14_gram39_run0 0 0 3 10 (-38984041736017) true).map Grid.toRows)
private def box7225_14_gram39_right : Option (Grid 12) := box7225_14_gram39_rightRows.map Grid.ofRows
private theorem box7225_14_gram39_right_eq : splitChild? row7225Orientation.signs box7225_14_gram39_run0 0 0 3 10 (-38984041736017) true = box7225_14_gram39_right := by decide +kernel

private def box7225_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram39_left.bind (run row7225Orientation.signs 32 0xb165b194b571b54165212170b450b5a791a6b086b165b194a964a154b05464a354a3a9838073a653ba716451435172514051403165214321b57051702170b45042103210b586b086b165916554a3a183718370836083867372514251652154a0517021707250431096b895a8b8a7b5a787a386a375a3a673a063a853a653a053ba71b07172617251))).map Grid.toRows)
private def box7225_14_gram40_run0 : Option (Grid 12) := box7225_14_gram40_run0Rows.map Grid.ofRows
private theorem box7225_14_gram40_run0_eq : (box7225_14_gram39_left.bind (run row7225Orientation.signs 32 0xb165b194b571b54165212170b450b5a791a6b086b165b194a964a154b05464a354a3a9838073a653ba716451435172514051403165214321b57051702170b45042103210b586b086b165916554a3a183718370836083867372514251652154a0517021707250431096b895a8b8a7b5a787a386a375a3a673a063a853a653a053ba71b07172617251)) = box7225_14_gram40_run0 := by decide +kernel

private def box7225_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram40_run0.bind (run row7225Orientation.signs 32 0xb165b194b571b54165212170b450b5a791a6b086b165b194a964a154b05464a354a3a9838073a653ba716451435172514051403165214321b57051702170b45042103210b586b086))).map Grid.toRows)
private def box7225_14_gram40_run32 : Option (Grid 12) := box7225_14_gram40_run32Rows.map Grid.ofRows
private theorem box7225_14_gram40_run32_eq : (box7225_14_gram40_run0.bind (run row7225Orientation.signs 32 0xb165b194b571b54165212170b450b5a791a6b086b165b194a964a154b05464a354a3a9838073a653ba716451435172514051403165214321b57051702170b45042103210b586b086)) = box7225_14_gram40_run32 := by decide +kernel

private def box7225_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram40_run32.bind (run row7225Orientation.signs 4 0xb165b194b571b541))).map Grid.toRows)
private def box7225_14_gram40_run64 : Option (Grid 12) := box7225_14_gram40_run64Rows.map Grid.ofRows
private theorem box7225_14_gram40_run64_eq : (box7225_14_gram40_run32.bind (run row7225Orientation.signs 4 0xb165b194b571b541)) = box7225_14_gram40_run64 := by decide +kernel

private theorem box7225_14_gram40_run : box7225_14_gram39_left.bind (run row7225Orientation.signs 68 0xb165b194b571b54165212170b450b5a791a6b086b165b194a964a154b05464a354a3a9838073a653ba716451435172514051403165214321b57051702170b45042103210b586b086b165916554a3a183718370836083867372514251652154a0517021707250431096b895a8b8a7b5a787a386a375a3a673a063a853a653a053ba71b07172617251) = box7225_14_gram40_run64 :=
  run_from_eq row7225Orientation.signs 32 36 0xb165b194b571b54165212170b450b5a791a6b086b165b194a964a154b05464a354a3a9838073a653ba716451435172514051403165214321b57051702170b45042103210b586b086b165916554a3a183718370836083867372514251652154a0517021707250431096b895a8b8a7b5a787a386a375a3a673a063a853a653a053ba71b07172617251 box7225_14_gram40_run0_eq (run_from_eq row7225Orientation.signs 32 4 0xb165b194b571b54165212170b450b5a791a6b086b165b194a964a154b05464a354a3a9838073a653ba716451435172514051403165214321b57051702170b45042103210b586b086 box7225_14_gram40_run32_eq (box7225_14_gram40_run64_eq))

def box7225_14_gram40 : Tree 12 := .close 68 0xb165b194b571b54165212170b450b5a791a6b086b165b194a964a154b05464a354a3a9838073a653ba716451435172514051403165214321b57051702170b45042103210b586b086b165916554a3a183718370836083867372514251652154a0517021707250431096b895a8b8a7b5a787a386a375a3a673a063a853a653a053ba71b07172617251
private theorem box7225_14_gram40_checked : box7225_14_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box7225_14_gram40_run (by decide +kernel)

private def box7225_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram39_right.bind (run row7225Orientation.signs 32 0x605265b1b561b541b165b15454a343516521b4502130b5a7b08654a36083b153ba7132614351b8a7b3a7b586b16587a386a375a354a3a183a853a653b0716521213054104310))).map Grid.toRows)
private def box7225_14_gram41_run0 : Option (Grid 12) := box7225_14_gram41_run0Rows.map Grid.ofRows
private theorem box7225_14_gram41_run0_eq : (box7225_14_gram39_right.bind (run row7225Orientation.signs 32 0x605265b1b561b541b165b15454a343516521b4502130b5a7b08654a36083b153ba7132614351b8a7b3a7b586b16587a386a375a354a3a183a853a653b0716521213054104310)) = box7225_14_gram41_run0 := by decide +kernel

private def box7225_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram41_run0.bind (run row7225Orientation.signs 3 0x605265b1b561))).map Grid.toRows)
private def box7225_14_gram41_run32 : Option (Grid 12) := box7225_14_gram41_run32Rows.map Grid.ofRows
private theorem box7225_14_gram41_run32_eq : (box7225_14_gram41_run0.bind (run row7225Orientation.signs 3 0x605265b1b561)) = box7225_14_gram41_run32 := by decide +kernel

private theorem box7225_14_gram41_run : box7225_14_gram39_right.bind (run row7225Orientation.signs 35 0x605265b1b561b541b165b15454a343516521b4502130b5a7b08654a36083b153ba7132614351b8a7b3a7b586b16587a386a375a354a3a183a853a653b0716521213054104310) = box7225_14_gram41_run32 :=
  run_from_eq row7225Orientation.signs 32 3 0x605265b1b561b541b165b15454a343516521b4502130b5a7b08654a36083b153ba7132614351b8a7b3a7b586b16587a386a375a354a3a183a853a653b0716521213054104310 box7225_14_gram41_run0_eq (box7225_14_gram41_run32_eq)

def box7225_14_gram41 : Tree 12 := .close 35 0x605265b1b561b541b165b15454a343516521b4502130b5a7b08654a36083b153ba7132614351b8a7b3a7b586b16587a386a375a354a3a183a853a653b0716521213054104310
private theorem box7225_14_gram41_checked : box7225_14_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram41_run (by decide +kernel)

def box7225_14_gram39 : Tree 12 := .split 12 0xb1656153b57140516521b18787a375a35183a85381536153 3 10 (-38984041736017) box7225_14_gram40 box7225_14_gram41
private theorem box7225_14_gram39_checked : box7225_14_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram39_run box7225_14_gram39_left_eq box7225_14_gram39_right_eq box7225_14_gram40_checked box7225_14_gram41_checked

def box7225_14_gram37 : Tree 12 := .split 0 0x0 3 5 (-85200568347397) box7225_14_gram38 box7225_14_gram39
private theorem box7225_14_gram37_checked : box7225_14_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box7225_14_gram37_run box7225_14_gram37_left_eq box7225_14_gram37_right_eq box7225_14_gram38_checked box7225_14_gram39_checked

private def box7225_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram36_right.bind (run row7225Orientation.signs 26 0x5042426164514251403164b5b46554a3b57164514351b16554a3b5702160753061306520431070636053b0626052405151205410))).map Grid.toRows)
private def box7225_14_gram42_run0 : Option (Grid 12) := box7225_14_gram42_run0Rows.map Grid.ofRows
private theorem box7225_14_gram42_run0_eq : (box7225_14_gram36_right.bind (run row7225Orientation.signs 26 0x5042426164514251403164b5b46554a3b57164514351b16554a3b5702160753061306520431070636053b0626052405151205410)) = box7225_14_gram42_run0 := by decide +kernel

private theorem box7225_14_gram42_run : box7225_14_gram36_right.bind (run row7225Orientation.signs 26 0x5042426164514251403164b5b46554a3b57164514351b16554a3b5702160753061306520431070636053b0626052405151205410) = box7225_14_gram42_run0 :=
  box7225_14_gram42_run0_eq

def box7225_14_gram42 : Tree 12 := .close 26 0x5042426164514251403164b5b46554a3b57164514351b16554a3b5702160753061306520431070636053b0626052405151205410
private theorem box7225_14_gram42_checked : box7225_14_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram42_run (by decide +kernel)

def box7225_14_gram36 : Tree 12 := .split 5 0x4310a673643140314310 0 5 (118378092201204) box7225_14_gram37 box7225_14_gram42
private theorem box7225_14_gram36_checked : box7225_14_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram36_run box7225_14_gram36_left_eq box7225_14_gram36_right_eq box7225_14_gram37_checked box7225_14_gram42_checked

def box7225_14_gram34 : Tree 12 := .split 14 0x40314310403143104031431040314310403143104051b18751838153 3 10 (-49189721213323) box7225_14_gram35 box7225_14_gram36
private theorem box7225_14_gram34_checked : box7225_14_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram34_run box7225_14_gram34_left_eq box7225_14_gram34_right_eq box7225_14_gram35_checked box7225_14_gram36_checked

def box7225_14_gram32 : Tree 12 := .split 0 0x0 3 5 (-96485009565134) box7225_14_gram33 box7225_14_gram34
private theorem box7225_14_gram32_checked : box7225_14_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box7225_14_gram32_run box7225_14_gram32_left_eq box7225_14_gram32_right_eq box7225_14_gram33_checked box7225_14_gram34_checked

private def box7225_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_14_gram31_right.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_14_gram43_run0 : Option (Grid 12) := box7225_14_gram43_run0Rows.map Grid.ofRows
private theorem box7225_14_gram43_run0_eq : (box7225_14_gram31_right.bind (run row7225Orientation.signs 1 0x5130)) = box7225_14_gram43_run0 := by decide +kernel

private theorem box7225_14_gram43_run : box7225_14_gram31_right.bind (run row7225Orientation.signs 1 0x5130) = box7225_14_gram43_run0 :=
  box7225_14_gram43_run0_eq

def box7225_14_gram43 : Tree 12 := .close 1 0x5130
private theorem box7225_14_gram43_checked : box7225_14_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box7225_14_gram43_run (by decide +kernel)

def box7225_14_gram31 : Tree 12 := .split 0 0x0 0 5 (132230643585567) box7225_14_gram32 box7225_14_gram43
private theorem box7225_14_gram31_checked : box7225_14_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box7225_14_gram31_run box7225_14_gram31_left_eq box7225_14_gram31_right_eq box7225_14_gram32_checked box7225_14_gram43_checked

def box7225_14_gram29 : Tree 12 := .split 2 0x75835163 3 10 (-69601080167935) box7225_14_gram30 box7225_14_gram31
theorem box7225_14_gram29_checked : box7225_14_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box7225_14_gram29_run box7225_14_gram29_left_eq box7225_14_gram29_right_eq box7225_14_gram30_checked box7225_14_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
