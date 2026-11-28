module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box10526_3_start : Option (Grid 12) := box10526_3_startRows.map Grid.ofRows
private theorem box10526_3_start_eq : (some (angleStart row10526Pattern row10526Cuts (204896190859312, 205265626766245))) = box10526_3_start := by decide +kernel

private def box10526_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_start.bind (run row10526Orientation.signs 5 0x2130326082a3a0836032))).map Grid.toRows)
private def box10526_3_gram0_run0 : Option (Grid 12) := box10526_3_gram0_run0Rows.map Grid.ofRows
private theorem box10526_3_gram0_run0_eq : (box10526_3_start.bind (run row10526Orientation.signs 5 0x2130326082a3a0836032)) = box10526_3_gram0_run0 := by decide +kernel

private theorem box10526_3_gram0_run : box10526_3_start.bind (run row10526Orientation.signs 5 0x2130326082a3a0836032) = box10526_3_gram0_run0 :=
  box10526_3_gram0_run0_eq

private def box10526_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram0_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box10526_3_gram0_left : Option (Grid 12) := box10526_3_gram0_leftRows.map Grid.ofRows
private theorem box10526_3_gram0_left_eq : splitChild? row10526Orientation.signs box10526_3_gram0_run0 0 0 4 7 (-111046945961444) false = box10526_3_gram0_left := by decide +kernel

private def box10526_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram0_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box10526_3_gram0_right : Option (Grid 12) := box10526_3_gram0_rightRows.map Grid.ofRows
private theorem box10526_3_gram0_right_eq : splitChild? row10526Orientation.signs box10526_3_gram0_run0 0 0 4 7 (-111046945961444) true = box10526_3_gram0_right := by decide +kernel

private def box10526_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram0_left.bind (run row10526Orientation.signs 3 0x648775b44371))).map Grid.toRows)
private def box10526_3_gram1_run0 : Option (Grid 12) := box10526_3_gram1_run0Rows.map Grid.ofRows
private theorem box10526_3_gram1_run0_eq : (box10526_3_gram0_left.bind (run row10526Orientation.signs 3 0x648775b44371)) = box10526_3_gram1_run0 := by decide +kernel

private theorem box10526_3_gram1_run : box10526_3_gram0_left.bind (run row10526Orientation.signs 3 0x648775b44371) = box10526_3_gram1_run0 :=
  box10526_3_gram1_run0_eq

private def box10526_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram1_run0 0 0 3 4 (90063645890143) false).map Grid.toRows)
private def box10526_3_gram1_left : Option (Grid 12) := box10526_3_gram1_leftRows.map Grid.ofRows
private theorem box10526_3_gram1_left_eq : splitChild? row10526Orientation.signs box10526_3_gram1_run0 0 0 3 4 (90063645890143) false = box10526_3_gram1_left := by decide +kernel

private def box10526_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram1_run0 0 0 3 4 (90063645890143) true).map Grid.toRows)
private def box10526_3_gram1_right : Option (Grid 12) := box10526_3_gram1_rightRows.map Grid.ofRows
private theorem box10526_3_gram1_right_eq : splitChild? row10526Orientation.signs box10526_3_gram1_run0 0 0 3 4 (90063645890143) true = box10526_3_gram1_right := by decide +kernel

private def box10526_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram1_left.bind (run row10526Orientation.signs 10 0xb183b37460324380a04140314380a18381434031))).map Grid.toRows)
private def box10526_3_gram2_run0 : Option (Grid 12) := box10526_3_gram2_run0Rows.map Grid.ofRows
private theorem box10526_3_gram2_run0_eq : (box10526_3_gram1_left.bind (run row10526Orientation.signs 10 0xb183b37460324380a04140314380a18381434031)) = box10526_3_gram2_run0 := by decide +kernel

private theorem box10526_3_gram2_run : box10526_3_gram1_left.bind (run row10526Orientation.signs 10 0xb183b37460324380a04140314380a18381434031) = box10526_3_gram2_run0 :=
  box10526_3_gram2_run0_eq

private def box10526_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram2_run0 0 0 4 7 (-143643634367468) false).map Grid.toRows)
private def box10526_3_gram2_left : Option (Grid 12) := box10526_3_gram2_leftRows.map Grid.ofRows
private theorem box10526_3_gram2_left_eq : splitChild? row10526Orientation.signs box10526_3_gram2_run0 0 0 4 7 (-143643634367468) false = box10526_3_gram2_left := by decide +kernel

private def box10526_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram2_run0 0 0 4 7 (-143643634367468) true).map Grid.toRows)
private def box10526_3_gram2_right : Option (Grid 12) := box10526_3_gram2_rightRows.map Grid.ofRows
private theorem box10526_3_gram2_right_eq : splitChild? row10526Orientation.signs box10526_3_gram2_run0 0 0 4 7 (-143643634367468) true = box10526_3_gram2_right := by decide +kernel

private def box10526_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram2_left.bind (run row10526Orientation.signs 4 0x83b1b374b1748174))).map Grid.toRows)
private def box10526_3_gram3_run0 : Option (Grid 12) := box10526_3_gram3_run0Rows.map Grid.ofRows
private theorem box10526_3_gram3_run0_eq : (box10526_3_gram2_left.bind (run row10526Orientation.signs 4 0x83b1b374b1748174)) = box10526_3_gram3_run0 := by decide +kernel

private theorem box10526_3_gram3_run : box10526_3_gram2_left.bind (run row10526Orientation.signs 4 0x83b1b374b1748174) = box10526_3_gram3_run0 :=
  box10526_3_gram3_run0_eq

def box10526_3_gram3 : Tree 12 := .close 4 0x83b1b374b1748174
private theorem box10526_3_gram3_checked : box10526_3_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_3_gram3_run (by decide +kernel)

private def box10526_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram2_right.bind (run row10526Orientation.signs 1 0xa974))).map Grid.toRows)
private def box10526_3_gram4_run0 : Option (Grid 12) := box10526_3_gram4_run0Rows.map Grid.ofRows
private theorem box10526_3_gram4_run0_eq : (box10526_3_gram2_right.bind (run row10526Orientation.signs 1 0xa974)) = box10526_3_gram4_run0 := by decide +kernel

private theorem box10526_3_gram4_run : box10526_3_gram2_right.bind (run row10526Orientation.signs 1 0xa974) = box10526_3_gram4_run0 :=
  box10526_3_gram4_run0_eq

private def box10526_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram4_run0 0 0 3 4 (67299192188431) false).map Grid.toRows)
private def box10526_3_gram4_left : Option (Grid 12) := box10526_3_gram4_leftRows.map Grid.ofRows
private theorem box10526_3_gram4_left_eq : splitChild? row10526Orientation.signs box10526_3_gram4_run0 0 0 3 4 (67299192188431) false = box10526_3_gram4_left := by decide +kernel

private def box10526_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram4_run0 0 0 3 4 (67299192188431) true).map Grid.toRows)
private def box10526_3_gram4_right : Option (Grid 12) := box10526_3_gram4_rightRows.map Grid.ofRows
private theorem box10526_3_gram4_right_eq : splitChild? row10526Orientation.signs box10526_3_gram4_run0 0 0 3 4 (67299192188431) true = box10526_3_gram4_right := by decide +kernel

private def box10526_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram4_left.bind (run row10526Orientation.signs 32 0x408660a2a062a260a620a2b5ba40b240421042969263b04343809260213093b490b490a4a6946084b3746483b043a04380436032438032606084648340838043))).map Grid.toRows)
private def box10526_3_gram5_run0 : Option (Grid 12) := box10526_3_gram5_run0Rows.map Grid.ofRows
private theorem box10526_3_gram5_run0_eq : (box10526_3_gram4_left.bind (run row10526Orientation.signs 32 0x408660a2a062a260a620a2b5ba40b240421042969263b04343809260213093b490b490a4a6946084b3746483b043a04380436032438032606084648340838043)) = box10526_3_gram5_run0 := by decide +kernel

private theorem box10526_3_gram5_run : box10526_3_gram4_left.bind (run row10526Orientation.signs 32 0x408660a2a062a260a620a2b5ba40b240421042969263b04343809260213093b490b490a4a6946084b3746483b043a04380436032438032606084648340838043) = box10526_3_gram5_run0 :=
  box10526_3_gram5_run0_eq

def box10526_3_gram5 : Tree 12 := .close 32 0x408660a2a062a260a620a2b5ba40b240421042969263b04343809260213093b490b490a4a6946084b3746483b043a04380436032438032606084648340838043
private theorem box10526_3_gram5_checked : box10526_3_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_3_gram5_run (by decide +kernel)

private def box10526_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram4_right.bind (run row10526Orientation.signs 23 0x506265a3a1434210a3b7ba94ba4061302130b183b0436032326053b7a687a69461846084b37464838743a0434031))).map Grid.toRows)
private def box10526_3_gram6_run0 : Option (Grid 12) := box10526_3_gram6_run0Rows.map Grid.ofRows
private theorem box10526_3_gram6_run0_eq : (box10526_3_gram4_right.bind (run row10526Orientation.signs 23 0x506265a3a1434210a3b7ba94ba4061302130b183b0436032326053b7a687a69461846084b37464838743a0434031)) = box10526_3_gram6_run0 := by decide +kernel

private theorem box10526_3_gram6_run : box10526_3_gram4_right.bind (run row10526Orientation.signs 23 0x506265a3a1434210a3b7ba94ba4061302130b183b0436032326053b7a687a69461846084b37464838743a0434031) = box10526_3_gram6_run0 :=
  box10526_3_gram6_run0_eq

private def box10526_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram6_run0 0 0 4 7 (-127345290164456) false).map Grid.toRows)
private def box10526_3_gram6_left : Option (Grid 12) := box10526_3_gram6_leftRows.map Grid.ofRows
private theorem box10526_3_gram6_left_eq : splitChild? row10526Orientation.signs box10526_3_gram6_run0 0 0 4 7 (-127345290164456) false = box10526_3_gram6_left := by decide +kernel

private def box10526_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram6_run0 0 0 4 7 (-127345290164456) true).map Grid.toRows)
private def box10526_3_gram6_right : Option (Grid 12) := box10526_3_gram6_rightRows.map Grid.ofRows
private theorem box10526_3_gram6_right_eq : splitChild? row10526Orientation.signs box10526_3_gram6_run0 0 0 4 7 (-127345290164456) true = box10526_3_gram6_right := by decide +kernel

private def box10526_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram6_left.bind (run row10526Orientation.signs 18 0x605260b850b465a354a3b073b643b480a3b753b754a775b4ba94a694a974b374b0747043))).map Grid.toRows)
private def box10526_3_gram7_run0 : Option (Grid 12) := box10526_3_gram7_run0Rows.map Grid.ofRows
private theorem box10526_3_gram7_run0_eq : (box10526_3_gram6_left.bind (run row10526Orientation.signs 18 0x605260b850b465a354a3b073b643b480a3b753b754a775b4ba94a694a974b374b0747043)) = box10526_3_gram7_run0 := by decide +kernel

private theorem box10526_3_gram7_run : box10526_3_gram6_left.bind (run row10526Orientation.signs 18 0x605260b850b465a354a3b073b643b480a3b753b754a775b4ba94a694a974b374b0747043) = box10526_3_gram7_run0 :=
  box10526_3_gram7_run0_eq

def box10526_3_gram7 : Tree 12 := .close 18 0x605260b850b465a354a3b073b643b480a3b753b754a775b4ba94a694a974b374b0747043
private theorem box10526_3_gram7_checked : box10526_3_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box10526_3_gram7_run (by decide +kernel)

private def box10526_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram6_right.bind (run row10526Orientation.signs 32 0xa06360a2a062a63260b8a2b5b0a5a263a0435062ba91b691b2403240a3b7b9a7a197429691a4ba9465a3a143ba9153409230a3b7b9a754a7a19793a491a490a4ba94a694a974b174a174))).map Grid.toRows)
private def box10526_3_gram8_run0 : Option (Grid 12) := box10526_3_gram8_run0Rows.map Grid.ofRows
private theorem box10526_3_gram8_run0_eq : (box10526_3_gram6_right.bind (run row10526Orientation.signs 32 0xa06360a2a062a63260b8a2b5b0a5a263a0435062ba91b691b2403240a3b7b9a7a197429691a4ba9465a3a143ba9153409230a3b7b9a754a7a19793a491a490a4ba94a694a974b174a174)) = box10526_3_gram8_run0 := by decide +kernel

private def box10526_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram8_run0.bind (run row10526Orientation.signs 5 0xa06360a2a062a63260b8))).map Grid.toRows)
private def box10526_3_gram8_run32 : Option (Grid 12) := box10526_3_gram8_run32Rows.map Grid.ofRows
private theorem box10526_3_gram8_run32_eq : (box10526_3_gram8_run0.bind (run row10526Orientation.signs 5 0xa06360a2a062a63260b8)) = box10526_3_gram8_run32 := by decide +kernel

private theorem box10526_3_gram8_run : box10526_3_gram6_right.bind (run row10526Orientation.signs 37 0xa06360a2a062a63260b8a2b5b0a5a263a0435062ba91b691b2403240a3b7b9a7a197429691a4ba9465a3a143ba9153409230a3b7b9a754a7a19793a491a490a4ba94a694a974b174a174) = box10526_3_gram8_run32 :=
  run_from_eq row10526Orientation.signs 32 5 0xa06360a2a062a63260b8a2b5b0a5a263a0435062ba91b691b2403240a3b7b9a7a197429691a4ba9465a3a143ba9153409230a3b7b9a754a7a19793a491a490a4ba94a694a974b174a174 box10526_3_gram8_run0_eq (box10526_3_gram8_run32_eq)

def box10526_3_gram8 : Tree 12 := .close 37 0xa06360a2a062a63260b8a2b5b0a5a263a0435062ba91b691b2403240a3b7b9a7a197429691a4ba9465a3a143ba9153409230a3b7b9a754a7a19793a491a490a4ba94a694a974b174a174
private theorem box10526_3_gram8_checked : box10526_3_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box10526_3_gram8_run (by decide +kernel)

def box10526_3_gram6 : Tree 12 := .split 23 0x506265a3a1434210a3b7ba94ba4061302130b183b0436032326053b7a687a69461846084b37464838743a0434031 4 7 (-127345290164456) box10526_3_gram7 box10526_3_gram8
private theorem box10526_3_gram6_checked : box10526_3_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box10526_3_gram6_run box10526_3_gram6_left_eq box10526_3_gram6_right_eq box10526_3_gram7_checked box10526_3_gram8_checked

def box10526_3_gram4 : Tree 12 := .split 1 0xa974 3 4 (67299192188431) box10526_3_gram5 box10526_3_gram6
private theorem box10526_3_gram4_checked : box10526_3_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_3_gram4_run box10526_3_gram4_left_eq box10526_3_gram4_right_eq box10526_3_gram5_checked box10526_3_gram6_checked

def box10526_3_gram2 : Tree 12 := .split 10 0xb183b37460324380a04140314380a18381434031 4 7 (-143643634367468) box10526_3_gram3 box10526_3_gram4
private theorem box10526_3_gram2_checked : box10526_3_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_3_gram2_run box10526_3_gram2_left_eq box10526_3_gram2_right_eq box10526_3_gram3_checked box10526_3_gram4_checked

private def box10526_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram1_right.bind (run row10526Orientation.signs 32 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480923061302130431060b8648791b471b490b493a46184a97487b3b483b183b0738743b6438143b04380437043603240313260743043106084b374704390414031))).map Grid.toRows)
private def box10526_3_gram9_run0 : Option (Grid 12) := box10526_3_gram9_run0Rows.map Grid.ofRows
private theorem box10526_3_gram9_run0_eq : (box10526_3_gram1_right.bind (run row10526Orientation.signs 32 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480923061302130431060b8648791b471b490b493a46184a97487b3b483b183b0738743b6438143b04380437043603240313260743043106084b374704390414031)) = box10526_3_gram9_run0 := by decide +kernel

private def box10526_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram9_run0.bind (run row10526Orientation.signs 21 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480))).map Grid.toRows)
private def box10526_3_gram9_run32 : Option (Grid 12) := box10526_3_gram9_run32Rows.map Grid.ofRows
private theorem box10526_3_gram9_run32_eq : (box10526_3_gram9_run0.bind (run row10526Orientation.signs 21 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480)) = box10526_3_gram9_run32 := by decide +kernel

private theorem box10526_3_gram9_run : box10526_3_gram1_right.bind (run row10526Orientation.signs 53 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480923061302130431060b8648791b471b490b493a46184a97487b3b483b183b0738743b6438143b04380437043603240313260743043106084b374704390414031) = box10526_3_gram9_run32 :=
  run_from_eq row10526Orientation.signs 32 21 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480923061302130431060b8648791b471b490b493a46184a97487b3b483b183b0738743b6438143b04380437043603240313260743043106084b374704390414031 box10526_3_gram9_run0_eq (box10526_3_gram9_run32_eq)

def box10526_3_gram9 : Tree 12 := .close 53 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480923061302130431060b8648791b471b490b493a46184a97487b3b483b183b0738743b6438143b04380437043603240313260743043106084b374704390414031
private theorem box10526_3_gram9_checked : box10526_3_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_3_gram9_run (by decide +kernel)

def box10526_3_gram1 : Tree 12 := .split 3 0x648775b44371 3 4 (90063645890143) box10526_3_gram2 box10526_3_gram9
private theorem box10526_3_gram1_checked : box10526_3_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_3_gram1_run box10526_3_gram1_left_eq box10526_3_gram1_right_eq box10526_3_gram2_checked box10526_3_gram9_checked

private def box10526_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram0_right.bind (run row10526Orientation.signs 20 0x43104031431064934031438043104031438043104031438043104031438043104031438040314380))).map Grid.toRows)
private def box10526_3_gram10_run0 : Option (Grid 12) := box10526_3_gram10_run0Rows.map Grid.ofRows
private theorem box10526_3_gram10_run0_eq : (box10526_3_gram0_right.bind (run row10526Orientation.signs 20 0x43104031431064934031438043104031438043104031438043104031438043104031438040314380)) = box10526_3_gram10_run0 := by decide +kernel

private theorem box10526_3_gram10_run : box10526_3_gram0_right.bind (run row10526Orientation.signs 20 0x43104031431064934031438043104031438043104031438043104031438043104031438040314380) = box10526_3_gram10_run0 :=
  box10526_3_gram10_run0_eq

private def box10526_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram10_run0 0 0 3 4 (90148770763226) false).map Grid.toRows)
private def box10526_3_gram10_left : Option (Grid 12) := box10526_3_gram10_leftRows.map Grid.ofRows
private theorem box10526_3_gram10_left_eq : splitChild? row10526Orientation.signs box10526_3_gram10_run0 0 0 3 4 (90148770763226) false = box10526_3_gram10_left := by decide +kernel

private def box10526_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram10_run0 0 0 3 4 (90148770763226) true).map Grid.toRows)
private def box10526_3_gram10_right : Option (Grid 12) := box10526_3_gram10_rightRows.map Grid.ofRows
private theorem box10526_3_gram10_right_eq : splitChild? row10526Orientation.signs box10526_3_gram10_run0 0 0 3 4 (90148770763226) true = box10526_3_gram10_right := by decide +kernel

private def box10526_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram10_left.bind (run row10526Orientation.signs 25 0xb0737063a0436032438032606130b38461846084648360328031403143803260a0414031438076b9a183b643814360434031))).map Grid.toRows)
private def box10526_3_gram11_run0 : Option (Grid 12) := box10526_3_gram11_run0Rows.map Grid.ofRows
private theorem box10526_3_gram11_run0_eq : (box10526_3_gram10_left.bind (run row10526Orientation.signs 25 0xb0737063a0436032438032606130b38461846084648360328031403143803260a0414031438076b9a183b643814360434031)) = box10526_3_gram11_run0 := by decide +kernel

private theorem box10526_3_gram11_run : box10526_3_gram10_left.bind (run row10526Orientation.signs 25 0xb0737063a0436032438032606130b38461846084648360328031403143803260a0414031438076b9a183b643814360434031) = box10526_3_gram11_run0 :=
  box10526_3_gram11_run0_eq

private def box10526_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram11_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box10526_3_gram11_left : Option (Grid 12) := box10526_3_gram11_leftRows.map Grid.ofRows
private theorem box10526_3_gram11_left_eq : splitChild? row10526Orientation.signs box10526_3_gram11_run0 0 0 4 7 (-63937605559043) false = box10526_3_gram11_left := by decide +kernel

private def box10526_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram11_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box10526_3_gram11_right : Option (Grid 12) := box10526_3_gram11_rightRows.map Grid.ofRows
private theorem box10526_3_gram11_right_eq : splitChild? row10526Orientation.signs box10526_3_gram11_run0 0 0 4 7 (-63937605559043) true = box10526_3_gram11_right := by decide +kernel

private theorem box10526_3_gram12_run : box10526_3_gram11_left.bind (run row10526Orientation.signs 0 0x0) = box10526_3_gram11_left :=
  run_from_zero row10526Orientation.signs 0 box10526_3_gram11_left

private def box10526_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram11_left 0 0 4 7 (-87492275760244) false).map Grid.toRows)
private def box10526_3_gram12_left : Option (Grid 12) := box10526_3_gram12_leftRows.map Grid.ofRows
private theorem box10526_3_gram12_left_eq : splitChild? row10526Orientation.signs box10526_3_gram11_left 0 0 4 7 (-87492275760244) false = box10526_3_gram12_left := by decide +kernel

private def box10526_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram11_left 0 0 4 7 (-87492275760244) true).map Grid.toRows)
private def box10526_3_gram12_right : Option (Grid 12) := box10526_3_gram12_rightRows.map Grid.ofRows
private theorem box10526_3_gram12_right_eq : splitChild? row10526Orientation.signs box10526_3_gram11_left 0 0 4 7 (-87492275760244) true = box10526_3_gram12_right := by decide +kernel

private def box10526_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram12_left.bind (run row10526Orientation.signs 11 0xb9a79376ba749263769175b493a491a4ba94a974a174))).map Grid.toRows)
private def box10526_3_gram13_run0 : Option (Grid 12) := box10526_3_gram13_run0Rows.map Grid.ofRows
private theorem box10526_3_gram13_run0_eq : (box10526_3_gram12_left.bind (run row10526Orientation.signs 11 0xb9a79376ba749263769175b493a491a4ba94a974a174)) = box10526_3_gram13_run0 := by decide +kernel

private theorem box10526_3_gram13_run : box10526_3_gram12_left.bind (run row10526Orientation.signs 11 0xb9a79376ba749263769175b493a491a4ba94a974a174) = box10526_3_gram13_run0 :=
  box10526_3_gram13_run0_eq

private def box10526_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram13_run0 0 0 3 4 (67334091241363) false).map Grid.toRows)
private def box10526_3_gram13_left : Option (Grid 12) := box10526_3_gram13_leftRows.map Grid.ofRows
private theorem box10526_3_gram13_left_eq : splitChild? row10526Orientation.signs box10526_3_gram13_run0 0 0 3 4 (67334091241363) false = box10526_3_gram13_left := by decide +kernel

private def box10526_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram13_run0 0 0 3 4 (67334091241363) true).map Grid.toRows)
private def box10526_3_gram13_right : Option (Grid 12) := box10526_3_gram13_rightRows.map Grid.ofRows
private theorem box10526_3_gram13_right_eq : splitChild? row10526Orientation.signs box10526_3_gram13_run0 0 0 3 4 (67334091241363) true = box10526_3_gram13_right := by decide +kernel

private def box10526_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram13_left.bind (run row10526Orientation.signs 32 0x312032a6a3762176a2b572b5b2a5a694618463747183a26372638743a6437643b2438143648043806470326087407640421063b8a397429693a4b384b374a374607464834083b643804370434031))).map Grid.toRows)
private def box10526_3_gram14_run0 : Option (Grid 12) := box10526_3_gram14_run0Rows.map Grid.ofRows
private theorem box10526_3_gram14_run0_eq : (box10526_3_gram13_left.bind (run row10526Orientation.signs 32 0x312032a6a3762176a2b572b5b2a5a694618463747183a26372638743a6437643b2438143648043806470326087407640421063b8a397429693a4b384b374a374607464834083b643804370434031)) = box10526_3_gram14_run0 := by decide +kernel

private def box10526_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram14_run0.bind (run row10526Orientation.signs 7 0x312032a6a3762176a2b572b5b2a5))).map Grid.toRows)
private def box10526_3_gram14_run32 : Option (Grid 12) := box10526_3_gram14_run32Rows.map Grid.ofRows
private theorem box10526_3_gram14_run32_eq : (box10526_3_gram14_run0.bind (run row10526Orientation.signs 7 0x312032a6a3762176a2b572b5b2a5)) = box10526_3_gram14_run32 := by decide +kernel

private theorem box10526_3_gram14_run : box10526_3_gram13_left.bind (run row10526Orientation.signs 39 0x312032a6a3762176a2b572b5b2a5a694618463747183a26372638743a6437643b2438143648043806470326087407640421063b8a397429693a4b384b374a374607464834083b643804370434031) = box10526_3_gram14_run32 :=
  run_from_eq row10526Orientation.signs 32 7 0x312032a6a3762176a2b572b5b2a5a694618463747183a26372638743a6437643b2438143648043806470326087407640421063b8a397429693a4b384b374a374607464834083b643804370434031 box10526_3_gram14_run0_eq (box10526_3_gram14_run32_eq)

def box10526_3_gram14 : Tree 12 := .close 39 0x312032a6a3762176a2b572b5b2a5a694618463747183a26372638743a6437643b2438143648043806470326087407640421063b8a397429693a4b384b374a374607464834083b643804370434031
private theorem box10526_3_gram14_checked : box10526_3_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box10526_3_gram14_run (by decide +kernel)

private def box10526_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram13_right.bind (run row10526Orientation.signs 20 0x76912130421032606130213053a8b183b043604360323260a8406184b3746483a043804360434031))).map Grid.toRows)
private def box10526_3_gram15_run0 : Option (Grid 12) := box10526_3_gram15_run0Rows.map Grid.ofRows
private theorem box10526_3_gram15_run0_eq : (box10526_3_gram13_right.bind (run row10526Orientation.signs 20 0x76912130421032606130213053a8b183b043604360323260a8406184b3746483a043804360434031)) = box10526_3_gram15_run0 := by decide +kernel

private theorem box10526_3_gram15_run : box10526_3_gram13_right.bind (run row10526Orientation.signs 20 0x76912130421032606130213053a8b183b043604360323260a8406184b3746483a043804360434031) = box10526_3_gram15_run0 :=
  box10526_3_gram15_run0_eq

private def box10526_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram15_run0 0 0 4 7 (-99269610860844) false).map Grid.toRows)
private def box10526_3_gram15_left : Option (Grid 12) := box10526_3_gram15_leftRows.map Grid.ofRows
private theorem box10526_3_gram15_left_eq : splitChild? row10526Orientation.signs box10526_3_gram15_run0 0 0 4 7 (-99269610860844) false = box10526_3_gram15_left := by decide +kernel

private def box10526_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_3_gram15_run0 0 0 4 7 (-99269610860844) true).map Grid.toRows)
private def box10526_3_gram15_right : Option (Grid 12) := box10526_3_gram15_rightRows.map Grid.ofRows
private theorem box10526_3_gram15_right_eq : splitChild? row10526Orientation.signs box10526_3_gram15_run0 0 0 4 7 (-99269610860844) true = box10526_3_gram15_right := by decide +kernel

private def box10526_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram15_left.bind (run row10526Orientation.signs 32 0xb0a5ba94a06360a2a0625062a632b4803240632060b832a64286a2b5b0a550b4ba9465a354a382a3a0435062a632b69154a082a0b4805340b2403240613054b9a3b7b9a74296a2b5b0a5ba9465a3a04350626032b2913240923095baa3b7b9a7429693a491a4ba9465a3b1839230a3b753b7b9a795a7a19775b493a491a490a4ba94a694ba74a974b374b174a174))).map Grid.toRows)
private def box10526_3_gram16_run0 : Option (Grid 12) := box10526_3_gram16_run0Rows.map Grid.ofRows
private theorem box10526_3_gram16_run0_eq : (box10526_3_gram15_left.bind (run row10526Orientation.signs 32 0xb0a5ba94a06360a2a0625062a632b4803240632060b832a64286a2b5b0a550b4ba9465a354a382a3a0435062a632b69154a082a0b4805340b2403240613054b9a3b7b9a74296a2b5b0a5ba9465a3a04350626032b2913240923095baa3b7b9a7429693a491a4ba9465a3b1839230a3b753b7b9a795a7a19775b493a491a490a4ba94a694ba74a974b374b174a174)) = box10526_3_gram16_run0 := by decide +kernel

private def box10526_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram16_run0.bind (run row10526Orientation.signs 32 0xb0a5ba94a06360a2a0625062a632b4803240632060b832a64286a2b5b0a550b4ba9465a354a382a3a0435062a632b69154a082a0b4805340b2403240613054b9a3b7b9a74296a2b5b0a5ba9465a3))).map Grid.toRows)
private def box10526_3_gram16_run32 : Option (Grid 12) := box10526_3_gram16_run32Rows.map Grid.ofRows
private theorem box10526_3_gram16_run32_eq : (box10526_3_gram16_run0.bind (run row10526Orientation.signs 32 0xb0a5ba94a06360a2a0625062a632b4803240632060b832a64286a2b5b0a550b4ba9465a354a382a3a0435062a632b69154a082a0b4805340b2403240613054b9a3b7b9a74296a2b5b0a5ba9465a3)) = box10526_3_gram16_run32 := by decide +kernel

private def box10526_3_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram16_run32.bind (run row10526Orientation.signs 7 0xb0a5ba94a06360a2a0625062a632))).map Grid.toRows)
private def box10526_3_gram16_run64 : Option (Grid 12) := box10526_3_gram16_run64Rows.map Grid.ofRows
private theorem box10526_3_gram16_run64_eq : (box10526_3_gram16_run32.bind (run row10526Orientation.signs 7 0xb0a5ba94a06360a2a0625062a632)) = box10526_3_gram16_run64 := by decide +kernel

private theorem box10526_3_gram16_run : box10526_3_gram15_left.bind (run row10526Orientation.signs 71 0xb0a5ba94a06360a2a0625062a632b4803240632060b832a64286a2b5b0a550b4ba9465a354a382a3a0435062a632b69154a082a0b4805340b2403240613054b9a3b7b9a74296a2b5b0a5ba9465a3a04350626032b2913240923095baa3b7b9a7429693a491a4ba9465a3b1839230a3b753b7b9a795a7a19775b493a491a490a4ba94a694ba74a974b374b174a174) = box10526_3_gram16_run64 :=
  run_from_eq row10526Orientation.signs 32 39 0xb0a5ba94a06360a2a0625062a632b4803240632060b832a64286a2b5b0a550b4ba9465a354a382a3a0435062a632b69154a082a0b4805340b2403240613054b9a3b7b9a74296a2b5b0a5ba9465a3a04350626032b2913240923095baa3b7b9a7429693a491a4ba9465a3b1839230a3b753b7b9a795a7a19775b493a491a490a4ba94a694ba74a974b374b174a174 box10526_3_gram16_run0_eq (run_from_eq row10526Orientation.signs 32 7 0xb0a5ba94a06360a2a0625062a632b4803240632060b832a64286a2b5b0a550b4ba9465a354a382a3a0435062a632b69154a082a0b4805340b2403240613054b9a3b7b9a74296a2b5b0a5ba9465a3 box10526_3_gram16_run32_eq (box10526_3_gram16_run64_eq))

def box10526_3_gram16 : Tree 12 := .close 71 0xb0a5ba94a06360a2a0625062a632b4803240632060b832a64286a2b5b0a550b4ba9465a354a382a3a0435062a632b69154a082a0b4805340b2403240613054b9a3b7b9a74296a2b5b0a5ba9465a3a04350626032b2913240923095baa3b7b9a7429693a491a4ba9465a3b1839230a3b753b7b9a795a7a19775b493a491a490a4ba94a694ba74a974b374b174a174
private theorem box10526_3_gram16_checked : box10526_3_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box10526_3_gram16_run (by decide +kernel)

private def box10526_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram15_right.bind (run row10526Orientation.signs 21 0x632032a6a2b5ba94a6946084b29164709260b9a7a39793a491a490a4ba74a974a374a174a07460747043))).map Grid.toRows)
private def box10526_3_gram17_run0 : Option (Grid 12) := box10526_3_gram17_run0Rows.map Grid.ofRows
private theorem box10526_3_gram17_run0_eq : (box10526_3_gram15_right.bind (run row10526Orientation.signs 21 0x632032a6a2b5ba94a6946084b29164709260b9a7a39793a491a490a4ba74a974a374a174a07460747043)) = box10526_3_gram17_run0 := by decide +kernel

private theorem box10526_3_gram17_run : box10526_3_gram15_right.bind (run row10526Orientation.signs 21 0x632032a6a2b5ba94a6946084b29164709260b9a7a39793a491a490a4ba74a974a374a174a07460747043) = box10526_3_gram17_run0 :=
  box10526_3_gram17_run0_eq

def box10526_3_gram17 : Tree 12 := .close 21 0x632032a6a2b5ba94a6946084b29164709260b9a7a39793a491a490a4ba74a974a374a174a07460747043
private theorem box10526_3_gram17_checked : box10526_3_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box10526_3_gram17_run (by decide +kernel)

def box10526_3_gram15 : Tree 12 := .split 20 0x76912130421032606130213053a8b183b043604360323260a8406184b3746483a043804360434031 4 7 (-99269610860844) box10526_3_gram16 box10526_3_gram17
private theorem box10526_3_gram15_checked : box10526_3_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box10526_3_gram15_run box10526_3_gram15_left_eq box10526_3_gram15_right_eq box10526_3_gram16_checked box10526_3_gram17_checked

def box10526_3_gram13 : Tree 12 := .split 11 0xb9a79376ba749263769175b493a491a4ba94a974a174 3 4 (67334091241363) box10526_3_gram14 box10526_3_gram15
private theorem box10526_3_gram13_checked : box10526_3_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box10526_3_gram13_run box10526_3_gram13_left_eq box10526_3_gram13_right_eq box10526_3_gram14_checked box10526_3_gram15_checked

private def box10526_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram12_right.bind (run row10526Orientation.signs 32 0x632032a6a2b5a6946470b2404286b0626032769182a042a0647061703260a2b5607471837063b2436032769161703260874042966174607464737063b64360327691647061703260a07460747043b2a570b4ba749263b043769193a491a4ba94a974b374a174))).map Grid.toRows)
private def box10526_3_gram18_run0 : Option (Grid 12) := box10526_3_gram18_run0Rows.map Grid.ofRows
private theorem box10526_3_gram18_run0_eq : (box10526_3_gram12_right.bind (run row10526Orientation.signs 32 0x632032a6a2b5a6946470b2404286b0626032769182a042a0647061703260a2b5607471837063b2436032769161703260874042966174607464737063b64360327691647061703260a07460747043b2a570b4ba749263b043769193a491a4ba94a974b374a174)) = box10526_3_gram18_run0 := by decide +kernel

private def box10526_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram18_run0.bind (run row10526Orientation.signs 19 0x632032a6a2b5a6946470b2404286b0626032769182a042a0647061703260a2b5607471837063))).map Grid.toRows)
private def box10526_3_gram18_run32 : Option (Grid 12) := box10526_3_gram18_run32Rows.map Grid.ofRows
private theorem box10526_3_gram18_run32_eq : (box10526_3_gram18_run0.bind (run row10526Orientation.signs 19 0x632032a6a2b5a6946470b2404286b0626032769182a042a0647061703260a2b5607471837063)) = box10526_3_gram18_run32 := by decide +kernel

private theorem box10526_3_gram18_run : box10526_3_gram12_right.bind (run row10526Orientation.signs 51 0x632032a6a2b5a6946470b2404286b0626032769182a042a0647061703260a2b5607471837063b2436032769161703260874042966174607464737063b64360327691647061703260a07460747043b2a570b4ba749263b043769193a491a4ba94a974b374a174) = box10526_3_gram18_run32 :=
  run_from_eq row10526Orientation.signs 32 19 0x632032a6a2b5a6946470b2404286b0626032769182a042a0647061703260a2b5607471837063b2436032769161703260874042966174607464737063b64360327691647061703260a07460747043b2a570b4ba749263b043769193a491a4ba94a974b374a174 box10526_3_gram18_run0_eq (box10526_3_gram18_run32_eq)

def box10526_3_gram18 : Tree 12 := .close 51 0x632032a6a2b5a6946470b2404286b0626032769182a042a0647061703260a2b5607471837063b2436032769161703260874042966174607464737063b64360327691647061703260a07460747043b2a570b4ba749263b043769193a491a4ba94a974b374a174
private theorem box10526_3_gram18_checked : box10526_3_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box10526_3_gram18_run (by decide +kernel)

def box10526_3_gram12 : Tree 12 := .split 0 0x0 4 7 (-87492275760244) box10526_3_gram13 box10526_3_gram18
private theorem box10526_3_gram12_checked : box10526_3_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box10526_3_gram12_run box10526_3_gram12_left_eq box10526_3_gram12_right_eq box10526_3_gram13_checked box10526_3_gram18_checked

private def box10526_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram11_right.bind (run row10526Orientation.signs 4 0x639793a4a9747643))).map Grid.toRows)
private def box10526_3_gram19_run0 : Option (Grid 12) := box10526_3_gram19_run0Rows.map Grid.ofRows
private theorem box10526_3_gram19_run0_eq : (box10526_3_gram11_right.bind (run row10526Orientation.signs 4 0x639793a4a9747643)) = box10526_3_gram19_run0 := by decide +kernel

private theorem box10526_3_gram19_run : box10526_3_gram11_right.bind (run row10526Orientation.signs 4 0x639793a4a9747643) = box10526_3_gram19_run0 :=
  box10526_3_gram19_run0_eq

def box10526_3_gram19 : Tree 12 := .close 4 0x639793a4a9747643
private theorem box10526_3_gram19_checked : box10526_3_gram19.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box10526_3_gram19_run (by decide +kernel)

def box10526_3_gram11 : Tree 12 := .split 25 0xb0737063a0436032438032606130b38461846084648360328031403143803260a0414031438076b9a183b643814360434031 4 7 (-63937605559043) box10526_3_gram12 box10526_3_gram19
private theorem box10526_3_gram11_checked : box10526_3_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box10526_3_gram11_run box10526_3_gram11_left_eq box10526_3_gram11_right_eq box10526_3_gram12_checked box10526_3_gram19_checked

private def box10526_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram10_right.bind (run row10526Orientation.signs 32 0x80648043603240316480326063406430632043106084804360326431403132406130431060848043603264314231403132406130213043106084648361438043603242314031324021304310421061846483814340313260431042a360434031))).map Grid.toRows)
private def box10526_3_gram20_run0 : Option (Grid 12) := box10526_3_gram20_run0Rows.map Grid.ofRows
private theorem box10526_3_gram20_run0_eq : (box10526_3_gram10_right.bind (run row10526Orientation.signs 32 0x80648043603240316480326063406430632043106084804360326431403132406130431060848043603264314231403132406130213043106084648361438043603242314031324021304310421061846483814340313260431042a360434031)) = box10526_3_gram20_run0 := by decide +kernel

private def box10526_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_3_gram20_run0.bind (run row10526Orientation.signs 16 0x8064804360324031648032606340643063204310608480436032643140313240))).map Grid.toRows)
private def box10526_3_gram20_run32 : Option (Grid 12) := box10526_3_gram20_run32Rows.map Grid.ofRows
private theorem box10526_3_gram20_run32_eq : (box10526_3_gram20_run0.bind (run row10526Orientation.signs 16 0x8064804360324031648032606340643063204310608480436032643140313240)) = box10526_3_gram20_run32 := by decide +kernel

private theorem box10526_3_gram20_run : box10526_3_gram10_right.bind (run row10526Orientation.signs 48 0x80648043603240316480326063406430632043106084804360326431403132406130431060848043603264314231403132406130213043106084648361438043603242314031324021304310421061846483814340313260431042a360434031) = box10526_3_gram20_run32 :=
  run_from_eq row10526Orientation.signs 32 16 0x80648043603240316480326063406430632043106084804360326431403132406130431060848043603264314231403132406130213043106084648361438043603242314031324021304310421061846483814340313260431042a360434031 box10526_3_gram20_run0_eq (box10526_3_gram20_run32_eq)

def box10526_3_gram20 : Tree 12 := .close 48 0x80648043603240316480326063406430632043106084804360326431403132406130431060848043603264314231403132406130213043106084648361438043603242314031324021304310421061846483814340313260431042a360434031
private theorem box10526_3_gram20_checked : box10526_3_gram20.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box10526_3_gram20_run (by decide +kernel)

def box10526_3_gram10 : Tree 12 := .split 20 0x43104031431064934031438043104031438043104031438043104031438043104031438040314380 3 4 (90148770763226) box10526_3_gram11 box10526_3_gram20
private theorem box10526_3_gram10_checked : box10526_3_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_3_gram10_run box10526_3_gram10_left_eq box10526_3_gram10_right_eq box10526_3_gram11_checked box10526_3_gram20_checked

def box10526_3_gram0 : Tree 12 := .split 5 0x2130326082a3a0836032 4 7 (-111046945961444) box10526_3_gram1 box10526_3_gram10
private theorem box10526_3_gram0_checked : box10526_3_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_3_start = true :=
  Tree.checkToFrom_split_eq box10526_3_gram0_run box10526_3_gram0_left_eq box10526_3_gram0_right_eq box10526_3_gram1_checked box10526_3_gram10_checked

def box10526_3 : CoherenceTree 12 := .box box10526_3_gram0

theorem box10526_3_checked : box10526_3.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box10526_3_gram0)
    box10526_3_start_eq box10526_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
