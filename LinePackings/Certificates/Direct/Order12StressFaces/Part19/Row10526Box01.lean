module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box10526_1_start : Option (Grid 12) := box10526_1_startRows.map Grid.ofRows
private theorem box10526_1_start_eq : (some (angleStart row10526Pattern row10526Cuts (204157319045446, 204526754952379))) = box10526_1_start := by decide +kernel

private def box10526_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_start.bind (run row10526Orientation.signs 2 0xa0836032))).map Grid.toRows)
private def box10526_1_gram0_run0 : Option (Grid 12) := box10526_1_gram0_run0Rows.map Grid.ofRows
private theorem box10526_1_gram0_run0_eq : (box10526_1_start.bind (run row10526Orientation.signs 2 0xa0836032)) = box10526_1_gram0_run0 := by decide +kernel

private theorem box10526_1_gram0_run : box10526_1_start.bind (run row10526Orientation.signs 2 0xa0836032) = box10526_1_gram0_run0 :=
  box10526_1_gram0_run0_eq

private def box10526_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram0_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box10526_1_gram0_left : Option (Grid 12) := box10526_1_gram0_leftRows.map Grid.ofRows
private theorem box10526_1_gram0_left_eq : splitChild? row10526Orientation.signs box10526_1_gram0_run0 0 0 4 7 (-109603744591010) false = box10526_1_gram0_left := by decide +kernel

private def box10526_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram0_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box10526_1_gram0_right : Option (Grid 12) := box10526_1_gram0_rightRows.map Grid.ofRows
private theorem box10526_1_gram0_right_eq : splitChild? row10526Orientation.signs box10526_1_gram0_run0 0 0 4 7 (-109603744591010) true = box10526_1_gram0_right := by decide +kernel

private def box10526_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram0_left.bind (run row10526Orientation.signs 19 0x43104031438043104031438043104031438040314310b0734031438043106487b37440314380))).map Grid.toRows)
private def box10526_1_gram1_run0 : Option (Grid 12) := box10526_1_gram1_run0Rows.map Grid.ofRows
private theorem box10526_1_gram1_run0_eq : (box10526_1_gram0_left.bind (run row10526Orientation.signs 19 0x43104031438043104031438043104031438040314310b0734031438043106487b37440314380)) = box10526_1_gram1_run0 := by decide +kernel

private theorem box10526_1_gram1_run : box10526_1_gram0_left.bind (run row10526Orientation.signs 19 0x43104031438043104031438043104031438040314310b0734031438043106487b37440314380) = box10526_1_gram1_run0 :=
  box10526_1_gram1_run0_eq

private def box10526_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram1_run0 0 0 3 4 (88418218383896) false).map Grid.toRows)
private def box10526_1_gram1_left : Option (Grid 12) := box10526_1_gram1_leftRows.map Grid.ofRows
private theorem box10526_1_gram1_left_eq : splitChild? row10526Orientation.signs box10526_1_gram1_run0 0 0 3 4 (88418218383896) false = box10526_1_gram1_left := by decide +kernel

private def box10526_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram1_run0 0 0 3 4 (88418218383896) true).map Grid.toRows)
private def box10526_1_gram1_right : Option (Grid 12) := box10526_1_gram1_rightRows.map Grid.ofRows
private theorem box10526_1_gram1_right_eq : splitChild? row10526Orientation.signs box10526_1_gram1_run0 0 0 3 4 (88418218383896) true = box10526_1_gram1_right := by decide +kernel

private def box10526_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram1_left.bind (run row10526Orientation.signs 19 0x21306032438032606084b3746483926380436032a04140314380326093b46084a18381434031))).map Grid.toRows)
private def box10526_1_gram2_run0 : Option (Grid 12) := box10526_1_gram2_run0Rows.map Grid.ofRows
private theorem box10526_1_gram2_run0_eq : (box10526_1_gram1_left.bind (run row10526Orientation.signs 19 0x21306032438032606084b3746483926380436032a04140314380326093b46084a18381434031)) = box10526_1_gram2_run0 := by decide +kernel

private theorem box10526_1_gram2_run : box10526_1_gram1_left.bind (run row10526Orientation.signs 19 0x21306032438032606084b3746483926380436032a04140314380326093b46084a18381434031) = box10526_1_gram2_run0 :=
  box10526_1_gram2_run0_eq

private def box10526_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram2_run0 0 0 4 7 (-145428128217439) false).map Grid.toRows)
private def box10526_1_gram2_left : Option (Grid 12) := box10526_1_gram2_leftRows.map Grid.ofRows
private theorem box10526_1_gram2_left_eq : splitChild? row10526Orientation.signs box10526_1_gram2_run0 0 0 4 7 (-145428128217439) false = box10526_1_gram2_left := by decide +kernel

private def box10526_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram2_run0 0 0 4 7 (-145428128217439) true).map Grid.toRows)
private def box10526_1_gram2_right : Option (Grid 12) := box10526_1_gram2_rightRows.map Grid.ofRows
private theorem box10526_1_gram2_right_eq : splitChild? row10526Orientation.signs box10526_1_gram2_run0 0 0 4 7 (-145428128217439) true = box10526_1_gram2_right := by decide +kernel

private def box10526_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram2_left.bind (run row10526Orientation.signs 3 0xb183b374b174))).map Grid.toRows)
private def box10526_1_gram3_run0 : Option (Grid 12) := box10526_1_gram3_run0Rows.map Grid.ofRows
private theorem box10526_1_gram3_run0_eq : (box10526_1_gram2_left.bind (run row10526Orientation.signs 3 0xb183b374b174)) = box10526_1_gram3_run0 := by decide +kernel

private theorem box10526_1_gram3_run : box10526_1_gram2_left.bind (run row10526Orientation.signs 3 0xb183b374b174) = box10526_1_gram3_run0 :=
  box10526_1_gram3_run0_eq

def box10526_1_gram3 : Tree 12 := .close 3 0xb183b374b174
private theorem box10526_1_gram3_checked : box10526_1_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_1_gram3_run (by decide +kernel)

private def box10526_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram2_right.bind (run row10526Orientation.signs 1 0xa974))).map Grid.toRows)
private def box10526_1_gram4_run0 : Option (Grid 12) := box10526_1_gram4_run0Rows.map Grid.ofRows
private theorem box10526_1_gram4_run0_eq : (box10526_1_gram2_right.bind (run row10526Orientation.signs 1 0xa974)) = box10526_1_gram4_run0 := by decide +kernel

private theorem box10526_1_gram4_run : box10526_1_gram2_right.bind (run row10526Orientation.signs 1 0xa974) = box10526_1_gram4_run0 :=
  box10526_1_gram4_run0_eq

private def box10526_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram4_run0 0 0 3 4 (65740532698851) false).map Grid.toRows)
private def box10526_1_gram4_left : Option (Grid 12) := box10526_1_gram4_leftRows.map Grid.ofRows
private theorem box10526_1_gram4_left_eq : splitChild? row10526Orientation.signs box10526_1_gram4_run0 0 0 3 4 (65740532698851) false = box10526_1_gram4_left := by decide +kernel

private def box10526_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram4_run0 0 0 3 4 (65740532698851) true).map Grid.toRows)
private def box10526_1_gram4_right : Option (Grid 12) := box10526_1_gram4_rightRows.map Grid.ofRows
private theorem box10526_1_gram4_right_eq : splitChild? row10526Orientation.signs box10526_1_gram4_run0 0 0 3 4 (65740532698851) true = box10526_1_gram4_right := by decide +kernel

private def box10526_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram4_left.bind (run row10526Orientation.signs 32 0x4362643242b0b240324042104296b2a5a263b06292603260ba40b2402130a6204296a2b5b2a5b07464837083a2639263ba438743b643b243b043a04360324380926032604210429693b490b490a4a694608464834083b043a0438043))).map Grid.toRows)
private def box10526_1_gram5_run0 : Option (Grid 12) := box10526_1_gram5_run0Rows.map Grid.ofRows
private theorem box10526_1_gram5_run0_eq : (box10526_1_gram4_left.bind (run row10526Orientation.signs 32 0x4362643242b0b240324042104296b2a5a263b06292603260ba40b2402130a6204296a2b5b2a5b07464837083a2639263ba438743b643b243b043a04360324380926032604210429693b490b490a4a694608464834083b043a0438043)) = box10526_1_gram5_run0 := by decide +kernel

private def box10526_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram5_run0.bind (run row10526Orientation.signs 14 0x4362643242b0b240324042104296b2a5a263b06292603260ba40b240))).map Grid.toRows)
private def box10526_1_gram5_run32 : Option (Grid 12) := box10526_1_gram5_run32Rows.map Grid.ofRows
private theorem box10526_1_gram5_run32_eq : (box10526_1_gram5_run0.bind (run row10526Orientation.signs 14 0x4362643242b0b240324042104296b2a5a263b06292603260ba40b240)) = box10526_1_gram5_run32 := by decide +kernel

private theorem box10526_1_gram5_run : box10526_1_gram4_left.bind (run row10526Orientation.signs 46 0x4362643242b0b240324042104296b2a5a263b06292603260ba40b2402130a6204296a2b5b2a5b07464837083a2639263ba438743b643b243b043a04360324380926032604210429693b490b490a4a694608464834083b043a0438043) = box10526_1_gram5_run32 :=
  run_from_eq row10526Orientation.signs 32 14 0x4362643242b0b240324042104296b2a5a263b06292603260ba40b2402130a6204296a2b5b2a5b07464837083a2639263ba438743b643b243b043a04360324380926032604210429693b490b490a4a694608464834083b043a0438043 box10526_1_gram5_run0_eq (box10526_1_gram5_run32_eq)

def box10526_1_gram5 : Tree 12 := .close 46 0x4362643242b0b240324042104296b2a5a263b06292603260ba40b2402130a6204296a2b5b2a5b07464837083a2639263ba438743b643b243b043a04360324380926032604210429693b490b490a4a694608464834083b043a0438043
private theorem box10526_1_gram5_checked : box10526_1_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_1_gram5_run (by decide +kernel)

private def box10526_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram4_right.bind (run row10526Orientation.signs 20 0x4231326061302130421060323260ba402130b183b0436032326061846084b3746483a143a0434031))).map Grid.toRows)
private def box10526_1_gram6_run0 : Option (Grid 12) := box10526_1_gram6_run0Rows.map Grid.ofRows
private theorem box10526_1_gram6_run0_eq : (box10526_1_gram4_right.bind (run row10526Orientation.signs 20 0x4231326061302130421060323260ba402130b183b0436032326061846084b3746483a143a0434031)) = box10526_1_gram6_run0 := by decide +kernel

private theorem box10526_1_gram6_run : box10526_1_gram4_right.bind (run row10526Orientation.signs 20 0x4231326061302130421060323260ba402130b183b0436032326061846084b3746483a143a0434031) = box10526_1_gram6_run0 :=
  box10526_1_gram6_run0_eq

private def box10526_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram6_run0 0 0 4 7 (-127515936404225) false).map Grid.toRows)
private def box10526_1_gram6_left : Option (Grid 12) := box10526_1_gram6_leftRows.map Grid.ofRows
private theorem box10526_1_gram6_left_eq : splitChild? row10526Orientation.signs box10526_1_gram6_run0 0 0 4 7 (-127515936404225) false = box10526_1_gram6_left := by decide +kernel

private def box10526_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram6_run0 0 0 4 7 (-127515936404225) true).map Grid.toRows)
private def box10526_1_gram6_right : Option (Grid 12) := box10526_1_gram6_rightRows.map Grid.ofRows
private theorem box10526_1_gram6_right_eq : splitChild? row10526Orientation.signs box10526_1_gram6_run0 0 0 4 7 (-127515936404225) true = box10526_1_gram6_right := by decide +kernel

private def box10526_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram6_left.bind (run row10526Orientation.signs 32 0x60526042643242b0b480b240324060b864974296b2a550b465a354a3b073a263ba91b6917691b97164b0b6409230a3b753b754a7a197a68775b493a491a490a4ba94a694a974b374b174a174b07487437043))).map Grid.toRows)
private def box10526_1_gram7_run0 : Option (Grid 12) := box10526_1_gram7_run0Rows.map Grid.ofRows
private theorem box10526_1_gram7_run0_eq : (box10526_1_gram6_left.bind (run row10526Orientation.signs 32 0x60526042643242b0b480b240324060b864974296b2a550b465a354a3b073a263ba91b6917691b97164b0b6409230a3b753b754a7a197a68775b493a491a490a4ba94a694a974b374b174a174b07487437043)) = box10526_1_gram7_run0 := by decide +kernel

private def box10526_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram7_run0.bind (run row10526Orientation.signs 9 0x60526042643242b0b480b240324060b86497))).map Grid.toRows)
private def box10526_1_gram7_run32 : Option (Grid 12) := box10526_1_gram7_run32Rows.map Grid.ofRows
private theorem box10526_1_gram7_run32_eq : (box10526_1_gram7_run0.bind (run row10526Orientation.signs 9 0x60526042643242b0b480b240324060b86497)) = box10526_1_gram7_run32 := by decide +kernel

private theorem box10526_1_gram7_run : box10526_1_gram6_left.bind (run row10526Orientation.signs 41 0x60526042643242b0b480b240324060b864974296b2a550b465a354a3b073a263ba91b6917691b97164b0b6409230a3b753b754a7a197a68775b493a491a490a4ba94a694a974b374b174a174b07487437043) = box10526_1_gram7_run32 :=
  run_from_eq row10526Orientation.signs 32 9 0x60526042643242b0b480b240324060b864974296b2a550b465a354a3b073a263ba91b6917691b97164b0b6409230a3b753b754a7a197a68775b493a491a490a4ba94a694a974b374b174a174b07487437043 box10526_1_gram7_run0_eq (box10526_1_gram7_run32_eq)

def box10526_1_gram7 : Tree 12 := .close 41 0x60526042643242b0b480b240324060b864974296b2a550b465a354a3b073a263ba91b6917691b97164b0b6409230a3b753b754a7a197a68775b493a491a490a4ba94a694a974b374b174a174b07487437043
private theorem box10526_1_gram7_checked : box10526_1_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box10526_1_gram7_run (by decide +kernel)

private def box10526_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram6_right.bind (run row10526Orientation.signs 30 0x321021b932a69276a2b5b2a591a4ba94a694a2637263a143643276914231b2403240a3b7b9a7a1974296923093a491a490a4ba94a694ba74a974a174))).map Grid.toRows)
private def box10526_1_gram8_run0 : Option (Grid 12) := box10526_1_gram8_run0Rows.map Grid.ofRows
private theorem box10526_1_gram8_run0_eq : (box10526_1_gram6_right.bind (run row10526Orientation.signs 30 0x321021b932a69276a2b5b2a591a4ba94a694a2637263a143643276914231b2403240a3b7b9a7a1974296923093a491a490a4ba94a694ba74a974a174)) = box10526_1_gram8_run0 := by decide +kernel

private theorem box10526_1_gram8_run : box10526_1_gram6_right.bind (run row10526Orientation.signs 30 0x321021b932a69276a2b5b2a591a4ba94a694a2637263a143643276914231b2403240a3b7b9a7a1974296923093a491a490a4ba94a694ba74a974a174) = box10526_1_gram8_run0 :=
  box10526_1_gram8_run0_eq

def box10526_1_gram8 : Tree 12 := .close 30 0x321021b932a69276a2b5b2a591a4ba94a694a2637263a143643276914231b2403240a3b7b9a7a1974296923093a491a490a4ba94a694ba74a974a174
private theorem box10526_1_gram8_checked : box10526_1_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box10526_1_gram8_run (by decide +kernel)

def box10526_1_gram6 : Tree 12 := .split 20 0x4231326061302130421060323260ba402130b183b0436032326061846084b3746483a143a0434031 4 7 (-127515936404225) box10526_1_gram7 box10526_1_gram8
private theorem box10526_1_gram6_checked : box10526_1_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box10526_1_gram6_run box10526_1_gram6_left_eq box10526_1_gram6_right_eq box10526_1_gram7_checked box10526_1_gram8_checked

def box10526_1_gram4 : Tree 12 := .split 1 0xa974 3 4 (65740532698851) box10526_1_gram5 box10526_1_gram6
private theorem box10526_1_gram4_checked : box10526_1_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_1_gram4_run box10526_1_gram4_left_eq box10526_1_gram4_right_eq box10526_1_gram5_checked box10526_1_gram6_checked

def box10526_1_gram2 : Tree 12 := .split 19 0x21306032438032606084b3746483926380436032a04140314380326093b46084a18381434031 4 7 (-145428128217439) box10526_1_gram3 box10526_1_gram4
private theorem box10526_1_gram2_checked : box10526_1_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_1_gram2_run box10526_1_gram2_left_eq box10526_1_gram2_right_eq box10526_1_gram3_checked box10526_1_gram4_checked

private def box10526_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram1_right.bind (run row10526Orientation.signs 32 0x70627032769172919261729092607230613021306320321060b8219691b471b490b46184b183b0738143804370436032b691b97164314031b48032607430923061302130431091b490b493a46184a974b174b483b183b0738143b043804370436043603240313260743043106084b374704390414031))).map Grid.toRows)
private def box10526_1_gram9_run0 : Option (Grid 12) := box10526_1_gram9_run0Rows.map Grid.ofRows
private theorem box10526_1_gram9_run0_eq : (box10526_1_gram1_right.bind (run row10526Orientation.signs 32 0x70627032769172919261729092607230613021306320321060b8219691b471b490b46184b183b0738143804370436032b691b97164314031b48032607430923061302130431091b490b493a46184a974b174b483b183b0738143b043804370436043603240313260743043106084b374704390414031)) = box10526_1_gram9_run0 := by decide +kernel

private def box10526_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram9_run0.bind (run row10526Orientation.signs 27 0x70627032769172919261729092607230613021306320321060b8219691b471b490b46184b183b0738143804370436032b691b9716431))).map Grid.toRows)
private def box10526_1_gram9_run32 : Option (Grid 12) := box10526_1_gram9_run32Rows.map Grid.ofRows
private theorem box10526_1_gram9_run32_eq : (box10526_1_gram9_run0.bind (run row10526Orientation.signs 27 0x70627032769172919261729092607230613021306320321060b8219691b471b490b46184b183b0738143804370436032b691b9716431)) = box10526_1_gram9_run32 := by decide +kernel

private theorem box10526_1_gram9_run : box10526_1_gram1_right.bind (run row10526Orientation.signs 59 0x70627032769172919261729092607230613021306320321060b8219691b471b490b46184b183b0738143804370436032b691b97164314031b48032607430923061302130431091b490b493a46184a974b174b483b183b0738143b043804370436043603240313260743043106084b374704390414031) = box10526_1_gram9_run32 :=
  run_from_eq row10526Orientation.signs 32 27 0x70627032769172919261729092607230613021306320321060b8219691b471b490b46184b183b0738143804370436032b691b97164314031b48032607430923061302130431091b490b493a46184a974b174b483b183b0738143b043804370436043603240313260743043106084b374704390414031 box10526_1_gram9_run0_eq (box10526_1_gram9_run32_eq)

def box10526_1_gram9 : Tree 12 := .close 59 0x70627032769172919261729092607230613021306320321060b8219691b471b490b46184b183b0738143804370436032b691b97164314031b48032607430923061302130431091b490b493a46184a974b174b483b183b0738143b043804370436043603240313260743043106084b374704390414031
private theorem box10526_1_gram9_checked : box10526_1_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_1_gram9_run (by decide +kernel)

def box10526_1_gram1 : Tree 12 := .split 19 0x43104031438043104031438043104031438040314310b0734031438043106487b37440314380 3 4 (88418218383896) box10526_1_gram2 box10526_1_gram9
private theorem box10526_1_gram1_checked : box10526_1_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_1_gram1_run box10526_1_gram1_left_eq box10526_1_gram1_right_eq box10526_1_gram2_checked box10526_1_gram9_checked

private def box10526_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram0_right.bind (run row10526Orientation.signs 7 0x4310403143804310403143804031))).map Grid.toRows)
private def box10526_1_gram10_run0 : Option (Grid 12) := box10526_1_gram10_run0Rows.map Grid.ofRows
private theorem box10526_1_gram10_run0_eq : (box10526_1_gram0_right.bind (run row10526Orientation.signs 7 0x4310403143804310403143804031)) = box10526_1_gram10_run0 := by decide +kernel

private theorem box10526_1_gram10_run : box10526_1_gram0_right.bind (run row10526Orientation.signs 7 0x4310403143804310403143804031) = box10526_1_gram10_run0 :=
  box10526_1_gram10_run0_eq

private def box10526_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram10_run0 0 0 3 4 (88418218383896) false).map Grid.toRows)
private def box10526_1_gram10_left : Option (Grid 12) := box10526_1_gram10_leftRows.map Grid.ofRows
private theorem box10526_1_gram10_left_eq : splitChild? row10526Orientation.signs box10526_1_gram10_run0 0 0 3 4 (88418218383896) false = box10526_1_gram10_left := by decide +kernel

private def box10526_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram10_run0 0 0 3 4 (88418218383896) true).map Grid.toRows)
private def box10526_1_gram10_right : Option (Grid 12) := box10526_1_gram10_rightRows.map Grid.ofRows
private theorem box10526_1_gram10_right_eq : splitChild? row10526Orientation.signs box10526_1_gram10_run0 0 0 3 4 (88418218383896) true = box10526_1_gram10_right := by decide +kernel

private def box10526_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram10_left.bind (run row10526Orientation.signs 28 0x2130746376914031438061306184608464836032803140314380326060846483a18381438043603240314380326076b960846483b6434031))).map Grid.toRows)
private def box10526_1_gram11_run0 : Option (Grid 12) := box10526_1_gram11_run0Rows.map Grid.ofRows
private theorem box10526_1_gram11_run0_eq : (box10526_1_gram10_left.bind (run row10526Orientation.signs 28 0x2130746376914031438061306184608464836032803140314380326060846483a18381438043603240314380326076b960846483b6434031)) = box10526_1_gram11_run0 := by decide +kernel

private theorem box10526_1_gram11_run : box10526_1_gram10_left.bind (run row10526Orientation.signs 28 0x2130746376914031438061306184608464836032803140314380326060846483a18381438043603240314380326076b960846483b6434031) = box10526_1_gram11_run0 :=
  box10526_1_gram11_run0_eq

private def box10526_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram11_run0 0 0 4 7 (-64411407593368) false).map Grid.toRows)
private def box10526_1_gram11_left : Option (Grid 12) := box10526_1_gram11_leftRows.map Grid.ofRows
private theorem box10526_1_gram11_left_eq : splitChild? row10526Orientation.signs box10526_1_gram11_run0 0 0 4 7 (-64411407593368) false = box10526_1_gram11_left := by decide +kernel

private def box10526_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram11_run0 0 0 4 7 (-64411407593368) true).map Grid.toRows)
private def box10526_1_gram11_right : Option (Grid 12) := box10526_1_gram11_rightRows.map Grid.ofRows
private theorem box10526_1_gram11_right_eq : splitChild? row10526Orientation.signs box10526_1_gram11_run0 0 0 4 7 (-64411407593368) true = box10526_1_gram11_right := by decide +kernel

private def box10526_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram11_left.bind (run row10526Orientation.signs 3 0x9263ba94a974))).map Grid.toRows)
private def box10526_1_gram12_run0 : Option (Grid 12) := box10526_1_gram12_run0Rows.map Grid.ofRows
private theorem box10526_1_gram12_run0_eq : (box10526_1_gram11_left.bind (run row10526Orientation.signs 3 0x9263ba94a974)) = box10526_1_gram12_run0 := by decide +kernel

private theorem box10526_1_gram12_run : box10526_1_gram11_left.bind (run row10526Orientation.signs 3 0x9263ba94a974) = box10526_1_gram12_run0 :=
  box10526_1_gram12_run0_eq

private def box10526_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram12_run0 0 0 3 4 (65740532698851) false).map Grid.toRows)
private def box10526_1_gram12_left : Option (Grid 12) := box10526_1_gram12_leftRows.map Grid.ofRows
private theorem box10526_1_gram12_left_eq : splitChild? row10526Orientation.signs box10526_1_gram12_run0 0 0 3 4 (65740532698851) false = box10526_1_gram12_left := by decide +kernel

private def box10526_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram12_run0 0 0 3 4 (65740532698851) true).map Grid.toRows)
private def box10526_1_gram12_right : Option (Grid 12) := box10526_1_gram12_rightRows.map Grid.ofRows
private theorem box10526_1_gram12_right_eq : splitChild? row10526Orientation.signs box10526_1_gram12_run0 0 0 3 4 (65740532698851) true = box10526_1_gram12_right := by decide +kernel

private def box10526_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram12_left.bind (run row10526Orientation.signs 32 0x21b772a6a2b572b5b2a575b4ba94a974b1837463a2637263a6437643b243814371436480438064703260421063b84296b3846084b37440836473b64380437043))).map Grid.toRows)
private def box10526_1_gram13_run0 : Option (Grid 12) := box10526_1_gram13_run0Rows.map Grid.ofRows
private theorem box10526_1_gram13_run0_eq : (box10526_1_gram12_left.bind (run row10526Orientation.signs 32 0x21b772a6a2b572b5b2a575b4ba94a974b1837463a2637263a6437643b243814371436480438064703260421063b84296b3846084b37440836473b64380437043)) = box10526_1_gram13_run0 := by decide +kernel

private theorem box10526_1_gram13_run : box10526_1_gram12_left.bind (run row10526Orientation.signs 32 0x21b772a6a2b572b5b2a575b4ba94a974b1837463a2637263a6437643b243814371436480438064703260421063b84296b3846084b37440836473b64380437043) = box10526_1_gram13_run0 :=
  box10526_1_gram13_run0_eq

def box10526_1_gram13 : Tree 12 := .close 32 0x21b772a6a2b572b5b2a575b4ba94a974b1837463a2637263a6437643b243814371436480438064703260421063b84296b3846084b37440836473b64380437043
private theorem box10526_1_gram13_checked : box10526_1_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box10526_1_gram13_run (by decide +kernel)

private def box10526_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram12_right.bind (run row10526Orientation.signs 6 0x613021306032326060434031))).map Grid.toRows)
private def box10526_1_gram14_run0 : Option (Grid 12) := box10526_1_gram14_run0Rows.map Grid.ofRows
private theorem box10526_1_gram14_run0_eq : (box10526_1_gram12_right.bind (run row10526Orientation.signs 6 0x613021306032326060434031)) = box10526_1_gram14_run0 := by decide +kernel

private theorem box10526_1_gram14_run : box10526_1_gram12_right.bind (run row10526Orientation.signs 6 0x613021306032326060434031) = box10526_1_gram14_run0 :=
  box10526_1_gram14_run0_eq

private def box10526_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram14_run0 0 0 4 7 (-87007576092189) false).map Grid.toRows)
private def box10526_1_gram14_left : Option (Grid 12) := box10526_1_gram14_leftRows.map Grid.ofRows
private theorem box10526_1_gram14_left_eq : splitChild? row10526Orientation.signs box10526_1_gram14_run0 0 0 4 7 (-87007576092189) false = box10526_1_gram14_left := by decide +kernel

private def box10526_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram14_run0 0 0 4 7 (-87007576092189) true).map Grid.toRows)
private def box10526_1_gram14_right : Option (Grid 12) := box10526_1_gram14_rightRows.map Grid.ofRows
private theorem box10526_1_gram14_right_eq : splitChild? row10526Orientation.signs box10526_1_gram14_run0 0 0 4 7 (-87007576092189) true = box10526_1_gram14_right := by decide +kernel

private def box10526_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram14_left.bind (run row10526Orientation.signs 9 0xb1837263769191a4ba74a974b374b174a174))).map Grid.toRows)
private def box10526_1_gram15_run0 : Option (Grid 12) := box10526_1_gram15_run0Rows.map Grid.ofRows
private theorem box10526_1_gram15_run0_eq : (box10526_1_gram14_left.bind (run row10526Orientation.signs 9 0xb1837263769191a4ba74a974b374b174a174)) = box10526_1_gram15_run0 := by decide +kernel

private theorem box10526_1_gram15_run : box10526_1_gram14_left.bind (run row10526Orientation.signs 9 0xb1837263769191a4ba74a974b374b174a174) = box10526_1_gram15_run0 :=
  box10526_1_gram15_run0_eq

private def box10526_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram15_run0 0 0 3 4 (77079375541373) false).map Grid.toRows)
private def box10526_1_gram15_left : Option (Grid 12) := box10526_1_gram15_leftRows.map Grid.ofRows
private theorem box10526_1_gram15_left_eq : splitChild? row10526Orientation.signs box10526_1_gram15_run0 0 0 3 4 (77079375541373) false = box10526_1_gram15_left := by decide +kernel

private def box10526_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_1_gram15_run0 0 0 3 4 (77079375541373) true).map Grid.toRows)
private def box10526_1_gram15_right : Option (Grid 12) := box10526_1_gram15_rightRows.map Grid.ofRows
private theorem box10526_1_gram15_right_eq : splitChild? row10526Orientation.signs box10526_1_gram15_run0 0 0 3 4 (77079375541373) true = box10526_1_gram15_right := by decide +kernel

private def box10526_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram15_left.bind (run row10526Orientation.signs 17 0xb2a5a263a643b27164707260326076406320a39793a46084a3746473714370434031))).map Grid.toRows)
private def box10526_1_gram16_run0 : Option (Grid 12) := box10526_1_gram16_run0Rows.map Grid.ofRows
private theorem box10526_1_gram16_run0_eq : (box10526_1_gram15_left.bind (run row10526Orientation.signs 17 0xb2a5a263a643b27164707260326076406320a39793a46084a3746473714370434031)) = box10526_1_gram16_run0 := by decide +kernel

private theorem box10526_1_gram16_run : box10526_1_gram15_left.bind (run row10526Orientation.signs 17 0xb2a5a263a643b27164707260326076406320a39793a46084a3746473714370434031) = box10526_1_gram16_run0 :=
  box10526_1_gram16_run0_eq

def box10526_1_gram16 : Tree 12 := .close 17 0xb2a5a263a643b27164707260326076406320a39793a46084a3746473714370434031
private theorem box10526_1_gram16_checked : box10526_1_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box10526_1_gram16_run (by decide +kernel)

private def box10526_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram15_right.bind (run row10526Orientation.signs 11 0x31606320618460846480647081438043704360434031))).map Grid.toRows)
private def box10526_1_gram17_run0 : Option (Grid 12) := box10526_1_gram17_run0Rows.map Grid.ofRows
private theorem box10526_1_gram17_run0_eq : (box10526_1_gram15_right.bind (run row10526Orientation.signs 11 0x31606320618460846480647081438043704360434031)) = box10526_1_gram17_run0 := by decide +kernel

private theorem box10526_1_gram17_run : box10526_1_gram15_right.bind (run row10526Orientation.signs 11 0x31606320618460846480647081438043704360434031) = box10526_1_gram17_run0 :=
  box10526_1_gram17_run0_eq

def box10526_1_gram17 : Tree 12 := .close 11 0x31606320618460846480647081438043704360434031
private theorem box10526_1_gram17_checked : box10526_1_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box10526_1_gram17_run (by decide +kernel)

def box10526_1_gram15 : Tree 12 := .split 9 0xb1837263769191a4ba74a974b374b174a174 3 4 (77079375541373) box10526_1_gram16 box10526_1_gram17
private theorem box10526_1_gram15_checked : box10526_1_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box10526_1_gram15_run box10526_1_gram15_left_eq box10526_1_gram15_right_eq box10526_1_gram16_checked box10526_1_gram17_checked

private def box10526_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram14_right.bind (run row10526Orientation.signs 16 0xb2a5ba74a263a643b243326063204296a2b5ba94a694a974b374607464737043))).map Grid.toRows)
private def box10526_1_gram18_run0 : Option (Grid 12) := box10526_1_gram18_run0Rows.map Grid.ofRows
private theorem box10526_1_gram18_run0_eq : (box10526_1_gram14_right.bind (run row10526Orientation.signs 16 0xb2a5ba74a263a643b243326063204296a2b5ba94a694a974b374607464737043)) = box10526_1_gram18_run0 := by decide +kernel

private theorem box10526_1_gram18_run : box10526_1_gram14_right.bind (run row10526Orientation.signs 16 0xb2a5ba74a263a643b243326063204296a2b5ba94a694a974b374607464737043) = box10526_1_gram18_run0 :=
  box10526_1_gram18_run0_eq

def box10526_1_gram18 : Tree 12 := .close 16 0xb2a5ba74a263a643b243326063204296a2b5ba94a694a974b374607464737043
private theorem box10526_1_gram18_checked : box10526_1_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box10526_1_gram18_run (by decide +kernel)

def box10526_1_gram14 : Tree 12 := .split 6 0x613021306032326060434031 4 7 (-87007576092189) box10526_1_gram15 box10526_1_gram18
private theorem box10526_1_gram14_checked : box10526_1_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box10526_1_gram14_run box10526_1_gram14_left_eq box10526_1_gram14_right_eq box10526_1_gram15_checked box10526_1_gram18_checked

def box10526_1_gram12 : Tree 12 := .split 3 0x9263ba94a974 3 4 (65740532698851) box10526_1_gram13 box10526_1_gram14
private theorem box10526_1_gram12_checked : box10526_1_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box10526_1_gram12_run box10526_1_gram12_left_eq box10526_1_gram12_right_eq box10526_1_gram13_checked box10526_1_gram14_checked

private def box10526_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram11_right.bind (run row10526Orientation.signs 10 0x3076637460747064647360737463764370436471))).map Grid.toRows)
private def box10526_1_gram19_run0 : Option (Grid 12) := box10526_1_gram19_run0Rows.map Grid.ofRows
private theorem box10526_1_gram19_run0_eq : (box10526_1_gram11_right.bind (run row10526Orientation.signs 10 0x3076637460747064647360737463764370436471)) = box10526_1_gram19_run0 := by decide +kernel

private theorem box10526_1_gram19_run : box10526_1_gram11_right.bind (run row10526Orientation.signs 10 0x3076637460747064647360737463764370436471) = box10526_1_gram19_run0 :=
  box10526_1_gram19_run0_eq

def box10526_1_gram19 : Tree 12 := .close 10 0x3076637460747064647360737463764370436471
private theorem box10526_1_gram19_checked : box10526_1_gram19.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box10526_1_gram19_run (by decide +kernel)

def box10526_1_gram11 : Tree 12 := .split 28 0x2130746376914031438061306184608464836032803140314380326060846483a18381438043603240314380326076b960846483b6434031 4 7 (-64411407593368) box10526_1_gram12 box10526_1_gram19
private theorem box10526_1_gram11_checked : box10526_1_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box10526_1_gram11_run box10526_1_gram11_left_eq box10526_1_gram11_right_eq box10526_1_gram12_checked box10526_1_gram19_checked

private def box10526_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_1_gram10_right.bind (run row10526Orientation.signs 31 0x8460643063204310608480436032643140313260613043106184608480436032643140313260613043106184648381436043603240313260431064934031))).map Grid.toRows)
private def box10526_1_gram20_run0 : Option (Grid 12) := box10526_1_gram20_run0Rows.map Grid.ofRows
private theorem box10526_1_gram20_run0_eq : (box10526_1_gram10_right.bind (run row10526Orientation.signs 31 0x8460643063204310608480436032643140313260613043106184608480436032643140313260613043106184648381436043603240313260431064934031)) = box10526_1_gram20_run0 := by decide +kernel

private theorem box10526_1_gram20_run : box10526_1_gram10_right.bind (run row10526Orientation.signs 31 0x8460643063204310608480436032643140313260613043106184608480436032643140313260613043106184648381436043603240313260431064934031) = box10526_1_gram20_run0 :=
  box10526_1_gram20_run0_eq

def box10526_1_gram20 : Tree 12 := .close 31 0x8460643063204310608480436032643140313260613043106184608480436032643140313260613043106184648381436043603240313260431064934031
private theorem box10526_1_gram20_checked : box10526_1_gram20.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box10526_1_gram20_run (by decide +kernel)

def box10526_1_gram10 : Tree 12 := .split 7 0x4310403143804310403143804031 3 4 (88418218383896) box10526_1_gram11 box10526_1_gram20
private theorem box10526_1_gram10_checked : box10526_1_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_1_gram10_run box10526_1_gram10_left_eq box10526_1_gram10_right_eq box10526_1_gram11_checked box10526_1_gram20_checked

def box10526_1_gram0 : Tree 12 := .split 2 0xa0836032 4 7 (-109603744591010) box10526_1_gram1 box10526_1_gram10
private theorem box10526_1_gram0_checked : box10526_1_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_1_start = true :=
  Tree.checkToFrom_split_eq box10526_1_gram0_run box10526_1_gram0_left_eq box10526_1_gram0_right_eq box10526_1_gram1_checked box10526_1_gram10_checked

def box10526_1 : CoherenceTree 12 := .box box10526_1_gram0

theorem box10526_1_checked : box10526_1.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box10526_1_gram0)
    box10526_1_start_eq box10526_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
