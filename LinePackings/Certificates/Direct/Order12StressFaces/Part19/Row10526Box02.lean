module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box10526_2_start : Option (Grid 12) := box10526_2_startRows.map Grid.ofRows
private theorem box10526_2_start_eq : (some (angleStart row10526Pattern row10526Cuts (204526754952379, 204896190859312))) = box10526_2_start := by decide +kernel

private def box10526_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_start.bind (run row10526Orientation.signs 1 0x6032))).map Grid.toRows)
private def box10526_2_gram0_run0 : Option (Grid 12) := box10526_2_gram0_run0Rows.map Grid.ofRows
private theorem box10526_2_gram0_run0_eq : (box10526_2_start.bind (run row10526Orientation.signs 1 0x6032)) = box10526_2_gram0_run0 := by decide +kernel

private theorem box10526_2_gram0_run : box10526_2_start.bind (run row10526Orientation.signs 1 0x6032) = box10526_2_gram0_run0 :=
  box10526_2_gram0_run0_eq

private def box10526_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram0_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box10526_2_gram0_left : Option (Grid 12) := box10526_2_gram0_leftRows.map Grid.ofRows
private theorem box10526_2_gram0_left_eq : splitChild? row10526Orientation.signs box10526_2_gram0_run0 0 0 4 7 (-110324860391599) false = box10526_2_gram0_left := by decide +kernel

private def box10526_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram0_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box10526_2_gram0_right : Option (Grid 12) := box10526_2_gram0_rightRows.map Grid.ofRows
private theorem box10526_2_gram0_right_eq : splitChild? row10526Orientation.signs box10526_2_gram0_run0 0 0 4 7 (-110324860391599) true = box10526_2_gram0_right := by decide +kernel

private def box10526_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram0_left.bind (run row10526Orientation.signs 20 0x43104031438040314310403143804310403143804310403143804310403143804310648740314380))).map Grid.toRows)
private def box10526_2_gram1_run0 : Option (Grid 12) := box10526_2_gram1_run0Rows.map Grid.ofRows
private theorem box10526_2_gram1_run0_eq : (box10526_2_gram0_left.bind (run row10526Orientation.signs 20 0x43104031438040314310403143804310403143804310403143804310403143804310648740314380)) = box10526_2_gram1_run0 := by decide +kernel

private theorem box10526_2_gram1_run : box10526_2_gram0_left.bind (run row10526Orientation.signs 20 0x43104031438040314310403143804310403143804310403143804310403143804310648740314380) = box10526_2_gram1_run0 :=
  box10526_2_gram1_run0_eq

private def box10526_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram1_run0 0 0 3 4 (89281067433161) false).map Grid.toRows)
private def box10526_2_gram1_left : Option (Grid 12) := box10526_2_gram1_leftRows.map Grid.ofRows
private theorem box10526_2_gram1_left_eq : splitChild? row10526Orientation.signs box10526_2_gram1_run0 0 0 3 4 (89281067433161) false = box10526_2_gram1_left := by decide +kernel

private def box10526_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram1_run0 0 0 3 4 (89281067433161) true).map Grid.toRows)
private def box10526_2_gram1_right : Option (Grid 12) := box10526_2_gram1_rightRows.map Grid.ofRows
private theorem box10526_2_gram1_right_eq : splitChild? row10526Orientation.signs box10526_2_gram1_run0 0 0 3 4 (89281067433161) true = box10526_2_gram1_right := by decide +kernel

private def box10526_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram1_left.bind (run row10526Orientation.signs 14 0x2130b37443806032403143803260a04140314380a183814360434031))).map Grid.toRows)
private def box10526_2_gram2_run0 : Option (Grid 12) := box10526_2_gram2_run0Rows.map Grid.ofRows
private theorem box10526_2_gram2_run0_eq : (box10526_2_gram1_left.bind (run row10526Orientation.signs 14 0x2130b37443806032403143803260a04140314380a183814360434031)) = box10526_2_gram2_run0 := by decide +kernel

private theorem box10526_2_gram2_run : box10526_2_gram1_left.bind (run row10526Orientation.signs 14 0x2130b37443806032403143803260a04140314380a183814360434031) = box10526_2_gram2_run0 :=
  box10526_2_gram2_run0_eq

private def box10526_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram2_run0 0 0 4 7 (-144513439496383) false).map Grid.toRows)
private def box10526_2_gram2_left : Option (Grid 12) := box10526_2_gram2_leftRows.map Grid.ofRows
private theorem box10526_2_gram2_left_eq : splitChild? row10526Orientation.signs box10526_2_gram2_run0 0 0 4 7 (-144513439496383) false = box10526_2_gram2_left := by decide +kernel

private def box10526_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram2_run0 0 0 4 7 (-144513439496383) true).map Grid.toRows)
private def box10526_2_gram2_right : Option (Grid 12) := box10526_2_gram2_rightRows.map Grid.ofRows
private theorem box10526_2_gram2_right_eq : splitChild? row10526Orientation.signs box10526_2_gram2_run0 0 0 4 7 (-144513439496383) true = box10526_2_gram2_right := by decide +kernel

private def box10526_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram2_left.bind (run row10526Orientation.signs 3 0xb183b374b174))).map Grid.toRows)
private def box10526_2_gram3_run0 : Option (Grid 12) := box10526_2_gram3_run0Rows.map Grid.ofRows
private theorem box10526_2_gram3_run0_eq : (box10526_2_gram2_left.bind (run row10526Orientation.signs 3 0xb183b374b174)) = box10526_2_gram3_run0 := by decide +kernel

private theorem box10526_2_gram3_run : box10526_2_gram2_left.bind (run row10526Orientation.signs 3 0xb183b374b174) = box10526_2_gram3_run0 :=
  box10526_2_gram3_run0_eq

def box10526_2_gram3 : Tree 12 := .close 3 0xb183b374b174
private theorem box10526_2_gram3_checked : box10526_2_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_2_gram3_run (by decide +kernel)

private def box10526_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram2_right.bind (run row10526Orientation.signs 1 0xa974))).map Grid.toRows)
private def box10526_2_gram4_run0 : Option (Grid 12) := box10526_2_gram4_run0Rows.map Grid.ofRows
private theorem box10526_2_gram4_run0_eq : (box10526_2_gram2_right.bind (run row10526Orientation.signs 1 0xa974)) = box10526_2_gram4_run0 := by decide +kernel

private theorem box10526_2_gram4_run : box10526_2_gram2_right.bind (run row10526Orientation.signs 1 0xa974) = box10526_2_gram4_run0 :=
  box10526_2_gram4_run0_eq

private def box10526_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram4_run0 0 0 3 4 (66536289959070) false).map Grid.toRows)
private def box10526_2_gram4_left : Option (Grid 12) := box10526_2_gram4_leftRows.map Grid.ofRows
private theorem box10526_2_gram4_left_eq : splitChild? row10526Orientation.signs box10526_2_gram4_run0 0 0 3 4 (66536289959070) false = box10526_2_gram4_left := by decide +kernel

private def box10526_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram4_run0 0 0 3 4 (66536289959070) true).map Grid.toRows)
private def box10526_2_gram4_right : Option (Grid 12) := box10526_2_gram4_rightRows.map Grid.ofRows
private theorem box10526_2_gram4_right_eq : splitChild? row10526Orientation.signs box10526_2_gram4_run0 0 0 3 4 (66536289959070) true = box10526_2_gram4_right := by decide +kernel

private def box10526_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram4_left.bind (run row10526Orientation.signs 32 0x643242b0b2403240b420632032a64286a2b5b2a582a3b06282a042a0a260ba40b240a62042104296a2b5b2a5a2639263b643b243b043a043438092603260ba402130429693b490b490a4a6946084b37464839263b043a0438043603243803260421093b46084648340838043))).map Grid.toRows)
private def box10526_2_gram5_run0 : Option (Grid 12) := box10526_2_gram5_run0Rows.map Grid.ofRows
private theorem box10526_2_gram5_run0_eq : (box10526_2_gram4_left.bind (run row10526Orientation.signs 32 0x643242b0b2403240b420632032a64286a2b5b2a582a3b06282a042a0a260ba40b240a62042104296a2b5b2a5a2639263b643b243b043a043438092603260ba402130429693b490b490a4a6946084b37464839263b043a0438043603243803260421093b46084648340838043)) = box10526_2_gram5_run0 := by decide +kernel

private def box10526_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram5_run0.bind (run row10526Orientation.signs 22 0x643242b0b2403240b420632032a64286a2b5b2a582a3b06282a042a0a260ba40b240a62042104296a2b5b2a5))).map Grid.toRows)
private def box10526_2_gram5_run32 : Option (Grid 12) := box10526_2_gram5_run32Rows.map Grid.ofRows
private theorem box10526_2_gram5_run32_eq : (box10526_2_gram5_run0.bind (run row10526Orientation.signs 22 0x643242b0b2403240b420632032a64286a2b5b2a582a3b06282a042a0a260ba40b240a62042104296a2b5b2a5)) = box10526_2_gram5_run32 := by decide +kernel

private theorem box10526_2_gram5_run : box10526_2_gram4_left.bind (run row10526Orientation.signs 54 0x643242b0b2403240b420632032a64286a2b5b2a582a3b06282a042a0a260ba40b240a62042104296a2b5b2a5a2639263b643b243b043a043438092603260ba402130429693b490b490a4a6946084b37464839263b043a0438043603243803260421093b46084648340838043) = box10526_2_gram5_run32 :=
  run_from_eq row10526Orientation.signs 32 22 0x643242b0b2403240b420632032a64286a2b5b2a582a3b06282a042a0a260ba40b240a62042104296a2b5b2a5a2639263b643b243b043a043438092603260ba402130429693b490b490a4a6946084b37464839263b043a0438043603243803260421093b46084648340838043 box10526_2_gram5_run0_eq (box10526_2_gram5_run32_eq)

def box10526_2_gram5 : Tree 12 := .close 54 0x643242b0b2403240b420632032a64286a2b5b2a582a3b06282a042a0a260ba40b240a62042104296a2b5b2a5a2639263b643b243b043a043438092603260ba402130429693b490b490a4a6946084b37464839263b043a0438043603243803260421093b46084648340838043
private theorem box10526_2_gram5_checked : box10526_2_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_2_gram5_run (by decide +kernel)

private def box10526_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram4_right.bind (run row10526Orientation.signs 13 0x421021303260ba40b183b043603232606084b3746483a0434031))).map Grid.toRows)
private def box10526_2_gram6_run0 : Option (Grid 12) := box10526_2_gram6_run0Rows.map Grid.ofRows
private theorem box10526_2_gram6_run0_eq : (box10526_2_gram4_right.bind (run row10526Orientation.signs 13 0x421021303260ba40b183b043603232606084b3746483a0434031)) = box10526_2_gram6_run0 := by decide +kernel

private theorem box10526_2_gram6_run : box10526_2_gram4_right.bind (run row10526Orientation.signs 13 0x421021303260ba40b183b043603232606084b3746483a0434031) = box10526_2_gram6_run0 :=
  box10526_2_gram6_run0_eq

private def box10526_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram6_run0 0 0 4 7 (-127419149943991) false).map Grid.toRows)
private def box10526_2_gram6_left : Option (Grid 12) := box10526_2_gram6_leftRows.map Grid.ofRows
private theorem box10526_2_gram6_left_eq : splitChild? row10526Orientation.signs box10526_2_gram6_run0 0 0 4 7 (-127419149943991) false = box10526_2_gram6_left := by decide +kernel

private def box10526_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram6_run0 0 0 4 7 (-127419149943991) true).map Grid.toRows)
private def box10526_2_gram6_right : Option (Grid 12) := box10526_2_gram6_rightRows.map Grid.ofRows
private theorem box10526_2_gram6_right_eq : splitChild? row10526Orientation.signs box10526_2_gram6_run0 0 0 4 7 (-127419149943991) true = box10526_2_gram6_right := by decide +kernel

private def box10526_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram6_left.bind (run row10526Orientation.signs 20 0x605260b850b465a354a3b073b643b480a3b753b754a7a68775b4ba94a694a974b374b07487437043))).map Grid.toRows)
private def box10526_2_gram7_run0 : Option (Grid 12) := box10526_2_gram7_run0Rows.map Grid.ofRows
private theorem box10526_2_gram7_run0_eq : (box10526_2_gram6_left.bind (run row10526Orientation.signs 20 0x605260b850b465a354a3b073b643b480a3b753b754a7a68775b4ba94a694a974b374b07487437043)) = box10526_2_gram7_run0 := by decide +kernel

private theorem box10526_2_gram7_run : box10526_2_gram6_left.bind (run row10526Orientation.signs 20 0x605260b850b465a354a3b073b643b480a3b753b754a7a68775b4ba94a694a974b374b07487437043) = box10526_2_gram7_run0 :=
  box10526_2_gram7_run0_eq

def box10526_2_gram7 : Tree 12 := .close 20 0x605260b850b465a354a3b073b643b480a3b753b754a7a68775b4ba94a694a974b374b07487437043
private theorem box10526_2_gram7_checked : box10526_2_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box10526_2_gram7_run (by decide +kernel)

private def box10526_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram6_right.bind (run row10526Orientation.signs 32 0x4362643242b03240632032a64296a2b5b2a5a263ba914231b24032409230a3b7a197429691a490a4ba94a143a0439230a3b7b9a7a19793a490a4ba94a694ba74a974b174))).map Grid.toRows)
private def box10526_2_gram8_run0 : Option (Grid 12) := box10526_2_gram8_run0Rows.map Grid.ofRows
private theorem box10526_2_gram8_run0_eq : (box10526_2_gram6_right.bind (run row10526Orientation.signs 32 0x4362643242b03240632032a64296a2b5b2a5a263ba914231b24032409230a3b7a197429691a490a4ba94a143a0439230a3b7b9a7a19793a490a4ba94a694ba74a974b174)) = box10526_2_gram8_run0 := by decide +kernel

private def box10526_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram8_run0.bind (run row10526Orientation.signs 2 0x43626432))).map Grid.toRows)
private def box10526_2_gram8_run32 : Option (Grid 12) := box10526_2_gram8_run32Rows.map Grid.ofRows
private theorem box10526_2_gram8_run32_eq : (box10526_2_gram8_run0.bind (run row10526Orientation.signs 2 0x43626432)) = box10526_2_gram8_run32 := by decide +kernel

private theorem box10526_2_gram8_run : box10526_2_gram6_right.bind (run row10526Orientation.signs 34 0x4362643242b03240632032a64296a2b5b2a5a263ba914231b24032409230a3b7a197429691a490a4ba94a143a0439230a3b7b9a7a19793a490a4ba94a694ba74a974b174) = box10526_2_gram8_run32 :=
  run_from_eq row10526Orientation.signs 32 2 0x4362643242b03240632032a64296a2b5b2a5a263ba914231b24032409230a3b7a197429691a490a4ba94a143a0439230a3b7b9a7a19793a490a4ba94a694ba74a974b174 box10526_2_gram8_run0_eq (box10526_2_gram8_run32_eq)

def box10526_2_gram8 : Tree 12 := .close 34 0x4362643242b03240632032a64296a2b5b2a5a263ba914231b24032409230a3b7a197429691a490a4ba94a143a0439230a3b7b9a7a19793a490a4ba94a694ba74a974b174
private theorem box10526_2_gram8_checked : box10526_2_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box10526_2_gram8_run (by decide +kernel)

def box10526_2_gram6 : Tree 12 := .split 13 0x421021303260ba40b183b043603232606084b3746483a0434031 4 7 (-127419149943991) box10526_2_gram7 box10526_2_gram8
private theorem box10526_2_gram6_checked : box10526_2_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box10526_2_gram6_run box10526_2_gram6_left_eq box10526_2_gram6_right_eq box10526_2_gram7_checked box10526_2_gram8_checked

def box10526_2_gram4 : Tree 12 := .split 1 0xa974 3 4 (66536289959070) box10526_2_gram5 box10526_2_gram6
private theorem box10526_2_gram4_checked : box10526_2_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_2_gram4_run box10526_2_gram4_left_eq box10526_2_gram4_right_eq box10526_2_gram5_checked box10526_2_gram6_checked

def box10526_2_gram2 : Tree 12 := .split 14 0x2130b37443806032403143803260a04140314380a183814360434031 4 7 (-144513439496383) box10526_2_gram3 box10526_2_gram4
private theorem box10526_2_gram2_checked : box10526_2_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_2_gram2_run box10526_2_gram2_left_eq box10526_2_gram2_right_eq box10526_2_gram3_checked box10526_2_gram4_checked

private def box10526_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram1_right.bind (run row10526Orientation.signs 32 0x926192609230613021306320321060b86187219691b471b490b493a46184a974b183b07387438143b04380437043b6917691b97164314031b4807430923061302130431060b891b471b490b470b493a46184a974b17487b3b483b183b073b6438143b04380437043603240313260743043106084b374704390414031))).map Grid.toRows)
private def box10526_2_gram9_run0 : Option (Grid 12) := box10526_2_gram9_run0Rows.map Grid.ofRows
private theorem box10526_2_gram9_run0_eq : (box10526_2_gram1_right.bind (run row10526Orientation.signs 32 0x926192609230613021306320321060b86187219691b471b490b493a46184a974b183b07387438143b04380437043b6917691b97164314031b4807430923061302130431060b891b471b490b470b493a46184a974b17487b3b483b183b073b6438143b04380437043603240313260743043106084b374704390414031)) = box10526_2_gram9_run0 := by decide +kernel

private def box10526_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram9_run0.bind (run row10526Orientation.signs 30 0x926192609230613021306320321060b86187219691b471b490b493a46184a974b183b07387438143b04380437043b6917691b97164314031b4807430))).map Grid.toRows)
private def box10526_2_gram9_run32 : Option (Grid 12) := box10526_2_gram9_run32Rows.map Grid.ofRows
private theorem box10526_2_gram9_run32_eq : (box10526_2_gram9_run0.bind (run row10526Orientation.signs 30 0x926192609230613021306320321060b86187219691b471b490b493a46184a974b183b07387438143b04380437043b6917691b97164314031b4807430)) = box10526_2_gram9_run32 := by decide +kernel

private theorem box10526_2_gram9_run : box10526_2_gram1_right.bind (run row10526Orientation.signs 62 0x926192609230613021306320321060b86187219691b471b490b493a46184a974b183b07387438143b04380437043b6917691b97164314031b4807430923061302130431060b891b471b490b470b493a46184a974b17487b3b483b183b073b6438143b04380437043603240313260743043106084b374704390414031) = box10526_2_gram9_run32 :=
  run_from_eq row10526Orientation.signs 32 30 0x926192609230613021306320321060b86187219691b471b490b493a46184a974b183b07387438143b04380437043b6917691b97164314031b4807430923061302130431060b891b471b490b470b493a46184a974b17487b3b483b183b073b6438143b04380437043603240313260743043106084b374704390414031 box10526_2_gram9_run0_eq (box10526_2_gram9_run32_eq)

def box10526_2_gram9 : Tree 12 := .close 62 0x926192609230613021306320321060b86187219691b471b490b493a46184a974b183b07387438143b04380437043b6917691b97164314031b4807430923061302130431060b891b471b490b470b493a46184a974b17487b3b483b183b073b6438143b04380437043603240313260743043106084b374704390414031
private theorem box10526_2_gram9_checked : box10526_2_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_2_gram9_run (by decide +kernel)

def box10526_2_gram1 : Tree 12 := .split 20 0x43104031438040314310403143804310403143804310403143804310403143804310648740314380 3 4 (89281067433161) box10526_2_gram2 box10526_2_gram9
private theorem box10526_2_gram1_checked : box10526_2_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_2_gram1_run box10526_2_gram1_left_eq box10526_2_gram1_right_eq box10526_2_gram2_checked box10526_2_gram9_checked

private def box10526_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram0_right.bind (run row10526Orientation.signs 8 0x43104031438043104031438040314380))).map Grid.toRows)
private def box10526_2_gram10_run0 : Option (Grid 12) := box10526_2_gram10_run0Rows.map Grid.ofRows
private theorem box10526_2_gram10_run0_eq : (box10526_2_gram0_right.bind (run row10526Orientation.signs 8 0x43104031438043104031438040314380)) = box10526_2_gram10_run0 := by decide +kernel

private theorem box10526_2_gram10_run : box10526_2_gram0_right.bind (run row10526Orientation.signs 8 0x43104031438043104031438040314380) = box10526_2_gram10_run0 :=
  box10526_2_gram10_run0_eq

private def box10526_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram10_run0 0 0 3 4 (89281067433161) false).map Grid.toRows)
private def box10526_2_gram10_left : Option (Grid 12) := box10526_2_gram10_leftRows.map Grid.ofRows
private theorem box10526_2_gram10_left_eq : splitChild? row10526Orientation.signs box10526_2_gram10_run0 0 0 3 4 (89281067433161) false = box10526_2_gram10_left := by decide +kernel

private def box10526_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram10_run0 0 0 3 4 (89281067433161) true).map Grid.toRows)
private def box10526_2_gram10_right : Option (Grid 12) := box10526_2_gram10_rightRows.map Grid.ofRows
private theorem box10526_2_gram10_right_eq : splitChild? row10526Orientation.signs box10526_2_gram10_run0 0 0 3 4 (89281067433161) true = box10526_2_gram10_right := by decide +kernel

private def box10526_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram10_left.bind (run row10526Orientation.signs 32 0x2130b07370636032769180314031438032606130b384618460848143a04360324031438032606084648380436032a04140314380326076b9a183b64381434031))).map Grid.toRows)
private def box10526_2_gram11_run0 : Option (Grid 12) := box10526_2_gram11_run0Rows.map Grid.ofRows
private theorem box10526_2_gram11_run0_eq : (box10526_2_gram10_left.bind (run row10526Orientation.signs 32 0x2130b07370636032769180314031438032606130b384618460848143a04360324031438032606084648380436032a04140314380326076b9a183b64381434031)) = box10526_2_gram11_run0 := by decide +kernel

private theorem box10526_2_gram11_run : box10526_2_gram10_left.bind (run row10526Orientation.signs 32 0x2130b07370636032769180314031438032606130b384618460848143a04360324031438032606084648380436032a04140314380326076b9a183b64381434031) = box10526_2_gram11_run0 :=
  box10526_2_gram11_run0_eq

private def box10526_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram11_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box10526_2_gram11_left : Option (Grid 12) := box10526_2_gram11_leftRows.map Grid.ofRows
private theorem box10526_2_gram11_left_eq : splitChild? row10526Orientation.signs box10526_2_gram11_run0 0 0 4 7 (-63039195157743) false = box10526_2_gram11_left := by decide +kernel

private def box10526_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram11_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box10526_2_gram11_right : Option (Grid 12) := box10526_2_gram11_rightRows.map Grid.ofRows
private theorem box10526_2_gram11_right_eq : splitChild? row10526Orientation.signs box10526_2_gram11_run0 0 0 4 7 (-63039195157743) true = box10526_2_gram11_right := by decide +kernel

private theorem box10526_2_gram12_run : box10526_2_gram11_left.bind (run row10526Orientation.signs 0 0x0) = box10526_2_gram11_left :=
  run_from_zero row10526Orientation.signs 0 box10526_2_gram11_left

private def box10526_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram11_left 0 0 4 7 (-86682027774671) false).map Grid.toRows)
private def box10526_2_gram12_left : Option (Grid 12) := box10526_2_gram12_leftRows.map Grid.ofRows
private theorem box10526_2_gram12_left_eq : splitChild? row10526Orientation.signs box10526_2_gram11_left 0 0 4 7 (-86682027774671) false = box10526_2_gram12_left := by decide +kernel

private def box10526_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram11_left 0 0 4 7 (-86682027774671) true).map Grid.toRows)
private def box10526_2_gram12_right : Option (Grid 12) := box10526_2_gram12_rightRows.map Grid.ofRows
private theorem box10526_2_gram12_right_eq : splitChild? row10526Orientation.signs box10526_2_gram11_left 0 0 4 7 (-86682027774671) true = box10526_2_gram12_right := by decide +kernel

private def box10526_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram12_left.bind (run row10526Orientation.signs 10 0xb9a79376ba749263769193a491a4ba94a974a174))).map Grid.toRows)
private def box10526_2_gram13_run0 : Option (Grid 12) := box10526_2_gram13_run0Rows.map Grid.ofRows
private theorem box10526_2_gram13_run0_eq : (box10526_2_gram12_left.bind (run row10526Orientation.signs 10 0xb9a79376ba749263769193a491a4ba94a974a174)) = box10526_2_gram13_run0 := by decide +kernel

private theorem box10526_2_gram13_run : box10526_2_gram12_left.bind (run row10526Orientation.signs 10 0xb9a79376ba749263769193a491a4ba94a974a174) = box10526_2_gram13_run0 :=
  box10526_2_gram13_run0_eq

private def box10526_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram13_run0 0 0 3 4 (66536289959070) false).map Grid.toRows)
private def box10526_2_gram13_left : Option (Grid 12) := box10526_2_gram13_leftRows.map Grid.ofRows
private theorem box10526_2_gram13_left_eq : splitChild? row10526Orientation.signs box10526_2_gram13_run0 0 0 3 4 (66536289959070) false = box10526_2_gram13_left := by decide +kernel

private def box10526_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram13_run0 0 0 3 4 (66536289959070) true).map Grid.toRows)
private def box10526_2_gram13_right : Option (Grid 12) := box10526_2_gram13_rightRows.map Grid.ofRows
private theorem box10526_2_gram13_right_eq : splitChild? row10526Orientation.signs box10526_2_gram13_run0 0 0 3 4 (66536289959070) true = box10526_2_gram13_right := by decide +kernel

private def box10526_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram13_left.bind (run row10526Orientation.signs 27 0x32a6a376a2b5a6946374a6437643b2436480438064703260421063b8a397429693a4b3846084b374a37440836473b643804370434031))).map Grid.toRows)
private def box10526_2_gram14_run0 : Option (Grid 12) := box10526_2_gram14_run0Rows.map Grid.ofRows
private theorem box10526_2_gram14_run0_eq : (box10526_2_gram13_left.bind (run row10526Orientation.signs 27 0x32a6a376a2b5a6946374a6437643b2436480438064703260421063b8a397429693a4b3846084b374a37440836473b643804370434031)) = box10526_2_gram14_run0 := by decide +kernel

private theorem box10526_2_gram14_run : box10526_2_gram13_left.bind (run row10526Orientation.signs 27 0x32a6a376a2b5a6946374a6437643b2436480438064703260421063b8a397429693a4b3846084b374a37440836473b643804370434031) = box10526_2_gram14_run0 :=
  box10526_2_gram14_run0_eq

def box10526_2_gram14 : Tree 12 := .close 27 0x32a6a376a2b5a6946374a6437643b2436480438064703260421063b8a397429693a4b3846084b374a37440836473b643804370434031
private theorem box10526_2_gram14_checked : box10526_2_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box10526_2_gram14_run (by decide +kernel)

private def box10526_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram13_right.bind (run row10526Orientation.signs 17 0x42102130603276913260613053a8b183b04360323260b3746483a043804360434031))).map Grid.toRows)
private def box10526_2_gram15_run0 : Option (Grid 12) := box10526_2_gram15_run0Rows.map Grid.ofRows
private theorem box10526_2_gram15_run0_eq : (box10526_2_gram13_right.bind (run row10526Orientation.signs 17 0x42102130603276913260613053a8b183b04360323260b3746483a043804360434031)) = box10526_2_gram15_run0 := by decide +kernel

private theorem box10526_2_gram15_run : box10526_2_gram13_right.bind (run row10526Orientation.signs 17 0x42102130603276913260613053a8b183b04360323260b3746483a043804360434031) = box10526_2_gram15_run0 :=
  box10526_2_gram15_run0_eq

private def box10526_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram15_run0 0 0 4 7 (-98503444083135) false).map Grid.toRows)
private def box10526_2_gram15_left : Option (Grid 12) := box10526_2_gram15_leftRows.map Grid.ofRows
private theorem box10526_2_gram15_left_eq : splitChild? row10526Orientation.signs box10526_2_gram15_run0 0 0 4 7 (-98503444083135) false = box10526_2_gram15_left := by decide +kernel

private def box10526_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_2_gram15_run0 0 0 4 7 (-98503444083135) true).map Grid.toRows)
private def box10526_2_gram15_right : Option (Grid 12) := box10526_2_gram15_rightRows.map Grid.ofRows
private theorem box10526_2_gram15_right_eq : splitChild? row10526Orientation.signs box10526_2_gram15_run0 0 0 4 7 (-98503444083135) true = box10526_2_gram15_right := by decide +kernel

private def box10526_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram15_left.bind (run row10526Orientation.signs 32 0x43626342643242b0b240321021b9b9a74286b2a5b0a5ba9482a3a2635062a632423182a03240a3b7b9a74296a2b5ba9465a3b183a043b2919230a3b753b7b9a775b493a491a490a4ba94a694a974b374a374a174))).map Grid.toRows)
private def box10526_2_gram16_run0 : Option (Grid 12) := box10526_2_gram16_run0Rows.map Grid.ofRows
private theorem box10526_2_gram16_run0_eq : (box10526_2_gram15_left.bind (run row10526Orientation.signs 32 0x43626342643242b0b240321021b9b9a74286b2a5b0a5ba9482a3a2635062a632423182a03240a3b7b9a74296a2b5ba9465a3b183a043b2919230a3b753b7b9a775b493a491a490a4ba94a694a974b374a374a174)) = box10526_2_gram16_run0 := by decide +kernel

private def box10526_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram16_run0.bind (run row10526Orientation.signs 10 0x43626342643242b0b240321021b9b9a74286b2a5))).map Grid.toRows)
private def box10526_2_gram16_run32 : Option (Grid 12) := box10526_2_gram16_run32Rows.map Grid.ofRows
private theorem box10526_2_gram16_run32_eq : (box10526_2_gram16_run0.bind (run row10526Orientation.signs 10 0x43626342643242b0b240321021b9b9a74286b2a5)) = box10526_2_gram16_run32 := by decide +kernel

private theorem box10526_2_gram16_run : box10526_2_gram15_left.bind (run row10526Orientation.signs 42 0x43626342643242b0b240321021b9b9a74286b2a5b0a5ba9482a3a2635062a632423182a03240a3b7b9a74296a2b5ba9465a3b183a043b2919230a3b753b7b9a775b493a491a490a4ba94a694a974b374a374a174) = box10526_2_gram16_run32 :=
  run_from_eq row10526Orientation.signs 32 10 0x43626342643242b0b240321021b9b9a74286b2a5b0a5ba9482a3a2635062a632423182a03240a3b7b9a74296a2b5ba9465a3b183a043b2919230a3b753b7b9a775b493a491a490a4ba94a694a974b374a374a174 box10526_2_gram16_run0_eq (box10526_2_gram16_run32_eq)

def box10526_2_gram16 : Tree 12 := .close 42 0x43626342643242b0b240321021b9b9a74286b2a5b0a5ba9482a3a2635062a632423182a03240a3b7b9a74296a2b5ba9465a3b183a043b2919230a3b753b7b9a775b493a491a490a4ba94a694a974b374a374a174
private theorem box10526_2_gram16_checked : box10526_2_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box10526_2_gram16_run (by decide +kernel)

private def box10526_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram15_right.bind (run row10526Orientation.signs 28 0x20a882a6a2b5ba94a694a263b2916480647092603260a8407640b9a7a39793a491a490a4ba94a694ba74a974b174a174a074607471437043))).map Grid.toRows)
private def box10526_2_gram17_run0 : Option (Grid 12) := box10526_2_gram17_run0Rows.map Grid.ofRows
private theorem box10526_2_gram17_run0_eq : (box10526_2_gram15_right.bind (run row10526Orientation.signs 28 0x20a882a6a2b5ba94a694a263b2916480647092603260a8407640b9a7a39793a491a490a4ba94a694ba74a974b174a174a074607471437043)) = box10526_2_gram17_run0 := by decide +kernel

private theorem box10526_2_gram17_run : box10526_2_gram15_right.bind (run row10526Orientation.signs 28 0x20a882a6a2b5ba94a694a263b2916480647092603260a8407640b9a7a39793a491a490a4ba94a694ba74a974b174a174a074607471437043) = box10526_2_gram17_run0 :=
  box10526_2_gram17_run0_eq

def box10526_2_gram17 : Tree 12 := .close 28 0x20a882a6a2b5ba94a694a263b2916480647092603260a8407640b9a7a39793a491a490a4ba94a694ba74a974b174a174a074607471437043
private theorem box10526_2_gram17_checked : box10526_2_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box10526_2_gram17_run (by decide +kernel)

def box10526_2_gram15 : Tree 12 := .split 17 0x42102130603276913260613053a8b183b04360323260b3746483a043804360434031 4 7 (-98503444083135) box10526_2_gram16 box10526_2_gram17
private theorem box10526_2_gram15_checked : box10526_2_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box10526_2_gram15_run box10526_2_gram15_left_eq box10526_2_gram15_right_eq box10526_2_gram16_checked box10526_2_gram17_checked

def box10526_2_gram13 : Tree 12 := .split 10 0xb9a79376ba749263769193a491a4ba94a974a174 3 4 (66536289959070) box10526_2_gram14 box10526_2_gram15
private theorem box10526_2_gram13_checked : box10526_2_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box10526_2_gram13_run box10526_2_gram13_left_eq box10526_2_gram13_right_eq box10526_2_gram14_checked box10526_2_gram15_checked

private def box10526_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram12_right.bind (run row10526Orientation.signs 32 0x312032a6a3762176a2b5a694637461746473726371637643b243769164806470617061747183706360327691617032608740429661746074718370636032769164706170326087406074704370b4ba749263b04393a491a4ba94a974b374a174))).map Grid.toRows)
private def box10526_2_gram18_run0 : Option (Grid 12) := box10526_2_gram18_run0Rows.map Grid.ofRows
private theorem box10526_2_gram18_run0_eq : (box10526_2_gram12_right.bind (run row10526Orientation.signs 32 0x312032a6a3762176a2b5a694637461746473726371637643b243769164806470617061747183706360327691617032608740429661746074718370636032769164706170326087406074704370b4ba749263b04393a491a4ba94a974b374a174)) = box10526_2_gram18_run0 := by decide +kernel

private def box10526_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram18_run0.bind (run row10526Orientation.signs 16 0x312032a6a3762176a2b5a694637461746473726371637643b243769164806470))).map Grid.toRows)
private def box10526_2_gram18_run32 : Option (Grid 12) := box10526_2_gram18_run32Rows.map Grid.ofRows
private theorem box10526_2_gram18_run32_eq : (box10526_2_gram18_run0.bind (run row10526Orientation.signs 16 0x312032a6a3762176a2b5a694637461746473726371637643b243769164806470)) = box10526_2_gram18_run32 := by decide +kernel

private theorem box10526_2_gram18_run : box10526_2_gram12_right.bind (run row10526Orientation.signs 48 0x312032a6a3762176a2b5a694637461746473726371637643b243769164806470617061747183706360327691617032608740429661746074718370636032769164706170326087406074704370b4ba749263b04393a491a4ba94a974b374a174) = box10526_2_gram18_run32 :=
  run_from_eq row10526Orientation.signs 32 16 0x312032a6a3762176a2b5a694637461746473726371637643b243769164806470617061747183706360327691617032608740429661746074718370636032769164706170326087406074704370b4ba749263b04393a491a4ba94a974b374a174 box10526_2_gram18_run0_eq (box10526_2_gram18_run32_eq)

def box10526_2_gram18 : Tree 12 := .close 48 0x312032a6a3762176a2b5a694637461746473726371637643b243769164806470617061747183706360327691617032608740429661746074718370636032769164706170326087406074704370b4ba749263b04393a491a4ba94a974b374a174
private theorem box10526_2_gram18_checked : box10526_2_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box10526_2_gram18_run (by decide +kernel)

def box10526_2_gram12 : Tree 12 := .split 0 0x0 4 7 (-86682027774671) box10526_2_gram13 box10526_2_gram18
private theorem box10526_2_gram12_checked : box10526_2_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box10526_2_gram12_run box10526_2_gram12_left_eq box10526_2_gram12_right_eq box10526_2_gram13_checked box10526_2_gram18_checked

private def box10526_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram11_right.bind (run row10526Orientation.signs 12 0x709690a4a974a07490746074706464736073764370436471))).map Grid.toRows)
private def box10526_2_gram19_run0 : Option (Grid 12) := box10526_2_gram19_run0Rows.map Grid.ofRows
private theorem box10526_2_gram19_run0_eq : (box10526_2_gram11_right.bind (run row10526Orientation.signs 12 0x709690a4a974a07490746074706464736073764370436471)) = box10526_2_gram19_run0 := by decide +kernel

private theorem box10526_2_gram19_run : box10526_2_gram11_right.bind (run row10526Orientation.signs 12 0x709690a4a974a07490746074706464736073764370436471) = box10526_2_gram19_run0 :=
  box10526_2_gram19_run0_eq

def box10526_2_gram19 : Tree 12 := .close 12 0x709690a4a974a07490746074706464736073764370436471
private theorem box10526_2_gram19_checked : box10526_2_gram19.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box10526_2_gram19_run (by decide +kernel)

def box10526_2_gram11 : Tree 12 := .split 32 0x2130b07370636032769180314031438032606130b384618460848143a04360324031438032606084648380436032a04140314380326076b9a183b64381434031 4 7 (-63039195157743) box10526_2_gram12 box10526_2_gram19
private theorem box10526_2_gram11_checked : box10526_2_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box10526_2_gram11_run box10526_2_gram11_left_eq box10526_2_gram11_right_eq box10526_2_gram12_checked box10526_2_gram19_checked

private def box10526_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_2_gram10_right.bind (run row10526Orientation.signs 32 0x60848043603264803260643063204310608480436431403161304310618460436032643140313260613043106184648381436043603240313260431064934031))).map Grid.toRows)
private def box10526_2_gram20_run0 : Option (Grid 12) := box10526_2_gram20_run0Rows.map Grid.ofRows
private theorem box10526_2_gram20_run0_eq : (box10526_2_gram10_right.bind (run row10526Orientation.signs 32 0x60848043603264803260643063204310608480436431403161304310618460436032643140313260613043106184648381436043603240313260431064934031)) = box10526_2_gram20_run0 := by decide +kernel

private theorem box10526_2_gram20_run : box10526_2_gram10_right.bind (run row10526Orientation.signs 32 0x60848043603264803260643063204310608480436431403161304310618460436032643140313260613043106184648381436043603240313260431064934031) = box10526_2_gram20_run0 :=
  box10526_2_gram20_run0_eq

def box10526_2_gram20 : Tree 12 := .close 32 0x60848043603264803260643063204310608480436431403161304310618460436032643140313260613043106184648381436043603240313260431064934031
private theorem box10526_2_gram20_checked : box10526_2_gram20.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box10526_2_gram20_run (by decide +kernel)

def box10526_2_gram10 : Tree 12 := .split 8 0x43104031438043104031438040314380 3 4 (89281067433161) box10526_2_gram11 box10526_2_gram20
private theorem box10526_2_gram10_checked : box10526_2_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_2_gram10_run box10526_2_gram10_left_eq box10526_2_gram10_right_eq box10526_2_gram11_checked box10526_2_gram20_checked

def box10526_2_gram0 : Tree 12 := .split 1 0x6032 4 7 (-110324860391599) box10526_2_gram1 box10526_2_gram10
private theorem box10526_2_gram0_checked : box10526_2_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_2_start = true :=
  Tree.checkToFrom_split_eq box10526_2_gram0_run box10526_2_gram0_left_eq box10526_2_gram0_right_eq box10526_2_gram1_checked box10526_2_gram10_checked

def box10526_2 : CoherenceTree 12 := .box box10526_2_gram0

theorem box10526_2_checked : box10526_2.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box10526_2_gram0)
    box10526_2_start_eq box10526_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
