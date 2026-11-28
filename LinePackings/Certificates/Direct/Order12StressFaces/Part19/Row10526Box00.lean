module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box10526_0_start : Option (Grid 12) := box10526_0_startRows.map Grid.ofRows
private theorem box10526_0_start_eq : (some (angleStart row10526Pattern row10526Cuts (203787883138514, 204157319045446))) = box10526_0_start := by decide +kernel

private def box10526_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_start.bind (run row10526Orientation.signs 2 0x60323260))).map Grid.toRows)
private def box10526_0_gram0_run0 : Option (Grid 12) := box10526_0_gram0_run0Rows.map Grid.ofRows
private theorem box10526_0_gram0_run0_eq : (box10526_0_start.bind (run row10526Orientation.signs 2 0x60323260)) = box10526_0_gram0_run0 := by decide +kernel

private theorem box10526_0_gram0_run : box10526_0_start.bind (run row10526Orientation.signs 2 0x60323260) = box10526_0_gram0_run0 :=
  box10526_0_gram0_run0_eq

private def box10526_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram0_run0 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box10526_0_gram0_left : Option (Grid 12) := box10526_0_gram0_leftRows.map Grid.ofRows
private theorem box10526_0_gram0_left_eq : splitChild? row10526Orientation.signs box10526_0_gram0_run0 0 0 4 7 (-108883598559678) false = box10526_0_gram0_left := by decide +kernel

private def box10526_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram0_run0 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box10526_0_gram0_right : Option (Grid 12) := box10526_0_gram0_rightRows.map Grid.ofRows
private theorem box10526_0_gram0_right_eq : splitChild? row10526Orientation.signs box10526_0_gram0_run0 0 0 4 7 (-108883598559678) true = box10526_0_gram0_right := by decide +kernel

private def box10526_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram0_left.bind (run row10526Orientation.signs 27 0x43104031438043104031431040314380403143804310403143804310403143804310403143804310b0734031438043106487b3744031))).map Grid.toRows)
private def box10526_0_gram1_run0 : Option (Grid 12) := box10526_0_gram1_run0Rows.map Grid.ofRows
private theorem box10526_0_gram1_run0_eq : (box10526_0_gram0_left.bind (run row10526Orientation.signs 27 0x43104031438043104031431040314380403143804310403143804310403143804310403143804310b0734031438043106487b3744031)) = box10526_0_gram1_run0 := by decide +kernel

private theorem box10526_0_gram1_run : box10526_0_gram0_left.bind (run row10526Orientation.signs 27 0x43104031438043104031431040314380403143804310403143804310403143804310403143804310b0734031438043106487b3744031) = box10526_0_gram1_run0 :=
  box10526_0_gram1_run0_eq

private def box10526_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram1_run0 0 0 3 4 (87560090829175) false).map Grid.toRows)
private def box10526_0_gram1_left : Option (Grid 12) := box10526_0_gram1_leftRows.map Grid.ofRows
private theorem box10526_0_gram1_left_eq : splitChild? row10526Orientation.signs box10526_0_gram1_run0 0 0 3 4 (87560090829175) false = box10526_0_gram1_left := by decide +kernel

private def box10526_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram1_run0 0 0 3 4 (87560090829175) true).map Grid.toRows)
private def box10526_0_gram1_right : Option (Grid 12) := box10526_0_gram1_rightRows.map Grid.ofRows
private theorem box10526_0_gram1_right_eq : splitChild? row10526Orientation.signs box10526_0_gram1_run0 0 0 3 4 (87560090829175) true = box10526_0_gram1_right := by decide +kernel

private def box10526_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram1_left.bind (run row10526Orientation.signs 18 0x6032438032602130b37492636032a04140314380326093b4769460846483a18381434031))).map Grid.toRows)
private def box10526_0_gram2_run0 : Option (Grid 12) := box10526_0_gram2_run0Rows.map Grid.ofRows
private theorem box10526_0_gram2_run0_eq : (box10526_0_gram1_left.bind (run row10526Orientation.signs 18 0x6032438032602130b37492636032a04140314380326093b4769460846483a18381434031)) = box10526_0_gram2_run0 := by decide +kernel

private theorem box10526_0_gram2_run : box10526_0_gram1_left.bind (run row10526Orientation.signs 18 0x6032438032602130b37492636032a04140314380326093b4769460846483a18381434031) = box10526_0_gram2_run0 :=
  box10526_0_gram2_run0_eq

private def box10526_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram2_run0 0 0 4 7 (-146329615806263) false).map Grid.toRows)
private def box10526_0_gram2_left : Option (Grid 12) := box10526_0_gram2_leftRows.map Grid.ofRows
private theorem box10526_0_gram2_left_eq : splitChild? row10526Orientation.signs box10526_0_gram2_run0 0 0 4 7 (-146329615806263) false = box10526_0_gram2_left := by decide +kernel

private def box10526_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram2_run0 0 0 4 7 (-146329615806263) true).map Grid.toRows)
private def box10526_0_gram2_right : Option (Grid 12) := box10526_0_gram2_rightRows.map Grid.ofRows
private theorem box10526_0_gram2_right_eq : splitChild? row10526Orientation.signs box10526_0_gram2_run0 0 0 4 7 (-146329615806263) true = box10526_0_gram2_right := by decide +kernel

private def box10526_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram2_left.bind (run row10526Orientation.signs 3 0xb183b374b174))).map Grid.toRows)
private def box10526_0_gram3_run0 : Option (Grid 12) := box10526_0_gram3_run0Rows.map Grid.ofRows
private theorem box10526_0_gram3_run0_eq : (box10526_0_gram2_left.bind (run row10526Orientation.signs 3 0xb183b374b174)) = box10526_0_gram3_run0 := by decide +kernel

private theorem box10526_0_gram3_run : box10526_0_gram2_left.bind (run row10526Orientation.signs 3 0xb183b374b174) = box10526_0_gram3_run0 :=
  box10526_0_gram3_run0_eq

def box10526_0_gram3 : Tree 12 := .close 3 0xb183b374b174
private theorem box10526_0_gram3_checked : box10526_0_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_0_gram3_run (by decide +kernel)

private def box10526_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram2_right.bind (run row10526Orientation.signs 1 0xa974))).map Grid.toRows)
private def box10526_0_gram4_run0 : Option (Grid 12) := box10526_0_gram4_run0Rows.map Grid.ofRows
private theorem box10526_0_gram4_run0_eq : (box10526_0_gram2_right.bind (run row10526Orientation.signs 1 0xa974)) = box10526_0_gram4_run0 := by decide +kernel

private theorem box10526_0_gram4_run : box10526_0_gram2_right.bind (run row10526Orientation.signs 1 0xa974) = box10526_0_gram4_run0 :=
  box10526_0_gram4_run0_eq

private def box10526_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram4_run0 0 0 3 4 (64946820875052) false).map Grid.toRows)
private def box10526_0_gram4_left : Option (Grid 12) := box10526_0_gram4_leftRows.map Grid.ofRows
private theorem box10526_0_gram4_left_eq : splitChild? row10526Orientation.signs box10526_0_gram4_run0 0 0 3 4 (64946820875052) false = box10526_0_gram4_left := by decide +kernel

private def box10526_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram4_run0 0 0 3 4 (64946820875052) true).map Grid.toRows)
private def box10526_0_gram4_right : Option (Grid 12) := box10526_0_gram4_rightRows.map Grid.ofRows
private theorem box10526_0_gram4_right_eq : splitChild? row10526Orientation.signs box10526_0_gram4_run0 0 0 3 4 (64946820875052) true = box10526_0_gram4_right := by decide +kernel

private def box10526_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram4_left.bind (run row10526Orientation.signs 32 0x72b1726121b0b180b2a561846483b183a2637263b043b062769143803260ba40b2406130a6204296a2b5b2a591a46483a2639263ba43b643a643b243a1438143b043a043804360324380926032604210a197429693b490b490a4a6946184608464834083b043a04380434031))).map Grid.toRows)
private def box10526_0_gram5_run0 : Option (Grid 12) := box10526_0_gram5_run0Rows.map Grid.ofRows
private theorem box10526_0_gram5_run0_eq : (box10526_0_gram4_left.bind (run row10526Orientation.signs 32 0x72b1726121b0b180b2a561846483b183a2637263b043b062769143803260ba40b2406130a6204296a2b5b2a591a46483a2639263ba43b643a643b243a1438143b043a043804360324380926032604210a197429693b490b490a4a6946184608464834083b043a04380434031)) = box10526_0_gram5_run0 := by decide +kernel

private def box10526_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram5_run0.bind (run row10526Orientation.signs 22 0x72b1726121b0b180b2a561846483b183a2637263b043b062769143803260ba40b2406130a6204296a2b5b2a5))).map Grid.toRows)
private def box10526_0_gram5_run32 : Option (Grid 12) := box10526_0_gram5_run32Rows.map Grid.ofRows
private theorem box10526_0_gram5_run32_eq : (box10526_0_gram5_run0.bind (run row10526Orientation.signs 22 0x72b1726121b0b180b2a561846483b183a2637263b043b062769143803260ba40b2406130a6204296a2b5b2a5)) = box10526_0_gram5_run32 := by decide +kernel

private theorem box10526_0_gram5_run : box10526_0_gram4_left.bind (run row10526Orientation.signs 54 0x72b1726121b0b180b2a561846483b183a2637263b043b062769143803260ba40b2406130a6204296a2b5b2a591a46483a2639263ba43b643a643b243a1438143b043a043804360324380926032604210a197429693b490b490a4a6946184608464834083b043a04380434031) = box10526_0_gram5_run32 :=
  run_from_eq row10526Orientation.signs 32 22 0x72b1726121b0b180b2a561846483b183a2637263b043b062769143803260ba40b2406130a6204296a2b5b2a591a46483a2639263ba43b643a643b243a1438143b043a043804360324380926032604210a197429693b490b490a4a6946184608464834083b043a04380434031 box10526_0_gram5_run0_eq (box10526_0_gram5_run32_eq)

def box10526_0_gram5 : Tree 12 := .close 54 0x72b1726121b0b180b2a561846483b183a2637263b043b062769143803260ba40b2406130a6204296a2b5b2a591a46483a2639263ba43b643a643b243a1438143b043a043804360324380926032604210a197429693b490b490a4a6946184608464834083b043a04380434031
private theorem box10526_0_gram5_checked : box10526_0_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_0_gram5_run (by decide +kernel)

private def box10526_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram4_right.bind (run row10526Orientation.signs 21 0x423132604210603276913260ba406130213091a4b183b0436032326061846084b3746483a143a0434031))).map Grid.toRows)
private def box10526_0_gram6_run0 : Option (Grid 12) := box10526_0_gram6_run0Rows.map Grid.ofRows
private theorem box10526_0_gram6_run0_eq : (box10526_0_gram4_right.bind (run row10526Orientation.signs 21 0x423132604210603276913260ba406130213091a4b183b0436032326061846084b3746483a143a0434031)) = box10526_0_gram6_run0 := by decide +kernel

private theorem box10526_0_gram6_run : box10526_0_gram4_right.bind (run row10526Orientation.signs 21 0x423132604210603276913260ba406130213091a4b183b0436032326061846084b3746483a143a0434031) = box10526_0_gram6_run0 :=
  box10526_0_gram6_run0_eq

private def box10526_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram6_run0 0 0 4 7 (-127606607182971) false).map Grid.toRows)
private def box10526_0_gram6_left : Option (Grid 12) := box10526_0_gram6_leftRows.map Grid.ofRows
private theorem box10526_0_gram6_left_eq : splitChild? row10526Orientation.signs box10526_0_gram6_run0 0 0 4 7 (-127606607182971) false = box10526_0_gram6_left := by decide +kernel

private def box10526_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram6_run0 0 0 4 7 (-127606607182971) true).map Grid.toRows)
private def box10526_0_gram6_right : Option (Grid 12) := box10526_0_gram6_rightRows.map Grid.ofRows
private theorem box10526_0_gram6_right_eq : splitChild? row10526Orientation.signs box10526_0_gram6_run0 0 0 4 7 (-127606607182971) true = box10526_0_gram6_right := by decide +kernel

private def box10526_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram6_left.bind (run row10526Orientation.signs 32 0x7261724142b021b0b480b240618742962176b2a571b487b3b183b073a26372636143ba917691b97164b0b480b64092307230a3b7a397a197a687618793a491a490a4ba94a694a974b374b174a174b07487437043))).map Grid.toRows)
private def box10526_0_gram7_run0 : Option (Grid 12) := box10526_0_gram7_run0Rows.map Grid.ofRows
private theorem box10526_0_gram7_run0_eq : (box10526_0_gram6_left.bind (run row10526Orientation.signs 32 0x7261724142b021b0b480b240618742962176b2a571b487b3b183b073a26372636143ba917691b97164b0b480b64092307230a3b7a397a197a687618793a491a490a4ba94a694a974b374b174a174b07487437043)) = box10526_0_gram7_run0 := by decide +kernel

private def box10526_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram7_run0.bind (run row10526Orientation.signs 10 0x7261724142b021b0b480b240618742962176b2a5))).map Grid.toRows)
private def box10526_0_gram7_run32 : Option (Grid 12) := box10526_0_gram7_run32Rows.map Grid.ofRows
private theorem box10526_0_gram7_run32_eq : (box10526_0_gram7_run0.bind (run row10526Orientation.signs 10 0x7261724142b021b0b480b240618742962176b2a5)) = box10526_0_gram7_run32 := by decide +kernel

private theorem box10526_0_gram7_run : box10526_0_gram6_left.bind (run row10526Orientation.signs 42 0x7261724142b021b0b480b240618742962176b2a571b487b3b183b073a26372636143ba917691b97164b0b480b64092307230a3b7a397a197a687618793a491a490a4ba94a694a974b374b174a174b07487437043) = box10526_0_gram7_run32 :=
  run_from_eq row10526Orientation.signs 32 10 0x7261724142b021b0b480b240618742962176b2a571b487b3b183b073a26372636143ba917691b97164b0b480b64092307230a3b7a397a197a687618793a491a490a4ba94a694a974b374b174a174b07487437043 box10526_0_gram7_run0_eq (box10526_0_gram7_run32_eq)

def box10526_0_gram7 : Tree 12 := .close 42 0x7261724142b021b0b480b240618742962176b2a571b487b3b183b073a26372636143ba917691b97164b0b480b64092307230a3b7a397a197a687618793a491a490a4ba94a694a974b374b174a174b07487437043
private theorem box10526_0_gram7_checked : box10526_0_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box10526_0_gram7_run (by decide +kernel)

private def box10526_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram6_right.bind (run row10526Orientation.signs 31 0x42868276726472634263874382434362643272b1769142b0b24032404296b2a591a4ba9482a3a26372639230a3b7b9a793a490a4ba94a694ba74a974b174))).map Grid.toRows)
private def box10526_0_gram8_run0 : Option (Grid 12) := box10526_0_gram8_run0Rows.map Grid.ofRows
private theorem box10526_0_gram8_run0_eq : (box10526_0_gram6_right.bind (run row10526Orientation.signs 31 0x42868276726472634263874382434362643272b1769142b0b24032404296b2a591a4ba9482a3a26372639230a3b7b9a793a490a4ba94a694ba74a974b174)) = box10526_0_gram8_run0 := by decide +kernel

private theorem box10526_0_gram8_run : box10526_0_gram6_right.bind (run row10526Orientation.signs 31 0x42868276726472634263874382434362643272b1769142b0b24032404296b2a591a4ba9482a3a26372639230a3b7b9a793a490a4ba94a694ba74a974b174) = box10526_0_gram8_run0 :=
  box10526_0_gram8_run0_eq

def box10526_0_gram8 : Tree 12 := .close 31 0x42868276726472634263874382434362643272b1769142b0b24032404296b2a591a4ba9482a3a26372639230a3b7b9a793a490a4ba94a694ba74a974b174
private theorem box10526_0_gram8_checked : box10526_0_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box10526_0_gram8_run (by decide +kernel)

def box10526_0_gram6 : Tree 12 := .split 21 0x423132604210603276913260ba406130213091a4b183b0436032326061846084b3746483a143a0434031 4 7 (-127606607182971) box10526_0_gram7 box10526_0_gram8
private theorem box10526_0_gram6_checked : box10526_0_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box10526_0_gram6_run box10526_0_gram6_left_eq box10526_0_gram6_right_eq box10526_0_gram7_checked box10526_0_gram8_checked

def box10526_0_gram4 : Tree 12 := .split 1 0xa974 3 4 (64946820875052) box10526_0_gram5 box10526_0_gram6
private theorem box10526_0_gram4_checked : box10526_0_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_0_gram4_run box10526_0_gram4_left_eq box10526_0_gram4_right_eq box10526_0_gram5_checked box10526_0_gram6_checked

def box10526_0_gram2 : Tree 12 := .split 18 0x6032438032602130b37492636032a04140314380326093b4769460846483a18381434031 4 7 (-146329615806263) box10526_0_gram3 box10526_0_gram4
private theorem box10526_0_gram2_checked : box10526_0_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_0_gram2_run box10526_0_gram2_left_eq box10526_0_gram2_right_eq box10526_0_gram3_checked box10526_0_gram4_checked

private def box10526_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram1_right.bind (run row10526Orientation.signs 32 0x9271926172619260726072306130213063203210217691b471b490b470b490a461846084a974b18372638143b043804370436032769164314031b4803260743072306130213043106184b0738143b04380437043604360326431403132606130431061846084b37481434031))).map Grid.toRows)
private def box10526_0_gram9_run0 : Option (Grid 12) := box10526_0_gram9_run0Rows.map Grid.ofRows
private theorem box10526_0_gram9_run0_eq : (box10526_0_gram1_right.bind (run row10526Orientation.signs 32 0x9271926172619260726072306130213063203210217691b471b490b470b490a461846084a974b18372638143b043804370436032769164314031b4803260743072306130213043106184b0738143b04380437043604360326431403132606130431061846084b37481434031)) = box10526_0_gram9_run0 := by decide +kernel

private def box10526_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram9_run0.bind (run row10526Orientation.signs 22 0x9271926172619260726072306130213063203210217691b471b490b470b490a461846084a974b18372638143))).map Grid.toRows)
private def box10526_0_gram9_run32 : Option (Grid 12) := box10526_0_gram9_run32Rows.map Grid.ofRows
private theorem box10526_0_gram9_run32_eq : (box10526_0_gram9_run0.bind (run row10526Orientation.signs 22 0x9271926172619260726072306130213063203210217691b471b490b470b490a461846084a974b18372638143)) = box10526_0_gram9_run32 := by decide +kernel

private theorem box10526_0_gram9_run : box10526_0_gram1_right.bind (run row10526Orientation.signs 54 0x9271926172619260726072306130213063203210217691b471b490b470b490a461846084a974b18372638143b043804370436032769164314031b4803260743072306130213043106184b0738143b04380437043604360326431403132606130431061846084b37481434031) = box10526_0_gram9_run32 :=
  run_from_eq row10526Orientation.signs 32 22 0x9271926172619260726072306130213063203210217691b471b490b470b490a461846084a974b18372638143b043804370436032769164314031b4803260743072306130213043106184b0738143b04380437043604360326431403132606130431061846084b37481434031 box10526_0_gram9_run0_eq (box10526_0_gram9_run32_eq)

def box10526_0_gram9 : Tree 12 := .close 54 0x9271926172619260726072306130213063203210217691b471b490b470b490a461846084a974b18372638143b043804370436032769164314031b4803260743072306130213043106184b0738143b04380437043604360326431403132606130431061846084b37481434031
private theorem box10526_0_gram9_checked : box10526_0_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_0_gram9_run (by decide +kernel)

def box10526_0_gram1 : Tree 12 := .split 27 0x43104031438043104031431040314380403143804310403143804310403143804310403143804310b0734031438043106487b3744031 3 4 (87560090829175) box10526_0_gram2 box10526_0_gram9
private theorem box10526_0_gram1_checked : box10526_0_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_0_gram1_run box10526_0_gram1_left_eq box10526_0_gram1_right_eq box10526_0_gram2_checked box10526_0_gram9_checked

private def box10526_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram0_right.bind (run row10526Orientation.signs 10 0x4310403143804310403143104031438040314380))).map Grid.toRows)
private def box10526_0_gram10_run0 : Option (Grid 12) := box10526_0_gram10_run0Rows.map Grid.ofRows
private theorem box10526_0_gram10_run0_eq : (box10526_0_gram0_right.bind (run row10526Orientation.signs 10 0x4310403143804310403143104031438040314380)) = box10526_0_gram10_run0 := by decide +kernel

private theorem box10526_0_gram10_run : box10526_0_gram0_right.bind (run row10526Orientation.signs 10 0x4310403143804310403143104031438040314380) = box10526_0_gram10_run0 :=
  box10526_0_gram10_run0_eq

private def box10526_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram10_run0 0 0 3 4 (87560090829175) false).map Grid.toRows)
private def box10526_0_gram10_left : Option (Grid 12) := box10526_0_gram10_leftRows.map Grid.ofRows
private theorem box10526_0_gram10_left_eq : splitChild? row10526Orientation.signs box10526_0_gram10_run0 0 0 3 4 (87560090829175) false = box10526_0_gram10_left := by decide +kernel

private def box10526_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram10_run0 0 0 3 4 (87560090829175) true).map Grid.toRows)
private def box10526_0_gram10_right : Option (Grid 12) := box10526_0_gram10_rightRows.map Grid.ofRows
private theorem box10526_0_gram10_right_eq : splitChild? row10526Orientation.signs box10526_0_gram10_run0 0 0 3 4 (87560090829175) true = box10526_0_gram10_right := by decide +kernel

private def box10526_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram10_left.bind (run row10526Orientation.signs 17 0x7463769161306032a04140314380326076b9b384618460846483a183b64381434031))).map Grid.toRows)
private def box10526_0_gram11_run0 : Option (Grid 12) := box10526_0_gram11_run0Rows.map Grid.ofRows
private theorem box10526_0_gram11_run0_eq : (box10526_0_gram10_left.bind (run row10526Orientation.signs 17 0x7463769161306032a04140314380326076b9b384618460846483a183b64381434031)) = box10526_0_gram11_run0 := by decide +kernel

private theorem box10526_0_gram11_run : box10526_0_gram10_left.bind (run row10526Orientation.signs 17 0x7463769161306032a04140314380326076b9b384618460846483a183b64381434031) = box10526_0_gram11_run0 :=
  box10526_0_gram11_run0_eq

private def box10526_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram11_run0 0 0 4 7 (-66403565666949) false).map Grid.toRows)
private def box10526_0_gram11_left : Option (Grid 12) := box10526_0_gram11_leftRows.map Grid.ofRows
private theorem box10526_0_gram11_left_eq : splitChild? row10526Orientation.signs box10526_0_gram11_run0 0 0 4 7 (-66403565666949) false = box10526_0_gram11_left := by decide +kernel

private def box10526_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram11_run0 0 0 4 7 (-66403565666949) true).map Grid.toRows)
private def box10526_0_gram11_right : Option (Grid 12) := box10526_0_gram11_rightRows.map Grid.ofRows
private theorem box10526_0_gram11_right_eq : splitChild? row10526Orientation.signs box10526_0_gram11_run0 0 0 4 7 (-66403565666949) true = box10526_0_gram11_right := by decide +kernel

private def box10526_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram11_left.bind (run row10526Orientation.signs 4 0x926393a4ba94a974))).map Grid.toRows)
private def box10526_0_gram12_run0 : Option (Grid 12) := box10526_0_gram12_run0Rows.map Grid.ofRows
private theorem box10526_0_gram12_run0_eq : (box10526_0_gram11_left.bind (run row10526Orientation.signs 4 0x926393a4ba94a974)) = box10526_0_gram12_run0 := by decide +kernel

private theorem box10526_0_gram12_run : box10526_0_gram11_left.bind (run row10526Orientation.signs 4 0x926393a4ba94a974) = box10526_0_gram12_run0 :=
  box10526_0_gram12_run0_eq

private def box10526_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram12_run0 0 0 3 4 (64946820875052) false).map Grid.toRows)
private def box10526_0_gram12_left : Option (Grid 12) := box10526_0_gram12_leftRows.map Grid.ofRows
private theorem box10526_0_gram12_left_eq : splitChild? row10526Orientation.signs box10526_0_gram12_run0 0 0 3 4 (64946820875052) false = box10526_0_gram12_left := by decide +kernel

private def box10526_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram12_run0 0 0 3 4 (64946820875052) true).map Grid.toRows)
private def box10526_0_gram12_right : Option (Grid 12) := box10526_0_gram12_rightRows.map Grid.ofRows
private theorem box10526_0_gram12_right_eq : splitChild? row10526Orientation.signs box10526_0_gram12_run0 0 0 3 4 (64946820875052) true = box10526_0_gram12_right := by decide +kernel

private def box10526_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram12_left.bind (run row10526Orientation.signs 21 0xb2a5ba747463a263ba43a6437643b243648043806470326063b84296b3846084b37440836473b6437043))).map Grid.toRows)
private def box10526_0_gram13_run0 : Option (Grid 12) := box10526_0_gram13_run0Rows.map Grid.ofRows
private theorem box10526_0_gram13_run0_eq : (box10526_0_gram12_left.bind (run row10526Orientation.signs 21 0xb2a5ba747463a263ba43a6437643b243648043806470326063b84296b3846084b37440836473b6437043)) = box10526_0_gram13_run0 := by decide +kernel

private theorem box10526_0_gram13_run : box10526_0_gram12_left.bind (run row10526Orientation.signs 21 0xb2a5ba747463a263ba43a6437643b243648043806470326063b84296b3846084b37440836473b6437043) = box10526_0_gram13_run0 :=
  box10526_0_gram13_run0_eq

def box10526_0_gram13 : Tree 12 := .close 21 0xb2a5ba747463a263ba43a6437643b243648043806470326063b84296b3846084b37440836473b6437043
private theorem box10526_0_gram13_checked : box10526_0_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box10526_0_gram13_run (by decide +kernel)

private def box10526_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram12_right.bind (run row10526Orientation.signs 15 0x21306130603276913260613060323260618460846483b073a04370434031))).map Grid.toRows)
private def box10526_0_gram14_run0 : Option (Grid 12) := box10526_0_gram14_run0Rows.map Grid.ofRows
private theorem box10526_0_gram14_run0_eq : (box10526_0_gram12_right.bind (run row10526Orientation.signs 15 0x21306130603276913260613060323260618460846483b073a04370434031)) = box10526_0_gram14_run0 := by decide +kernel

private theorem box10526_0_gram14_run : box10526_0_gram12_right.bind (run row10526Orientation.signs 15 0x21306130603276913260613060323260618460846483b073a04370434031) = box10526_0_gram14_run0 :=
  box10526_0_gram14_run0_eq

private def box10526_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram14_run0 0 0 4 7 (-87643582113314) false).map Grid.toRows)
private def box10526_0_gram14_left : Option (Grid 12) := box10526_0_gram14_leftRows.map Grid.ofRows
private theorem box10526_0_gram14_left_eq : splitChild? row10526Orientation.signs box10526_0_gram14_run0 0 0 4 7 (-87643582113314) false = box10526_0_gram14_left := by decide +kernel

private def box10526_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_0_gram14_run0 0 0 4 7 (-87643582113314) true).map Grid.toRows)
private def box10526_0_gram14_right : Option (Grid 12) := box10526_0_gram14_rightRows.map Grid.ofRows
private theorem box10526_0_gram14_right_eq : splitChild? row10526Orientation.signs box10526_0_gram14_run0 0 0 4 7 (-87643582113314) true = box10526_0_gram14_right := by decide +kernel

private def box10526_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram14_left.bind (run row10526Orientation.signs 32 0x7642763272b142b07260b24021304210321021b9b2a5a26372637043b062b691b29192603260b2a5ba94a69461846084b18364737063b04376916471b9a791a490a4ba74a974b374b174a1747143))).map Grid.toRows)
private def box10526_0_gram15_run0 : Option (Grid 12) := box10526_0_gram15_run0Rows.map Grid.ofRows
private theorem box10526_0_gram15_run0_eq : (box10526_0_gram14_left.bind (run row10526Orientation.signs 32 0x7642763272b142b07260b24021304210321021b9b2a5a26372637043b062b691b29192603260b2a5ba94a69461846084b18364737063b04376916471b9a791a490a4ba74a974b374b174a1747143)) = box10526_0_gram15_run0 := by decide +kernel

private def box10526_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram15_run0.bind (run row10526Orientation.signs 7 0x7642763272b142b07260b2402130))).map Grid.toRows)
private def box10526_0_gram15_run32 : Option (Grid 12) := box10526_0_gram15_run32Rows.map Grid.ofRows
private theorem box10526_0_gram15_run32_eq : (box10526_0_gram15_run0.bind (run row10526Orientation.signs 7 0x7642763272b142b07260b2402130)) = box10526_0_gram15_run32 := by decide +kernel

private theorem box10526_0_gram15_run : box10526_0_gram14_left.bind (run row10526Orientation.signs 39 0x7642763272b142b07260b24021304210321021b9b2a5a26372637043b062b691b29192603260b2a5ba94a69461846084b18364737063b04376916471b9a791a490a4ba74a974b374b174a1747143) = box10526_0_gram15_run32 :=
  run_from_eq row10526Orientation.signs 32 7 0x7642763272b142b07260b24021304210321021b9b2a5a26372637043b062b691b29192603260b2a5ba94a69461846084b18364737063b04376916471b9a791a490a4ba74a974b374b174a1747143 box10526_0_gram15_run0_eq (box10526_0_gram15_run32_eq)

def box10526_0_gram15 : Tree 12 := .close 39 0x7642763272b142b07260b24021304210321021b9b2a5a26372637043b062b691b29192603260b2a5ba94a69461846084b18364737063b04376916471b9a791a490a4ba74a974b374b174a1747143
private theorem box10526_0_gram15_checked : box10526_0_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box10526_0_gram15_run (by decide +kernel)

private def box10526_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram14_right.bind (run row10526Orientation.signs 15 0xb2a5b274a26372634263a64332607640643063204296a694607470436471))).map Grid.toRows)
private def box10526_0_gram16_run0 : Option (Grid 12) := box10526_0_gram16_run0Rows.map Grid.ofRows
private theorem box10526_0_gram16_run0_eq : (box10526_0_gram14_right.bind (run row10526Orientation.signs 15 0xb2a5b274a26372634263a64332607640643063204296a694607470436471)) = box10526_0_gram16_run0 := by decide +kernel

private theorem box10526_0_gram16_run : box10526_0_gram14_right.bind (run row10526Orientation.signs 15 0xb2a5b274a26372634263a64332607640643063204296a694607470436471) = box10526_0_gram16_run0 :=
  box10526_0_gram16_run0_eq

def box10526_0_gram16 : Tree 12 := .close 15 0xb2a5b274a26372634263a64332607640643063204296a694607470436471
private theorem box10526_0_gram16_checked : box10526_0_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box10526_0_gram16_run (by decide +kernel)

def box10526_0_gram14 : Tree 12 := .split 15 0x21306130603276913260613060323260618460846483b073a04370434031 4 7 (-87643582113314) box10526_0_gram15 box10526_0_gram16
private theorem box10526_0_gram14_checked : box10526_0_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box10526_0_gram14_run box10526_0_gram14_left_eq box10526_0_gram14_right_eq box10526_0_gram15_checked box10526_0_gram16_checked

def box10526_0_gram12 : Tree 12 := .split 4 0x926393a4ba94a974 3 4 (64946820875052) box10526_0_gram13 box10526_0_gram14
private theorem box10526_0_gram12_checked : box10526_0_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box10526_0_gram12_run box10526_0_gram12_left_eq box10526_0_gram12_right_eq box10526_0_gram13_checked box10526_0_gram14_checked

private def box10526_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram11_right.bind (run row10526Orientation.signs 7 0x7064647360737463764370436471))).map Grid.toRows)
private def box10526_0_gram17_run0 : Option (Grid 12) := box10526_0_gram17_run0Rows.map Grid.ofRows
private theorem box10526_0_gram17_run0_eq : (box10526_0_gram11_right.bind (run row10526Orientation.signs 7 0x7064647360737463764370436471)) = box10526_0_gram17_run0 := by decide +kernel

private theorem box10526_0_gram17_run : box10526_0_gram11_right.bind (run row10526Orientation.signs 7 0x7064647360737463764370436471) = box10526_0_gram17_run0 :=
  box10526_0_gram17_run0_eq

def box10526_0_gram17 : Tree 12 := .close 7 0x7064647360737463764370436471
private theorem box10526_0_gram17_checked : box10526_0_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box10526_0_gram17_run (by decide +kernel)

def box10526_0_gram11 : Tree 12 := .split 17 0x7463769161306032a04140314380326076b9b384618460846483a183b64381434031 4 7 (-66403565666949) box10526_0_gram12 box10526_0_gram17
private theorem box10526_0_gram11_checked : box10526_0_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box10526_0_gram11_run box10526_0_gram11_left_eq box10526_0_gram11_right_eq box10526_0_gram12_checked box10526_0_gram17_checked

private def box10526_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_0_gram10_right.bind (run row10526Orientation.signs 27 0x608460324031648032606430632043106084804360326431403132606130431061846483814360436032403132604310649360434031))).map Grid.toRows)
private def box10526_0_gram18_run0 : Option (Grid 12) := box10526_0_gram18_run0Rows.map Grid.ofRows
private theorem box10526_0_gram18_run0_eq : (box10526_0_gram10_right.bind (run row10526Orientation.signs 27 0x608460324031648032606430632043106084804360326431403132606130431061846483814360436032403132604310649360434031)) = box10526_0_gram18_run0 := by decide +kernel

private theorem box10526_0_gram18_run : box10526_0_gram10_right.bind (run row10526Orientation.signs 27 0x608460324031648032606430632043106084804360326431403132606130431061846483814360436032403132604310649360434031) = box10526_0_gram18_run0 :=
  box10526_0_gram18_run0_eq

def box10526_0_gram18 : Tree 12 := .close 27 0x608460324031648032606430632043106084804360326431403132606130431061846483814360436032403132604310649360434031
private theorem box10526_0_gram18_checked : box10526_0_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box10526_0_gram18_run (by decide +kernel)

def box10526_0_gram10 : Tree 12 := .split 10 0x4310403143804310403143104031438040314380 3 4 (87560090829175) box10526_0_gram11 box10526_0_gram18
private theorem box10526_0_gram10_checked : box10526_0_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_0_gram10_run box10526_0_gram10_left_eq box10526_0_gram10_right_eq box10526_0_gram11_checked box10526_0_gram18_checked

def box10526_0_gram0 : Tree 12 := .split 2 0x60323260 4 7 (-108883598559678) box10526_0_gram1 box10526_0_gram10
private theorem box10526_0_gram0_checked : box10526_0_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_0_start = true :=
  Tree.checkToFrom_split_eq box10526_0_gram0_run box10526_0_gram0_left_eq box10526_0_gram0_right_eq box10526_0_gram1_checked box10526_0_gram10_checked

def box10526_0 : CoherenceTree 12 := .box box10526_0_gram0

theorem box10526_0_checked : box10526_0.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box10526_0_gram0)
    box10526_0_start_eq box10526_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
