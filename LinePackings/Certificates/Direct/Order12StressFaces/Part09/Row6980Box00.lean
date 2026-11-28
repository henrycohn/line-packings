module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6980_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box6980_0_start : Option (Grid 12) := box6980_0_startRows.map Grid.ofRows
private theorem box6980_0_start_eq : (some (angleStart row6980Pattern row6980Cuts (203787883138514, 204157319045446))) = box6980_0_start := by decide +kernel

private def box6980_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_start.bind (run row6980Orientation.signs 8 0x72858270728550728270728582658270728582708261726121303210a07132612170a1747261))).map Grid.toRows)
private def box6980_0_gram0_run0 : Option (Grid 12) := box6980_0_gram0_run0Rows.map Grid.ofRows
private theorem box6980_0_gram0_run0_eq : (box6980_0_start.bind (run row6980Orientation.signs 8 0x72858270728550728270728582658270728582708261726121303210a07132612170a1747261)) = box6980_0_gram0_run0 := by decide +kernel

private def box6980_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram0_run0.bind (run row6980Orientation.signs 8 0x72858270728550728270728582658270728582708261))).map Grid.toRows)
private def box6980_0_gram0_run8 : Option (Grid 12) := box6980_0_gram0_run8Rows.map Grid.ofRows
private theorem box6980_0_gram0_run8_eq : (box6980_0_gram0_run0.bind (run row6980Orientation.signs 8 0x72858270728550728270728582658270728582708261)) = box6980_0_gram0_run8 := by decide +kernel

private def box6980_0_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram0_run8.bind (run row6980Orientation.signs 3 0x728582707285))).map Grid.toRows)
private def box6980_0_gram0_run16 : Option (Grid 12) := box6980_0_gram0_run16Rows.map Grid.ofRows
private theorem box6980_0_gram0_run16_eq : (box6980_0_gram0_run8.bind (run row6980Orientation.signs 3 0x728582707285)) = box6980_0_gram0_run16 := by decide +kernel

private theorem box6980_0_gram0_run : box6980_0_start.bind (run row6980Orientation.signs 19 0x72858270728550728270728582658270728582708261726121303210a07132612170a1747261) = box6980_0_gram0_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x72858270728550728270728582658270728582708261726121303210a07132612170a1747261 box6980_0_gram0_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x72858270728550728270728582658270728582708261 box6980_0_gram0_run8_eq (box6980_0_gram0_run16_eq))

private def box6980_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram0_run16 0 0 1 5 (-47747951084464) false).map Grid.toRows)
private def box6980_0_gram0_left : Option (Grid 12) := box6980_0_gram0_leftRows.map Grid.ofRows
private theorem box6980_0_gram0_left_eq : splitChild? row6980Orientation.signs box6980_0_gram0_run16 0 0 1 5 (-47747951084464) false = box6980_0_gram0_left := by decide +kernel

private def box6980_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram0_run16 0 0 1 5 (-47747951084464) true).map Grid.toRows)
private def box6980_0_gram0_right : Option (Grid 12) := box6980_0_gram0_rightRows.map Grid.ofRows
private theorem box6980_0_gram0_right_eq : splitChild? row6980Orientation.signs box6980_0_gram0_run16 0 0 1 5 (-47747951084464) true = box6980_0_gram0_right := by decide +kernel

private def box6980_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram0_left.bind (run row6980Orientation.signs 8 0x21858175826586526581865165218270217051867285817565218270217051867285817551836571537182705170))).map Grid.toRows)
private def box6980_0_gram1_run0 : Option (Grid 12) := box6980_0_gram1_run0Rows.map Grid.ofRows
private theorem box6980_0_gram1_run0_eq : (box6980_0_gram0_left.bind (run row6980Orientation.signs 8 0x21858175826586526581865165218270217051867285817565218270217051867285817551836571537182705170)) = box6980_0_gram1_run0 := by decide +kernel

private def box6980_0_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram1_run0.bind (run row6980Orientation.signs 8 0x218581758265865265818651652182702170518672858175652182702170))).map Grid.toRows)
private def box6980_0_gram1_run8 : Option (Grid 12) := box6980_0_gram1_run8Rows.map Grid.ofRows
private theorem box6980_0_gram1_run8_eq : (box6980_0_gram1_run0.bind (run row6980Orientation.signs 8 0x218581758265865265818651652182702170518672858175652182702170)) = box6980_0_gram1_run8 := by decide +kernel

private def box6980_0_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram1_run8.bind (run row6980Orientation.signs 7 0x2185817582658652658186516521))).map Grid.toRows)
private def box6980_0_gram1_run16 : Option (Grid 12) := box6980_0_gram1_run16Rows.map Grid.ofRows
private theorem box6980_0_gram1_run16_eq : (box6980_0_gram1_run8.bind (run row6980Orientation.signs 7 0x2185817582658652658186516521)) = box6980_0_gram1_run16 := by decide +kernel

private theorem box6980_0_gram1_run : box6980_0_gram0_left.bind (run row6980Orientation.signs 23 0x21858175826586526581865165218270217051867285817565218270217051867285817551836571537182705170) = box6980_0_gram1_run16 :=
  run_from_eq row6980Orientation.signs 8 15 0x21858175826586526581865165218270217051867285817565218270217051867285817551836571537182705170 box6980_0_gram1_run0_eq (run_from_eq row6980Orientation.signs 8 7 0x218581758265865265818651652182702170518672858175652182702170 box6980_0_gram1_run8_eq (box6980_0_gram1_run16_eq))

def box6980_0_gram1 : Tree 12 := .close 23 0x21858175826586526581865165218270217051867285817565218270217051867285817551836571537182705170
private theorem box6980_0_gram1_checked : box6980_0_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box6980_0_gram1_run (by decide +kernel)

private theorem box6980_0_gram2_run : box6980_0_gram0_right.bind (run row6980Orientation.signs 0 0x0) = box6980_0_gram0_right :=
  run_from_zero row6980Orientation.signs 0 box6980_0_gram0_right

private def box6980_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram0_right 0 0 3 4 (108883598559678) false).map Grid.toRows)
private def box6980_0_gram2_left : Option (Grid 12) := box6980_0_gram2_leftRows.map Grid.ofRows
private theorem box6980_0_gram2_left_eq : splitChild? row6980Orientation.signs box6980_0_gram0_right 0 0 3 4 (108883598559678) false = box6980_0_gram2_left := by decide +kernel

private def box6980_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram0_right 0 0 3 4 (108883598559678) true).map Grid.toRows)
private def box6980_0_gram2_right : Option (Grid 12) := box6980_0_gram2_rightRows.map Grid.ofRows
private theorem box6980_0_gram2_right_eq : splitChild? row6980Orientation.signs box6980_0_gram0_right 0 0 3 4 (108883598559678) true = box6980_0_gram2_right := by decide +kernel

private theorem box6980_0_gram3_run : box6980_0_gram2_left.bind (run row6980Orientation.signs 0 0x0) = box6980_0_gram2_left :=
  run_from_zero row6980Orientation.signs 0 box6980_0_gram2_left

private def box6980_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram2_left 0 0 3 5 (-83192376072305) false).map Grid.toRows)
private def box6980_0_gram3_left : Option (Grid 12) := box6980_0_gram3_leftRows.map Grid.ofRows
private theorem box6980_0_gram3_left_eq : splitChild? row6980Orientation.signs box6980_0_gram2_left 0 0 3 5 (-83192376072305) false = box6980_0_gram3_left := by decide +kernel

private def box6980_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram2_left 0 0 3 5 (-83192376072305) true).map Grid.toRows)
private def box6980_0_gram3_right : Option (Grid 12) := box6980_0_gram3_rightRows.map Grid.ofRows
private theorem box6980_0_gram3_right_eq : splitChild? row6980Orientation.signs box6980_0_gram2_left 0 0 3 5 (-83192376072305) true = box6980_0_gram3_right := by decide +kernel

private def box6980_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram3_left.bind (run row6980Orientation.signs 5 0x72512170a57172515163))).map Grid.toRows)
private def box6980_0_gram4_run0 : Option (Grid 12) := box6980_0_gram4_run0Rows.map Grid.ofRows
private theorem box6980_0_gram4_run0_eq : (box6980_0_gram3_left.bind (run row6980Orientation.signs 5 0x72512170a57172515163)) = box6980_0_gram4_run0 := by decide +kernel

private theorem box6980_0_gram4_run : box6980_0_gram3_left.bind (run row6980Orientation.signs 5 0x72512170a57172515163) = box6980_0_gram4_run0 :=
  box6980_0_gram4_run0_eq

private def box6980_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram4_run0 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box6980_0_gram4_left : Option (Grid 12) := box6980_0_gram4_leftRows.map Grid.ofRows
private theorem box6980_0_gram4_left_eq : splitChild? row6980Orientation.signs box6980_0_gram4_run0 0 0 3 4 (61246738316794) false = box6980_0_gram4_left := by decide +kernel

private def box6980_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram4_run0 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box6980_0_gram4_right : Option (Grid 12) := box6980_0_gram4_rightRows.map Grid.ofRows
private theorem box6980_0_gram4_right_eq : splitChild? row6980Orientation.signs box6980_0_gram4_run0 0 0 3 4 (61246738316794) true = box6980_0_gram4_right := by decide +kernel

private def box6980_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram4_left.bind (run row6980Orientation.signs 3 0x4031a2702170))).map Grid.toRows)
private def box6980_0_gram5_run0 : Option (Grid 12) := box6980_0_gram5_run0Rows.map Grid.ofRows
private theorem box6980_0_gram5_run0_eq : (box6980_0_gram4_left.bind (run row6980Orientation.signs 3 0x4031a2702170)) = box6980_0_gram5_run0 := by decide +kernel

private theorem box6980_0_gram5_run : box6980_0_gram4_left.bind (run row6980Orientation.signs 3 0x4031a2702170) = box6980_0_gram5_run0 :=
  box6980_0_gram5_run0_eq

private def box6980_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram5_run0 0 0 1 5 (-12074546355195) false).map Grid.toRows)
private def box6980_0_gram5_left : Option (Grid 12) := box6980_0_gram5_leftRows.map Grid.ofRows
private theorem box6980_0_gram5_left_eq : splitChild? row6980Orientation.signs box6980_0_gram5_run0 0 0 1 5 (-12074546355195) false = box6980_0_gram5_left := by decide +kernel

private def box6980_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram5_run0 0 0 1 5 (-12074546355195) true).map Grid.toRows)
private def box6980_0_gram5_right : Option (Grid 12) := box6980_0_gram5_rightRows.map Grid.ofRows
private theorem box6980_0_gram5_right_eq : splitChild? row6980Orientation.signs box6980_0_gram5_run0 0 0 1 5 (-12074546355195) true = box6980_0_gram5_right := by decide +kernel

private def box6980_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram5_left.bind (run row6980Orientation.signs 8 0x51863261725121708673706372517621652121705186816586737063725176216521217042105186725165212170518686737063725176216521217051868165867370637251762165212170706376517251))).map Grid.toRows)
private def box6980_0_gram6_run0 : Option (Grid 12) := box6980_0_gram6_run0Rows.map Grid.ofRows
private theorem box6980_0_gram6_run0_eq : (box6980_0_gram5_left.bind (run row6980Orientation.signs 8 0x51863261725121708673706372517621652121705186816586737063725176216521217042105186725165212170518686737063725176216521217051868165867370637251762165212170706376517251)) = box6980_0_gram6_run0 := by decide +kernel

private def box6980_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram6_run0.bind (run row6980Orientation.signs 8 0x518632617251217086737063725176216521217051868165867370637251762165212170421051867251652121705186867370637251762165212170518681658673))).map Grid.toRows)
private def box6980_0_gram6_run8 : Option (Grid 12) := box6980_0_gram6_run8Rows.map Grid.ofRows
private theorem box6980_0_gram6_run8_eq : (box6980_0_gram6_run0.bind (run row6980Orientation.signs 8 0x518632617251217086737063725176216521217051868165867370637251762165212170421051867251652121705186867370637251762165212170518681658673)) = box6980_0_gram6_run8 := by decide +kernel

private def box6980_0_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram6_run8.bind (run row6980Orientation.signs 8 0x5186326172512170867370637251762165212170518681658673706372517621652121704210518672516521217051868673))).map Grid.toRows)
private def box6980_0_gram6_run16 : Option (Grid 12) := box6980_0_gram6_run16Rows.map Grid.ofRows
private theorem box6980_0_gram6_run16_eq : (box6980_0_gram6_run8.bind (run row6980Orientation.signs 8 0x5186326172512170867370637251762165212170518681658673706372517621652121704210518672516521217051868673)) = box6980_0_gram6_run16 := by decide +kernel

private def box6980_0_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram6_run16.bind (run row6980Orientation.signs 8 0x51863261725121708673706372517621652121705186816586737063725176216521))).map Grid.toRows)
private def box6980_0_gram6_run24 : Option (Grid 12) := box6980_0_gram6_run24Rows.map Grid.ofRows
private theorem box6980_0_gram6_run24_eq : (box6980_0_gram6_run16.bind (run row6980Orientation.signs 8 0x51863261725121708673706372517621652121705186816586737063725176216521)) = box6980_0_gram6_run24 := by decide +kernel

private def box6980_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram6_run24.bind (run row6980Orientation.signs 8 0x518632617251217086737063725176216521))).map Grid.toRows)
private def box6980_0_gram6_run32 : Option (Grid 12) := box6980_0_gram6_run32Rows.map Grid.ofRows
private theorem box6980_0_gram6_run32_eq : (box6980_0_gram6_run24.bind (run row6980Orientation.signs 8 0x518632617251217086737063725176216521)) = box6980_0_gram6_run32 := by decide +kernel

private def box6980_0_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram6_run32.bind (run row6980Orientation.signs 1 0x5186))).map Grid.toRows)
private def box6980_0_gram6_run40 : Option (Grid 12) := box6980_0_gram6_run40Rows.map Grid.ofRows
private theorem box6980_0_gram6_run40_eq : (box6980_0_gram6_run32.bind (run row6980Orientation.signs 1 0x5186)) = box6980_0_gram6_run40 := by decide +kernel

private theorem box6980_0_gram6_run : box6980_0_gram5_left.bind (run row6980Orientation.signs 41 0x51863261725121708673706372517621652121705186816586737063725176216521217042105186725165212170518686737063725176216521217051868165867370637251762165212170706376517251) = box6980_0_gram6_run40 :=
  run_from_eq row6980Orientation.signs 8 33 0x51863261725121708673706372517621652121705186816586737063725176216521217042105186725165212170518686737063725176216521217051868165867370637251762165212170706376517251 box6980_0_gram6_run0_eq (run_from_eq row6980Orientation.signs 8 25 0x518632617251217086737063725176216521217051868165867370637251762165212170421051867251652121705186867370637251762165212170518681658673 box6980_0_gram6_run8_eq (run_from_eq row6980Orientation.signs 8 17 0x5186326172512170867370637251762165212170518681658673706372517621652121704210518672516521217051868673 box6980_0_gram6_run16_eq (run_from_eq row6980Orientation.signs 8 9 0x51863261725121708673706372517621652121705186816586737063725176216521 box6980_0_gram6_run24_eq (run_from_eq row6980Orientation.signs 8 1 0x518632617251217086737063725176216521 box6980_0_gram6_run32_eq (box6980_0_gram6_run40_eq)))))

private def box6980_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram6_run40 0 0 3 5 (-111028551014227) false).map Grid.toRows)
private def box6980_0_gram6_left : Option (Grid 12) := box6980_0_gram6_leftRows.map Grid.ofRows
private theorem box6980_0_gram6_left_eq : splitChild? row6980Orientation.signs box6980_0_gram6_run40 0 0 3 5 (-111028551014227) false = box6980_0_gram6_left := by decide +kernel

private def box6980_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram6_run40 0 0 3 5 (-111028551014227) true).map Grid.toRows)
private def box6980_0_gram6_right : Option (Grid 12) := box6980_0_gram6_rightRows.map Grid.ofRows
private theorem box6980_0_gram6_right_eq : splitChild? row6980Orientation.signs box6980_0_gram6_run40 0 0 3 5 (-111028551014227) true = box6980_0_gram6_right := by decide +kernel

private def box6980_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram6_left.bind (run row6980Orientation.signs 5 0x61858673516387535361))).map Grid.toRows)
private def box6980_0_gram7_run0 : Option (Grid 12) := box6980_0_gram7_run0Rows.map Grid.ofRows
private theorem box6980_0_gram7_run0_eq : (box6980_0_gram6_left.bind (run row6980Orientation.signs 5 0x61858673516387535361)) = box6980_0_gram7_run0 := by decide +kernel

private theorem box6980_0_gram7_run : box6980_0_gram6_left.bind (run row6980Orientation.signs 5 0x61858673516387535361) = box6980_0_gram7_run0 :=
  box6980_0_gram7_run0_eq

def box6980_0_gram7 : Tree 12 := .close 5 0x61858673516387535361
private theorem box6980_0_gram7_checked : box6980_0_gram7.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box6980_0_gram7_run (by decide +kernel)

private def box6980_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram6_right.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a2517251652174212170a17471835183706387536153a57172517621742121704230))).map Grid.toRows)
private def box6980_0_gram8_run0 : Option (Grid 12) := box6980_0_gram8_run0Rows.map Grid.ofRows
private theorem box6980_0_gram8_run0_eq : (box6980_0_gram6_right.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a2517251652174212170a17471835183706387536153a57172517621742121704230)) = box6980_0_gram8_run0 := by decide +kernel

private def box6980_0_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run0.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a2517251652174212170a174718351837063))).map Grid.toRows)
private def box6980_0_gram8_run8 : Option (Grid 12) := box6980_0_gram8_run8Rows.map Grid.ofRows
private theorem box6980_0_gram8_run8_eq : (box6980_0_gram8_run0.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a2517251652174212170a174718351837063)) = box6980_0_gram8_run8 := by decide +kernel

private def box6980_0_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run8.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a251))).map Grid.toRows)
private def box6980_0_gram8_run16 : Option (Grid 12) := box6980_0_gram8_run16Rows.map Grid.ofRows
private theorem box6980_0_gram8_run16_eq : (box6980_0_gram8_run8.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a251)) = box6980_0_gram8_run16 := by decide +kernel

private def box6980_0_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run16.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a165))).map Grid.toRows)
private def box6980_0_gram8_run24 : Option (Grid 12) := box6980_0_gram8_run24Rows.map Grid.ofRows
private theorem box6980_0_gram8_run24_eq : (box6980_0_gram8_run16.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a165)) = box6980_0_gram8_run24 := by decide +kernel

private def box6980_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run24.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a651))).map Grid.toRows)
private def box6980_0_gram8_run32 : Option (Grid 12) := box6980_0_gram8_run32Rows.map Grid.ofRows
private theorem box6980_0_gram8_run32_eq : (box6980_0_gram8_run24.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a651)) = box6980_0_gram8_run32 := by decide +kernel

private def box6980_0_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run32.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4))).map Grid.toRows)
private def box6980_0_gram8_run40 : Option (Grid 12) := box6980_0_gram8_run40Rows.map Grid.ofRows
private theorem box6980_0_gram8_run40_eq : (box6980_0_gram8_run32.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4)) = box6980_0_gram8_run40 := by decide +kernel

private def box6980_0_gram8_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run40.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170))).map Grid.toRows)
private def box6980_0_gram8_run48 : Option (Grid 12) := box6980_0_gram8_run48Rows.map Grid.ofRows
private theorem box6980_0_gram8_run48_eq : (box6980_0_gram8_run40.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170)) = box6980_0_gram8_run48 := by decide +kernel

private def box6980_0_gram8_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run48.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b152))).map Grid.toRows)
private def box6980_0_gram8_run56 : Option (Grid 12) := box6980_0_gram8_run56Rows.map Grid.ofRows
private theorem box6980_0_gram8_run56_eq : (box6980_0_gram8_run48.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b152)) = box6980_0_gram8_run56 := by decide +kernel

private def box6980_0_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run56.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a174))).map Grid.toRows)
private def box6980_0_gram8_run64 : Option (Grid 12) := box6980_0_gram8_run64Rows.map Grid.ofRows
private theorem box6980_0_gram8_run64_eq : (box6980_0_gram8_run56.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a174)) = box6980_0_gram8_run64 := by decide +kernel

private def box6980_0_gram8_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run64.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071))).map Grid.toRows)
private def box6980_0_gram8_run72 : Option (Grid 12) := box6980_0_gram8_run72Rows.map Grid.ofRows
private theorem box6980_0_gram8_run72_eq : (box6980_0_gram8_run64.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071)) = box6980_0_gram8_run72 := by decide +kernel

private def box6980_0_gram8_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run72.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b062))).map Grid.toRows)
private def box6980_0_gram8_run80 : Option (Grid 12) := box6980_0_gram8_run80Rows.map Grid.ofRows
private theorem box6980_0_gram8_run80_eq : (box6980_0_gram8_run72.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b062)) = box6980_0_gram8_run80 := by decide +kernel

private def box6980_0_gram8_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run80.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7))).map Grid.toRows)
private def box6980_0_gram8_run88 : Option (Grid 12) := box6980_0_gram8_run88Rows.map Grid.ofRows
private theorem box6980_0_gram8_run88_eq : (box6980_0_gram8_run80.bind (run row6980Orientation.signs 8 0xb751b741b541b7217421542174a0b47042a7)) = box6980_0_gram8_run88 := by decide +kernel

private def box6980_0_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram8_run88.bind (run row6980Orientation.signs 1 0xb751))).map Grid.toRows)
private def box6980_0_gram8_run96 : Option (Grid 12) := box6980_0_gram8_run96Rows.map Grid.ofRows
private theorem box6980_0_gram8_run96_eq : (box6980_0_gram8_run88.bind (run row6980Orientation.signs 1 0xb751)) = box6980_0_gram8_run96 := by decide +kernel

private theorem box6980_0_gram8_run : box6980_0_gram6_right.bind (run row6980Orientation.signs 97 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a2517251652174212170a17471835183706387536153a57172517621742121704230) = box6980_0_gram8_run96 :=
  run_from_eq row6980Orientation.signs 8 89 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a2517251652174212170a17471835183706387536153a57172517621742121704230 box6980_0_gram8_run0_eq (run_from_eq row6980Orientation.signs 8 81 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a2517251652174212170a174718351837063 box6980_0_gram8_run8_eq (run_from_eq row6980Orientation.signs 8 73 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a251 box6980_0_gram8_run16_eq (run_from_eq row6980Orientation.signs 8 65 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a165 box6980_0_gram8_run24_eq (run_from_eq row6980Orientation.signs 8 57 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a651 box6980_0_gram8_run32_eq (run_from_eq row6980Orientation.signs 8 49 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4 box6980_0_gram8_run40_eq (run_from_eq row6980Orientation.signs 8 41 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170 box6980_0_gram8_run48_eq (run_from_eq row6980Orientation.signs 8 33 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b152 box6980_0_gram8_run56_eq (run_from_eq row6980Orientation.signs 8 25 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a174 box6980_0_gram8_run64_eq (run_from_eq row6980Orientation.signs 8 17 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071 box6980_0_gram8_run72_eq (run_from_eq row6980Orientation.signs 8 9 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b062 box6980_0_gram8_run80_eq (run_from_eq row6980Orientation.signs 8 1 0xb751b741b541b7217421542174a0b47042a7 box6980_0_gram8_run88_eq (box6980_0_gram8_run96_eq))))))))))))

def box6980_0_gram8 : Tree 12 := .close 97 0xb751b741b541b7217421542174a0b47042a7a2b6b7a65186b1a4a174b562b162b06274a154a1b2a1a5715471a271a0714071a651a521652174a02170a2b65186a1746083867370636153a172a072b162b15274a1a571b271a071a651765172512170a2b6b7a6b586b2865186a1658165b1a4a174867370636153b15274a1a571a65176517251652182702170b5865186a1658165a174867370636153a5717651a2517251652174212170a17471835183706387536153a57172517621742121704230
private theorem box6980_0_gram8_checked : box6980_0_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box6980_0_gram8_run (by decide +kernel)

def box6980_0_gram6 : Tree 12 := .split 41 0x51863261725121708673706372517621652121705186816586737063725176216521217042105186725165212170518686737063725176216521217051868165867370637251762165212170706376517251 3 5 (-111028551014227) box6980_0_gram7 box6980_0_gram8
private theorem box6980_0_gram6_checked : box6980_0_gram6.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box6980_0_gram6_run box6980_0_gram6_left_eq box6980_0_gram6_right_eq box6980_0_gram7_checked box6980_0_gram8_checked

private def box6980_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram5_right.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261a651a25172517621652182702170b58671838673706387536153536176517251))).map Grid.toRows)
private def box6980_0_gram9_run0 : Option (Grid 12) := box6980_0_gram9_run0Rows.map Grid.ofRows
private theorem box6980_0_gram9_run0_eq : (box6980_0_gram5_right.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261a651a25172517621652182702170b58671838673706387536153536176517251)) = box6980_0_gram9_run0 := by decide +kernel

private def box6980_0_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram9_run0.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261a651a25172517621652182702170b586))).map Grid.toRows)
private def box6980_0_gram9_run8 : Option (Grid 12) := box6980_0_gram9_run8Rows.map Grid.ofRows
private theorem box6980_0_gram9_run8_eq : (box6980_0_gram9_run0.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261a651a25172517621652182702170b586)) = box6980_0_gram9_run8 := by decide +kernel

private def box6980_0_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram9_run8.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261))).map Grid.toRows)
private def box6980_0_gram9_run16 : Option (Grid 12) := box6980_0_gram9_run16Rows.map Grid.ofRows
private theorem box6980_0_gram9_run16_eq : (box6980_0_gram9_run8.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261)) = box6980_0_gram9_run16 := by decide +kernel

private def box6980_0_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram9_run16.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673))).map Grid.toRows)
private def box6980_0_gram9_run24 : Option (Grid 12) := box6980_0_gram9_run24Rows.map Grid.ofRows
private theorem box6980_0_gram9_run24_eq : (box6980_0_gram9_run16.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673)) = box6980_0_gram9_run24 := by decide +kernel

private def box6980_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram9_run24.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a6517251762165217421))).map Grid.toRows)
private def box6980_0_gram9_run32 : Option (Grid 12) := box6980_0_gram9_run32Rows.map Grid.ofRows
private theorem box6980_0_gram9_run32_eq : (box6980_0_gram9_run24.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a6517251762165217421)) = box6980_0_gram9_run32 := by decide +kernel

private def box6980_0_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram9_run32.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a172))).map Grid.toRows)
private def box6980_0_gram9_run40 : Option (Grid 12) := box6980_0_gram9_run40Rows.map Grid.ofRows
private theorem box6980_0_gram9_run40_eq : (box6980_0_gram9_run32.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a172)) = box6980_0_gram9_run40 := by decide +kernel

private def box6980_0_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram9_run40.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165))).map Grid.toRows)
private def box6980_0_gram9_run48 : Option (Grid 12) := box6980_0_gram9_run48Rows.map Grid.ofRows
private theorem box6980_0_gram9_run48_eq : (box6980_0_gram9_run40.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165)) = box6980_0_gram9_run48 := by decide +kernel

private def box6980_0_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram9_run48.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a6517251))).map Grid.toRows)
private def box6980_0_gram9_run56 : Option (Grid 12) := box6980_0_gram9_run56Rows.map Grid.ofRows
private theorem box6980_0_gram9_run56_eq : (box6980_0_gram9_run48.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a6517251)) = box6980_0_gram9_run56 := by decide +kernel

private def box6980_0_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram9_run56.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172))).map Grid.toRows)
private def box6980_0_gram9_run64 : Option (Grid 12) := box6980_0_gram9_run64Rows.map Grid.ofRows
private theorem box6980_0_gram9_run64_eq : (box6980_0_gram9_run56.bind (run row6980Orientation.signs 8 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172)) = box6980_0_gram9_run64 := by decide +kernel

private def box6980_0_gram9_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram9_run64.bind (run row6980Orientation.signs 5 0xb1a4b470b162b06274a1))).map Grid.toRows)
private def box6980_0_gram9_run72 : Option (Grid 12) := box6980_0_gram9_run72Rows.map Grid.ofRows
private theorem box6980_0_gram9_run72_eq : (box6980_0_gram9_run64.bind (run row6980Orientation.signs 5 0xb1a4b470b162b06274a1)) = box6980_0_gram9_run72 := by decide +kernel

private theorem box6980_0_gram9_run : box6980_0_gram5_right.bind (run row6980Orientation.signs 77 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261a651a25172517621652182702170b58671838673706387536153536176517251) = box6980_0_gram9_run72 :=
  run_from_eq row6980Orientation.signs 8 69 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261a651a25172517621652182702170b58671838673706387536153536176517251 box6980_0_gram9_run0_eq (run_from_eq row6980Orientation.signs 8 61 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261a651a25172517621652182702170b586 box6980_0_gram9_run8_eq (run_from_eq row6980Orientation.signs 8 53 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261 box6980_0_gram9_run16_eq (run_from_eq row6980Orientation.signs 8 45 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673 box6980_0_gram9_run24_eq (run_from_eq row6980Orientation.signs 8 37 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a6517251762165217421 box6980_0_gram9_run32_eq (run_from_eq row6980Orientation.signs 8 29 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a172 box6980_0_gram9_run40_eq (run_from_eq row6980Orientation.signs 8 21 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165 box6980_0_gram9_run48_eq (run_from_eq row6980Orientation.signs 8 13 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a6517251 box6980_0_gram9_run56_eq (run_from_eq row6980Orientation.signs 8 5 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172 box6980_0_gram9_run64_eq (box6980_0_gram9_run72_eq)))))))))

def box6980_0_gram9 : Tree 12 := .close 77 0xb1a4b470b162b06274a1b2a1a271407174a0b1a4a1747063a172a072a2b674a1b2a1a271a071a65172516051762165212170a2b6b2865086b165b1a4a17471838673706387536153a1725072a5715361a65172517621652174218270217042304210a2b6b28671838673706387536153b562b152a57153613261a651a25172517621652182702170b58671838673706387536153536176517251
private theorem box6980_0_gram9_checked : box6980_0_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box6980_0_gram9_run (by decide +kernel)

def box6980_0_gram5 : Tree 12 := .split 3 0x4031a2702170 1 5 (-12074546355195) box6980_0_gram6 box6980_0_gram9
private theorem box6980_0_gram5_checked : box6980_0_gram5.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box6980_0_gram5_run box6980_0_gram5_left_eq box6980_0_gram5_right_eq box6980_0_gram6_checked box6980_0_gram9_checked

private def box6980_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram4_right.bind (run row6980Orientation.signs 3 0x421040312170))).map Grid.toRows)
private def box6980_0_gram10_run0 : Option (Grid 12) := box6980_0_gram10_run0Rows.map Grid.ofRows
private theorem box6980_0_gram10_run0_eq : (box6980_0_gram4_right.bind (run row6980Orientation.signs 3 0x421040312170)) = box6980_0_gram10_run0 := by decide +kernel

private theorem box6980_0_gram10_run : box6980_0_gram4_right.bind (run row6980Orientation.signs 3 0x421040312170) = box6980_0_gram10_run0 :=
  box6980_0_gram10_run0_eq

private def box6980_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram10_run0 0 0 1 5 (-12074546355195) false).map Grid.toRows)
private def box6980_0_gram10_left : Option (Grid 12) := box6980_0_gram10_leftRows.map Grid.ofRows
private theorem box6980_0_gram10_left_eq : splitChild? row6980Orientation.signs box6980_0_gram10_run0 0 0 1 5 (-12074546355195) false = box6980_0_gram10_left := by decide +kernel

private def box6980_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram10_run0 0 0 1 5 (-12074546355195) true).map Grid.toRows)
private def box6980_0_gram10_right : Option (Grid 12) := box6980_0_gram10_rightRows.map Grid.ofRows
private theorem box6980_0_gram10_right_eq : splitChild? row6980Orientation.signs box6980_0_gram10_run0 0 0 1 5 (-12074546355195) true = box6980_0_gram10_right := by decide +kernel

private def box6980_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram10_left.bind (run row6980Orientation.signs 8 0x403232613241423140314321217032404320429882657063326176519241843142318270816572516521))).map Grid.toRows)
private def box6980_0_gram11_run0 : Option (Grid 12) := box6980_0_gram11_run0Rows.map Grid.ofRows
private theorem box6980_0_gram11_run0_eq : (box6980_0_gram10_left.bind (run row6980Orientation.signs 8 0x403232613241423140314321217032404320429882657063326176519241843142318270816572516521)) = box6980_0_gram11_run0 := by decide +kernel

private def box6980_0_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram11_run0.bind (run row6980Orientation.signs 8 0x4032326132414231403143212170324043204298826570633261))).map Grid.toRows)
private def box6980_0_gram11_run8 : Option (Grid 12) := box6980_0_gram11_run8Rows.map Grid.ofRows
private theorem box6980_0_gram11_run8_eq : (box6980_0_gram11_run0.bind (run row6980Orientation.signs 8 0x4032326132414231403143212170324043204298826570633261)) = box6980_0_gram11_run8 := by decide +kernel

private def box6980_0_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram11_run8.bind (run row6980Orientation.signs 5 0x40323261324142314031))).map Grid.toRows)
private def box6980_0_gram11_run16 : Option (Grid 12) := box6980_0_gram11_run16Rows.map Grid.ofRows
private theorem box6980_0_gram11_run16_eq : (box6980_0_gram11_run8.bind (run row6980Orientation.signs 5 0x40323261324142314031)) = box6980_0_gram11_run16 := by decide +kernel

private theorem box6980_0_gram11_run : box6980_0_gram10_left.bind (run row6980Orientation.signs 21 0x403232613241423140314321217032404320429882657063326176519241843142318270816572516521) = box6980_0_gram11_run16 :=
  run_from_eq row6980Orientation.signs 8 13 0x403232613241423140314321217032404320429882657063326176519241843142318270816572516521 box6980_0_gram11_run0_eq (run_from_eq row6980Orientation.signs 8 5 0x4032326132414231403143212170324043204298826570633261 box6980_0_gram11_run8_eq (box6980_0_gram11_run16_eq))

def box6980_0_gram11 : Tree 12 := .close 21 0x403232613241423140314321217032404320429882657063326176519241843142318270816572516521
private theorem box6980_0_gram11_checked : box6980_0_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box6980_0_gram11_run (by decide +kernel)

private def box6980_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram10_right.bind (run row6980Orientation.signs 8 0x4231432121703240423043204298826532617251325192418431827021708165718386737063875361535361765172516521))).map Grid.toRows)
private def box6980_0_gram12_run0 : Option (Grid 12) := box6980_0_gram12_run0Rows.map Grid.ofRows
private theorem box6980_0_gram12_run0_eq : (box6980_0_gram10_right.bind (run row6980Orientation.signs 8 0x4231432121703240423043204298826532617251325192418431827021708165718386737063875361535361765172516521)) = box6980_0_gram12_run0 := by decide +kernel

private def box6980_0_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram12_run0.bind (run row6980Orientation.signs 8 0x42314321217032404230432042988265326172513251924184318270217081657183))).map Grid.toRows)
private def box6980_0_gram12_run8 : Option (Grid 12) := box6980_0_gram12_run8Rows.map Grid.ofRows
private theorem box6980_0_gram12_run8_eq : (box6980_0_gram12_run0.bind (run row6980Orientation.signs 8 0x42314321217032404230432042988265326172513251924184318270217081657183)) = box6980_0_gram12_run8 := by decide +kernel

private def box6980_0_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram12_run8.bind (run row6980Orientation.signs 8 0x423143212170324042304320429882653261))).map Grid.toRows)
private def box6980_0_gram12_run16 : Option (Grid 12) := box6980_0_gram12_run16Rows.map Grid.ofRows
private theorem box6980_0_gram12_run16_eq : (box6980_0_gram12_run8.bind (run row6980Orientation.signs 8 0x423143212170324042304320429882653261)) = box6980_0_gram12_run16 := by decide +kernel

private def box6980_0_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram12_run16.bind (run row6980Orientation.signs 1 0x4231))).map Grid.toRows)
private def box6980_0_gram12_run24 : Option (Grid 12) := box6980_0_gram12_run24Rows.map Grid.ofRows
private theorem box6980_0_gram12_run24_eq : (box6980_0_gram12_run16.bind (run row6980Orientation.signs 1 0x4231)) = box6980_0_gram12_run24 := by decide +kernel

private theorem box6980_0_gram12_run : box6980_0_gram10_right.bind (run row6980Orientation.signs 25 0x4231432121703240423043204298826532617251325192418431827021708165718386737063875361535361765172516521) = box6980_0_gram12_run24 :=
  run_from_eq row6980Orientation.signs 8 17 0x4231432121703240423043204298826532617251325192418431827021708165718386737063875361535361765172516521 box6980_0_gram12_run0_eq (run_from_eq row6980Orientation.signs 8 9 0x42314321217032404230432042988265326172513251924184318270217081657183 box6980_0_gram12_run8_eq (run_from_eq row6980Orientation.signs 8 1 0x423143212170324042304320429882653261 box6980_0_gram12_run16_eq (box6980_0_gram12_run24_eq)))

def box6980_0_gram12 : Tree 12 := .close 25 0x4231432121703240423043204298826532617251325192418431827021708165718386737063875361535361765172516521
private theorem box6980_0_gram12_checked : box6980_0_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box6980_0_gram12_run (by decide +kernel)

def box6980_0_gram10 : Tree 12 := .split 3 0x421040312170 1 5 (-12074546355195) box6980_0_gram11 box6980_0_gram12
private theorem box6980_0_gram10_checked : box6980_0_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box6980_0_gram10_run box6980_0_gram10_left_eq box6980_0_gram10_right_eq box6980_0_gram11_checked box6980_0_gram12_checked

def box6980_0_gram4 : Tree 12 := .split 5 0x72512170a57172515163 3 4 (61246738316794) box6980_0_gram5 box6980_0_gram10
private theorem box6980_0_gram4_checked : box6980_0_gram4.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box6980_0_gram4_run box6980_0_gram4_left_eq box6980_0_gram4_right_eq box6980_0_gram5_checked box6980_0_gram10_checked

private def box6980_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram3_right.bind (run row6980Orientation.signs 7 0x7285826565218270517072858753))).map Grid.toRows)
private def box6980_0_gram13_run0 : Option (Grid 12) := box6980_0_gram13_run0Rows.map Grid.ofRows
private theorem box6980_0_gram13_run0_eq : (box6980_0_gram3_right.bind (run row6980Orientation.signs 7 0x7285826565218270517072858753)) = box6980_0_gram13_run0 := by decide +kernel

private theorem box6980_0_gram13_run : box6980_0_gram3_right.bind (run row6980Orientation.signs 7 0x7285826565218270517072858753) = box6980_0_gram13_run0 :=
  box6980_0_gram13_run0_eq

private def box6980_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram13_run0 0 0 1 5 (11096034147704) false).map Grid.toRows)
private def box6980_0_gram13_left : Option (Grid 12) := box6980_0_gram13_leftRows.map Grid.ofRows
private theorem box6980_0_gram13_left_eq : splitChild? row6980Orientation.signs box6980_0_gram13_run0 0 0 1 5 (11096034147704) false = box6980_0_gram13_left := by decide +kernel

private def box6980_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram13_run0 0 0 1 5 (11096034147704) true).map Grid.toRows)
private def box6980_0_gram13_right : Option (Grid 12) := box6980_0_gram13_rightRows.map Grid.ofRows
private theorem box6980_0_gram13_right_eq : splitChild? row6980Orientation.signs box6980_0_gram13_run0 0 0 1 5 (11096034147704) true = box6980_0_gram13_right := by decide +kernel

private def box6980_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram13_left.bind (run row6980Orientation.signs 8 0x3275827021703210928672858265816570635072503176216521a27082702170))).map Grid.toRows)
private def box6980_0_gram14_run0 : Option (Grid 12) := box6980_0_gram14_run0Rows.map Grid.ofRows
private theorem box6980_0_gram14_run0_eq : (box6980_0_gram13_left.bind (run row6980Orientation.signs 8 0x3275827021703210928672858265816570635072503176216521a27082702170)) = box6980_0_gram14_run0 := by decide +kernel

private def box6980_0_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram14_run0.bind (run row6980Orientation.signs 8 0x32758270217032109286728582658165))).map Grid.toRows)
private def box6980_0_gram14_run8 : Option (Grid 12) := box6980_0_gram14_run8Rows.map Grid.ofRows
private theorem box6980_0_gram14_run8_eq : (box6980_0_gram14_run0.bind (run row6980Orientation.signs 8 0x32758270217032109286728582658165)) = box6980_0_gram14_run8 := by decide +kernel

private theorem box6980_0_gram14_run : box6980_0_gram13_left.bind (run row6980Orientation.signs 16 0x3275827021703210928672858265816570635072503176216521a27082702170) = box6980_0_gram14_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x3275827021703210928672858265816570635072503176216521a27082702170 box6980_0_gram14_run0_eq (box6980_0_gram14_run8_eq)

private def box6980_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram14_run8 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box6980_0_gram14_left : Option (Grid 12) := box6980_0_gram14_leftRows.map Grid.ofRows
private theorem box6980_0_gram14_left_eq : splitChild? row6980Orientation.signs box6980_0_gram14_run8 0 0 3 4 (61246738316794) false = box6980_0_gram14_left := by decide +kernel

private def box6980_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram14_run8 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box6980_0_gram14_right : Option (Grid 12) := box6980_0_gram14_rightRows.map Grid.ofRows
private theorem box6980_0_gram14_right_eq : splitChild? row6980Orientation.signs box6980_0_gram14_run8 0 0 3 4 (61246738316794) true = box6980_0_gram14_right := by decide +kernel

private def box6980_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram14_left.bind (run row6980Orientation.signs 6 0xa571a1747421423042104031))).map Grid.toRows)
private def box6980_0_gram15_run0 : Option (Grid 12) := box6980_0_gram15_run0Rows.map Grid.ofRows
private theorem box6980_0_gram15_run0_eq : (box6980_0_gram14_left.bind (run row6980Orientation.signs 6 0xa571a1747421423042104031)) = box6980_0_gram15_run0 := by decide +kernel

private theorem box6980_0_gram15_run : box6980_0_gram14_left.bind (run row6980Orientation.signs 6 0xa571a1747421423042104031) = box6980_0_gram15_run0 :=
  box6980_0_gram15_run0_eq

private def box6980_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram15_run0 0 0 1 5 (-18200369388025) false).map Grid.toRows)
private def box6980_0_gram15_left : Option (Grid 12) := box6980_0_gram15_leftRows.map Grid.ofRows
private theorem box6980_0_gram15_left_eq : splitChild? row6980Orientation.signs box6980_0_gram15_run0 0 0 1 5 (-18200369388025) false = box6980_0_gram15_left := by decide +kernel

private def box6980_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_0_gram15_run0 0 0 1 5 (-18200369388025) true).map Grid.toRows)
private def box6980_0_gram15_right : Option (Grid 12) := box6980_0_gram15_rightRows.map Grid.ofRows
private theorem box6980_0_gram15_right_eq : splitChild? row6980Orientation.signs box6980_0_gram15_run0 0 0 1 5 (-18200369388025) true = box6980_0_gram15_right := by decide +kernel

private def box6980_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram15_left.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371a651a25132515031762165217421827042302130b5865186a571725132516521))).map Grid.toRows)
private def box6980_0_gram16_run0 : Option (Grid 12) := box6980_0_gram16_run0Rows.map Grid.ofRows
private theorem box6980_0_gram16_run0_eq : (box6980_0_gram15_left.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371a651a25132515031762165217421827042302130b5865186a571725132516521)) = box6980_0_gram16_run0 := by decide +kernel

private def box6980_0_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run0.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371a651a251325150317621652174218270))).map Grid.toRows)
private def box6980_0_gram16_run8 : Option (Grid 12) := box6980_0_gram16_run8Rows.map Grid.ofRows
private theorem box6980_0_gram16_run8_eq : (box6980_0_gram16_run0.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371a651a251325150317621652174218270)) = box6980_0_gram16_run8 := by decide +kernel

private def box6980_0_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run8.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371))).map Grid.toRows)
private def box6980_0_gram16_run16 : Option (Grid 12) := box6980_0_gram16_run16Rows.map Grid.ofRows
private theorem box6980_0_gram16_run16_eq : (box6980_0_gram16_run8.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371)) = box6980_0_gram16_run16 := by decide +kernel

private def box6980_0_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run16.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4))).map Grid.toRows)
private def box6980_0_gram16_run24 : Option (Grid 12) := box6980_0_gram16_run24Rows.map Grid.ofRows
private theorem box6980_0_gram16_run24_eq : (box6980_0_gram16_run16.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4)) = box6980_0_gram16_run24 := by decide +kernel

private def box6980_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run24.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a87082704230))).map Grid.toRows)
private def box6980_0_gram16_run32 : Option (Grid 12) := box6980_0_gram16_run32Rows.map Grid.ofRows
private theorem box6980_0_gram16_run32_eq : (box6980_0_gram16_run24.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a87082704230)) = box6980_0_gram16_run32 := by decide +kernel

private def box6980_0_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run32.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031))).map Grid.toRows)
private def box6980_0_gram16_run40 : Option (Grid 12) := box6980_0_gram16_run40Rows.map Grid.ofRows
private theorem box6980_0_gram16_run40_eq : (box6980_0_gram16_run32.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031)) = box6980_0_gram16_run40 := by decide +kernel

private def box6980_0_gram16_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run40.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571))).map Grid.toRows)
private def box6980_0_gram16_run48 : Option (Grid 12) := box6980_0_gram16_run48Rows.map Grid.ofRows
private theorem box6980_0_gram16_run48_eq : (box6980_0_gram16_run40.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571)) = box6980_0_gram16_run48 := by decide +kernel

private def box6980_0_gram16_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run48.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063))).map Grid.toRows)
private def box6980_0_gram16_run56 : Option (Grid 12) := box6980_0_gram16_run56Rows.map Grid.ofRows
private theorem box6980_0_gram16_run56_eq : (box6980_0_gram16_run48.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063)) = box6980_0_gram16_run56 := by decide +kernel

private def box6980_0_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run56.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186))).map Grid.toRows)
private def box6980_0_gram16_run64 : Option (Grid 12) := box6980_0_gram16_run64Rows.map Grid.ofRows
private theorem box6980_0_gram16_run64_eq : (box6980_0_gram16_run56.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186)) = box6980_0_gram16_run64 := by decide +kernel

private def box6980_0_gram16_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run64.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0))).map Grid.toRows)
private def box6980_0_gram16_run72 : Option (Grid 12) := box6980_0_gram16_run72Rows.map Grid.ofRows
private theorem box6980_0_gram16_run72_eq : (box6980_0_gram16_run64.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0)) = box6980_0_gram16_run72 := by decide +kernel

private def box6980_0_gram16_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run72.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651))).map Grid.toRows)
private def box6980_0_gram16_run80 : Option (Grid 12) := box6980_0_gram16_run80Rows.map Grid.ofRows
private theorem box6980_0_gram16_run80_eq : (box6980_0_gram16_run72.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651)) = box6980_0_gram16_run80 := by decide +kernel

private def box6980_0_gram16_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run80.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a174867370637153))).map Grid.toRows)
private def box6980_0_gram16_run88 : Option (Grid 12) := box6980_0_gram16_run88Rows.map Grid.ofRows
private theorem box6980_0_gram16_run88_eq : (box6980_0_gram16_run80.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a174867370637153)) = box6980_0_gram16_run88 := by decide +kernel

private def box6980_0_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run88.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b286))).map Grid.toRows)
private def box6980_0_gram16_run96 : Option (Grid 12) := box6980_0_gram16_run96Rows.map Grid.ofRows
private theorem box6980_0_gram16_run96_eq : (box6980_0_gram16_run88.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b286)) = box6980_0_gram16_run96 := by decide +kernel

private def box6980_0_gram16_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run96.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a2617251))).map Grid.toRows)
private def box6980_0_gram16_run104 : Option (Grid 12) := box6980_0_gram16_run104Rows.map Grid.ofRows
private theorem box6980_0_gram16_run104_eq : (box6980_0_gram16_run96.bind (run row6980Orientation.signs 8 0xb1a4a174b4537153a172b562b162b1525471a2617251)) = box6980_0_gram16_run104 := by decide +kernel

private def box6980_0_gram16_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram16_run104.bind (run row6980Orientation.signs 3 0xb1a4a174b453))).map Grid.toRows)
private def box6980_0_gram16_run112 : Option (Grid 12) := box6980_0_gram16_run112Rows.map Grid.ofRows
private theorem box6980_0_gram16_run112_eq : (box6980_0_gram16_run104.bind (run row6980Orientation.signs 3 0xb1a4a174b453)) = box6980_0_gram16_run112 := by decide +kernel

private theorem box6980_0_gram16_run : box6980_0_gram15_left.bind (run row6980Orientation.signs 115 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371a651a25132515031762165217421827042302130b5865186a571725132516521) = box6980_0_gram16_run112 :=
  run_from_eq row6980Orientation.signs 8 107 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371a651a25132515031762165217421827042302130b5865186a571725132516521 box6980_0_gram16_run0_eq (run_from_eq row6980Orientation.signs 8 99 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371a651a251325150317621652174218270 box6980_0_gram16_run8_eq (run_from_eq row6980Orientation.signs 8 91 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371 box6980_0_gram16_run16_eq (run_from_eq row6980Orientation.signs 8 83 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4 box6980_0_gram16_run24_eq (run_from_eq row6980Orientation.signs 8 75 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a87082704230 box6980_0_gram16_run32_eq (run_from_eq row6980Orientation.signs 8 67 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031 box6980_0_gram16_run40_eq (run_from_eq row6980Orientation.signs 8 59 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571 box6980_0_gram16_run48_eq (run_from_eq row6980Orientation.signs 8 51 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063 box6980_0_gram16_run56_eq (run_from_eq row6980Orientation.signs 8 43 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186 box6980_0_gram16_run64_eq (run_from_eq row6980Orientation.signs 8 35 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0 box6980_0_gram16_run72_eq (run_from_eq row6980Orientation.signs 8 27 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651 box6980_0_gram16_run80_eq (run_from_eq row6980Orientation.signs 8 19 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a174867370637153 box6980_0_gram16_run88_eq (run_from_eq row6980Orientation.signs 8 11 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b286 box6980_0_gram16_run96_eq (run_from_eq row6980Orientation.signs 8 3 0xb1a4a174b4537153a172b562b162b1525471a2617251 box6980_0_gram16_run104_eq (box6980_0_gram16_run112_eq))))))))))))))

def box6980_0_gram16 : Tree 12 := .close 115 0xb1a4a174b4537153a172b562b162b1525471a26172516521532174a021303210b2a7a2b6b2865186a086b3658165a1748673706371536153a172b56260526032a271a071a651725132515031b72176216521532174a0a870827021303210a2b6b586b2865186a086b3768165b1a4a174a87386737063875371536153a372a07260526032a571a271a071a65176517251325180315031b7217621652174215321a8708270423021303210a2b6b2865186a3768165b1a4a1748673706371536153b15260525371a651a25132515031762165217421827042302130b5865186a571725132516521
private theorem box6980_0_gram16_checked : box6980_0_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box6980_0_gram16_run (by decide +kernel)

private def box6980_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram15_right.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a6517251762165217421827021704230a2b6b586b28632758673706387536052a6517651a2517251503165215310))).map Grid.toRows)
private def box6980_0_gram17_run0 : Option (Grid 12) := box6980_0_gram17_run0Rows.map Grid.ofRows
private theorem box6980_0_gram17_run0_eq : (box6980_0_gram15_right.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a6517251762165217421827021704230a2b6b586b28632758673706387536052a6517651a2517251503165215310)) = box6980_0_gram17_run0 := by decide +kernel

private def box6980_0_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run0.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a6517251762165217421827021704230a2b6b586b2863275867370638753))).map Grid.toRows)
private def box6980_0_gram17_run8 : Option (Grid 12) := box6980_0_gram17_run8Rows.map Grid.ofRows
private theorem box6980_0_gram17_run8_eq : (box6980_0_gram17_run0.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a6517251762165217421827021704230a2b6b586b2863275867370638753)) = box6980_0_gram17_run8 := by decide +kernel

private def box6980_0_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run8.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a651725176216521742182702170))).map Grid.toRows)
private def box6980_0_gram17_run16 : Option (Grid 12) := box6980_0_gram17_run16Rows.map Grid.ofRows
private theorem box6980_0_gram17_run16_eq : (box6980_0_gram17_run8.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a651725176216521742182702170)) = box6980_0_gram17_run16 := by decide +kernel

private def box6980_0_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run16.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562))).map Grid.toRows)
private def box6980_0_gram17_run24 : Option (Grid 12) := box6980_0_gram17_run24Rows.map Grid.ofRows
private theorem box6980_0_gram17_run24_eq : (box6980_0_gram17_run16.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562)) = box6980_0_gram17_run24 := by decide +kernel

private def box6980_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run24.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6))).map Grid.toRows)
private def box6980_0_gram17_run32 : Option (Grid 12) := box6980_0_gram17_run32Rows.map Grid.ofRows
private theorem box6980_0_gram17_run32_eq : (box6980_0_gram17_run24.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6)) = box6980_0_gram17_run32 := by decide +kernel

private def box6980_0_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run32.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271))).map Grid.toRows)
private def box6980_0_gram17_run40 : Option (Grid 12) := box6980_0_gram17_run40Rows.map Grid.ofRows
private theorem box6980_0_gram17_run40_eq : (box6980_0_gram17_run32.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271)) = box6980_0_gram17_run40 := by decide +kernel

private def box6980_0_gram17_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run40.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a65172512130))).map Grid.toRows)
private def box6980_0_gram17_run48 : Option (Grid 12) := box6980_0_gram17_run48Rows.map Grid.ofRows
private theorem box6980_0_gram17_run48_eq : (box6980_0_gram17_run40.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a65172512130)) = box6980_0_gram17_run48 := by decide +kernel

private def box6980_0_gram17_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run48.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174))).map Grid.toRows)
private def box6980_0_gram17_run56 : Option (Grid 12) := box6980_0_gram17_run56Rows.map Grid.ofRows
private theorem box6980_0_gram17_run56_eq : (box6980_0_gram17_run48.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174)) = box6980_0_gram17_run56 := by decide +kernel

private def box6980_0_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run56.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251))).map Grid.toRows)
private def box6980_0_gram17_run64 : Option (Grid 12) := box6980_0_gram17_run64Rows.map Grid.ofRows
private theorem box6980_0_gram17_run64_eq : (box6980_0_gram17_run56.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251)) = box6980_0_gram17_run64 := by decide +kernel

private def box6980_0_gram17_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run64.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562))).map Grid.toRows)
private def box6980_0_gram17_run72 : Option (Grid 12) := box6980_0_gram17_run72Rows.map Grid.ofRows
private theorem box6980_0_gram17_run72_eq : (box6980_0_gram17_run64.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562)) = box6980_0_gram17_run72 := by decide +kernel

private def box6980_0_gram17_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run72.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a521))).map Grid.toRows)
private def box6980_0_gram17_run80 : Option (Grid 12) := box6980_0_gram17_run80Rows.map Grid.ofRows
private theorem box6980_0_gram17_run80_eq : (box6980_0_gram17_run72.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a521)) = box6980_0_gram17_run80 := by decide +kernel

private def box6980_0_gram17_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram17_run80.bind (run row6980Orientation.signs 6 0xb1a4a174a172b16274a0b430))).map Grid.toRows)
private def box6980_0_gram17_run88 : Option (Grid 12) := box6980_0_gram17_run88Rows.map Grid.ofRows
private theorem box6980_0_gram17_run88_eq : (box6980_0_gram17_run80.bind (run row6980Orientation.signs 6 0xb1a4a174a172b16274a0b430)) = box6980_0_gram17_run88 := by decide +kernel

private theorem box6980_0_gram17_run : box6980_0_gram15_right.bind (run row6980Orientation.signs 94 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a6517251762165217421827021704230a2b6b586b28632758673706387536052a6517651a2517251503165215310) = box6980_0_gram17_run88 :=
  run_from_eq row6980Orientation.signs 8 86 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a6517251762165217421827021704230a2b6b586b28632758673706387536052a6517651a2517251503165215310 box6980_0_gram17_run0_eq (run_from_eq row6980Orientation.signs 8 78 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a6517251762165217421827021704230a2b6b586b2863275867370638753 box6980_0_gram17_run8_eq (run_from_eq row6980Orientation.signs 8 70 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a651725176216521742182702170 box6980_0_gram17_run16_eq (run_from_eq row6980Orientation.signs 8 62 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562 box6980_0_gram17_run24_eq (run_from_eq row6980Orientation.signs 8 54 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6 box6980_0_gram17_run32_eq (run_from_eq row6980Orientation.signs 8 46 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271 box6980_0_gram17_run40_eq (run_from_eq row6980Orientation.signs 8 38 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a65172512130 box6980_0_gram17_run48_eq (run_from_eq row6980Orientation.signs 8 30 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174 box6980_0_gram17_run56_eq (run_from_eq row6980Orientation.signs 8 22 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251 box6980_0_gram17_run64_eq (run_from_eq row6980Orientation.signs 8 14 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562 box6980_0_gram17_run72_eq (run_from_eq row6980Orientation.signs 8 6 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a521 box6980_0_gram17_run80_eq (box6980_0_gram17_run88_eq)))))))))))

def box6980_0_gram17 : Tree 12 := .close 94 0xb1a4a174a172b16274a0b430a2b6b365a072b562b062b5a1b2a1a5216521213053103210a2b63275a172b562b362b162b2a1a571a271a071a6517251605121303210a2b63275b165b1a4a174a172507274a1b2a1a271a651725121303210a2b63275a174a172b2a1a571a271a651725165217421423021303210a2b6b2863275b165b1a4a1748673a172b562b152a6517251762165217421827021704230a2b6b586b28632758673706387536052a6517651a2517251503165215310
private theorem box6980_0_gram17_checked : box6980_0_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box6980_0_gram17_run (by decide +kernel)

def box6980_0_gram15 : Tree 12 := .split 6 0xa571a1747421423042104031 1 5 (-18200369388025) box6980_0_gram16 box6980_0_gram17
private theorem box6980_0_gram15_checked : box6980_0_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box6980_0_gram15_run box6980_0_gram15_left_eq box6980_0_gram15_right_eq box6980_0_gram16_checked box6980_0_gram17_checked

private def box6980_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram14_right.bind (run row6980Orientation.signs 8 0x5432543154215321324043204210429884314031))).map Grid.toRows)
private def box6980_0_gram18_run0 : Option (Grid 12) := box6980_0_gram18_run0Rows.map Grid.ofRows
private theorem box6980_0_gram18_run0_eq : (box6980_0_gram14_right.bind (run row6980Orientation.signs 8 0x5432543154215321324043204210429884314031)) = box6980_0_gram18_run0 := by decide +kernel

private def box6980_0_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram18_run0.bind (run row6980Orientation.signs 2 0x54325431))).map Grid.toRows)
private def box6980_0_gram18_run8 : Option (Grid 12) := box6980_0_gram18_run8Rows.map Grid.ofRows
private theorem box6980_0_gram18_run8_eq : (box6980_0_gram18_run0.bind (run row6980Orientation.signs 2 0x54325431)) = box6980_0_gram18_run8 := by decide +kernel

private theorem box6980_0_gram18_run : box6980_0_gram14_right.bind (run row6980Orientation.signs 10 0x5432543154215321324043204210429884314031) = box6980_0_gram18_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x5432543154215321324043204210429884314031 box6980_0_gram18_run0_eq (box6980_0_gram18_run8_eq)

def box6980_0_gram18 : Tree 12 := .close 10 0x5432543154215321324043204210429884314031
private theorem box6980_0_gram18_checked : box6980_0_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box6980_0_gram18_run (by decide +kernel)

def box6980_0_gram14 : Tree 12 := .split 16 0x3275827021703210928672858265816570635072503176216521a27082702170 3 4 (61246738316794) box6980_0_gram15 box6980_0_gram18
private theorem box6980_0_gram14_checked : box6980_0_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box6980_0_gram14_run box6980_0_gram14_left_eq box6980_0_gram14_right_eq box6980_0_gram15_checked box6980_0_gram18_checked

private def box6980_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram13_right.bind (run row6980Orientation.signs 3 0x312032752175))).map Grid.toRows)
private def box6980_0_gram19_run0 : Option (Grid 12) := box6980_0_gram19_run0Rows.map Grid.ofRows
private theorem box6980_0_gram19_run0_eq : (box6980_0_gram13_right.bind (run row6980Orientation.signs 3 0x312032752175)) = box6980_0_gram19_run0 := by decide +kernel

private theorem box6980_0_gram19_run : box6980_0_gram13_right.bind (run row6980Orientation.signs 3 0x312032752175) = box6980_0_gram19_run0 :=
  box6980_0_gram19_run0_eq

def box6980_0_gram19 : Tree 12 := .close 3 0x312032752175
private theorem box6980_0_gram19_checked : box6980_0_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box6980_0_gram19_run (by decide +kernel)

def box6980_0_gram13 : Tree 12 := .split 7 0x7285826565218270517072858753 1 5 (11096034147704) box6980_0_gram14 box6980_0_gram19
private theorem box6980_0_gram13_checked : box6980_0_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box6980_0_gram13_run box6980_0_gram13_left_eq box6980_0_gram13_right_eq box6980_0_gram14_checked box6980_0_gram19_checked

def box6980_0_gram3 : Tree 12 := .split 0 0x0 3 5 (-83192376072305) box6980_0_gram4 box6980_0_gram13
private theorem box6980_0_gram3_checked : box6980_0_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box6980_0_gram3_run box6980_0_gram3_left_eq box6980_0_gram3_right_eq box6980_0_gram4_checked box6980_0_gram13_checked

private def box6980_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_0_gram2_right.bind (run row6980Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6980_0_gram20_run0 : Option (Grid 12) := box6980_0_gram20_run0Rows.map Grid.ofRows
private theorem box6980_0_gram20_run0_eq : (box6980_0_gram2_right.bind (run row6980Orientation.signs 1 0x3041)) = box6980_0_gram20_run0 := by decide +kernel

private theorem box6980_0_gram20_run : box6980_0_gram2_right.bind (run row6980Orientation.signs 1 0x3041) = box6980_0_gram20_run0 :=
  box6980_0_gram20_run0_eq

def box6980_0_gram20 : Tree 12 := .close 1 0x3041
private theorem box6980_0_gram20_checked : box6980_0_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box6980_0_gram20_run (by decide +kernel)

def box6980_0_gram2 : Tree 12 := .split 0 0x0 3 4 (108883598559678) box6980_0_gram3 box6980_0_gram20
private theorem box6980_0_gram2_checked : box6980_0_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_0_gram2_run box6980_0_gram2_left_eq box6980_0_gram2_right_eq box6980_0_gram3_checked box6980_0_gram20_checked

def box6980_0_gram0 : Tree 12 := .split 19 0x72858270728550728270728582658270728582708261726121303210a07132612170a1747261 1 5 (-47747951084464) box6980_0_gram1 box6980_0_gram2
private theorem box6980_0_gram0_checked : box6980_0_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_0_start = true :=
  Tree.checkToFrom_split_eq box6980_0_gram0_run box6980_0_gram0_left_eq box6980_0_gram0_right_eq box6980_0_gram1_checked box6980_0_gram2_checked

def box6980_0 : CoherenceTree 12 := .box box6980_0_gram0

theorem box6980_0_checked : box6980_0.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box6980_0_gram0)
    box6980_0_start_eq box6980_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
