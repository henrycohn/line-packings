module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box03.Bounds

/-! # Gram checks for row 6980 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram7_right.bind (run row6980Orientation.signs 8 0x7285826565218270517021707285507282707285826582708753))).map Grid.toRows)
private def box6980_3_gram23_run0 : Option (Grid 12) := box6980_3_gram23_run0Rows.map Grid.ofRows
private theorem box6980_3_gram23_run0_eq : (box6980_3_gram7_right.bind (run row6980Orientation.signs 8 0x7285826565218270517021707285507282707285826582708753)) = box6980_3_gram23_run0 := by decide +kernel

private def box6980_3_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram23_run0.bind (run row6980Orientation.signs 5 0x72858265652182705170))).map Grid.toRows)
private def box6980_3_gram23_run8 : Option (Grid 12) := box6980_3_gram23_run8Rows.map Grid.ofRows
private theorem box6980_3_gram23_run8_eq : (box6980_3_gram23_run0.bind (run row6980Orientation.signs 5 0x72858265652182705170)) = box6980_3_gram23_run8 := by decide +kernel

private theorem box6980_3_gram23_run : box6980_3_gram7_right.bind (run row6980Orientation.signs 13 0x7285826565218270517021707285507282707285826582708753) = box6980_3_gram23_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0x7285826565218270517021707285507282707285826582708753 box6980_3_gram23_run0_eq (box6980_3_gram23_run8_eq)

private def box6980_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram23_run8 0 0 1 5 (14429176166782) false).map Grid.toRows)
private def box6980_3_gram23_left : Option (Grid 12) := box6980_3_gram23_leftRows.map Grid.ofRows
private theorem box6980_3_gram23_left_eq : splitChild? row6980Orientation.signs box6980_3_gram23_run8 0 0 1 5 (14429176166782) false = box6980_3_gram23_left := by decide +kernel

private def box6980_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram23_run8 0 0 1 5 (14429176166782) true).map Grid.toRows)
private def box6980_3_gram23_right : Option (Grid 12) := box6980_3_gram23_rightRows.map Grid.ofRows
private theorem box6980_3_gram23_right_eq : splitChild? row6980Orientation.signs box6980_3_gram23_run8 0 0 1 5 (14429176166782) true = box6980_3_gram23_right := by decide +kernel

private def box6980_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram23_left.bind (run row6980Orientation.signs 8 0x816586737063762165212170728582657063762165218270217072857063875353715031762182702170))).map Grid.toRows)
private def box6980_3_gram24_run0 : Option (Grid 12) := box6980_3_gram24_run0Rows.map Grid.ofRows
private theorem box6980_3_gram24_run0_eq : (box6980_3_gram23_left.bind (run row6980Orientation.signs 8 0x816586737063762165212170728582657063762165218270217072857063875353715031762182702170)) = box6980_3_gram24_run0 := by decide +kernel

private def box6980_3_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram24_run0.bind (run row6980Orientation.signs 8 0x8165867370637621652121707285826570637621652182702170))).map Grid.toRows)
private def box6980_3_gram24_run8 : Option (Grid 12) := box6980_3_gram24_run8Rows.map Grid.ofRows
private theorem box6980_3_gram24_run8_eq : (box6980_3_gram24_run0.bind (run row6980Orientation.signs 8 0x8165867370637621652121707285826570637621652182702170)) = box6980_3_gram24_run8 := by decide +kernel

private def box6980_3_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram24_run8.bind (run row6980Orientation.signs 5 0x81658673706376216521))).map Grid.toRows)
private def box6980_3_gram24_run16 : Option (Grid 12) := box6980_3_gram24_run16Rows.map Grid.ofRows
private theorem box6980_3_gram24_run16_eq : (box6980_3_gram24_run8.bind (run row6980Orientation.signs 5 0x81658673706376216521)) = box6980_3_gram24_run16 := by decide +kernel

private theorem box6980_3_gram24_run : box6980_3_gram23_left.bind (run row6980Orientation.signs 21 0x816586737063762165212170728582657063762165218270217072857063875353715031762182702170) = box6980_3_gram24_run16 :=
  run_from_eq row6980Orientation.signs 8 13 0x816586737063762165212170728582657063762165218270217072857063875353715031762182702170 box6980_3_gram24_run0_eq (run_from_eq row6980Orientation.signs 8 5 0x8165867370637621652121707285826570637621652182702170 box6980_3_gram24_run8_eq (box6980_3_gram24_run16_eq))

private def box6980_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram24_run16 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box6980_3_gram24_left : Option (Grid 12) := box6980_3_gram24_leftRows.map Grid.ofRows
private theorem box6980_3_gram24_left_eq : splitChild? row6980Orientation.signs box6980_3_gram24_run16 0 0 3 4 (63937605559042) false = box6980_3_gram24_left := by decide +kernel

private def box6980_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram24_run16 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box6980_3_gram24_right : Option (Grid 12) := box6980_3_gram24_rightRows.map Grid.ofRows
private theorem box6980_3_gram24_right_eq : splitChild? row6980Orientation.signs box6980_3_gram24_run16 0 0 3 4 (63937605559042) true = box6980_3_gram24_right := by decide +kernel

private def box6980_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram24_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_3_gram25_run0 : Option (Grid 12) := box6980_3_gram25_run0Rows.map Grid.ofRows
private theorem box6980_3_gram25_run0_eq : (box6980_3_gram24_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_3_gram25_run0 := by decide +kernel

private theorem box6980_3_gram25_run : box6980_3_gram24_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_3_gram25_run0 :=
  box6980_3_gram25_run0_eq

private def box6980_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram25_run0 0 0 3 5 (-53038416475745) false).map Grid.toRows)
private def box6980_3_gram25_left : Option (Grid 12) := box6980_3_gram25_leftRows.map Grid.ofRows
private theorem box6980_3_gram25_left_eq : splitChild? row6980Orientation.signs box6980_3_gram25_run0 0 0 3 5 (-53038416475745) false = box6980_3_gram25_left := by decide +kernel

private def box6980_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram25_run0 0 0 3 5 (-53038416475745) true).map Grid.toRows)
private def box6980_3_gram25_right : Option (Grid 12) := box6980_3_gram25_rightRows.map Grid.ofRows
private theorem box6980_3_gram25_right_eq : splitChild? row6980Orientation.signs box6980_3_gram25_run0 0 0 3 5 (-53038416475745) true = box6980_3_gram25_right := by decide +kernel

private def box6980_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram25_left.bind (run row6980Orientation.signs 2 0x42108753))).map Grid.toRows)
private def box6980_3_gram26_run0 : Option (Grid 12) := box6980_3_gram26_run0Rows.map Grid.ofRows
private theorem box6980_3_gram26_run0_eq : (box6980_3_gram25_left.bind (run row6980Orientation.signs 2 0x42108753)) = box6980_3_gram26_run0 := by decide +kernel

private theorem box6980_3_gram26_run : box6980_3_gram25_left.bind (run row6980Orientation.signs 2 0x42108753) = box6980_3_gram26_run0 :=
  box6980_3_gram26_run0_eq

private def box6980_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram26_run0 0 0 1 5 (-12854905788771) false).map Grid.toRows)
private def box6980_3_gram26_left : Option (Grid 12) := box6980_3_gram26_leftRows.map Grid.ofRows
private theorem box6980_3_gram26_left_eq : splitChild? row6980Orientation.signs box6980_3_gram26_run0 0 0 1 5 (-12854905788771) false = box6980_3_gram26_left := by decide +kernel

private def box6980_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram26_run0 0 0 1 5 (-12854905788771) true).map Grid.toRows)
private def box6980_3_gram26_right : Option (Grid 12) := box6980_3_gram26_rightRows.map Grid.ofRows
private theorem box6980_3_gram26_right_eq : splitChild? row6980Orientation.signs box6980_3_gram26_run0 0 0 1 5 (-12854905788771) true = box6980_3_gram26_right := by decide +kernel

private def box6980_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram26_left.bind (run row6980Orientation.signs 8 0x8165867370636153a57176216521213032107251325121303210a1746153325165217421a270423021303210a071325121303210a174725171537052605232515031))).map Grid.toRows)
private def box6980_3_gram27_run0 : Option (Grid 12) := box6980_3_gram27_run0Rows.map Grid.ofRows
private theorem box6980_3_gram27_run0_eq : (box6980_3_gram26_left.bind (run row6980Orientation.signs 8 0x8165867370636153a57176216521213032107251325121303210a1746153325165217421a270423021303210a071325121303210a174725171537052605232515031)) = box6980_3_gram27_run0 := by decide +kernel

private def box6980_3_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram27_run0.bind (run row6980Orientation.signs 8 0x8165867370636153a57176216521213032107251325121303210a1746153325165217421a270423021303210a07132512130))).map Grid.toRows)
private def box6980_3_gram27_run8 : Option (Grid 12) := box6980_3_gram27_run8Rows.map Grid.ofRows
private theorem box6980_3_gram27_run8_eq : (box6980_3_gram27_run0.bind (run row6980Orientation.signs 8 0x8165867370636153a57176216521213032107251325121303210a1746153325165217421a270423021303210a07132512130)) = box6980_3_gram27_run8 := by decide +kernel

private def box6980_3_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram27_run8.bind (run row6980Orientation.signs 8 0x8165867370636153a57176216521213032107251325121303210a174615332516521))).map Grid.toRows)
private def box6980_3_gram27_run16 : Option (Grid 12) := box6980_3_gram27_run16Rows.map Grid.ofRows
private theorem box6980_3_gram27_run16_eq : (box6980_3_gram27_run8.bind (run row6980Orientation.signs 8 0x8165867370636153a57176216521213032107251325121303210a174615332516521)) = box6980_3_gram27_run16 := by decide +kernel

private def box6980_3_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram27_run16.bind (run row6980Orientation.signs 8 0x8165867370636153a5717621652121303210))).map Grid.toRows)
private def box6980_3_gram27_run24 : Option (Grid 12) := box6980_3_gram27_run24Rows.map Grid.ofRows
private theorem box6980_3_gram27_run24_eq : (box6980_3_gram27_run16.bind (run row6980Orientation.signs 8 0x8165867370636153a5717621652121303210)) = box6980_3_gram27_run24 := by decide +kernel

private def box6980_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram27_run24.bind (run row6980Orientation.signs 1 0x8165))).map Grid.toRows)
private def box6980_3_gram27_run32 : Option (Grid 12) := box6980_3_gram27_run32Rows.map Grid.ofRows
private theorem box6980_3_gram27_run32_eq : (box6980_3_gram27_run24.bind (run row6980Orientation.signs 1 0x8165)) = box6980_3_gram27_run32 := by decide +kernel

private theorem box6980_3_gram27_run : box6980_3_gram26_left.bind (run row6980Orientation.signs 33 0x8165867370636153a57176216521213032107251325121303210a1746153325165217421a270423021303210a071325121303210a174725171537052605232515031) = box6980_3_gram27_run32 :=
  run_from_eq row6980Orientation.signs 8 25 0x8165867370636153a57176216521213032107251325121303210a1746153325165217421a270423021303210a071325121303210a174725171537052605232515031 box6980_3_gram27_run0_eq (run_from_eq row6980Orientation.signs 8 17 0x8165867370636153a57176216521213032107251325121303210a1746153325165217421a270423021303210a07132512130 box6980_3_gram27_run8_eq (run_from_eq row6980Orientation.signs 8 9 0x8165867370636153a57176216521213032107251325121303210a174615332516521 box6980_3_gram27_run16_eq (run_from_eq row6980Orientation.signs 8 1 0x8165867370636153a5717621652121303210 box6980_3_gram27_run24_eq (box6980_3_gram27_run32_eq))))

private def box6980_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram27_run32 0 0 3 4 (40382935357842) false).map Grid.toRows)
private def box6980_3_gram27_left : Option (Grid 12) := box6980_3_gram27_leftRows.map Grid.ofRows
private theorem box6980_3_gram27_left_eq : splitChild? row6980Orientation.signs box6980_3_gram27_run32 0 0 3 4 (40382935357842) false = box6980_3_gram27_left := by decide +kernel

private def box6980_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram27_run32 0 0 3 4 (40382935357842) true).map Grid.toRows)
private def box6980_3_gram27_right : Option (Grid 12) := box6980_3_gram27_rightRows.map Grid.ofRows
private theorem box6980_3_gram27_right_eq : splitChild? row6980Orientation.signs box6980_3_gram27_run32 0 0 3 4 (40382935357842) true = box6980_3_gram27_right := by decide +kernel

private def box6980_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram27_left.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651a251725132519341924174315431803140317621652174218270423021303210))).map Grid.toRows)
private def box6980_3_gram28_run0 : Option (Grid 12) := box6980_3_gram28_run0Rows.map Grid.ofRows
private theorem box6980_3_gram28_run0_eq : (box6980_3_gram27_left.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651a251725132519341924174315431803140317621652174218270423021303210)) = box6980_3_gram28_run0 := by decide +kernel

private def box6980_3_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run0.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651a2517251325193419241743154318031))).map Grid.toRows)
private def box6980_3_gram28_run8 : Option (Grid 12) := box6980_3_gram28_run8Rows.map Grid.ofRows
private theorem box6980_3_gram28_run8_eq : (box6980_3_gram28_run0.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651a2517251325193419241743154318031)) = box6980_3_gram28_run8 := by decide +kernel

private def box6980_3_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run8.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651))).map Grid.toRows)
private def box6980_3_gram28_run16 : Option (Grid 12) := box6980_3_gram28_run16Rows.map Grid.ofRows
private theorem box6980_3_gram28_run16_eq : (box6980_3_gram28_run8.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651)) = box6980_3_gram28_run16 := by decide +kernel

private def box6980_3_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run16.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071))).map Grid.toRows)
private def box6980_3_gram28_run24 : Option (Grid 12) := box6980_3_gram28_run24Rows.map Grid.ofRows
private theorem box6980_3_gram28_run24_eq : (box6980_3_gram28_run16.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071)) = box6980_3_gram28_run24 := by decide +kernel

private def box6980_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run24.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a873867370636153))).map Grid.toRows)
private def box6980_3_gram28_run32 : Option (Grid 12) := box6980_3_gram28_run32Rows.map Grid.ofRows
private theorem box6980_3_gram28_run32_eq : (box6980_3_gram28_run24.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a873867370636153)) = box6980_3_gram28_run32 := by decide +kernel

private def box6980_3_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run32.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0))).map Grid.toRows)
private def box6980_3_gram28_run40 : Option (Grid 12) := box6980_3_gram28_run40Rows.map Grid.ofRows
private theorem box6980_3_gram28_run40_eq : (box6980_3_gram28_run32.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0)) = box6980_3_gram28_run40 := by decide +kernel

private def box6980_3_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run40.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a651))).map Grid.toRows)
private def box6980_3_gram28_run48 : Option (Grid 12) := box6980_3_gram28_run48Rows.map Grid.ofRows
private theorem box6980_3_gram28_run48_eq : (box6980_3_gram28_run40.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a651)) = box6980_3_gram28_run48 := by decide +kernel

private def box6980_3_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run48.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571))).map Grid.toRows)
private def box6980_3_gram28_run56 : Option (Grid 12) := box6980_3_gram28_run56Rows.map Grid.ofRows
private theorem box6980_3_gram28_run56_eq : (box6980_3_gram28_run48.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571)) = box6980_3_gram28_run56 := by decide +kernel

private def box6980_3_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run56.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086))).map Grid.toRows)
private def box6980_3_gram28_run64 : Option (Grid 12) := box6980_3_gram28_run64Rows.map Grid.ofRows
private theorem box6980_3_gram28_run64_eq : (box6980_3_gram28_run56.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086)) = box6980_3_gram28_run64 := by decide +kernel

private def box6980_3_gram28_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run64.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a174))).map Grid.toRows)
private def box6980_3_gram28_run72 : Option (Grid 12) := box6980_3_gram28_run72Rows.map Grid.ofRows
private theorem box6980_3_gram28_run72_eq : (box6980_3_gram28_run64.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a174)) = box6980_3_gram28_run72 := by decide +kernel

private def box6980_3_gram28_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run72.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471))).map Grid.toRows)
private def box6980_3_gram28_run80 : Option (Grid 12) := box6980_3_gram28_run80Rows.map Grid.ofRows
private theorem box6980_3_gram28_run80_eq : (box6980_3_gram28_run72.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471)) = box6980_3_gram28_run80 := by decide +kernel

private def box6980_3_gram28_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run80.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a0))).map Grid.toRows)
private def box6980_3_gram28_run88 : Option (Grid 12) := box6980_3_gram28_run88Rows.map Grid.ofRows
private theorem box6980_3_gram28_run88_eq : (box6980_3_gram28_run80.bind (run row6980Orientation.signs 8 0xa08697859543917254719271a0719071a65174a0)) = box6980_3_gram28_run88 := by decide +kernel

private def box6980_3_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_run88.bind (run row6980Orientation.signs 2 0xa0869785))).map Grid.toRows)
private def box6980_3_gram28_run96 : Option (Grid 12) := box6980_3_gram28_run96Rows.map Grid.ofRows
private theorem box6980_3_gram28_run96_eq : (box6980_3_gram28_run88.bind (run row6980Orientation.signs 2 0xa0869785)) = box6980_3_gram28_run96 := by decide +kernel

private theorem box6980_3_gram28_run : box6980_3_gram27_left.bind (run row6980Orientation.signs 98 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651a251725132519341924174315431803140317621652174218270423021303210) = box6980_3_gram28_run96 :=
  run_from_eq row6980Orientation.signs 8 90 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651a251725132519341924174315431803140317621652174218270423021303210 box6980_3_gram28_run0_eq (run_from_eq row6980Orientation.signs 8 82 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651a2517251325193419241743154318031 box6980_3_gram28_run8_eq (run_from_eq row6980Orientation.signs 8 74 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651 box6980_3_gram28_run16_eq (run_from_eq row6980Orientation.signs 8 66 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071 box6980_3_gram28_run24_eq (run_from_eq row6980Orientation.signs 8 58 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a873867370636153 box6980_3_gram28_run32_eq (run_from_eq row6980Orientation.signs 8 50 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0 box6980_3_gram28_run40_eq (run_from_eq row6980Orientation.signs 8 42 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a651 box6980_3_gram28_run48_eq (run_from_eq row6980Orientation.signs 8 34 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571 box6980_3_gram28_run56_eq (run_from_eq row6980Orientation.signs 8 26 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086 box6980_3_gram28_run64_eq (run_from_eq row6980Orientation.signs 8 18 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a174 box6980_3_gram28_run72_eq (run_from_eq row6980Orientation.signs 8 10 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471 box6980_3_gram28_run80_eq (run_from_eq row6980Orientation.signs 8 2 0xa08697859543917254719271a0719071a65174a0 box6980_3_gram28_run88_eq (box6980_3_gram28_run96_eq))))))))))))

private def box6980_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram28_run96 0 0 3 5 (-67637704962969) false).map Grid.toRows)
private def box6980_3_gram28_left : Option (Grid 12) := box6980_3_gram28_leftRows.map Grid.ofRows
private theorem box6980_3_gram28_left_eq : splitChild? row6980Orientation.signs box6980_3_gram28_run96 0 0 3 5 (-67637704962969) false = box6980_3_gram28_left := by decide +kernel

private def box6980_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_3_gram28_run96 0 0 3 5 (-67637704962969) true).map Grid.toRows)
private def box6980_3_gram28_right : Option (Grid 12) := box6980_3_gram28_rightRows.map Grid.ofRows
private theorem box6980_3_gram28_right_eq : splitChild? row6980Orientation.signs box6980_3_gram28_run96 0 0 3 5 (-67637704962969) true = box6980_3_gram28_right := by decide +kernel

private def box6980_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_left.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a17451837063875386537653815371536153954391729381a571547192719071543174a09780))).map Grid.toRows)
private def box6980_3_gram29_run0 : Option (Grid 12) := box6980_3_gram29_run0Rows.map Grid.ofRows
private theorem box6980_3_gram29_run0_eq : (box6980_3_gram28_left.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a17451837063875386537653815371536153954391729381a571547192719071543174a09780)) = box6980_3_gram29_run0 := by decide +kernel

private def box6980_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram29_run0.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a1745183706387538653765381537153615395439172))).map Grid.toRows)
private def box6980_3_gram29_run8 : Option (Grid 12) := box6980_3_gram29_run8Rows.map Grid.ofRows
private theorem box6980_3_gram29_run8_eq : (box6980_3_gram29_run0.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a1745183706387538653765381537153615395439172)) = box6980_3_gram29_run8 := by decide +kernel

private def box6980_3_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram29_run8.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a17451837063))).map Grid.toRows)
private def box6980_3_gram29_run16 : Option (Grid 12) := box6980_3_gram29_run16Rows.map Grid.ofRows
private theorem box6980_3_gram29_run16_eq : (box6980_3_gram29_run8.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a17451837063)) = box6980_3_gram29_run16 := by decide +kernel

private def box6980_3_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram29_run16.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a651725132515431803150316521))).map Grid.toRows)
private def box6980_3_gram29_run24 : Option (Grid 12) := box6980_3_gram29_run24Rows.map Grid.ofRows
private theorem box6980_3_gram29_run24_eq : (box6980_3_gram29_run16.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a651725132515431803150316521)) = box6980_3_gram29_run24 := by decide +kernel

private def box6980_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram29_run24.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a071))).map Grid.toRows)
private def box6980_3_gram29_run32 : Option (Grid 12) := box6980_3_gram29_run32Rows.map Grid.ofRows
private theorem box6980_3_gram29_run32_eq : (box6980_3_gram29_run24.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a071)) = box6980_3_gram29_run32 := by decide +kernel

private def box6980_3_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram29_run32.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a172))).map Grid.toRows)
private def box6980_3_gram29_run40 : Option (Grid 12) := box6980_3_gram29_run40Rows.map Grid.ofRows
private theorem box6980_3_gram29_run40_eq : (box6980_3_gram29_run32.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a172)) = box6980_3_gram29_run40 := by decide +kernel

private def box6980_3_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram29_run40.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598))).map Grid.toRows)
private def box6980_3_gram29_run48 : Option (Grid 12) := box6980_3_gram29_run48Rows.map Grid.ofRows
private theorem box6980_3_gram29_run48_eq : (box6980_3_gram29_run40.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598)) = box6980_3_gram29_run48 := by decide +kernel

private def box6980_3_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram29_run48.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a261))).map Grid.toRows)
private def box6980_3_gram29_run56 : Option (Grid 12) := box6980_3_gram29_run56Rows.map Grid.ofRows
private theorem box6980_3_gram29_run56_eq : (box6980_3_gram29_run48.bind (run row6980Orientation.signs 8 0xb165b1a4b194a1946153a1729172b562a261)) = box6980_3_gram29_run56 := by decide +kernel

private def box6980_3_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram29_run56.bind (run row6980Orientation.signs 1 0xb165))).map Grid.toRows)
private def box6980_3_gram29_run64 : Option (Grid 12) := box6980_3_gram29_run64Rows.map Grid.ofRows
private theorem box6980_3_gram29_run64_eq : (box6980_3_gram29_run56.bind (run row6980Orientation.signs 1 0xb165)) = box6980_3_gram29_run64 := by decide +kernel

private theorem box6980_3_gram29_run : box6980_3_gram28_left.bind (run row6980Orientation.signs 65 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a17451837063875386537653815371536153954391729381a571547192719071543174a09780) = box6980_3_gram29_run64 :=
  run_from_eq row6980Orientation.signs 8 57 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a17451837063875386537653815371536153954391729381a571547192719071543174a09780 box6980_3_gram29_run0_eq (run_from_eq row6980Orientation.signs 8 49 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a1745183706387538653765381537153615395439172 box6980_3_gram29_run8_eq (run_from_eq row6980Orientation.signs 8 41 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a17451837063 box6980_3_gram29_run16_eq (run_from_eq row6980Orientation.signs 8 33 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a651725132515431803150316521 box6980_3_gram29_run24_eq (run_from_eq row6980Orientation.signs 8 25 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a071 box6980_3_gram29_run32_eq (run_from_eq row6980Orientation.signs 8 17 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a172 box6980_3_gram29_run40_eq (run_from_eq row6980Orientation.signs 8 9 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598 box6980_3_gram29_run48_eq (run_from_eq row6980Orientation.signs 8 1 0xb165b1a4b194a1946153a1729172b562a261 box6980_3_gram29_run56_eq (box6980_3_gram29_run64_eq))))))))

def box6980_3_gram29 : Tree 12 := .close 65 0xb165b1a4b194a1946153a1729172b562a26172516521a9809780a870b4702170b598b7a6a17470637653715361539543a1729072b06260526032938154719271a0719071a65172513251543180315031652174a09780b286a0869785a17451837063875386537653815371536153954391729381a571547192719071543174a09780
private theorem box6980_3_gram29_checked : box6980_3_gram29.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box6980_3_gram29_run (by decide +kernel)

private def box6980_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram28_right.bind (run row6980Orientation.signs 3 0x205350323251))).map Grid.toRows)
private def box6980_3_gram30_run0 : Option (Grid 12) := box6980_3_gram30_run0Rows.map Grid.ofRows
private theorem box6980_3_gram30_run0_eq : (box6980_3_gram28_right.bind (run row6980Orientation.signs 3 0x205350323251)) = box6980_3_gram30_run0 := by decide +kernel

private theorem box6980_3_gram30_run : box6980_3_gram28_right.bind (run row6980Orientation.signs 3 0x205350323251) = box6980_3_gram30_run0 :=
  box6980_3_gram30_run0_eq

def box6980_3_gram30 : Tree 12 := .close 3 0x205350323251
private theorem box6980_3_gram30_checked : box6980_3_gram30.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box6980_3_gram30_run (by decide +kernel)

def box6980_3_gram28 : Tree 12 := .split 98 0xa08697859543917254719271a0719071a65174a09780a870a0869785a1749543a5715471a0719071a65174a0a870a0869785a1749543a172a5715471a07174a0a870a086a174a071a65174a0a870a086a174a571a071904174a0a870a2b6a086a174a65174a0a870a0869381a571a071a17474a0a870a086a8708165a8738673706361539143a372a172a07260329381a271a071a2b6b286a376a174914390435072a651a251725132519341924174315431803140317621652174218270423021303210 3 5 (-67637704962969) box6980_3_gram29 box6980_3_gram30
private theorem box6980_3_gram28_checked : box6980_3_gram28.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box6980_3_gram28_run box6980_3_gram28_left_eq box6980_3_gram28_right_eq box6980_3_gram29_checked box6980_3_gram30_checked

private def box6980_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram27_right.bind (run row6980Orientation.signs 8 0x5432435154315421324042305420432042988265325192418431403165218270))).map Grid.toRows)
private def box6980_3_gram31_run0 : Option (Grid 12) := box6980_3_gram31_run0Rows.map Grid.ofRows
private theorem box6980_3_gram31_run0_eq : (box6980_3_gram27_right.bind (run row6980Orientation.signs 8 0x5432435154315421324042305420432042988265325192418431403165218270)) = box6980_3_gram31_run0 := by decide +kernel

private def box6980_3_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram31_run0.bind (run row6980Orientation.signs 8 0x54324351543154213240423054204320))).map Grid.toRows)
private def box6980_3_gram31_run8 : Option (Grid 12) := box6980_3_gram31_run8Rows.map Grid.ofRows
private theorem box6980_3_gram31_run8_eq : (box6980_3_gram31_run0.bind (run row6980Orientation.signs 8 0x54324351543154213240423054204320)) = box6980_3_gram31_run8 := by decide +kernel

private theorem box6980_3_gram31_run : box6980_3_gram27_right.bind (run row6980Orientation.signs 16 0x5432435154315421324042305420432042988265325192418431403165218270) = box6980_3_gram31_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x5432435154315421324042305420432042988265325192418431403165218270 box6980_3_gram31_run0_eq (box6980_3_gram31_run8_eq)

def box6980_3_gram31 : Tree 12 := .close 16 0x5432435154315421324042305420432042988265325192418431403165218270
private theorem box6980_3_gram31_checked : box6980_3_gram31.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box6980_3_gram31_run (by decide +kernel)

def box6980_3_gram27 : Tree 12 := .split 33 0x8165867370636153a57176216521213032107251325121303210a1746153325165217421a270423021303210a071325121303210a174725171537052605232515031 3 4 (40382935357842) box6980_3_gram28 box6980_3_gram31
private theorem box6980_3_gram27_checked : box6980_3_gram27.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box6980_3_gram27_run box6980_3_gram27_left_eq box6980_3_gram27_right_eq box6980_3_gram28_checked box6980_3_gram31_checked

private def box6980_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram26_right.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562b1527152765172516521742121704230b5863275706361536052765172515031))).map Grid.toRows)
private def box6980_3_gram32_run0 : Option (Grid 12) := box6980_3_gram32_run0Rows.map Grid.ofRows
private theorem box6980_3_gram32_run0_eq : (box6980_3_gram26_right.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562b1527152765172516521742121704230b5863275706361536052765172515031)) = box6980_3_gram32_run0 := by decide +kernel

private def box6980_3_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run0.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562b1527152765172516521742121704230))).map Grid.toRows)
private def box6980_3_gram32_run8 : Option (Grid 12) := box6980_3_gram32_run8Rows.map Grid.ofRows
private theorem box6980_3_gram32_run8_eq : (box6980_3_gram32_run0.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562b1527152765172516521742121704230)) = box6980_3_gram32_run8 := by decide +kernel

private def box6980_3_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run8.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562))).map Grid.toRows)
private def box6980_3_gram32_run16 : Option (Grid 12) := box6980_3_gram32_run16Rows.map Grid.ofRows
private theorem box6980_3_gram32_run16_eq : (box6980_3_gram32_run8.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562)) = box6980_3_gram32_run16 := by decide +kernel

private def box6980_3_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run16.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571))).map Grid.toRows)
private def box6980_3_gram32_run24 : Option (Grid 12) := box6980_3_gram32_run24Rows.map Grid.ofRows
private theorem box6980_3_gram32_run24_eq : (box6980_3_gram32_run16.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571)) = box6980_3_gram32_run24 := by decide +kernel

private def box6980_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run24.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a25172517621))).map Grid.toRows)
private def box6980_3_gram32_run32 : Option (Grid 12) := box6980_3_gram32_run32Rows.map Grid.ofRows
private theorem box6980_3_gram32_run32_eq : (box6980_3_gram32_run24.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a25172517621)) = box6980_3_gram32_run32 := by decide +kernel

private def box6980_3_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run32.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174))).map Grid.toRows)
private def box6980_3_gram32_run40 : Option (Grid 12) := box6980_3_gram32_run40Rows.map Grid.ofRows
private theorem box6980_3_gram32_run40_eq : (box6980_3_gram32_run32.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174)) = box6980_3_gram32_run40 := by decide +kernel

private def box6980_3_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run40.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210))).map Grid.toRows)
private def box6980_3_gram32_run48 : Option (Grid 12) := box6980_3_gram32_run48Rows.map Grid.ofRows
private theorem box6980_3_gram32_run48_eq : (box6980_3_gram32_run40.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210)) = box6980_3_gram32_run48 := by decide +kernel

private def box6980_3_gram32_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run48.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571))).map Grid.toRows)
private def box6980_3_gram32_run56 : Option (Grid 12) := box6980_3_gram32_run56Rows.map Grid.ofRows
private theorem box6980_3_gram32_run56_eq : (box6980_3_gram32_run48.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571)) = box6980_3_gram32_run56 := by decide +kernel

private def box6980_3_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run56.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a873))).map Grid.toRows)
private def box6980_3_gram32_run64 : Option (Grid 12) := box6980_3_gram32_run64Rows.map Grid.ofRows
private theorem box6980_3_gram32_run64_eq : (box6980_3_gram32_run56.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a873)) = box6980_3_gram32_run64 := by decide +kernel

private def box6980_3_gram32_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run64.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621))).map Grid.toRows)
private def box6980_3_gram32_run72 : Option (Grid 12) := box6980_3_gram32_run72Rows.map Grid.ofRows
private theorem box6980_3_gram32_run72_eq : (box6980_3_gram32_run64.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621)) = box6980_3_gram32_run72 := by decide +kernel

private def box6980_3_gram32_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run72.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b562))).map Grid.toRows)
private def box6980_3_gram32_run80 : Option (Grid 12) := box6980_3_gram32_run80Rows.map Grid.ofRows
private theorem box6980_3_gram32_run80_eq : (box6980_3_gram32_run72.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b562)) = box6980_3_gram32_run80 := by decide +kernel

private def box6980_3_gram32_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run80.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6))).map Grid.toRows)
private def box6980_3_gram32_run88 : Option (Grid 12) := box6980_3_gram32_run88Rows.map Grid.ofRows
private theorem box6980_3_gram32_run88_eq : (box6980_3_gram32_run80.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6)) = box6980_3_gram32_run88 := by decide +kernel

private def box6980_3_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run88.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1))).map Grid.toRows)
private def box6980_3_gram32_run96 : Option (Grid 12) := box6980_3_gram32_run96Rows.map Grid.ofRows
private theorem box6980_3_gram32_run96_eq : (box6980_3_gram32_run88.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1)) = box6980_3_gram32_run96 := by decide +kernel

private def box6980_3_gram32_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run96.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210))).map Grid.toRows)
private def box6980_3_gram32_run104 : Option (Grid 12) := box6980_3_gram32_run104Rows.map Grid.ofRows
private theorem box6980_3_gram32_run104_eq : (box6980_3_gram32_run96.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210)) = box6980_3_gram32_run104 := by decide +kernel

private def box6980_3_gram32_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run104.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271))).map Grid.toRows)
private def box6980_3_gram32_run112 : Option (Grid 12) := box6980_3_gram32_run112Rows.map Grid.ofRows
private theorem box6980_3_gram32_run112_eq : (box6980_3_gram32_run104.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271)) = box6980_3_gram32_run112 := by decide +kernel

private def box6980_3_gram32_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run112.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4))).map Grid.toRows)
private def box6980_3_gram32_run120 : Option (Grid 12) := box6980_3_gram32_run120Rows.map Grid.ofRows
private theorem box6980_3_gram32_run120_eq : (box6980_3_gram32_run112.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4)) = box6980_3_gram32_run120 := by decide +kernel

private def box6980_3_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run120.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1))).map Grid.toRows)
private def box6980_3_gram32_run128 : Option (Grid 12) := box6980_3_gram32_run128Rows.map Grid.ofRows
private theorem box6980_3_gram32_run128_eq : (box6980_3_gram32_run120.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1)) = box6980_3_gram32_run128 := by decide +kernel

private def box6980_3_gram32_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run128.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6))).map Grid.toRows)
private def box6980_3_gram32_run136 : Option (Grid 12) := box6980_3_gram32_run136Rows.map Grid.ofRows
private theorem box6980_3_gram32_run136_eq : (box6980_3_gram32_run128.bind (run row6980Orientation.signs 8 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6)) = box6980_3_gram32_run136 := by decide +kernel

private def box6980_3_gram32_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram32_run136.bind (run row6980Orientation.signs 5 0xb1a4a174a172b1627152))).map Grid.toRows)
private def box6980_3_gram32_run144 : Option (Grid 12) := box6980_3_gram32_run144Rows.map Grid.ofRows
private theorem box6980_3_gram32_run144_eq : (box6980_3_gram32_run136.bind (run row6980Orientation.signs 5 0xb1a4a174a172b1627152)) = box6980_3_gram32_run144 := by decide +kernel

private theorem box6980_3_gram32_run : box6980_3_gram26_right.bind (run row6980Orientation.signs 149 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562b1527152765172516521742121704230b5863275706361536052765172515031) = box6980_3_gram32_run144 :=
  run_from_eq row6980Orientation.signs 8 141 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562b1527152765172516521742121704230b5863275706361536052765172515031 box6980_3_gram32_run0_eq (run_from_eq row6980Orientation.signs 8 133 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562b1527152765172516521742121704230 box6980_3_gram32_run8_eq (run_from_eq row6980Orientation.signs 8 125 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562 box6980_3_gram32_run16_eq (run_from_eq row6980Orientation.signs 8 117 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571 box6980_3_gram32_run24_eq (run_from_eq row6980Orientation.signs 8 109 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a25172517621 box6980_3_gram32_run32_eq (run_from_eq row6980Orientation.signs 8 101 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174 box6980_3_gram32_run40_eq (run_from_eq row6980Orientation.signs 8 93 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210 box6980_3_gram32_run48_eq (run_from_eq row6980Orientation.signs 8 85 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571 box6980_3_gram32_run56_eq (run_from_eq row6980Orientation.signs 8 77 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a873 box6980_3_gram32_run64_eq (run_from_eq row6980Orientation.signs 8 69 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621 box6980_3_gram32_run72_eq (run_from_eq row6980Orientation.signs 8 61 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b562 box6980_3_gram32_run80_eq (run_from_eq row6980Orientation.signs 8 53 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6 box6980_3_gram32_run88_eq (run_from_eq row6980Orientation.signs 8 45 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1 box6980_3_gram32_run96_eq (run_from_eq row6980Orientation.signs 8 37 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210 box6980_3_gram32_run104_eq (run_from_eq row6980Orientation.signs 8 29 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271 box6980_3_gram32_run112_eq (run_from_eq row6980Orientation.signs 8 21 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4 box6980_3_gram32_run120_eq (run_from_eq row6980Orientation.signs 8 13 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1 box6980_3_gram32_run128_eq (run_from_eq row6980Orientation.signs 8 5 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6 box6980_3_gram32_run136_eq (box6980_3_gram32_run144_eq))))))))))))))))))

def box6980_3_gram32 : Tree 12 := .close 149 0xb1a4a174a172b16271527132b2a1a271725174a02170b430a2b6b365a172a072b562b362b0627132b5a1b2a1a571a271a071a651a2b63275b1a4a1747063a17271527132b2a1a571a271a651725160517621652174a021303210a2b6a0863275b1a4a17486737063b2a1a571a271a071a6517251762174a0a2b6a086b165b1a4a1748673a1725072b5627152b2a1a571a271a071a65172517621652174a0a870a2b6a086a8702170a87386737063a372a172a07271528052a571a271a071a65172516051762121703210a2b6b286a37632758265b165b1a4a174867370637152a571a651a2517251762165217421a2708270217070637152a571a071725176212170a17470635072b562b1527152765172516521742121704230b5863275706361536052765172515031
private theorem box6980_3_gram32_checked : box6980_3_gram32.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box6980_3_gram32_run (by decide +kernel)

def box6980_3_gram26 : Tree 12 := .split 2 0x42108753 1 5 (-12854905788771) box6980_3_gram27 box6980_3_gram32
private theorem box6980_3_gram26_checked : box6980_3_gram26.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box6980_3_gram26_run box6980_3_gram26_left_eq box6980_3_gram26_right_eq box6980_3_gram27_checked box6980_3_gram32_checked

private def box6980_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram25_right.bind (run row6980Orientation.signs 2 0x31505130))).map Grid.toRows)
private def box6980_3_gram33_run0 : Option (Grid 12) := box6980_3_gram33_run0Rows.map Grid.ofRows
private theorem box6980_3_gram33_run0_eq : (box6980_3_gram25_right.bind (run row6980Orientation.signs 2 0x31505130)) = box6980_3_gram33_run0 := by decide +kernel

private theorem box6980_3_gram33_run : box6980_3_gram25_right.bind (run row6980Orientation.signs 2 0x31505130) = box6980_3_gram33_run0 :=
  box6980_3_gram33_run0_eq

def box6980_3_gram33 : Tree 12 := .close 2 0x31505130
private theorem box6980_3_gram33_checked : box6980_3_gram33.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box6980_3_gram33_run (by decide +kernel)

def box6980_3_gram25 : Tree 12 := .split 1 0x4031 3 5 (-53038416475745) box6980_3_gram26 box6980_3_gram33
private theorem box6980_3_gram25_checked : box6980_3_gram25.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box6980_3_gram25_run box6980_3_gram25_left_eq box6980_3_gram25_right_eq box6980_3_gram26_checked box6980_3_gram33_checked

private def box6980_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram24_right.bind (run row6980Orientation.signs 8 0x40324351324142314031324021305420432042989285327595434351543132404230541042104298928672853275826593845473843140318270))).map Grid.toRows)
private def box6980_3_gram34_run0 : Option (Grid 12) := box6980_3_gram34_run0Rows.map Grid.ofRows
private theorem box6980_3_gram34_run0_eq : (box6980_3_gram24_right.bind (run row6980Orientation.signs 8 0x40324351324142314031324021305420432042989285327595434351543132404230541042104298928672853275826593845473843140318270)) = box6980_3_gram34_run0 := by decide +kernel

private def box6980_3_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram34_run0.bind (run row6980Orientation.signs 8 0x403243513241423140313240213054204320429892853275954343515431324042305410421042989286))).map Grid.toRows)
private def box6980_3_gram34_run8 : Option (Grid 12) := box6980_3_gram34_run8Rows.map Grid.ofRows
private theorem box6980_3_gram34_run8_eq : (box6980_3_gram34_run0.bind (run row6980Orientation.signs 8 0x403243513241423140313240213054204320429892853275954343515431324042305410421042989286)) = box6980_3_gram34_run8 := by decide +kernel

private def box6980_3_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram34_run8.bind (run row6980Orientation.signs 8 0x4032435132414231403132402130542043204298928532759543))).map Grid.toRows)
private def box6980_3_gram34_run16 : Option (Grid 12) := box6980_3_gram34_run16Rows.map Grid.ofRows
private theorem box6980_3_gram34_run16_eq : (box6980_3_gram34_run8.bind (run row6980Orientation.signs 8 0x4032435132414231403132402130542043204298928532759543)) = box6980_3_gram34_run16 := by decide +kernel

private def box6980_3_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram34_run16.bind (run row6980Orientation.signs 5 0x40324351324142314031))).map Grid.toRows)
private def box6980_3_gram34_run24 : Option (Grid 12) := box6980_3_gram34_run24Rows.map Grid.ofRows
private theorem box6980_3_gram34_run24_eq : (box6980_3_gram34_run16.bind (run row6980Orientation.signs 5 0x40324351324142314031)) = box6980_3_gram34_run24 := by decide +kernel

private theorem box6980_3_gram34_run : box6980_3_gram24_right.bind (run row6980Orientation.signs 29 0x40324351324142314031324021305420432042989285327595434351543132404230541042104298928672853275826593845473843140318270) = box6980_3_gram34_run24 :=
  run_from_eq row6980Orientation.signs 8 21 0x40324351324142314031324021305420432042989285327595434351543132404230541042104298928672853275826593845473843140318270 box6980_3_gram34_run0_eq (run_from_eq row6980Orientation.signs 8 13 0x403243513241423140313240213054204320429892853275954343515431324042305410421042989286 box6980_3_gram34_run8_eq (run_from_eq row6980Orientation.signs 8 5 0x4032435132414231403132402130542043204298928532759543 box6980_3_gram34_run16_eq (box6980_3_gram34_run24_eq)))

def box6980_3_gram34 : Tree 12 := .close 29 0x40324351324142314031324021305420432042989285327595434351543132404230541042104298928672853275826593845473843140318270
private theorem box6980_3_gram34_checked : box6980_3_gram34.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box6980_3_gram34_run (by decide +kernel)

def box6980_3_gram24 : Tree 12 := .split 21 0x816586737063762165212170728582657063762165218270217072857063875353715031762182702170 3 4 (63937605559042) box6980_3_gram25 box6980_3_gram34
private theorem box6980_3_gram24_checked : box6980_3_gram24.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box6980_3_gram24_run box6980_3_gram24_left_eq box6980_3_gram24_right_eq box6980_3_gram25_checked box6980_3_gram34_checked

private def box6980_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_3_gram23_right.bind (run row6980Orientation.signs 3 0x312032752175))).map Grid.toRows)
private def box6980_3_gram35_run0 : Option (Grid 12) := box6980_3_gram35_run0Rows.map Grid.ofRows
private theorem box6980_3_gram35_run0_eq : (box6980_3_gram23_right.bind (run row6980Orientation.signs 3 0x312032752175)) = box6980_3_gram35_run0 := by decide +kernel

private theorem box6980_3_gram35_run : box6980_3_gram23_right.bind (run row6980Orientation.signs 3 0x312032752175) = box6980_3_gram35_run0 :=
  box6980_3_gram35_run0_eq

def box6980_3_gram35 : Tree 12 := .close 3 0x312032752175
private theorem box6980_3_gram35_checked : box6980_3_gram35.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box6980_3_gram35_run (by decide +kernel)

def box6980_3_gram23 : Tree 12 := .split 13 0x7285826565218270517021707285507282707285826582708753 1 5 (14429176166782) box6980_3_gram24 box6980_3_gram35
theorem box6980_3_gram23_checked : box6980_3_gram23.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box6980_3_gram23_run box6980_3_gram23_left_eq box6980_3_gram23_right_eq box6980_3_gram24_checked box6980_3_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
