module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds

/-! # Gram checks for row 6980 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram30_right.bind (run row6980Orientation.signs 8 0xb062b286b15282702170b5867063615376515031))).map Grid.toRows)
private def box6980_13_gram54_run0 : Option (Grid 12) := box6980_13_gram54_run0Rows.map Grid.ofRows
private theorem box6980_13_gram54_run0_eq : (box6980_13_gram30_right.bind (run row6980Orientation.signs 8 0xb062b286b15282702170b5867063615376515031)) = box6980_13_gram54_run0 := by decide +kernel

private def box6980_13_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram54_run0.bind (run row6980Orientation.signs 2 0xb062b286))).map Grid.toRows)
private def box6980_13_gram54_run8 : Option (Grid 12) := box6980_13_gram54_run8Rows.map Grid.ofRows
private theorem box6980_13_gram54_run8_eq : (box6980_13_gram54_run0.bind (run row6980Orientation.signs 2 0xb062b286)) = box6980_13_gram54_run8 := by decide +kernel

private theorem box6980_13_gram54_run : box6980_13_gram30_right.bind (run row6980Orientation.signs 10 0xb062b286b15282702170b5867063615376515031) = box6980_13_gram54_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0xb062b286b15282702170b5867063615376515031 box6980_13_gram54_run0_eq (box6980_13_gram54_run8_eq)

private def box6980_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram54_run8 0 0 3 4 (49247074319746) false).map Grid.toRows)
private def box6980_13_gram54_left : Option (Grid 12) := box6980_13_gram54_leftRows.map Grid.ofRows
private theorem box6980_13_gram54_left_eq : splitChild? row6980Orientation.signs box6980_13_gram54_run8 0 0 3 4 (49247074319746) false = box6980_13_gram54_left := by decide +kernel

private def box6980_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram54_run8 0 0 3 4 (49247074319746) true).map Grid.toRows)
private def box6980_13_gram54_right : Option (Grid 12) := box6980_13_gram54_rightRows.map Grid.ofRows
private theorem box6980_13_gram54_right_eq : splitChild? row6980Orientation.signs box6980_13_gram54_run8 0 0 3 4 (49247074319746) true = box6980_13_gram54_right := by decide +kernel

private theorem box6980_13_gram55_run : box6980_13_gram54_left.bind (run row6980Orientation.signs 0 0x0) = box6980_13_gram54_left :=
  run_from_zero row6980Orientation.signs 0 box6980_13_gram54_left

private def box6980_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram54_left 0 0 3 5 (-89860161434781) false).map Grid.toRows)
private def box6980_13_gram55_left : Option (Grid 12) := box6980_13_gram55_leftRows.map Grid.ofRows
private theorem box6980_13_gram55_left_eq : splitChild? row6980Orientation.signs box6980_13_gram54_left 0 0 3 5 (-89860161434781) false = box6980_13_gram55_left := by decide +kernel

private def box6980_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram54_left 0 0 3 5 (-89860161434781) true).map Grid.toRows)
private def box6980_13_gram55_right : Option (Grid 12) := box6980_13_gram55_rightRows.map Grid.ofRows
private theorem box6980_13_gram55_right_eq : splitChild? row6980Orientation.signs box6980_13_gram54_left 0 0 3 5 (-89860161434781) true = box6980_13_gram55_right := by decide +kernel

private def box6980_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram55_left.bind (run row6980Orientation.signs 8 0x60525061605150316153506253616531603151636153))).map Grid.toRows)
private def box6980_13_gram56_run0 : Option (Grid 12) := box6980_13_gram56_run0Rows.map Grid.ofRows
private theorem box6980_13_gram56_run0_eq : (box6980_13_gram55_left.bind (run row6980Orientation.signs 8 0x60525061605150316153506253616531603151636153)) = box6980_13_gram56_run0 := by decide +kernel

private def box6980_13_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram56_run0.bind (run row6980Orientation.signs 3 0x605250616051))).map Grid.toRows)
private def box6980_13_gram56_run8 : Option (Grid 12) := box6980_13_gram56_run8Rows.map Grid.ofRows
private theorem box6980_13_gram56_run8_eq : (box6980_13_gram56_run0.bind (run row6980Orientation.signs 3 0x605250616051)) = box6980_13_gram56_run8 := by decide +kernel

private theorem box6980_13_gram56_run : box6980_13_gram55_left.bind (run row6980Orientation.signs 11 0x60525061605150316153506253616531603151636153) = box6980_13_gram56_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x60525061605150316153506253616531603151636153 box6980_13_gram56_run0_eq (box6980_13_gram56_run8_eq)

def box6980_13_gram56 : Tree 12 := .close 11 0x60525061605150316153506253616531603151636153
private theorem box6980_13_gram56_checked : box6980_13_gram56.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram56_run (by decide +kernel)

private def box6980_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram55_right.bind (run row6980Orientation.signs 8 0x715272512170715272512170725121708673716370638753765371536153))).map Grid.toRows)
private def box6980_13_gram57_run0 : Option (Grid 12) := box6980_13_gram57_run0Rows.map Grid.ofRows
private theorem box6980_13_gram57_run0_eq : (box6980_13_gram55_right.bind (run row6980Orientation.signs 8 0x715272512170715272512170725121708673716370638753765371536153)) = box6980_13_gram57_run0 := by decide +kernel

private def box6980_13_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram57_run0.bind (run row6980Orientation.signs 7 0x7152725121707152725121707251))).map Grid.toRows)
private def box6980_13_gram57_run8 : Option (Grid 12) := box6980_13_gram57_run8Rows.map Grid.ofRows
private theorem box6980_13_gram57_run8_eq : (box6980_13_gram57_run0.bind (run row6980Orientation.signs 7 0x7152725121707152725121707251)) = box6980_13_gram57_run8 := by decide +kernel

private theorem box6980_13_gram57_run : box6980_13_gram55_right.bind (run row6980Orientation.signs 15 0x715272512170715272512170725121708673716370638753765371536153) = box6980_13_gram57_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0x715272512170715272512170725121708673716370638753765371536153 box6980_13_gram57_run0_eq (box6980_13_gram57_run8_eq)

private def box6980_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram57_run8 0 0 1 5 (1430638323974) false).map Grid.toRows)
private def box6980_13_gram57_left : Option (Grid 12) := box6980_13_gram57_leftRows.map Grid.ofRows
private theorem box6980_13_gram57_left_eq : splitChild? row6980Orientation.signs box6980_13_gram57_run8 0 0 1 5 (1430638323974) false = box6980_13_gram57_left := by decide +kernel

private def box6980_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram57_run8 0 0 1 5 (1430638323974) true).map Grid.toRows)
private def box6980_13_gram57_right : Option (Grid 12) := box6980_13_gram57_rightRows.map Grid.ofRows
private theorem box6980_13_gram57_right_eq : splitChild? row6980Orientation.signs box6980_13_gram57_run8 0 0 1 5 (1430638323974) true = box6980_13_gram57_right := by decide +kernel

private def box6980_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram57_left.bind (run row6980Orientation.signs 8 0x93817251b1a4a1747483914371522170b3767063765381536052725150316521))).map Grid.toRows)
private def box6980_13_gram58_run0 : Option (Grid 12) := box6980_13_gram58_run0Rows.map Grid.ofRows
private theorem box6980_13_gram58_run0_eq : (box6980_13_gram57_left.bind (run row6980Orientation.signs 8 0x93817251b1a4a1747483914371522170b3767063765381536052725150316521)) = box6980_13_gram58_run0 := by decide +kernel

private def box6980_13_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram58_run0.bind (run row6980Orientation.signs 8 0x93817251b1a4a1747483914371522170))).map Grid.toRows)
private def box6980_13_gram58_run8 : Option (Grid 12) := box6980_13_gram58_run8Rows.map Grid.ofRows
private theorem box6980_13_gram58_run8_eq : (box6980_13_gram58_run0.bind (run row6980Orientation.signs 8 0x93817251b1a4a1747483914371522170)) = box6980_13_gram58_run8 := by decide +kernel

private theorem box6980_13_gram58_run : box6980_13_gram57_left.bind (run row6980Orientation.signs 16 0x93817251b1a4a1747483914371522170b3767063765381536052725150316521) = box6980_13_gram58_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x93817251b1a4a1747483914371522170b3767063765381536052725150316521 box6980_13_gram58_run0_eq (box6980_13_gram58_run8_eq)

private def box6980_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram58_run8 0 0 3 4 (38464683211037) false).map Grid.toRows)
private def box6980_13_gram58_left : Option (Grid 12) := box6980_13_gram58_leftRows.map Grid.ofRows
private theorem box6980_13_gram58_left_eq : splitChild? row6980Orientation.signs box6980_13_gram58_run8 0 0 3 4 (38464683211037) false = box6980_13_gram58_left := by decide +kernel

private def box6980_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram58_run8 0 0 3 4 (38464683211037) true).map Grid.toRows)
private def box6980_13_gram58_right : Option (Grid 12) := box6980_13_gram58_rightRows.map Grid.ofRows
private theorem box6980_13_gram58_right_eq : splitChild? row6980Orientation.signs box6980_13_gram58_run8 0 0 3 4 (38464683211037) true = box6980_13_gram58_right := by decide +kernel

private def box6980_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram58_left.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a5713261725132517431652121706430b165a1747483b5627152725142518431743154314031652182702170))).map Grid.toRows)
private def box6980_13_gram59_run0 : Option (Grid 12) := box6980_13_gram59_run0Rows.map Grid.ofRows
private theorem box6980_13_gram59_run0_eq : (box6980_13_gram58_left.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a5713261725132517431652121706430b165a1747483b5627152725142518431743154314031652182702170)) = box6980_13_gram59_run0 := by decide +kernel

private def box6980_13_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram59_run0.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a5713261725132517431652121706430b165a1747483b56271527251))).map Grid.toRows)
private def box6980_13_gram59_run8 : Option (Grid 12) := box6980_13_gram59_run8Rows.map Grid.ofRows
private theorem box6980_13_gram59_run8_eq : (box6980_13_gram59_run0.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a5713261725132517431652121706430b165a1747483b56271527251)) = box6980_13_gram59_run8 := by decide +kernel

private def box6980_13_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram59_run8.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a57132617251325174316521))).map Grid.toRows)
private def box6980_13_gram59_run16 : Option (Grid 12) := box6980_13_gram59_run16Rows.map Grid.ofRows
private theorem box6980_13_gram59_run16_eq : (box6980_13_gram59_run8.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a57132617251325174316521)) = box6980_13_gram59_run16 := by decide +kernel

private def box6980_13_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram59_run16.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b562))).map Grid.toRows)
private def box6980_13_gram59_run24 : Option (Grid 12) := box6980_13_gram59_run24Rows.map Grid.ofRows
private theorem box6980_13_gram59_run24_eq : (box6980_13_gram59_run16.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b562)) = box6980_13_gram59_run24 := by decide +kernel

private def box6980_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram59_run24.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432))).map Grid.toRows)
private def box6980_13_gram59_run32 : Option (Grid 12) := box6980_13_gram59_run32Rows.map Grid.ofRows
private theorem box6980_13_gram59_run32_eq : (box6980_13_gram59_run24.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432)) = box6980_13_gram59_run32 := by decide +kernel

private def box6980_13_gram59_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram59_run32.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a251))).map Grid.toRows)
private def box6980_13_gram59_run40 : Option (Grid 12) := box6980_13_gram59_run40Rows.map Grid.ofRows
private theorem box6980_13_gram59_run40_eq : (box6980_13_gram59_run32.bind (run row6980Orientation.signs 8 0x51a4a57454737463765374a2a17254614261a251)) = box6980_13_gram59_run40 := by decide +kernel

private def box6980_13_gram59_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram59_run40.bind (run row6980Orientation.signs 2 0x51a4a574))).map Grid.toRows)
private def box6980_13_gram59_run48 : Option (Grid 12) := box6980_13_gram59_run48Rows.map Grid.ofRows
private theorem box6980_13_gram59_run48_eq : (box6980_13_gram59_run40.bind (run row6980Orientation.signs 2 0x51a4a574)) = box6980_13_gram59_run48 := by decide +kernel

private theorem box6980_13_gram59_run : box6980_13_gram58_left.bind (run row6980Orientation.signs 50 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a5713261725132517431652121706430b165a1747483b5627152725142518431743154314031652182702170) = box6980_13_gram59_run48 :=
  run_from_eq row6980Orientation.signs 8 42 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a5713261725132517431652121706430b165a1747483b5627152725142518431743154314031652182702170 box6980_13_gram59_run0_eq (run_from_eq row6980Orientation.signs 8 34 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a5713261725132517431652121706430b165a1747483b56271527251 box6980_13_gram59_run8_eq (run_from_eq row6980Orientation.signs 8 26 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a57132617251325174316521 box6980_13_gram59_run16_eq (run_from_eq row6980Orientation.signs 8 18 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b562 box6980_13_gram59_run24_eq (run_from_eq row6980Orientation.signs 8 10 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432 box6980_13_gram59_run32_eq (run_from_eq row6980Orientation.signs 8 2 0x51a4a57454737463765374a2a17254614261a251 box6980_13_gram59_run40_eq (box6980_13_gram59_run48_eq))))))

def box6980_13_gram59 : Tree 12 := .close 50 0x51a4a57454737463765374a2a17254614261a2517251652164ba42a7a2b6b2437152b432a571a65121704230b286b365a174b5627152b5a1a5713261725132517431652121706430b165a1747483b5627152725142518431743154314031652182702170
private theorem box6980_13_gram59_checked : box6980_13_gram59.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram59_run (by decide +kernel)

private def box6980_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram58_right.bind (run row6980Orientation.signs 8 0x64b996b89685b8948453b45164519541543165212170b16554839143b56271527251843165212170))).map Grid.toRows)
private def box6980_13_gram60_run0 : Option (Grid 12) := box6980_13_gram60_run0Rows.map Grid.ofRows
private theorem box6980_13_gram60_run0_eq : (box6980_13_gram58_right.bind (run row6980Orientation.signs 8 0x64b996b89685b8948453b45164519541543165212170b16554839143b56271527251843165212170)) = box6980_13_gram60_run0 := by decide +kernel

private def box6980_13_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram60_run0.bind (run row6980Orientation.signs 8 0x64b996b89685b8948453b45164519541543165212170b165))).map Grid.toRows)
private def box6980_13_gram60_run8 : Option (Grid 12) := box6980_13_gram60_run8Rows.map Grid.ofRows
private theorem box6980_13_gram60_run8_eq : (box6980_13_gram60_run0.bind (run row6980Orientation.signs 8 0x64b996b89685b8948453b45164519541543165212170b165)) = box6980_13_gram60_run8 := by decide +kernel

private def box6980_13_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram60_run8.bind (run row6980Orientation.signs 4 0x64b996b89685b894))).map Grid.toRows)
private def box6980_13_gram60_run16 : Option (Grid 12) := box6980_13_gram60_run16Rows.map Grid.ofRows
private theorem box6980_13_gram60_run16_eq : (box6980_13_gram60_run8.bind (run row6980Orientation.signs 4 0x64b996b89685b894)) = box6980_13_gram60_run16 := by decide +kernel

private theorem box6980_13_gram60_run : box6980_13_gram58_right.bind (run row6980Orientation.signs 20 0x64b996b89685b8948453b45164519541543165212170b16554839143b56271527251843165212170) = box6980_13_gram60_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x64b996b89685b8948453b45164519541543165212170b16554839143b56271527251843165212170 box6980_13_gram60_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x64b996b89685b8948453b45164519541543165212170b165 box6980_13_gram60_run8_eq (box6980_13_gram60_run16_eq))

def box6980_13_gram60 : Tree 12 := .close 20 0x64b996b89685b8948453b45164519541543165212170b16554839143b56271527251843165212170
private theorem box6980_13_gram60_checked : box6980_13_gram60.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram60_run (by decide +kernel)

def box6980_13_gram58 : Tree 12 := .split 16 0x93817251b1a4a1747483914371522170b3767063765381536052725150316521 3 4 (38464683211037) box6980_13_gram59 box6980_13_gram60
private theorem box6980_13_gram58_checked : box6980_13_gram58.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram58_run box6980_13_gram58_left_eq box6980_13_gram58_right_eq box6980_13_gram59_checked box6980_13_gram60_checked

private def box6980_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram57_right.bind (run row6980Orientation.signs 8 0x62102175716361536152605272516051503165212170))).map Grid.toRows)
private def box6980_13_gram61_run0 : Option (Grid 12) := box6980_13_gram61_run0Rows.map Grid.ofRows
private theorem box6980_13_gram61_run0_eq : (box6980_13_gram57_right.bind (run row6980Orientation.signs 8 0x62102175716361536152605272516051503165212170)) = box6980_13_gram61_run0 := by decide +kernel

private def box6980_13_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram61_run0.bind (run row6980Orientation.signs 3 0x621021757163))).map Grid.toRows)
private def box6980_13_gram61_run8 : Option (Grid 12) := box6980_13_gram61_run8Rows.map Grid.ofRows
private theorem box6980_13_gram61_run8_eq : (box6980_13_gram61_run0.bind (run row6980Orientation.signs 3 0x621021757163)) = box6980_13_gram61_run8 := by decide +kernel

private theorem box6980_13_gram61_run : box6980_13_gram57_right.bind (run row6980Orientation.signs 11 0x62102175716361536152605272516051503165212170) = box6980_13_gram61_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x62102175716361536152605272516051503165212170 box6980_13_gram61_run0_eq (box6980_13_gram61_run8_eq)

def box6980_13_gram61 : Tree 12 := .close 11 0x62102175716361536152605272516051503165212170
private theorem box6980_13_gram61_checked : box6980_13_gram61.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram61_run (by decide +kernel)

def box6980_13_gram57 : Tree 12 := .split 15 0x715272512170715272512170725121708673716370638753765371536153 1 5 (1430638323974) box6980_13_gram58 box6980_13_gram61
private theorem box6980_13_gram57_checked : box6980_13_gram57.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram57_run box6980_13_gram57_left_eq box6980_13_gram57_right_eq box6980_13_gram58_checked box6980_13_gram61_checked

def box6980_13_gram55 : Tree 12 := .split 0 0x0 3 5 (-89860161434781) box6980_13_gram56 box6980_13_gram57
private theorem box6980_13_gram55_checked : box6980_13_gram55.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram55_run box6980_13_gram55_left_eq box6980_13_gram55_right_eq box6980_13_gram56_checked box6980_13_gram57_checked

private def box6980_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram54_right.bind (run row6980Orientation.signs 4 0xb470743054104031))).map Grid.toRows)
private def box6980_13_gram62_run0 : Option (Grid 12) := box6980_13_gram62_run0Rows.map Grid.ofRows
private theorem box6980_13_gram62_run0_eq : (box6980_13_gram54_right.bind (run row6980Orientation.signs 4 0xb470743054104031)) = box6980_13_gram62_run0 := by decide +kernel

private theorem box6980_13_gram62_run : box6980_13_gram54_right.bind (run row6980Orientation.signs 4 0xb470743054104031) = box6980_13_gram62_run0 :=
  box6980_13_gram62_run0_eq

private def box6980_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram62_run0 0 0 3 5 (-89860161434781) false).map Grid.toRows)
private def box6980_13_gram62_left : Option (Grid 12) := box6980_13_gram62_leftRows.map Grid.ofRows
private theorem box6980_13_gram62_left_eq : splitChild? row6980Orientation.signs box6980_13_gram62_run0 0 0 3 5 (-89860161434781) false = box6980_13_gram62_left := by decide +kernel

private def box6980_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram62_run0 0 0 3 5 (-89860161434781) true).map Grid.toRows)
private def box6980_13_gram62_right : Option (Grid 12) := box6980_13_gram62_rightRows.map Grid.ofRows
private theorem box6980_13_gram62_right_eq : splitChild? row6980Orientation.signs box6980_13_gram62_run0 0 0 3 5 (-89860161434781) true = box6980_13_gram62_right := by decide +kernel

private def box6980_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram62_left.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a571536164516531543184b9b865b465b165a17471635163765371536153b562645165315431))).map Grid.toRows)
private def box6980_13_gram63_run0 : Option (Grid 12) := box6980_13_gram63_run0Rows.map Grid.ofRows
private theorem box6980_13_gram63_run0_eq : (box6980_13_gram62_left.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a571536164516531543184b9b865b465b165a17471635163765371536153b562645165315431)) = box6980_13_gram63_run0 := by decide +kernel

private def box6980_13_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram63_run0.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a571536164516531543184b9b865b465b165a1747163))).map Grid.toRows)
private def box6980_13_gram63_run8 : Option (Grid 12) := box6980_13_gram63_run8Rows.map Grid.ofRows
private theorem box6980_13_gram63_run8_eq : (box6980_13_gram63_run0.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a571536164516531543184b9b865b465b165a1747163)) = box6980_13_gram63_run8 := by decide +kernel

private def box6980_13_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram63_run8.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a57153616451))).map Grid.toRows)
private def box6980_13_gram63_run16 : Option (Grid 12) := box6980_13_gram63_run16Rows.map Grid.ofRows
private theorem box6980_13_gram63_run16_eq : (box6980_13_gram63_run8.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a57153616451)) = box6980_13_gram63_run16 := by decide +kernel

private def box6980_13_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram63_run16.bind (run row6980Orientation.signs 1 0x51b4))).map Grid.toRows)
private def box6980_13_gram63_run24 : Option (Grid 12) := box6980_13_gram63_run24Rows.map Grid.ofRows
private theorem box6980_13_gram63_run24_eq : (box6980_13_gram63_run16.bind (run row6980Orientation.signs 1 0x51b4)) = box6980_13_gram63_run24 := by decide +kernel

private theorem box6980_13_gram63_run : box6980_13_gram62_left.bind (run row6980Orientation.signs 25 0x51b4b564b1545483b562b5a1a571536164516531543184b9b865b465b165a17471635163765371536153b562645165315431) = box6980_13_gram63_run24 :=
  run_from_eq row6980Orientation.signs 8 17 0x51b4b564b1545483b562b5a1a571536164516531543184b9b865b465b165a17471635163765371536153b562645165315431 box6980_13_gram63_run0_eq (run_from_eq row6980Orientation.signs 8 9 0x51b4b564b1545483b562b5a1a571536164516531543184b9b865b465b165a1747163 box6980_13_gram63_run8_eq (run_from_eq row6980Orientation.signs 8 1 0x51b4b564b1545483b562b5a1a57153616451 box6980_13_gram63_run16_eq (box6980_13_gram63_run24_eq)))

def box6980_13_gram63 : Tree 12 := .close 25 0x51b4b564b1545483b562b5a1a571536164516531543184b9b865b465b165a17471635163765371536153b562645165315431
private theorem box6980_13_gram63_checked : box6980_13_gram63.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram63_run (by decide +kernel)

private def box6980_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram62_right.bind (run row6980Orientation.signs 8 0x54717461546164bab4767653a65164516521217064baa571a65172516521b470a574a1747163706376537453715361535431))).map Grid.toRows)
private def box6980_13_gram64_run0 : Option (Grid 12) := box6980_13_gram64_run0Rows.map Grid.ofRows
private theorem box6980_13_gram64_run0_eq : (box6980_13_gram62_right.bind (run row6980Orientation.signs 8 0x54717461546164bab4767653a65164516521217064baa571a65172516521b470a574a1747163706376537453715361535431)) = box6980_13_gram64_run0 := by decide +kernel

private def box6980_13_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram64_run0.bind (run row6980Orientation.signs 8 0x54717461546164bab4767653a65164516521217064baa571a65172516521b470a574))).map Grid.toRows)
private def box6980_13_gram64_run8 : Option (Grid 12) := box6980_13_gram64_run8Rows.map Grid.ofRows
private theorem box6980_13_gram64_run8_eq : (box6980_13_gram64_run0.bind (run row6980Orientation.signs 8 0x54717461546164bab4767653a65164516521217064baa571a65172516521b470a574)) = box6980_13_gram64_run8 := by decide +kernel

private def box6980_13_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram64_run8.bind (run row6980Orientation.signs 8 0x54717461546164bab4767653a65164516521))).map Grid.toRows)
private def box6980_13_gram64_run16 : Option (Grid 12) := box6980_13_gram64_run16Rows.map Grid.ofRows
private theorem box6980_13_gram64_run16_eq : (box6980_13_gram64_run8.bind (run row6980Orientation.signs 8 0x54717461546164bab4767653a65164516521)) = box6980_13_gram64_run16 := by decide +kernel

private def box6980_13_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram64_run16.bind (run row6980Orientation.signs 1 0x5471))).map Grid.toRows)
private def box6980_13_gram64_run24 : Option (Grid 12) := box6980_13_gram64_run24Rows.map Grid.ofRows
private theorem box6980_13_gram64_run24_eq : (box6980_13_gram64_run16.bind (run row6980Orientation.signs 1 0x5471)) = box6980_13_gram64_run24 := by decide +kernel

private theorem box6980_13_gram64_run : box6980_13_gram62_right.bind (run row6980Orientation.signs 25 0x54717461546164bab4767653a65164516521217064baa571a65172516521b470a574a1747163706376537453715361535431) = box6980_13_gram64_run24 :=
  run_from_eq row6980Orientation.signs 8 17 0x54717461546164bab4767653a65164516521217064baa571a65172516521b470a574a1747163706376537453715361535431 box6980_13_gram64_run0_eq (run_from_eq row6980Orientation.signs 8 9 0x54717461546164bab4767653a65164516521217064baa571a65172516521b470a574 box6980_13_gram64_run8_eq (run_from_eq row6980Orientation.signs 8 1 0x54717461546164bab4767653a65164516521 box6980_13_gram64_run16_eq (box6980_13_gram64_run24_eq)))

def box6980_13_gram64 : Tree 12 := .close 25 0x54717461546164bab4767653a65164516521217064baa571a65172516521b470a574a1747163706376537453715361535431
private theorem box6980_13_gram64_checked : box6980_13_gram64.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram64_run (by decide +kernel)

def box6980_13_gram62 : Tree 12 := .split 4 0xb470743054104031 3 5 (-89860161434781) box6980_13_gram63 box6980_13_gram64
private theorem box6980_13_gram62_checked : box6980_13_gram62.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram62_run box6980_13_gram62_left_eq box6980_13_gram62_right_eq box6980_13_gram63_checked box6980_13_gram64_checked

def box6980_13_gram54 : Tree 12 := .split 10 0xb062b286b15282702170b5867063615376515031 3 4 (49247074319746) box6980_13_gram55 box6980_13_gram62
theorem box6980_13_gram54_checked : box6980_13_gram54.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram54_run box6980_13_gram54_left_eq box6980_13_gram54_right_eq box6980_13_gram55_checked box6980_13_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
