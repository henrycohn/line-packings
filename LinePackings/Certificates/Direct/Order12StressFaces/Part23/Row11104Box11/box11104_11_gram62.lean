module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box11.Bounds

/-! # Gram checks for row 11104 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram0_right.bind (run row11104Orientation.signs 2 0x84634361))).map Grid.toRows)
private def box11104_11_gram62_run0 : Option (Grid 12) := box11104_11_gram62_run0Rows.map Grid.ofRows
private theorem box11104_11_gram62_run0_eq : (box11104_11_gram0_right.bind (run row11104Orientation.signs 2 0x84634361)) = box11104_11_gram62_run0 := by decide +kernel

private theorem box11104_11_gram62_run : box11104_11_gram0_right.bind (run row11104Orientation.signs 2 0x84634361) = box11104_11_gram62_run0 :=
  box11104_11_gram62_run0_eq

private def box11104_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram62_run0 0 0 3 4 (60637499241751) false).map Grid.toRows)
private def box11104_11_gram62_left : Option (Grid 12) := box11104_11_gram62_leftRows.map Grid.ofRows
private theorem box11104_11_gram62_left_eq : splitChild? row11104Orientation.signs box11104_11_gram62_run0 0 0 3 4 (60637499241751) false = box11104_11_gram62_left := by decide +kernel

private def box11104_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram62_run0 0 0 3 4 (60637499241751) true).map Grid.toRows)
private def box11104_11_gram62_right : Option (Grid 12) := box11104_11_gram62_rightRows.map Grid.ofRows
private theorem box11104_11_gram62_right_eq : splitChild? row11104Orientation.signs box11104_11_gram62_run0 0 0 3 4 (60637499241751) true = box11104_11_gram62_right := by decide +kernel

private def box11104_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram62_left.bind (run row11104Orientation.signs 5 0x32102130326484536543))).map Grid.toRows)
private def box11104_11_gram63_run0 : Option (Grid 12) := box11104_11_gram63_run0Rows.map Grid.ofRows
private theorem box11104_11_gram63_run0_eq : (box11104_11_gram62_left.bind (run row11104Orientation.signs 5 0x32102130326484536543)) = box11104_11_gram63_run0 := by decide +kernel

private theorem box11104_11_gram63_run : box11104_11_gram62_left.bind (run row11104Orientation.signs 5 0x32102130326484536543) = box11104_11_gram63_run0 :=
  box11104_11_gram63_run0_eq

private def box11104_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram63_run0 0 0 3 6 (135851828623074) false).map Grid.toRows)
private def box11104_11_gram63_left : Option (Grid 12) := box11104_11_gram63_leftRows.map Grid.ofRows
private theorem box11104_11_gram63_left_eq : splitChild? row11104Orientation.signs box11104_11_gram63_run0 0 0 3 6 (135851828623074) false = box11104_11_gram63_left := by decide +kernel

private def box11104_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram63_run0 0 0 3 6 (135851828623074) true).map Grid.toRows)
private def box11104_11_gram63_right : Option (Grid 12) := box11104_11_gram63_rightRows.map Grid.ofRows
private theorem box11104_11_gram63_right_eq : splitChild? row11104Orientation.signs box11104_11_gram63_run0 0 0 3 6 (135851828623074) true = box11104_11_gram63_right := by decide +kernel

private def box11104_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram63_left.bind (run row11104Orientation.signs 4 0x7562876372635163))).map Grid.toRows)
private def box11104_11_gram64_run0 : Option (Grid 12) := box11104_11_gram64_run0Rows.map Grid.ofRows
private theorem box11104_11_gram64_run0_eq : (box11104_11_gram63_left.bind (run row11104Orientation.signs 4 0x7562876372635163)) = box11104_11_gram64_run0 := by decide +kernel

private theorem box11104_11_gram64_run : box11104_11_gram63_left.bind (run row11104Orientation.signs 4 0x7562876372635163) = box11104_11_gram64_run0 :=
  box11104_11_gram64_run0_eq

private def box11104_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram64_run0 0 0 3 4 (43066734823424) false).map Grid.toRows)
private def box11104_11_gram64_left : Option (Grid 12) := box11104_11_gram64_leftRows.map Grid.ofRows
private theorem box11104_11_gram64_left_eq : splitChild? row11104Orientation.signs box11104_11_gram64_run0 0 0 3 4 (43066734823424) false = box11104_11_gram64_left := by decide +kernel

private def box11104_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram64_run0 0 0 3 4 (43066734823424) true).map Grid.toRows)
private def box11104_11_gram64_right : Option (Grid 12) := box11104_11_gram64_rightRows.map Grid.ofRows
private theorem box11104_11_gram64_right_eq : splitChild? row11104Orientation.signs box11104_11_gram64_run0 0 0 3 4 (43066734823424) true = box11104_11_gram64_right := by decide +kernel

private def box11104_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram64_left.bind (run row11104Orientation.signs 19 0x75b8b5738753321075bab593749375637432756132402130b398936432646543a34190414031))).map Grid.toRows)
private def box11104_11_gram65_run0 : Option (Grid 12) := box11104_11_gram65_run0Rows.map Grid.ofRows
private theorem box11104_11_gram65_run0_eq : (box11104_11_gram64_left.bind (run row11104Orientation.signs 19 0x75b8b5738753321075bab593749375637432756132402130b398936432646543a34190414031)) = box11104_11_gram65_run0 := by decide +kernel

private theorem box11104_11_gram65_run : box11104_11_gram64_left.bind (run row11104Orientation.signs 19 0x75b8b5738753321075bab593749375637432756132402130b398936432646543a34190414031) = box11104_11_gram65_run0 :=
  box11104_11_gram65_run0_eq

private def box11104_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram65_run0 0 0 3 6 (123927490537365) false).map Grid.toRows)
private def box11104_11_gram65_left : Option (Grid 12) := box11104_11_gram65_leftRows.map Grid.ofRows
private theorem box11104_11_gram65_left_eq : splitChild? row11104Orientation.signs box11104_11_gram65_run0 0 0 3 6 (123927490537365) false = box11104_11_gram65_left := by decide +kernel

private def box11104_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram65_run0 0 0 3 6 (123927490537365) true).map Grid.toRows)
private def box11104_11_gram65_right : Option (Grid 12) := box11104_11_gram65_rightRows.map Grid.ofRows
private theorem box11104_11_gram65_right_eq : splitChild? row11104Orientation.signs box11104_11_gram65_run0 0 0 3 6 (123927490537365) true = box11104_11_gram65_right := by decide +kernel

private def box11104_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram65_left.bind (run row11104Orientation.signs 32 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263706387538453715350435062605251702170b450512054ba53b8b097b3764076b6853265b5736573b0637063b453504350626052504254ba75b8b685a164b57365738753b453a6438643504354ba75b8a397b493b483b673b5737563875384539043a3b975b853b8b397a376a6749364b573b073876375637463726381636043))).map Grid.toRows)
private def box11104_11_gram66_run0 : Option (Grid 12) := box11104_11_gram66_run0Rows.map Grid.ofRows
private theorem box11104_11_gram66_run0_eq : (box11104_11_gram65_left.bind (run row11104Orientation.signs 32 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263706387538453715350435062605251702170b450512054ba53b8b097b3764076b6853265b5736573b0637063b453504350626052504254ba75b8b685a164b57365738753b453a6438643504354ba75b8a397b493b483b673b5737563875384539043a3b975b853b8b397a376a6749364b573b073876375637463726381636043)) = box11104_11_gram66_run0 := by decide +kernel

private def box11104_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram66_run0.bind (run row11104Orientation.signs 32 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263706387538453715350435062605251702170b450512054ba53b8b097b3764076b6853265b5736573b0637063b453504350626052504254ba75b8b685a164b573))).map Grid.toRows)
private def box11104_11_gram66_run32 : Option (Grid 12) := box11104_11_gram66_run32Rows.map Grid.ofRows
private theorem box11104_11_gram66_run32_eq : (box11104_11_gram66_run0.bind (run row11104Orientation.signs 32 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263706387538453715350435062605251702170b450512054ba53b8b097b3764076b6853265b5736573b0637063b453504350626052504254ba75b8b685a164b573)) = box11104_11_gram66_run32 := by decide +kernel

private def box11104_11_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram66_run32.bind (run row11104Orientation.signs 32 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263))).map Grid.toRows)
private def box11104_11_gram66_run64 : Option (Grid 12) := box11104_11_gram66_run64Rows.map Grid.ofRows
private theorem box11104_11_gram66_run64_eq : (box11104_11_gram66_run32.bind (run row11104Orientation.signs 32 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263)) = box11104_11_gram66_run64 := by decide +kernel

private def box11104_11_gram66_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram66_run64.bind (run row11104Orientation.signs 8 0x21b7b1a6b176b2a5b685a254a154b673))).map Grid.toRows)
private def box11104_11_gram66_run96 : Option (Grid 12) := box11104_11_gram66_run96Rows.map Grid.ofRows
private theorem box11104_11_gram66_run96_eq : (box11104_11_gram66_run64.bind (run row11104Orientation.signs 8 0x21b7b1a6b176b2a5b685a254a154b673)) = box11104_11_gram66_run96 := by decide +kernel

private theorem box11104_11_gram66_run : box11104_11_gram65_left.bind (run row11104Orientation.signs 104 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263706387538453715350435062605251702170b450512054ba53b8b097b3764076b6853265b5736573b0637063b453504350626052504254ba75b8b685a164b57365738753b453a6438643504354ba75b8a397b493b483b673b5737563875384539043a3b975b853b8b397a376a6749364b573b073876375637463726381636043) = box11104_11_gram66_run96 :=
  run_from_eq row11104Orientation.signs 32 72 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263706387538453715350435062605251702170b450512054ba53b8b097b3764076b6853265b5736573b0637063b453504350626052504254ba75b8b685a164b57365738753b453a6438643504354ba75b8a397b493b483b673b5737563875384539043a3b975b853b8b397a376a6749364b573b073876375637463726381636043 box11104_11_gram66_run0_eq (run_from_eq row11104Orientation.signs 32 40 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263706387538453715350435062605251702170b450512054ba53b8b097b3764076b6853265b5736573b0637063b453504350626052504254ba75b8b685a164b573 box11104_11_gram66_run32_eq (run_from_eq row11104Orientation.signs 32 8 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263 box11104_11_gram66_run64_eq (box11104_11_gram66_run96_eq)))

def box11104_11_gram66 : Tree 12 := .close 104 0x21b7b1a6b176b2a5b685a254a154b673b5736573756372637153a6438643a243536265327251a34151702170326061305120321054ba75b853b8b376b685a154b483b183b673b5736573756354637263706387538453715350435062605251702170b450512054ba53b8b097b3764076b6853265b5736573b0637063b453504350626052504254ba75b8b685a164b57365738753b453a6438643504354ba75b8a397b493b483b673b5737563875384539043a3b975b853b8b397a376a6749364b573b073876375637463726381636043
private theorem box11104_11_gram66_checked : box11104_11_gram66.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram66_run (by decide +kernel)

private def box11104_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram65_right.bind (run row11104Orientation.signs 15 0xb375b36575b3b673b573756375b853b8b398b3979364b573876375636543))).map Grid.toRows)
private def box11104_11_gram67_run0 : Option (Grid 12) := box11104_11_gram67_run0Rows.map Grid.ofRows
private theorem box11104_11_gram67_run0_eq : (box11104_11_gram65_right.bind (run row11104Orientation.signs 15 0xb375b36575b3b673b573756375b853b8b398b3979364b573876375636543)) = box11104_11_gram67_run0 := by decide +kernel

private theorem box11104_11_gram67_run : box11104_11_gram65_right.bind (run row11104Orientation.signs 15 0xb375b36575b3b673b573756375b853b8b398b3979364b573876375636543) = box11104_11_gram67_run0 :=
  box11104_11_gram67_run0_eq

def box11104_11_gram67 : Tree 12 := .close 15 0xb375b36575b3b673b573756375b853b8b398b3979364b573876375636543
private theorem box11104_11_gram67_checked : box11104_11_gram67.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram67_run (by decide +kernel)

def box11104_11_gram65 : Tree 12 := .split 19 0x75b8b5738753321075bab593749375637432756132402130b398936432646543a34190414031 3 6 (123927490537365) box11104_11_gram66 box11104_11_gram67
private theorem box11104_11_gram65_checked : box11104_11_gram65.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram65_run box11104_11_gram65_left_eq box11104_11_gram65_right_eq box11104_11_gram66_checked box11104_11_gram67_checked

private def box11104_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram64_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_11_gram68_run0 : Option (Grid 12) := box11104_11_gram68_run0Rows.map Grid.ofRows
private theorem box11104_11_gram68_run0_eq : (box11104_11_gram64_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_11_gram68_run0 := by decide +kernel

private theorem box11104_11_gram68_run : box11104_11_gram64_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_11_gram68_run0 :=
  box11104_11_gram68_run0_eq

def box11104_11_gram68 : Tree 12 := .close 3 0x432032644031
private theorem box11104_11_gram68_checked : box11104_11_gram68.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram68_run (by decide +kernel)

def box11104_11_gram64 : Tree 12 := .split 4 0x7562876372635163 3 4 (43066734823424) box11104_11_gram65 box11104_11_gram68
private theorem box11104_11_gram64_checked : box11104_11_gram64.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram64_run box11104_11_gram64_left_eq box11104_11_gram64_right_eq box11104_11_gram65_checked box11104_11_gram68_checked

private def box11104_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram63_right.bind (run row11104Orientation.signs 7 0x63b7b386b6858694b58484636543))).map Grid.toRows)
private def box11104_11_gram69_run0 : Option (Grid 12) := box11104_11_gram69_run0Rows.map Grid.ofRows
private theorem box11104_11_gram69_run0_eq : (box11104_11_gram63_right.bind (run row11104Orientation.signs 7 0x63b7b386b6858694b58484636543)) = box11104_11_gram69_run0 := by decide +kernel

private theorem box11104_11_gram69_run : box11104_11_gram63_right.bind (run row11104Orientation.signs 7 0x63b7b386b6858694b58484636543) = box11104_11_gram69_run0 :=
  box11104_11_gram69_run0_eq

def box11104_11_gram69 : Tree 12 := .close 7 0x63b7b386b6858694b58484636543
private theorem box11104_11_gram69_checked : box11104_11_gram69.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram69_run (by decide +kernel)

def box11104_11_gram63 : Tree 12 := .split 5 0x32102130326484536543 3 6 (135851828623074) box11104_11_gram64 box11104_11_gram69
private theorem box11104_11_gram63_checked : box11104_11_gram63.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram63_run box11104_11_gram63_left_eq box11104_11_gram63_right_eq box11104_11_gram64_checked box11104_11_gram69_checked

private def box11104_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram62_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_11_gram70_run0 : Option (Grid 12) := box11104_11_gram70_run0Rows.map Grid.ofRows
private theorem box11104_11_gram70_run0_eq : (box11104_11_gram62_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_11_gram70_run0 := by decide +kernel

private theorem box11104_11_gram70_run : box11104_11_gram62_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_11_gram70_run0 :=
  box11104_11_gram70_run0_eq

def box11104_11_gram70 : Tree 12 := .close 3 0x432032644031
private theorem box11104_11_gram70_checked : box11104_11_gram70.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram70_run (by decide +kernel)

def box11104_11_gram62 : Tree 12 := .split 2 0x84634361 3 4 (60637499241751) box11104_11_gram63 box11104_11_gram70
theorem box11104_11_gram62_checked : box11104_11_gram62.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram62_run box11104_11_gram62_left_eq box11104_11_gram62_right_eq box11104_11_gram63_checked box11104_11_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
