module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09.Bounds

/-! # Gram checks for row 17149 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17149_9_gram4_run : box17149_9_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_9_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_9_gram3_left

private def box17149_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram3_left 0 0 5 6 (163928999474617) false).map Grid.toRows)
private def box17149_9_gram4_left : Option (Grid 12) := box17149_9_gram4_leftRows.map Grid.ofRows
private theorem box17149_9_gram4_left_eq : splitChild? row17149Orientation.signs box17149_9_gram3_left 0 0 5 6 (163928999474617) false = box17149_9_gram4_left := by decide +kernel

private def box17149_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram3_left 0 0 5 6 (163928999474617) true).map Grid.toRows)
private def box17149_9_gram4_right : Option (Grid 12) := box17149_9_gram4_rightRows.map Grid.ofRows
private theorem box17149_9_gram4_right_eq : splitChild? row17149Orientation.signs box17149_9_gram3_left 0 0 5 6 (163928999474617) true = box17149_9_gram4_right := by decide +kernel

private theorem box17149_9_gram5_run : box17149_9_gram4_left.bind (run row17149Orientation.signs 0 0x0) = box17149_9_gram4_left :=
  run_from_zero row17149Orientation.signs 0 box17149_9_gram4_left

private def box17149_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram4_left 0 0 4 5 (46338011280154) false).map Grid.toRows)
private def box17149_9_gram5_left : Option (Grid 12) := box17149_9_gram5_leftRows.map Grid.ofRows
private theorem box17149_9_gram5_left_eq : splitChild? row17149Orientation.signs box17149_9_gram4_left 0 0 4 5 (46338011280154) false = box17149_9_gram5_left := by decide +kernel

private def box17149_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram4_left 0 0 4 5 (46338011280154) true).map Grid.toRows)
private def box17149_9_gram5_right : Option (Grid 12) := box17149_9_gram5_rightRows.map Grid.ofRows
private theorem box17149_9_gram5_right_eq : splitChild? row17149Orientation.signs box17149_9_gram4_left 0 0 4 5 (46338011280154) true = box17149_9_gram5_right := by decide +kernel

private theorem box17149_9_gram6_run : box17149_9_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_9_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_9_gram5_left

private def box17149_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram5_left 0 0 5 6 (142679845270929) false).map Grid.toRows)
private def box17149_9_gram6_left : Option (Grid 12) := box17149_9_gram6_leftRows.map Grid.ofRows
private theorem box17149_9_gram6_left_eq : splitChild? row17149Orientation.signs box17149_9_gram5_left 0 0 5 6 (142679845270929) false = box17149_9_gram6_left := by decide +kernel

private def box17149_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram5_left 0 0 5 6 (142679845270929) true).map Grid.toRows)
private def box17149_9_gram6_right : Option (Grid 12) := box17149_9_gram6_rightRows.map Grid.ofRows
private theorem box17149_9_gram6_right_eq : splitChild? row17149Orientation.signs box17149_9_gram5_left 0 0 5 6 (142679845270929) true = box17149_9_gram6_right := by decide +kernel

private def box17149_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram6_left.bind (run row17149Orientation.signs 32 0x74a676a440724031431074a676a44072403174a676a4431074a676a4705440724031431074a676a4705440724031431074a6706576a440724031431074a6706576a4407274a6706576a476a574a5a564a562a296509692655062))).map Grid.toRows)
private def box17149_9_gram7_run0 : Option (Grid 12) := box17149_9_gram7_run0Rows.map Grid.ofRows
private theorem box17149_9_gram7_run0_eq : (box17149_9_gram6_left.bind (run row17149Orientation.signs 32 0x74a676a440724031431074a676a44072403174a676a4431074a676a4705440724031431074a676a4705440724031431074a6706576a440724031431074a6706576a4407274a6706576a476a574a5a564a562a296509692655062)) = box17149_9_gram7_run0 := by decide +kernel

private def box17149_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram7_run0.bind (run row17149Orientation.signs 13 0x74a676a440724031431074a676a44072403174a676a4431074a6))).map Grid.toRows)
private def box17149_9_gram7_run32 : Option (Grid 12) := box17149_9_gram7_run32Rows.map Grid.ofRows
private theorem box17149_9_gram7_run32_eq : (box17149_9_gram7_run0.bind (run row17149Orientation.signs 13 0x74a676a440724031431074a676a44072403174a676a4431074a6)) = box17149_9_gram7_run32 := by decide +kernel

private theorem box17149_9_gram7_run : box17149_9_gram6_left.bind (run row17149Orientation.signs 45 0x74a676a440724031431074a676a44072403174a676a4431074a676a4705440724031431074a676a4705440724031431074a6706576a440724031431074a6706576a4407274a6706576a476a574a5a564a562a296509692655062) = box17149_9_gram7_run32 :=
  run_from_eq row17149Orientation.signs 32 13 0x74a676a440724031431074a676a44072403174a676a4431074a676a4705440724031431074a676a4705440724031431074a6706576a440724031431074a6706576a4407274a6706576a476a574a5a564a562a296509692655062 box17149_9_gram7_run0_eq (box17149_9_gram7_run32_eq)

private def box17149_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram7_run32 0 0 4 5 (34827709071034) false).map Grid.toRows)
private def box17149_9_gram7_left : Option (Grid 12) := box17149_9_gram7_leftRows.map Grid.ofRows
private theorem box17149_9_gram7_left_eq : splitChild? row17149Orientation.signs box17149_9_gram7_run32 0 0 4 5 (34827709071034) false = box17149_9_gram7_left := by decide +kernel

private def box17149_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram7_run32 0 0 4 5 (34827709071034) true).map Grid.toRows)
private def box17149_9_gram7_right : Option (Grid 12) := box17149_9_gram7_rightRows.map Grid.ofRows
private theorem box17149_9_gram7_right_eq : splitChild? row17149Orientation.signs box17149_9_gram7_run32 0 0 4 5 (34827709071034) true = box17149_9_gram7_right := by decide +kernel

private def box17149_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram7_left.bind (run row17149Orientation.signs 14 0x76a476547542742074a64296946576a4765440729452754240314310))).map Grid.toRows)
private def box17149_9_gram8_run0 : Option (Grid 12) := box17149_9_gram8_run0Rows.map Grid.ofRows
private theorem box17149_9_gram8_run0_eq : (box17149_9_gram7_left.bind (run row17149Orientation.signs 14 0x76a476547542742074a64296946576a4765440729452754240314310)) = box17149_9_gram8_run0 := by decide +kernel

private theorem box17149_9_gram8_run : box17149_9_gram7_left.bind (run row17149Orientation.signs 14 0x76a476547542742074a64296946576a4765440729452754240314310) = box17149_9_gram8_run0 :=
  box17149_9_gram8_run0_eq

def box17149_9_gram8 : Tree 12 := .close 14 0x76a476547542742074a64296946576a4765440729452754240314310
private theorem box17149_9_gram8_checked : box17149_9_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box17149_9_gram8_run (by decide +kernel)

private def box17149_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram7_right.bind (run row17149Orientation.signs 32 0xa310a387a064a154a072607240727342514270424031a8212140431082a774a64296a276a295a875946576a432747654705440727342321094a574a5a5b4a564ba542140))).map Grid.toRows)
private def box17149_9_gram9_run0 : Option (Grid 12) := box17149_9_gram9_run0Rows.map Grid.ofRows
private theorem box17149_9_gram9_run0_eq : (box17149_9_gram7_right.bind (run row17149Orientation.signs 32 0xa310a387a064a154a072607240727342514270424031a8212140431082a774a64296a276a295a875946576a432747654705440727342321094a574a5a5b4a564ba542140)) = box17149_9_gram9_run0 := by decide +kernel

private def box17149_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram9_run0.bind (run row17149Orientation.signs 2 0xa310a387))).map Grid.toRows)
private def box17149_9_gram9_run32 : Option (Grid 12) := box17149_9_gram9_run32Rows.map Grid.ofRows
private theorem box17149_9_gram9_run32_eq : (box17149_9_gram9_run0.bind (run row17149Orientation.signs 2 0xa310a387)) = box17149_9_gram9_run32 := by decide +kernel

private theorem box17149_9_gram9_run : box17149_9_gram7_right.bind (run row17149Orientation.signs 34 0xa310a387a064a154a072607240727342514270424031a8212140431082a774a64296a276a295a875946576a432747654705440727342321094a574a5a5b4a564ba542140) = box17149_9_gram9_run32 :=
  run_from_eq row17149Orientation.signs 32 2 0xa310a387a064a154a072607240727342514270424031a8212140431082a774a64296a276a295a875946576a432747654705440727342321094a574a5a5b4a564ba542140 box17149_9_gram9_run0_eq (box17149_9_gram9_run32_eq)

def box17149_9_gram9 : Tree 12 := .close 34 0xa310a387a064a154a072607240727342514270424031a8212140431082a774a64296a276a295a875946576a432747654705440727342321094a574a5a5b4a564ba542140
private theorem box17149_9_gram9_checked : box17149_9_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram9_run (by decide +kernel)

def box17149_9_gram7 : Tree 12 := .split 45 0x74a676a440724031431074a676a44072403174a676a4431074a676a4705440724031431074a676a4705440724031431074a6706576a440724031431074a6706576a4407274a6706576a476a574a5a564a562a296509692655062 4 5 (34827709071034) box17149_9_gram8 box17149_9_gram9
private theorem box17149_9_gram7_checked : box17149_9_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram7_run box17149_9_gram7_left_eq box17149_9_gram7_right_eq box17149_9_gram8_checked box17149_9_gram9_checked

private def box17149_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram6_right.bind (run row17149Orientation.signs 32 0x40724031431074a570544072a562504240314310a25470544072a5624031431074a5a25470544072a5624031431074a5a25470544072a5624031431074a5a25470544072a56274a571a4a2547054a56274a5a254a562a29650969265a564))).map Grid.toRows)
private def box17149_9_gram10_run0 : Option (Grid 12) := box17149_9_gram10_run0Rows.map Grid.ofRows
private theorem box17149_9_gram10_run0_eq : (box17149_9_gram6_right.bind (run row17149Orientation.signs 32 0x40724031431074a570544072a562504240314310a25470544072a5624031431074a5a25470544072a5624031431074a5a25470544072a5624031431074a5a25470544072a56274a571a4a2547054a56274a5a254a562a29650969265a564)) = box17149_9_gram10_run0 := by decide +kernel

private def box17149_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram10_run0.bind (run row17149Orientation.signs 15 0x40724031431074a570544072a562504240314310a25470544072a5624031))).map Grid.toRows)
private def box17149_9_gram10_run32 : Option (Grid 12) := box17149_9_gram10_run32Rows.map Grid.ofRows
private theorem box17149_9_gram10_run32_eq : (box17149_9_gram10_run0.bind (run row17149Orientation.signs 15 0x40724031431074a570544072a562504240314310a25470544072a5624031)) = box17149_9_gram10_run32 := by decide +kernel

private theorem box17149_9_gram10_run : box17149_9_gram6_right.bind (run row17149Orientation.signs 47 0x40724031431074a570544072a562504240314310a25470544072a5624031431074a5a25470544072a5624031431074a5a25470544072a5624031431074a5a25470544072a56274a571a4a2547054a56274a5a254a562a29650969265a564) = box17149_9_gram10_run32 :=
  run_from_eq row17149Orientation.signs 32 15 0x40724031431074a570544072a562504240314310a25470544072a5624031431074a5a25470544072a5624031431074a5a25470544072a5624031431074a5a25470544072a56274a571a4a2547054a56274a5a254a562a29650969265a564 box17149_9_gram10_run0_eq (box17149_9_gram10_run32_eq)

private def box17149_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram10_run32 0 0 4 5 (34827709071034) false).map Grid.toRows)
private def box17149_9_gram10_left : Option (Grid 12) := box17149_9_gram10_leftRows.map Grid.ofRows
private theorem box17149_9_gram10_left_eq : splitChild? row17149Orientation.signs box17149_9_gram10_run32 0 0 4 5 (34827709071034) false = box17149_9_gram10_left := by decide +kernel

private def box17149_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram10_run32 0 0 4 5 (34827709071034) true).map Grid.toRows)
private def box17149_9_gram10_right : Option (Grid 12) := box17149_9_gram10_rightRows.map Grid.ofRows
private theorem box17149_9_gram10_right_eq : splitChild? row17149Orientation.signs box17149_9_gram10_run32 0 0 4 5 (34827709071034) true = box17149_9_gram10_right := by decide +kernel

private def box17149_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram10_left.bind (run row17149Orientation.signs 32 0x4271214071307310428774a57154a56275427042a2818271403121407130431051a974a57154914384b24072a562754273425142704274a5a564b254a25470547542504240319460214043103210))).map Grid.toRows)
private def box17149_9_gram11_run0 : Option (Grid 12) := box17149_9_gram11_run0Rows.map Grid.ofRows
private theorem box17149_9_gram11_run0_eq : (box17149_9_gram10_left.bind (run row17149Orientation.signs 32 0x4271214071307310428774a57154a56275427042a2818271403121407130431051a974a57154914384b24072a562754273425142704274a5a564b254a25470547542504240319460214043103210)) = box17149_9_gram11_run0 := by decide +kernel

private def box17149_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram11_run0.bind (run row17149Orientation.signs 7 0x4271214071307310428774a57154))).map Grid.toRows)
private def box17149_9_gram11_run32 : Option (Grid 12) := box17149_9_gram11_run32Rows.map Grid.ofRows
private theorem box17149_9_gram11_run32_eq : (box17149_9_gram11_run0.bind (run row17149Orientation.signs 7 0x4271214071307310428774a57154)) = box17149_9_gram11_run32 := by decide +kernel

private theorem box17149_9_gram11_run : box17149_9_gram10_left.bind (run row17149Orientation.signs 39 0x4271214071307310428774a57154a56275427042a2818271403121407130431051a974a57154914384b24072a562754273425142704274a5a564b254a25470547542504240319460214043103210) = box17149_9_gram11_run32 :=
  run_from_eq row17149Orientation.signs 32 7 0x4271214071307310428774a57154a56275427042a2818271403121407130431051a974a57154914384b24072a562754273425142704274a5a564b254a25470547542504240319460214043103210 box17149_9_gram11_run0_eq (box17149_9_gram11_run32_eq)

def box17149_9_gram11 : Tree 12 := .close 39 0x4271214071307310428774a57154a56275427042a2818271403121407130431051a974a57154914384b24072a562754273425142704274a5a564b254a25470547542504240319460214043103210
private theorem box17149_9_gram11_checked : box17149_9_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box17149_9_gram11_run (by decide +kernel)

private def box17149_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram10_right.bind (run row17149Orientation.signs 32 0xa75475627642a571514071307420428774a55074a5625142704284328271403121407130431074a53274a25471544072a56275427342704240314310321051a974a5a564a254705451425042403121404310))).map Grid.toRows)
private def box17149_9_gram12_run0 : Option (Grid 12) := box17149_9_gram12_run0Rows.map Grid.ofRows
private theorem box17149_9_gram12_run0_eq : (box17149_9_gram10_right.bind (run row17149Orientation.signs 32 0xa75475627642a571514071307420428774a55074a5625142704284328271403121407130431074a53274a25471544072a56275427342704240314310321051a974a5a564a254705451425042403121404310)) = box17149_9_gram12_run0 := by decide +kernel

private def box17149_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram12_run0.bind (run row17149Orientation.signs 9 0xa75475627642a571514071307420428774a5))).map Grid.toRows)
private def box17149_9_gram12_run32 : Option (Grid 12) := box17149_9_gram12_run32Rows.map Grid.ofRows
private theorem box17149_9_gram12_run32_eq : (box17149_9_gram12_run0.bind (run row17149Orientation.signs 9 0xa75475627642a571514071307420428774a5)) = box17149_9_gram12_run32 := by decide +kernel

private theorem box17149_9_gram12_run : box17149_9_gram10_right.bind (run row17149Orientation.signs 41 0xa75475627642a571514071307420428774a55074a5625142704284328271403121407130431074a53274a25471544072a56275427342704240314310321051a974a5a564a254705451425042403121404310) = box17149_9_gram12_run32 :=
  run_from_eq row17149Orientation.signs 32 9 0xa75475627642a571514071307420428774a55074a5625142704284328271403121407130431074a53274a25471544072a56275427342704240314310321051a974a5a564a254705451425042403121404310 box17149_9_gram12_run0_eq (box17149_9_gram12_run32_eq)

def box17149_9_gram12 : Tree 12 := .close 41 0xa75475627642a571514071307420428774a55074a5625142704284328271403121407130431074a53274a25471544072a56275427342704240314310321051a974a5a564a254705451425042403121404310
private theorem box17149_9_gram12_checked : box17149_9_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram12_run (by decide +kernel)

def box17149_9_gram10 : Tree 12 := .split 47 0x40724031431074a570544072a562504240314310a25470544072a5624031431074a5a25470544072a5624031431074a5a25470544072a5624031431074a5a25470544072a56274a571a4a2547054a56274a5a254a562a29650969265a564 4 5 (34827709071034) box17149_9_gram11 box17149_9_gram12
private theorem box17149_9_gram10_checked : box17149_9_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box17149_9_gram10_run box17149_9_gram10_left_eq box17149_9_gram10_right_eq box17149_9_gram11_checked box17149_9_gram12_checked

def box17149_9_gram6 : Tree 12 := .split 0 0x0 5 6 (142679845270929) box17149_9_gram7 box17149_9_gram10
private theorem box17149_9_gram6_checked : box17149_9_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram6_run box17149_9_gram6_left_eq box17149_9_gram6_right_eq box17149_9_gram7_checked box17149_9_gram10_checked

private theorem box17149_9_gram13_run : box17149_9_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_9_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_9_gram5_right

private def box17149_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram5_right 0 0 5 6 (142679845270929) false).map Grid.toRows)
private def box17149_9_gram13_left : Option (Grid 12) := box17149_9_gram13_leftRows.map Grid.ofRows
private theorem box17149_9_gram13_left_eq : splitChild? row17149Orientation.signs box17149_9_gram5_right 0 0 5 6 (142679845270929) false = box17149_9_gram13_left := by decide +kernel

private def box17149_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram5_right 0 0 5 6 (142679845270929) true).map Grid.toRows)
private def box17149_9_gram13_right : Option (Grid 12) := box17149_9_gram13_rightRows.map Grid.ofRows
private theorem box17149_9_gram13_right_eq : splitChild? row17149Orientation.signs box17149_9_gram5_right 0 0 5 6 (142679845270929) true = box17149_9_gram13_right := by decide +kernel

private def box17149_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram13_left.bind (run row17149Orientation.signs 4 0xa296509692657652))).map Grid.toRows)
private def box17149_9_gram14_run0 : Option (Grid 12) := box17149_9_gram14_run0Rows.map Grid.ofRows
private theorem box17149_9_gram14_run0_eq : (box17149_9_gram13_left.bind (run row17149Orientation.signs 4 0xa296509692657652)) = box17149_9_gram14_run0 := by decide +kernel

private theorem box17149_9_gram14_run : box17149_9_gram13_left.bind (run row17149Orientation.signs 4 0xa296509692657652) = box17149_9_gram14_run0 :=
  box17149_9_gram14_run0_eq

private def box17149_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram14_run0 0 0 4 5 (57848313489274) false).map Grid.toRows)
private def box17149_9_gram14_left : Option (Grid 12) := box17149_9_gram14_leftRows.map Grid.ofRows
private theorem box17149_9_gram14_left_eq : splitChild? row17149Orientation.signs box17149_9_gram14_run0 0 0 4 5 (57848313489274) false = box17149_9_gram14_left := by decide +kernel

private def box17149_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram14_run0 0 0 4 5 (57848313489274) true).map Grid.toRows)
private def box17149_9_gram14_right : Option (Grid 12) := box17149_9_gram14_rightRows.map Grid.ofRows
private theorem box17149_9_gram14_right_eq : splitChild? row17149Orientation.signs box17149_9_gram14_run0 0 0 4 5 (57848313489274) true = box17149_9_gram14_right := by decide +kernel

private def box17149_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram14_left.bind (run row17149Orientation.signs 12 0x74a6706576a474a676a474a676a474a676a474a676a474a6))).map Grid.toRows)
private def box17149_9_gram15_run0 : Option (Grid 12) := box17149_9_gram15_run0Rows.map Grid.ofRows
private theorem box17149_9_gram15_run0_eq : (box17149_9_gram14_left.bind (run row17149Orientation.signs 12 0x74a6706576a474a676a474a676a474a676a474a676a474a6)) = box17149_9_gram15_run0 := by decide +kernel

private theorem box17149_9_gram15_run : box17149_9_gram14_left.bind (run row17149Orientation.signs 12 0x74a6706576a474a676a474a676a474a676a474a676a474a6) = box17149_9_gram15_run0 :=
  box17149_9_gram15_run0_eq

private def box17149_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram15_run0 0 0 5 6 (132055268169085) false).map Grid.toRows)
private def box17149_9_gram15_left : Option (Grid 12) := box17149_9_gram15_leftRows.map Grid.ofRows
private theorem box17149_9_gram15_left_eq : splitChild? row17149Orientation.signs box17149_9_gram15_run0 0 0 5 6 (132055268169085) false = box17149_9_gram15_left := by decide +kernel

private def box17149_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram15_run0 0 0 5 6 (132055268169085) true).map Grid.toRows)
private def box17149_9_gram15_right : Option (Grid 12) := box17149_9_gram15_rightRows.map Grid.ofRows
private theorem box17149_9_gram15_right_eq : splitChild? row17149Orientation.signs box17149_9_gram15_run0 0 0 5 6 (132055268169085) true = box17149_9_gram15_right := by decide +kernel

private def box17149_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram15_left.bind (run row17149Orientation.signs 32 0xa075a5b45074a064a05460724072756260527542704250424031431074a64296ba76946576a4ba54b75476544072945275424031431074a5926542657065a5644072a562))).map Grid.toRows)
private def box17149_9_gram16_run0 : Option (Grid 12) := box17149_9_gram16_run0Rows.map Grid.ofRows
private theorem box17149_9_gram16_run0_eq : (box17149_9_gram15_left.bind (run row17149Orientation.signs 32 0xa075a5b45074a064a05460724072756260527542704250424031431074a64296ba76946576a4ba54b75476544072945275424031431074a5926542657065a5644072a562)) = box17149_9_gram16_run0 := by decide +kernel

private def box17149_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram16_run0.bind (run row17149Orientation.signs 2 0xa075a5b4))).map Grid.toRows)
private def box17149_9_gram16_run32 : Option (Grid 12) := box17149_9_gram16_run32Rows.map Grid.ofRows
private theorem box17149_9_gram16_run32_eq : (box17149_9_gram16_run0.bind (run row17149Orientation.signs 2 0xa075a5b4)) = box17149_9_gram16_run32 := by decide +kernel

private theorem box17149_9_gram16_run : box17149_9_gram15_left.bind (run row17149Orientation.signs 34 0xa075a5b45074a064a05460724072756260527542704250424031431074a64296ba76946576a4ba54b75476544072945275424031431074a5926542657065a5644072a562) = box17149_9_gram16_run32 :=
  run_from_eq row17149Orientation.signs 32 2 0xa075a5b45074a064a05460724072756260527542704250424031431074a64296ba76946576a4ba54b75476544072945275424031431074a5926542657065a5644072a562 box17149_9_gram16_run0_eq (box17149_9_gram16_run32_eq)

def box17149_9_gram16 : Tree 12 := .close 34 0xa075a5b45074a064a05460724072756260527542704250424031431074a64296ba76946576a4ba54b75476544072945275424031431074a5926542657065a5644072a562
private theorem box17149_9_gram16_checked : box17149_9_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box17149_9_gram16_run (by decide +kernel)

private def box17149_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram15_right.bind (run row17149Orientation.signs 32 0xa031a130a310a097a3879765a874a364a06497439043756260529742734284328271403194606340324021407130431082a7507676a4a87432747154a054705440727562734251425042403121404310507674a576a4a5647054a0724072a5624031431074a5706576a471a4a25484b24072a562403132904310429674a5a29594659265706576a4a5644072a562))).map Grid.toRows)
private def box17149_9_gram17_run0 : Option (Grid 12) := box17149_9_gram17_run0Rows.map Grid.ofRows
private theorem box17149_9_gram17_run0_eq : (box17149_9_gram15_right.bind (run row17149Orientation.signs 32 0xa031a130a310a097a3879765a874a364a06497439043756260529742734284328271403194606340324021407130431082a7507676a4a87432747154a054705440727562734251425042403121404310507674a576a4a5647054a0724072a5624031431074a5706576a471a4a25484b24072a562403132904310429674a5a29594659265706576a4a5644072a562)) = box17149_9_gram17_run0 := by decide +kernel

private def box17149_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram17_run0.bind (run row17149Orientation.signs 32 0xa031a130a310a097a3879765a874a364a06497439043756260529742734284328271403194606340324021407130431082a7507676a4a87432747154a05470544072756273425142504240312140))).map Grid.toRows)
private def box17149_9_gram17_run32 : Option (Grid 12) := box17149_9_gram17_run32Rows.map Grid.ofRows
private theorem box17149_9_gram17_run32_eq : (box17149_9_gram17_run0.bind (run row17149Orientation.signs 32 0xa031a130a310a097a3879765a874a364a06497439043756260529742734284328271403194606340324021407130431082a7507676a4a87432747154a05470544072756273425142504240312140)) = box17149_9_gram17_run32 := by decide +kernel

private def box17149_9_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram17_run32.bind (run row17149Orientation.signs 7 0xa031a130a310a097a3879765a874))).map Grid.toRows)
private def box17149_9_gram17_run64 : Option (Grid 12) := box17149_9_gram17_run64Rows.map Grid.ofRows
private theorem box17149_9_gram17_run64_eq : (box17149_9_gram17_run32.bind (run row17149Orientation.signs 7 0xa031a130a310a097a3879765a874)) = box17149_9_gram17_run64 := by decide +kernel

private theorem box17149_9_gram17_run : box17149_9_gram15_right.bind (run row17149Orientation.signs 71 0xa031a130a310a097a3879765a874a364a06497439043756260529742734284328271403194606340324021407130431082a7507676a4a87432747154a054705440727562734251425042403121404310507674a576a4a5647054a0724072a5624031431074a5706576a471a4a25484b24072a562403132904310429674a5a29594659265706576a4a5644072a562) = box17149_9_gram17_run64 :=
  run_from_eq row17149Orientation.signs 32 39 0xa031a130a310a097a3879765a874a364a06497439043756260529742734284328271403194606340324021407130431082a7507676a4a87432747154a054705440727562734251425042403121404310507674a576a4a5647054a0724072a5624031431074a5706576a471a4a25484b24072a562403132904310429674a5a29594659265706576a4a5644072a562 box17149_9_gram17_run0_eq (run_from_eq row17149Orientation.signs 32 7 0xa031a130a310a097a3879765a874a364a06497439043756260529742734284328271403194606340324021407130431082a7507676a4a87432747154a05470544072756273425142504240312140 box17149_9_gram17_run32_eq (box17149_9_gram17_run64_eq))

def box17149_9_gram17 : Tree 12 := .close 71 0xa031a130a310a097a3879765a874a364a06497439043756260529742734284328271403194606340324021407130431082a7507676a4a87432747154a054705440727562734251425042403121404310507674a576a4a5647054a0724072a5624031431074a5706576a471a4a25484b24072a562403132904310429674a5a29594659265706576a4a5644072a562
private theorem box17149_9_gram17_checked : box17149_9_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram17_run (by decide +kernel)

def box17149_9_gram15 : Tree 12 := .split 12 0x74a6706576a474a676a474a676a474a676a474a676a474a6 5 6 (132055268169085) box17149_9_gram16 box17149_9_gram17
private theorem box17149_9_gram15_checked : box17149_9_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram15_run box17149_9_gram15_left_eq box17149_9_gram15_right_eq box17149_9_gram16_checked box17149_9_gram17_checked

private def box17149_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram14_right.bind (run row17149Orientation.signs 32 0xa2947054407240319460431074a570544072a56250424031431074a5a2944072a56240319460431074a5706576a471a4a2944072a562946074a5706576a4a2944072a562946074a6706576a4a29474a6946576a4a564))).map Grid.toRows)
private def box17149_9_gram18_run0 : Option (Grid 12) := box17149_9_gram18_run0Rows.map Grid.ofRows
private theorem box17149_9_gram18_run0_eq : (box17149_9_gram14_right.bind (run row17149Orientation.signs 32 0xa2947054407240319460431074a570544072a56250424031431074a5a2944072a56240319460431074a5706576a471a4a2944072a562946074a5706576a4a2944072a562946074a6706576a4a29474a6946576a4a564)) = box17149_9_gram18_run0 := by decide +kernel

private def box17149_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram18_run0.bind (run row17149Orientation.signs 11 0xa2947054407240319460431074a570544072a5625042))).map Grid.toRows)
private def box17149_9_gram18_run32 : Option (Grid 12) := box17149_9_gram18_run32Rows.map Grid.ofRows
private theorem box17149_9_gram18_run32_eq : (box17149_9_gram18_run0.bind (run row17149Orientation.signs 11 0xa2947054407240319460431074a570544072a5625042)) = box17149_9_gram18_run32 := by decide +kernel

private theorem box17149_9_gram18_run : box17149_9_gram14_right.bind (run row17149Orientation.signs 43 0xa2947054407240319460431074a570544072a56250424031431074a5a2944072a56240319460431074a5706576a471a4a2944072a562946074a5706576a4a2944072a562946074a6706576a4a29474a6946576a4a564) = box17149_9_gram18_run32 :=
  run_from_eq row17149Orientation.signs 32 11 0xa2947054407240319460431074a570544072a56250424031431074a5a2944072a56240319460431074a5706576a471a4a2944072a562946074a5706576a4a2944072a562946074a6706576a4a29474a6946576a4a564 box17149_9_gram18_run0_eq (box17149_9_gram18_run32_eq)

private def box17149_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram18_run32 0 0 5 6 (132055268169085) false).map Grid.toRows)
private def box17149_9_gram18_left : Option (Grid 12) := box17149_9_gram18_leftRows.map Grid.ofRows
private theorem box17149_9_gram18_left_eq : splitChild? row17149Orientation.signs box17149_9_gram18_run32 0 0 5 6 (132055268169085) false = box17149_9_gram18_left := by decide +kernel

private def box17149_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram18_run32 0 0 5 6 (132055268169085) true).map Grid.toRows)
private def box17149_9_gram18_right : Option (Grid 12) := box17149_9_gram18_rightRows.map Grid.ofRows
private theorem box17149_9_gram18_right_eq : splitChild? row17149Orientation.signs box17149_9_gram18_run32 0 0 5 6 (132055268169085) true = box17149_9_gram18_right := by decide +kernel

private def box17149_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram18_left.bind (run row17149Orientation.signs 32 0xa76476427420428774a5a5b476a4a5644072ba62a56275628432a2818271403121407130431074a5a5b476a432747154ba62a5627562734251427042403121404310a25440724031431074a5a5b476a44072ba62ba60a094a254b0547054a072a5627562b04240314310507674a576a4a2544072a5624031431074a5b254a2544072a56240313290431042965096a295946592657065))).map Grid.toRows)
private def box17149_9_gram19_run0 : Option (Grid 12) := box17149_9_gram19_run0Rows.map Grid.ofRows
private theorem box17149_9_gram19_run0_eq : (box17149_9_gram18_left.bind (run row17149Orientation.signs 32 0xa76476427420428774a5a5b476a4a5644072ba62a56275628432a2818271403121407130431074a5a5b476a432747154ba62a5627562734251427042403121404310a25440724031431074a5a5b476a44072ba62ba60a094a254b0547054a072a5627562b04240314310507674a576a4a2544072a5624031431074a5b254a2544072a56240313290431042965096a295946592657065)) = box17149_9_gram19_run0 := by decide +kernel

private def box17149_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram19_run0.bind (run row17149Orientation.signs 32 0xa76476427420428774a5a5b476a4a5644072ba62a56275628432a2818271403121407130431074a5a5b476a432747154ba62a5627562734251427042403121404310a25440724031431074a5a5b476a44072ba62ba60))).map Grid.toRows)
private def box17149_9_gram19_run32 : Option (Grid 12) := box17149_9_gram19_run32Rows.map Grid.ofRows
private theorem box17149_9_gram19_run32_eq : (box17149_9_gram19_run0.bind (run row17149Orientation.signs 32 0xa76476427420428774a5a5b476a4a5644072ba62a56275628432a2818271403121407130431074a5a5b476a432747154ba62a5627562734251427042403121404310a25440724031431074a5a5b476a44072ba62ba60)) = box17149_9_gram19_run32 := by decide +kernel

private def box17149_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram19_run32.bind (run row17149Orientation.signs 11 0xa76476427420428774a5a5b476a4a5644072ba62a562))).map Grid.toRows)
private def box17149_9_gram19_run64 : Option (Grid 12) := box17149_9_gram19_run64Rows.map Grid.ofRows
private theorem box17149_9_gram19_run64_eq : (box17149_9_gram19_run32.bind (run row17149Orientation.signs 11 0xa76476427420428774a5a5b476a4a5644072ba62a562)) = box17149_9_gram19_run64 := by decide +kernel

private theorem box17149_9_gram19_run : box17149_9_gram18_left.bind (run row17149Orientation.signs 75 0xa76476427420428774a5a5b476a4a5644072ba62a56275628432a2818271403121407130431074a5a5b476a432747154ba62a5627562734251427042403121404310a25440724031431074a5a5b476a44072ba62ba60a094a254b0547054a072a5627562b04240314310507674a576a4a2544072a5624031431074a5b254a2544072a56240313290431042965096a295946592657065) = box17149_9_gram19_run64 :=
  run_from_eq row17149Orientation.signs 32 43 0xa76476427420428774a5a5b476a4a5644072ba62a56275628432a2818271403121407130431074a5a5b476a432747154ba62a5627562734251427042403121404310a25440724031431074a5a5b476a44072ba62ba60a094a254b0547054a072a5627562b04240314310507674a576a4a2544072a5624031431074a5b254a2544072a56240313290431042965096a295946592657065 box17149_9_gram19_run0_eq (run_from_eq row17149Orientation.signs 32 11 0xa76476427420428774a5a5b476a4a5644072ba62a56275628432a2818271403121407130431074a5a5b476a432747154ba62a5627562734251427042403121404310a25440724031431074a5a5b476a44072ba62ba60 box17149_9_gram19_run32_eq (box17149_9_gram19_run64_eq))

def box17149_9_gram19 : Tree 12 := .close 75 0xa76476427420428774a5a5b476a4a5644072ba62a56275628432a2818271403121407130431074a5a5b476a432747154ba62a5627562734251427042403121404310a25440724031431074a5a5b476a44072ba62ba60a094a254b0547054a072a5627562b04240314310507674a576a4a2544072a5624031431074a5b254a2544072a56240313290431042965096a295946592657065
private theorem box17149_9_gram19_checked : box17149_9_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box17149_9_gram19_run (by decide +kernel)

private def box17149_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram18_right.bind (run row17149Orientation.signs 32 0x428774a57562843282713240214071307310431082a776a4a8743274715470544072734251425042403121407120431074a5705450924072a562403132904310429674a5a29594659265a56470544072a562504240314310))).map Grid.toRows)
private def box17149_9_gram20_run0 : Option (Grid 12) := box17149_9_gram20_run0Rows.map Grid.ofRows
private theorem box17149_9_gram20_run0_eq : (box17149_9_gram18_right.bind (run row17149Orientation.signs 32 0x428774a57562843282713240214071307310431082a776a4a8743274715470544072734251425042403121407120431074a5705450924072a562403132904310429674a5a29594659265a56470544072a562504240314310)) = box17149_9_gram20_run0 := by decide +kernel

private def box17149_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram20_run0.bind (run row17149Orientation.signs 12 0x428774a57562843282713240214071307310431082a776a4))).map Grid.toRows)
private def box17149_9_gram20_run32 : Option (Grid 12) := box17149_9_gram20_run32Rows.map Grid.ofRows
private theorem box17149_9_gram20_run32_eq : (box17149_9_gram20_run0.bind (run row17149Orientation.signs 12 0x428774a57562843282713240214071307310431082a776a4)) = box17149_9_gram20_run32 := by decide +kernel

private theorem box17149_9_gram20_run : box17149_9_gram18_right.bind (run row17149Orientation.signs 44 0x428774a57562843282713240214071307310431082a776a4a8743274715470544072734251425042403121407120431074a5705450924072a562403132904310429674a5a29594659265a56470544072a562504240314310) = box17149_9_gram20_run32 :=
  run_from_eq row17149Orientation.signs 32 12 0x428774a57562843282713240214071307310431082a776a4a8743274715470544072734251425042403121407120431074a5705450924072a562403132904310429674a5a29594659265a56470544072a562504240314310 box17149_9_gram20_run0_eq (box17149_9_gram20_run32_eq)

def box17149_9_gram20 : Tree 12 := .close 44 0x428774a57562843282713240214071307310431082a776a4a8743274715470544072734251425042403121407120431074a5705450924072a562403132904310429674a5a29594659265a56470544072a562504240314310
private theorem box17149_9_gram20_checked : box17149_9_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram20_run (by decide +kernel)

def box17149_9_gram18 : Tree 12 := .split 43 0xa2947054407240319460431074a570544072a56250424031431074a5a2944072a56240319460431074a5706576a471a4a2944072a562946074a5706576a4a2944072a562946074a6706576a4a29474a6946576a4a564 5 6 (132055268169085) box17149_9_gram19 box17149_9_gram20
private theorem box17149_9_gram18_checked : box17149_9_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box17149_9_gram18_run box17149_9_gram18_left_eq box17149_9_gram18_right_eq box17149_9_gram19_checked box17149_9_gram20_checked

def box17149_9_gram14 : Tree 12 := .split 4 0xa296509692657652 4 5 (57848313489274) box17149_9_gram15 box17149_9_gram18
private theorem box17149_9_gram14_checked : box17149_9_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram14_run box17149_9_gram14_left_eq box17149_9_gram14_right_eq box17149_9_gram15_checked box17149_9_gram18_checked

private def box17149_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram13_right.bind (run row17149Orientation.signs 32 0x40312140431074a54072a5624031431074a5a29470544072a562504240319460431074a5a29470544072a562403194604310a2947054407240319460431074a571a470544072a5624031431074a5a29470544072a562403194604310a29470544072402194602140705440724021214074a57054a56274a5a294a562a2964296509694659265a564))).map Grid.toRows)
private def box17149_9_gram21_run0 : Option (Grid 12) := box17149_9_gram21_run0Rows.map Grid.ofRows
private theorem box17149_9_gram21_run0_eq : (box17149_9_gram13_right.bind (run row17149Orientation.signs 32 0x40312140431074a54072a5624031431074a5a29470544072a562504240319460431074a5a29470544072a562403194604310a2947054407240319460431074a571a470544072a5624031431074a5a29470544072a562403194604310a29470544072402194602140705440724021214074a57054a56274a5a294a562a2964296509694659265a564)) = box17149_9_gram21_run0 := by decide +kernel

private def box17149_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram21_run0.bind (run row17149Orientation.signs 32 0x40312140431074a54072a5624031431074a5a29470544072a562504240319460431074a5a29470544072a562403194604310a2947054407240319460431074a571a470544072a562))).map Grid.toRows)
private def box17149_9_gram21_run32 : Option (Grid 12) := box17149_9_gram21_run32Rows.map Grid.ofRows
private theorem box17149_9_gram21_run32_eq : (box17149_9_gram21_run0.bind (run row17149Orientation.signs 32 0x40312140431074a54072a5624031431074a5a29470544072a562504240319460431074a5a29470544072a562403194604310a2947054407240319460431074a571a470544072a562)) = box17149_9_gram21_run32 := by decide +kernel

private def box17149_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram21_run32.bind (run row17149Orientation.signs 4 0x40312140431074a5))).map Grid.toRows)
private def box17149_9_gram21_run64 : Option (Grid 12) := box17149_9_gram21_run64Rows.map Grid.ofRows
private theorem box17149_9_gram21_run64_eq : (box17149_9_gram21_run32.bind (run row17149Orientation.signs 4 0x40312140431074a5)) = box17149_9_gram21_run64 := by decide +kernel

private theorem box17149_9_gram21_run : box17149_9_gram13_right.bind (run row17149Orientation.signs 68 0x40312140431074a54072a5624031431074a5a29470544072a562504240319460431074a5a29470544072a562403194604310a2947054407240319460431074a571a470544072a5624031431074a5a29470544072a562403194604310a29470544072402194602140705440724021214074a57054a56274a5a294a562a2964296509694659265a564) = box17149_9_gram21_run64 :=
  run_from_eq row17149Orientation.signs 32 36 0x40312140431074a54072a5624031431074a5a29470544072a562504240319460431074a5a29470544072a562403194604310a2947054407240319460431074a571a470544072a5624031431074a5a29470544072a562403194604310a29470544072402194602140705440724021214074a57054a56274a5a294a562a2964296509694659265a564 box17149_9_gram21_run0_eq (run_from_eq row17149Orientation.signs 32 4 0x40312140431074a54072a5624031431074a5a29470544072a562504240319460431074a5a29470544072a562403194604310a2947054407240319460431074a571a470544072a562 box17149_9_gram21_run32_eq (box17149_9_gram21_run64_eq))

private def box17149_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram21_run64 0 0 4 5 (57848313489274) false).map Grid.toRows)
private def box17149_9_gram21_left : Option (Grid 12) := box17149_9_gram21_leftRows.map Grid.ofRows
private theorem box17149_9_gram21_left_eq : splitChild? row17149Orientation.signs box17149_9_gram21_run64 0 0 4 5 (57848313489274) false = box17149_9_gram21_left := by decide +kernel

private def box17149_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram21_run64 0 0 4 5 (57848313489274) true).map Grid.toRows)
private def box17149_9_gram21_right : Option (Grid 12) := box17149_9_gram21_rightRows.map Grid.ofRows
private theorem box17149_9_gram21_right_eq : splitChild? row17149Orientation.signs box17149_9_gram21_run64 0 0 4 5 (57848313489274) true = box17149_9_gram21_right := by decide +kernel

private def box17149_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram21_left.bind (run row17149Orientation.signs 30 0x7420428774a54072a56284328271403121407130431074a571a53274a2544072a56270424031431074a5a564a2547054734251425042403143103210))).map Grid.toRows)
private def box17149_9_gram22_run0 : Option (Grid 12) := box17149_9_gram22_run0Rows.map Grid.ofRows
private theorem box17149_9_gram22_run0_eq : (box17149_9_gram21_left.bind (run row17149Orientation.signs 30 0x7420428774a54072a56284328271403121407130431074a571a53274a2544072a56270424031431074a5a564a2547054734251425042403143103210)) = box17149_9_gram22_run0 := by decide +kernel

private theorem box17149_9_gram22_run : box17149_9_gram21_left.bind (run row17149Orientation.signs 30 0x7420428774a54072a56284328271403121407130431074a571a53274a2544072a56270424031431074a5a564a2547054734251425042403143103210) = box17149_9_gram22_run0 :=
  box17149_9_gram22_run0_eq

def box17149_9_gram22 : Tree 12 := .close 30 0x7420428774a54072a56284328271403121407130431074a571a53274a2544072a56270424031431074a5a564a2547054734251425042403143103210
private theorem box17149_9_gram22_checked : box17149_9_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box17149_9_gram22_run (by decide +kernel)

private def box17149_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram21_right.bind (run row17149Orientation.signs 31 0x7420428740a674a5a064a072a562605284328271403121407120431082a7429671a5a29594653274a5645164506440726152734251424031214043103210))).map Grid.toRows)
private def box17149_9_gram23_run0 : Option (Grid 12) := box17149_9_gram23_run0Rows.map Grid.ofRows
private theorem box17149_9_gram23_run0_eq : (box17149_9_gram21_right.bind (run row17149Orientation.signs 31 0x7420428740a674a5a064a072a562605284328271403121407120431082a7429671a5a29594653274a5645164506440726152734251424031214043103210)) = box17149_9_gram23_run0 := by decide +kernel

private theorem box17149_9_gram23_run : box17149_9_gram21_right.bind (run row17149Orientation.signs 31 0x7420428740a674a5a064a072a562605284328271403121407120431082a7429671a5a29594653274a5645164506440726152734251424031214043103210) = box17149_9_gram23_run0 :=
  box17149_9_gram23_run0_eq

def box17149_9_gram23 : Tree 12 := .close 31 0x7420428740a674a5a064a072a562605284328271403121407120431082a7429671a5a29594653274a5645164506440726152734251424031214043103210
private theorem box17149_9_gram23_checked : box17149_9_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram23_run (by decide +kernel)

def box17149_9_gram21 : Tree 12 := .split 68 0x40312140431074a54072a5624031431074a5a29470544072a562504240319460431074a5a29470544072a562403194604310a2947054407240319460431074a571a470544072a5624031431074a5a29470544072a562403194604310a29470544072402194602140705440724021214074a57054a56274a5a294a562a2964296509694659265a564 4 5 (57848313489274) box17149_9_gram22 box17149_9_gram23
private theorem box17149_9_gram21_checked : box17149_9_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box17149_9_gram21_run box17149_9_gram21_left_eq box17149_9_gram21_right_eq box17149_9_gram22_checked box17149_9_gram23_checked

def box17149_9_gram13 : Tree 12 := .split 0 0x0 5 6 (142679845270929) box17149_9_gram14 box17149_9_gram21
private theorem box17149_9_gram13_checked : box17149_9_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_9_gram13_run box17149_9_gram13_left_eq box17149_9_gram13_right_eq box17149_9_gram14_checked box17149_9_gram21_checked

def box17149_9_gram5 : Tree 12 := .split 0 0x0 4 5 (46338011280154) box17149_9_gram6 box17149_9_gram13
private theorem box17149_9_gram5_checked : box17149_9_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram5_run box17149_9_gram5_left_eq box17149_9_gram5_right_eq box17149_9_gram6_checked box17149_9_gram13_checked

private theorem box17149_9_gram24_run : box17149_9_gram4_right.bind (run row17149Orientation.signs 0 0x0) = box17149_9_gram4_right :=
  run_from_zero row17149Orientation.signs 0 box17149_9_gram4_right

private def box17149_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram4_right 0 0 4 5 (46338011280154) false).map Grid.toRows)
private def box17149_9_gram24_left : Option (Grid 12) := box17149_9_gram24_leftRows.map Grid.ofRows
private theorem box17149_9_gram24_left_eq : splitChild? row17149Orientation.signs box17149_9_gram4_right 0 0 4 5 (46338011280154) false = box17149_9_gram24_left := by decide +kernel

private def box17149_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram4_right 0 0 4 5 (46338011280154) true).map Grid.toRows)
private def box17149_9_gram24_right : Option (Grid 12) := box17149_9_gram24_rightRows.map Grid.ofRows
private theorem box17149_9_gram24_right_eq : splitChild? row17149Orientation.signs box17149_9_gram4_right 0 0 4 5 (46338011280154) true = box17149_9_gram24_right := by decide +kernel

private def box17149_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram24_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_9_gram25_run0 : Option (Grid 12) := box17149_9_gram25_run0Rows.map Grid.ofRows
private theorem box17149_9_gram25_run0_eq : (box17149_9_gram24_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_9_gram25_run0 := by decide +kernel

private theorem box17149_9_gram25_run : box17149_9_gram24_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_9_gram25_run0 :=
  box17149_9_gram25_run0_eq

private def box17149_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram25_run0 0 0 5 6 (185178153678305) false).map Grid.toRows)
private def box17149_9_gram25_left : Option (Grid 12) := box17149_9_gram25_leftRows.map Grid.ofRows
private theorem box17149_9_gram25_left_eq : splitChild? row17149Orientation.signs box17149_9_gram25_run0 0 0 5 6 (185178153678305) false = box17149_9_gram25_left := by decide +kernel

private def box17149_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram25_run0 0 0 5 6 (185178153678305) true).map Grid.toRows)
private def box17149_9_gram25_right : Option (Grid 12) := box17149_9_gram25_rightRows.map Grid.ofRows
private theorem box17149_9_gram25_right_eq : splitChild? row17149Orientation.signs box17149_9_gram25_run0 0 0 5 6 (185178153678305) true = box17149_9_gram25_right := by decide +kernel

private def box17149_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram25_left.bind (run row17149Orientation.signs 32 0x4072403143107054407240314310705440724031431070544072403143107054407240314310705440724031431070544072403143107054407240212140705440724021214071a4705474a5a562a29650969265))).map Grid.toRows)
private def box17149_9_gram26_run0 : Option (Grid 12) := box17149_9_gram26_run0Rows.map Grid.ofRows
private theorem box17149_9_gram26_run0_eq : (box17149_9_gram25_left.bind (run row17149Orientation.signs 32 0x4072403143107054407240314310705440724031431070544072403143107054407240314310705440724031431070544072403143107054407240212140705440724021214071a4705474a5a562a29650969265)) = box17149_9_gram26_run0 := by decide +kernel

private def box17149_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram26_run0.bind (run row17149Orientation.signs 10 0x4072403143107054407240314310705440724031))).map Grid.toRows)
private def box17149_9_gram26_run32 : Option (Grid 12) := box17149_9_gram26_run32Rows.map Grid.ofRows
private theorem box17149_9_gram26_run32_eq : (box17149_9_gram26_run0.bind (run row17149Orientation.signs 10 0x4072403143107054407240314310705440724031)) = box17149_9_gram26_run32 := by decide +kernel

private theorem box17149_9_gram26_run : box17149_9_gram25_left.bind (run row17149Orientation.signs 42 0x4072403143107054407240314310705440724031431070544072403143107054407240314310705440724031431070544072403143107054407240212140705440724021214071a4705474a5a562a29650969265) = box17149_9_gram26_run32 :=
  run_from_eq row17149Orientation.signs 32 10 0x4072403143107054407240314310705440724031431070544072403143107054407240314310705440724031431070544072403143107054407240212140705440724021214071a4705474a5a562a29650969265 box17149_9_gram26_run0_eq (box17149_9_gram26_run32_eq)

private def box17149_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram26_run32 0 0 4 5 (34827709071034) false).map Grid.toRows)
private def box17149_9_gram26_left : Option (Grid 12) := box17149_9_gram26_leftRows.map Grid.ofRows
private theorem box17149_9_gram26_left_eq : splitChild? row17149Orientation.signs box17149_9_gram26_run32 0 0 4 5 (34827709071034) false = box17149_9_gram26_left := by decide +kernel

private def box17149_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_9_gram26_run32 0 0 4 5 (34827709071034) true).map Grid.toRows)
private def box17149_9_gram26_right : Option (Grid 12) := box17149_9_gram26_rightRows.map Grid.ofRows
private theorem box17149_9_gram26_right_eq : splitChild? row17149Orientation.signs box17149_9_gram26_run32 0 0 4 5 (34827709071034) true = box17149_9_gram26_right := by decide +kernel

private def box17149_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram26_left.bind (run row17149Orientation.signs 32 0x4031437074307310431074a57354715470544072a562754251425042403121407120431051a950a974a5a2547054a0724072a562754251424031431074a5a564a25470547542504240314310))).map Grid.toRows)
private def box17149_9_gram27_run0 : Option (Grid 12) := box17149_9_gram27_run0Rows.map Grid.ofRows
private theorem box17149_9_gram27_run0_eq : (box17149_9_gram26_left.bind (run row17149Orientation.signs 32 0x4031437074307310431074a57354715470544072a562754251425042403121407120431051a950a974a5a2547054a0724072a562754251424031431074a5a564a25470547542504240314310)) = box17149_9_gram27_run0 := by decide +kernel

private def box17149_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram27_run0.bind (run row17149Orientation.signs 6 0x4031437074307310431074a5))).map Grid.toRows)
private def box17149_9_gram27_run32 : Option (Grid 12) := box17149_9_gram27_run32Rows.map Grid.ofRows
private theorem box17149_9_gram27_run32_eq : (box17149_9_gram27_run0.bind (run row17149Orientation.signs 6 0x4031437074307310431074a5)) = box17149_9_gram27_run32 := by decide +kernel

private theorem box17149_9_gram27_run : box17149_9_gram26_left.bind (run row17149Orientation.signs 38 0x4031437074307310431074a57354715470544072a562754251425042403121407120431051a950a974a5a2547054a0724072a562754251424031431074a5a564a25470547542504240314310) = box17149_9_gram27_run32 :=
  run_from_eq row17149Orientation.signs 32 6 0x4031437074307310431074a57354715470544072a562754251425042403121407120431051a950a974a5a2547054a0724072a562754251424031431074a5a564a25470547542504240314310 box17149_9_gram27_run0_eq (box17149_9_gram27_run32_eq)

def box17149_9_gram27 : Tree 12 := .close 38 0x4031437074307310431074a57354715470544072a562754251425042403121407120431051a950a974a5a2547054a0724072a562754251424031431074a5a564a25470547542504240314310
private theorem box17149_9_gram27_checked : box17149_9_gram27.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box17149_9_gram27_run (by decide +kernel)

private def box17149_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram26_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_9_gram28_run0 : Option (Grid 12) := box17149_9_gram28_run0Rows.map Grid.ofRows
private theorem box17149_9_gram28_run0_eq : (box17149_9_gram26_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_9_gram28_run0 := by decide +kernel

private theorem box17149_9_gram28_run : box17149_9_gram26_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_9_gram28_run0 :=
  box17149_9_gram28_run0_eq

def box17149_9_gram28 : Tree 12 := .close 1 0x6054
private theorem box17149_9_gram28_checked : box17149_9_gram28.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram28_run (by decide +kernel)

def box17149_9_gram26 : Tree 12 := .split 42 0x4072403143107054407240314310705440724031431070544072403143107054407240314310705440724031431070544072403143107054407240212140705440724021214071a4705474a5a562a29650969265 4 5 (34827709071034) box17149_9_gram27 box17149_9_gram28
private theorem box17149_9_gram26_checked : box17149_9_gram26.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram26_run box17149_9_gram26_left_eq box17149_9_gram26_right_eq box17149_9_gram27_checked box17149_9_gram28_checked

private def box17149_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram25_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_9_gram29_run0 : Option (Grid 12) := box17149_9_gram29_run0Rows.map Grid.ofRows
private theorem box17149_9_gram29_run0_eq : (box17149_9_gram25_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_9_gram29_run0 := by decide +kernel

private theorem box17149_9_gram29_run : box17149_9_gram25_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_9_gram29_run0 :=
  box17149_9_gram29_run0_eq

def box17149_9_gram29 : Tree 12 := .close 1 0x6054
private theorem box17149_9_gram29_checked : box17149_9_gram29.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram29_run (by decide +kernel)

def box17149_9_gram25 : Tree 12 := .split 1 0xa564 5 6 (185178153678305) box17149_9_gram26 box17149_9_gram29
private theorem box17149_9_gram25_checked : box17149_9_gram25.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram25_run box17149_9_gram25_left_eq box17149_9_gram25_right_eq box17149_9_gram26_checked box17149_9_gram29_checked

private def box17149_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_9_gram24_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_9_gram30_run0 : Option (Grid 12) := box17149_9_gram30_run0Rows.map Grid.ofRows
private theorem box17149_9_gram30_run0_eq : (box17149_9_gram24_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_9_gram30_run0 := by decide +kernel

private theorem box17149_9_gram30_run : box17149_9_gram24_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_9_gram30_run0 :=
  box17149_9_gram30_run0_eq

def box17149_9_gram30 : Tree 12 := .close 1 0x6054
private theorem box17149_9_gram30_checked : box17149_9_gram30.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box17149_9_gram30_run (by decide +kernel)

def box17149_9_gram24 : Tree 12 := .split 0 0x0 4 5 (46338011280154) box17149_9_gram25 box17149_9_gram30
private theorem box17149_9_gram24_checked : box17149_9_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_9_gram24_run box17149_9_gram24_left_eq box17149_9_gram24_right_eq box17149_9_gram25_checked box17149_9_gram30_checked

def box17149_9_gram4 : Tree 12 := .split 0 0x0 5 6 (163928999474617) box17149_9_gram5 box17149_9_gram24
theorem box17149_9_gram4_checked : box17149_9_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_9_gram4_run box17149_9_gram4_left_eq box17149_9_gram4_right_eq box17149_9_gram5_checked box17149_9_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
