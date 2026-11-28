module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box07.Bounds

/-! # Gram checks for row 21110 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_7_gram5_run : box21110_7_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_7_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_7_gram4_left

private def box21110_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram4_left 0 0 1 2 (81964124993125) false).map Grid.toRows)
private def box21110_7_gram5_left : Option (Grid 12) := box21110_7_gram5_leftRows.map Grid.ofRows
private theorem box21110_7_gram5_left_eq : splitChild? row21110Orientation.signs box21110_7_gram4_left 0 0 1 2 (81964124993125) false = box21110_7_gram5_left := by decide +kernel

private def box21110_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram4_left 0 0 1 2 (81964124993125) true).map Grid.toRows)
private def box21110_7_gram5_right : Option (Grid 12) := box21110_7_gram5_rightRows.map Grid.ofRows
private theorem box21110_7_gram5_right_eq : splitChild? row21110Orientation.signs box21110_7_gram4_left 0 0 1 2 (81964124993125) true = box21110_7_gram5_right := by decide +kernel

private def box21110_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram5_left.bind (run row21110Orientation.signs 18 0x654353216340541021536052532150213210215365435321541032102153532150213210))).map Grid.toRows)
private def box21110_7_gram6_run0 : Option (Grid 12) := box21110_7_gram6_run0Rows.map Grid.ofRows
private theorem box21110_7_gram6_run0_eq : (box21110_7_gram5_left.bind (run row21110Orientation.signs 18 0x654353216340541021536052532150213210215365435321541032102153532150213210)) = box21110_7_gram6_run0 := by decide +kernel

private theorem box21110_7_gram6_run : box21110_7_gram5_left.bind (run row21110Orientation.signs 18 0x654353216340541021536052532150213210215365435321541032102153532150213210) = box21110_7_gram6_run0 :=
  box21110_7_gram6_run0_eq

private def box21110_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram6_run0 0 0 0 7 (146962079708026) false).map Grid.toRows)
private def box21110_7_gram6_left : Option (Grid 12) := box21110_7_gram6_leftRows.map Grid.ofRows
private theorem box21110_7_gram6_left_eq : splitChild? row21110Orientation.signs box21110_7_gram6_run0 0 0 0 7 (146962079708026) false = box21110_7_gram6_left := by decide +kernel

private def box21110_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram6_run0 0 0 0 7 (146962079708026) true).map Grid.toRows)
private def box21110_7_gram6_right : Option (Grid 12) := box21110_7_gram6_rightRows.map Grid.ofRows
private theorem box21110_7_gram6_right_eq : splitChild? row21110Orientation.signs box21110_7_gram6_run0 0 0 0 7 (146962079708026) true = box21110_7_gram6_right := by decide +kernel

private def box21110_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram6_left.bind (run row21110Orientation.signs 32 0x90739043739093709340907673646072762176907490907671947690749096409076904176219640614090767194605291329640907692739253654376219640634061407194915490549573745360527351745075207120))).map Grid.toRows)
private def box21110_7_gram7_run0 : Option (Grid 12) := box21110_7_gram7_run0Rows.map Grid.ofRows
private theorem box21110_7_gram7_run0_eq : (box21110_7_gram6_left.bind (run row21110Orientation.signs 32 0x90739043739093709340907673646072762176907490907671947690749096409076904176219640614090767194605291329640907692739253654376219640634061407194915490549573745360527351745075207120)) = box21110_7_gram7_run0 := by decide +kernel

private def box21110_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram7_run0.bind (run row21110Orientation.signs 12 0x907390437390937093409076736460727621769074909076))).map Grid.toRows)
private def box21110_7_gram7_run32 : Option (Grid 12) := box21110_7_gram7_run32Rows.map Grid.ofRows
private theorem box21110_7_gram7_run32_eq : (box21110_7_gram7_run0.bind (run row21110Orientation.signs 12 0x907390437390937093409076736460727621769074909076)) = box21110_7_gram7_run32 := by decide +kernel

private theorem box21110_7_gram7_run : box21110_7_gram6_left.bind (run row21110Orientation.signs 44 0x90739043739093709340907673646072762176907490907671947690749096409076904176219640614090767194605291329640907692739253654376219640634061407194915490549573745360527351745075207120) = box21110_7_gram7_run32 :=
  run_from_eq row21110Orientation.signs 32 12 0x90739043739093709340907673646072762176907490907671947690749096409076904176219640614090767194605291329640907692739253654376219640634061407194915490549573745360527351745075207120 box21110_7_gram7_run0_eq (box21110_7_gram7_run32_eq)

def box21110_7_gram7 : Tree 12 := .close 44 0x90739043739093709340907673646072762176907490907671947690749096409076904176219640614090767194605291329640907692739253654376219640634061407194915490549573745360527351745075207120
private theorem box21110_7_gram7_checked : box21110_7_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram7_run (by decide +kernel)

private theorem box21110_7_gram8_run : box21110_7_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_7_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_7_gram6_right

private def box21110_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram6_right 0 0 1 2 (66585502687715) false).map Grid.toRows)
private def box21110_7_gram8_left : Option (Grid 12) := box21110_7_gram8_leftRows.map Grid.ofRows
private theorem box21110_7_gram8_left_eq : splitChild? row21110Orientation.signs box21110_7_gram6_right 0 0 1 2 (66585502687715) false = box21110_7_gram8_left := by decide +kernel

private def box21110_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram6_right 0 0 1 2 (66585502687715) true).map Grid.toRows)
private def box21110_7_gram8_right : Option (Grid 12) := box21110_7_gram8_rightRows.map Grid.ofRows
private theorem box21110_7_gram8_right_eq : splitChild? row21110Orientation.signs box21110_7_gram6_right 0 0 1 2 (66585502687715) true = box21110_7_gram8_right := by decide +kernel

private def box21110_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram8_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_7_gram9_run0 : Option (Grid 12) := box21110_7_gram9_run0Rows.map Grid.ofRows
private theorem box21110_7_gram9_run0_eq : (box21110_7_gram8_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_7_gram9_run0 := by decide +kernel

private theorem box21110_7_gram9_run : box21110_7_gram8_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_7_gram9_run0 :=
  box21110_7_gram9_run0_eq

def box21110_7_gram9 : Tree 12 := .close 2 0x31203251
private theorem box21110_7_gram9_checked : box21110_7_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram9_run (by decide +kernel)

private def box21110_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram8_right.bind (run row21110Orientation.signs 32 0x90766052654396406340907660526543a0517621964063406140a154a05460529042a451904154109154957392739253654375324231732153215021712042103210))).map Grid.toRows)
private def box21110_7_gram10_run0 : Option (Grid 12) := box21110_7_gram10_run0Rows.map Grid.ofRows
private theorem box21110_7_gram10_run0_eq : (box21110_7_gram8_right.bind (run row21110Orientation.signs 32 0x90766052654396406340907660526543a0517621964063406140a154a05460529042a451904154109154957392739253654375324231732153215021712042103210)) = box21110_7_gram10_run0 := by decide +kernel

private def box21110_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram10_run0.bind (run row21110Orientation.signs 1 0x9076))).map Grid.toRows)
private def box21110_7_gram10_run32 : Option (Grid 12) := box21110_7_gram10_run32Rows.map Grid.ofRows
private theorem box21110_7_gram10_run32_eq : (box21110_7_gram10_run0.bind (run row21110Orientation.signs 1 0x9076)) = box21110_7_gram10_run32 := by decide +kernel

private theorem box21110_7_gram10_run : box21110_7_gram8_right.bind (run row21110Orientation.signs 33 0x90766052654396406340907660526543a0517621964063406140a154a05460529042a451904154109154957392739253654375324231732153215021712042103210) = box21110_7_gram10_run32 :=
  run_from_eq row21110Orientation.signs 32 1 0x90766052654396406340907660526543a0517621964063406140a154a05460529042a451904154109154957392739253654375324231732153215021712042103210 box21110_7_gram10_run0_eq (box21110_7_gram10_run32_eq)

private def box21110_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram10_run32 0 0 0 7 (156925628155684) false).map Grid.toRows)
private def box21110_7_gram10_left : Option (Grid 12) := box21110_7_gram10_leftRows.map Grid.ofRows
private theorem box21110_7_gram10_left_eq : splitChild? row21110Orientation.signs box21110_7_gram10_run32 0 0 0 7 (156925628155684) false = box21110_7_gram10_left := by decide +kernel

private def box21110_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram10_run32 0 0 0 7 (156925628155684) true).map Grid.toRows)
private def box21110_7_gram10_right : Option (Grid 12) := box21110_7_gram10_rightRows.map Grid.ofRows
private theorem box21110_7_gram10_right_eq : splitChild? row21110Orientation.signs box21110_7_gram10_run32 0 0 0 7 (156925628155684) true = box21110_7_gram10_right := by decide +kernel

private def box21110_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram10_left.bind (run row21110Orientation.signs 32 0x40a8a8b68475a854a0548573807375328671a6907690a490749073909640864093407340614090768475a0546072756276217690a4907490746096406140907660728032827176909640))).map Grid.toRows)
private def box21110_7_gram11_run0 : Option (Grid 12) := box21110_7_gram11_run0Rows.map Grid.ofRows
private theorem box21110_7_gram11_run0_eq : (box21110_7_gram10_left.bind (run row21110Orientation.signs 32 0x40a8a8b68475a854a0548573807375328671a6907690a490749073909640864093407340614090768475a0546072756276217690a4907490746096406140907660728032827176909640)) = box21110_7_gram11_run0 := by decide +kernel

private def box21110_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram11_run0.bind (run row21110Orientation.signs 5 0x40a8a8b68475a854a054))).map Grid.toRows)
private def box21110_7_gram11_run32 : Option (Grid 12) := box21110_7_gram11_run32Rows.map Grid.ofRows
private theorem box21110_7_gram11_run32_eq : (box21110_7_gram11_run0.bind (run row21110Orientation.signs 5 0x40a8a8b68475a854a054)) = box21110_7_gram11_run32 := by decide +kernel

private theorem box21110_7_gram11_run : box21110_7_gram10_left.bind (run row21110Orientation.signs 37 0x40a8a8b68475a854a0548573807375328671a6907690a490749073909640864093407340614090768475a0546072756276217690a4907490746096406140907660728032827176909640) = box21110_7_gram11_run32 :=
  run_from_eq row21110Orientation.signs 32 5 0x40a8a8b68475a854a0548573807375328671a6907690a490749073909640864093407340614090768475a0546072756276217690a4907490746096406140907660728032827176909640 box21110_7_gram11_run0_eq (box21110_7_gram11_run32_eq)

def box21110_7_gram11 : Tree 12 := .close 37 0x40a8a8b68475a854a0548573807375328671a6907690a490749073909640864093407340614090768475a0546072756276217690a4907490746096406140907660728032827176909640
private theorem box21110_7_gram11_checked : box21110_7_gram11.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram11_run (by decide +kernel)

private def box21110_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram10_right.bind (run row21110Orientation.signs 32 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8b2a685a4a854a354a254a0548453a2538043b3a2a690a490a6409640b2a6907685a4a354a254a0548453a2537621a690a490a64096406140907685a4a354a05484536052a49096409076a0546543a490a054a490a3509640a2409076a0547621a490964063406140907660529640907665438532827176219640634061407120))).map Grid.toRows)
private def box21110_7_gram12_run0 : Option (Grid 12) := box21110_7_gram12_run0Rows.map Grid.ofRows
private theorem box21110_7_gram12_run0_eq : (box21110_7_gram10_right.bind (run row21110Orientation.signs 32 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8b2a685a4a854a354a254a0548453a2538043b3a2a690a490a6409640b2a6907685a4a354a254a0548453a2537621a690a490a64096406140907685a4a354a05484536052a49096409076a0546543a490a054a490a3509640a2409076a0547621a490964063406140907660529640907665438532827176219640634061407120)) = box21110_7_gram12_run0 := by decide +kernel

private def box21110_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram12_run0.bind (run row21110Orientation.signs 32 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8b2a685a4a854a354a254a0548453a2538043b3a2a690a490a6409640b2a6907685a4a354a254a0548453a2537621a690a490a64096406140907685a4a354a054))).map Grid.toRows)
private def box21110_7_gram12_run32 : Option (Grid 12) := box21110_7_gram12_run32Rows.map Grid.ofRows
private theorem box21110_7_gram12_run32_eq : (box21110_7_gram12_run0.bind (run row21110Orientation.signs 32 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8b2a685a4a854a354a254a0548453a2538043b3a2a690a490a6409640b2a6907685a4a354a254a0548453a2537621a690a490a64096406140907685a4a354a054)) = box21110_7_gram12_run32 := by decide +kernel

private def box21110_7_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram12_run32.bind (run row21110Orientation.signs 32 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8))).map Grid.toRows)
private def box21110_7_gram12_run64 : Option (Grid 12) := box21110_7_gram12_run64Rows.map Grid.ofRows
private theorem box21110_7_gram12_run64_eq : (box21110_7_gram12_run32.bind (run row21110Orientation.signs 32 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8)) = box21110_7_gram12_run64 := by decide +kernel

private def box21110_7_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram12_run64.bind (run row21110Orientation.signs 23 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8))).map Grid.toRows)
private def box21110_7_gram12_run96 : Option (Grid 12) := box21110_7_gram12_run96Rows.map Grid.ofRows
private theorem box21110_7_gram12_run96_eq : (box21110_7_gram12_run64.bind (run row21110Orientation.signs 23 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8)) = box21110_7_gram12_run96 := by decide +kernel

private theorem box21110_7_gram12_run : box21110_7_gram10_right.bind (run row21110Orientation.signs 119 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8b2a685a4a854a354a254a0548453a2538043b3a2a690a490a6409640b2a6907685a4a354a254a0548453a2537621a690a490a64096406140907685a4a354a05484536052a49096409076a0546543a490a054a490a3509640a2409076a0547621a490964063406140907660529640907665438532827176219640634061407120) = box21110_7_gram12_run96 :=
  run_from_eq row21110Orientation.signs 32 87 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8b2a685a4a854a354a254a0548453a2538043b3a2a690a490a6409640b2a6907685a4a354a254a0548453a2537621a690a490a64096406140907685a4a354a05484536052a49096409076a0546543a490a054a490a3509640a2409076a0547621a490964063406140907660529640907665438532827176219640634061407120 box21110_7_gram12_run0_eq (run_from_eq row21110Orientation.signs 32 55 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8b2a685a4a854a354a254a0548453a2538043b3a2a690a490a6409640b2a6907685a4a354a254a0548453a2537621a690a490a64096406140907685a4a354a054 box21110_7_gram12_run32_eq (run_from_eq row21110Orientation.signs 32 23 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8 box21110_7_gram12_run64_eq (box21110_7_gram12_run96_eq)))

private def box21110_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram12_run96 0 0 1 2 (74274813840420) false).map Grid.toRows)
private def box21110_7_gram12_left : Option (Grid 12) := box21110_7_gram12_leftRows.map Grid.ofRows
private theorem box21110_7_gram12_left_eq : splitChild? row21110Orientation.signs box21110_7_gram12_run96 0 0 1 2 (74274813840420) false = box21110_7_gram12_left := by decide +kernel

private def box21110_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram12_run96 0 0 1 2 (74274813840420) true).map Grid.toRows)
private def box21110_7_gram12_right : Option (Grid 12) := box21110_7_gram12_rightRows.map Grid.ofRows
private theorem box21110_7_gram12_right_eq : splitChild? row21110Orientation.signs box21110_7_gram12_run96 0 0 1 2 (74274813840420) true = box21110_7_gram12_right := by decide +kernel

private def box21110_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram12_left.bind (run row21110Orientation.signs 24 0x612060a9a6b8a8b69076a854a054845360526542853286b18671827154314231762153215021a6b0a690b14071203210))).map Grid.toRows)
private def box21110_7_gram13_run0 : Option (Grid 12) := box21110_7_gram13_run0Rows.map Grid.ofRows
private theorem box21110_7_gram13_run0_eq : (box21110_7_gram12_left.bind (run row21110Orientation.signs 24 0x612060a9a6b8a8b69076a854a054845360526542853286b18671827154314231762153215021a6b0a690b14071203210)) = box21110_7_gram13_run0 := by decide +kernel

private theorem box21110_7_gram13_run : box21110_7_gram12_left.bind (run row21110Orientation.signs 24 0x612060a9a6b8a8b69076a854a054845360526542853286b18671827154314231762153215021a6b0a690b14071203210) = box21110_7_gram13_run0 :=
  box21110_7_gram13_run0_eq

def box21110_7_gram13 : Tree 12 := .close 24 0x612060a9a6b8a8b69076a854a054845360526542853286b18671827154314231762153215021a6b0a690b14071203210
private theorem box21110_7_gram13_checked : box21110_7_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram13_run (by decide +kernel)

private def box21110_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram12_right.bind (run row21110Orientation.signs 29 0xa064a04360727681a6b0a49086baa3b8a8b69076b084a854a054605265428532813286b1827154314231762153215021a6b0b4608640b1407120))).map Grid.toRows)
private def box21110_7_gram14_run0 : Option (Grid 12) := box21110_7_gram14_run0Rows.map Grid.ofRows
private theorem box21110_7_gram14_run0_eq : (box21110_7_gram12_right.bind (run row21110Orientation.signs 29 0xa064a04360727681a6b0a49086baa3b8a8b69076b084a854a054605265428532813286b1827154314231762153215021a6b0b4608640b1407120)) = box21110_7_gram14_run0 := by decide +kernel

private theorem box21110_7_gram14_run : box21110_7_gram12_right.bind (run row21110Orientation.signs 29 0xa064a04360727681a6b0a49086baa3b8a8b69076b084a854a054605265428532813286b1827154314231762153215021a6b0b4608640b1407120) = box21110_7_gram14_run0 :=
  box21110_7_gram14_run0_eq

def box21110_7_gram14 : Tree 12 := .close 29 0xa064a04360727681a6b0a49086baa3b8a8b69076b084a854a054605265428532813286b1827154314231762153215021a6b0b4608640b1407120
private theorem box21110_7_gram14_checked : box21110_7_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box21110_7_gram14_run (by decide +kernel)

def box21110_7_gram12 : Tree 12 := .split 119 0xb096b4a585a4b584b184b0838453b143b9a0b4a0b460b396b09685a4b064a054b0838453b3a2b261b9a0a490a3b8b4a5b1a5b17585a4a354a254a054b583b0838453a2538043b3a2a490b960a840a140a3b8b2a685a4a354a254a0548453a2538043b3a2a690a490a840a640a3b8b2a685a4a854a354a254a0548453a2538043b3a2a690a490a6409640b2a6907685a4a354a254a0548453a2537621a690a490a64096406140907685a4a354a05484536052a49096409076a0546543a490a054a490a3509640a2409076a0547621a490964063406140907660529640907665438532827176219640634061407120 1 2 (74274813840420) box21110_7_gram13 box21110_7_gram14
private theorem box21110_7_gram12_checked : box21110_7_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram12_run box21110_7_gram12_left_eq box21110_7_gram12_right_eq box21110_7_gram13_checked box21110_7_gram14_checked

def box21110_7_gram10 : Tree 12 := .split 33 0x90766052654396406340907660526543a0517621964063406140a154a05460529042a451904154109154957392739253654375324231732153215021712042103210 0 7 (156925628155684) box21110_7_gram11 box21110_7_gram12
private theorem box21110_7_gram10_checked : box21110_7_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram10_run box21110_7_gram10_left_eq box21110_7_gram10_right_eq box21110_7_gram11_checked box21110_7_gram12_checked

def box21110_7_gram8 : Tree 12 := .split 0 0x0 1 2 (66585502687715) box21110_7_gram9 box21110_7_gram10
private theorem box21110_7_gram8_checked : box21110_7_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram8_run box21110_7_gram8_left_eq box21110_7_gram8_right_eq box21110_7_gram9_checked box21110_7_gram10_checked

def box21110_7_gram6 : Tree 12 := .split 18 0x654353216340541021536052532150213210215365435321541032102153532150213210 0 7 (146962079708026) box21110_7_gram7 box21110_7_gram8
private theorem box21110_7_gram6_checked : box21110_7_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_7_gram6_run box21110_7_gram6_left_eq box21110_7_gram6_right_eq box21110_7_gram7_checked box21110_7_gram8_checked

private def box21110_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram5_right.bind (run row21110Orientation.signs 14 0x71329041913221305410321092737321502121307120321021303210))).map Grid.toRows)
private def box21110_7_gram15_run0 : Option (Grid 12) := box21110_7_gram15_run0Rows.map Grid.ofRows
private theorem box21110_7_gram15_run0_eq : (box21110_7_gram5_right.bind (run row21110Orientation.signs 14 0x71329041913221305410321092737321502121307120321021303210)) = box21110_7_gram15_run0 := by decide +kernel

private theorem box21110_7_gram15_run : box21110_7_gram5_right.bind (run row21110Orientation.signs 14 0x71329041913221305410321092737321502121307120321021303210) = box21110_7_gram15_run0 :=
  box21110_7_gram15_run0_eq

private def box21110_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram15_run0 0 0 0 7 (146962079708026) false).map Grid.toRows)
private def box21110_7_gram15_left : Option (Grid 12) := box21110_7_gram15_leftRows.map Grid.ofRows
private theorem box21110_7_gram15_left_eq : splitChild? row21110Orientation.signs box21110_7_gram15_run0 0 0 0 7 (146962079708026) false = box21110_7_gram15_left := by decide +kernel

private def box21110_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram15_run0 0 0 0 7 (146962079708026) true).map Grid.toRows)
private def box21110_7_gram15_right : Option (Grid 12) := box21110_7_gram15_rightRows.map Grid.ofRows
private theorem box21110_7_gram15_right_eq : splitChild? row21110Orientation.signs box21110_7_gram15_run0 0 0 0 7 (146962079708026) true = box21110_7_gram15_right := by decide +kernel

private def box21110_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram15_left.bind (run row21110Orientation.signs 21 0x947074858475709485739073749073908540934090738453745390727532803285715371827173217120))).map Grid.toRows)
private def box21110_7_gram16_run0 : Option (Grid 12) := box21110_7_gram16_run0Rows.map Grid.ofRows
private theorem box21110_7_gram16_run0_eq : (box21110_7_gram15_left.bind (run row21110Orientation.signs 21 0x947074858475709485739073749073908540934090738453745390727532803285715371827173217120)) = box21110_7_gram16_run0 := by decide +kernel

private theorem box21110_7_gram16_run : box21110_7_gram15_left.bind (run row21110Orientation.signs 21 0x947074858475709485739073749073908540934090738453745390727532803285715371827173217120) = box21110_7_gram16_run0 :=
  box21110_7_gram16_run0_eq

def box21110_7_gram16 : Tree 12 := .close 21 0x947074858475709485739073749073908540934090738453745390727532803285715371827173217120
private theorem box21110_7_gram16_checked : box21110_7_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram16_run (by decide +kernel)

private def box21110_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram15_right.bind (run row21110Orientation.signs 1 0x6543))).map Grid.toRows)
private def box21110_7_gram17_run0 : Option (Grid 12) := box21110_7_gram17_run0Rows.map Grid.ofRows
private theorem box21110_7_gram17_run0_eq : (box21110_7_gram15_right.bind (run row21110Orientation.signs 1 0x6543)) = box21110_7_gram17_run0 := by decide +kernel

private theorem box21110_7_gram17_run : box21110_7_gram15_right.bind (run row21110Orientation.signs 1 0x6543) = box21110_7_gram17_run0 :=
  box21110_7_gram17_run0_eq

private def box21110_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram17_run0 0 0 1 2 (92144080685503) false).map Grid.toRows)
private def box21110_7_gram17_left : Option (Grid 12) := box21110_7_gram17_leftRows.map Grid.ofRows
private theorem box21110_7_gram17_left_eq : splitChild? row21110Orientation.signs box21110_7_gram17_run0 0 0 1 2 (92144080685503) false = box21110_7_gram17_left := by decide +kernel

private def box21110_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_7_gram17_run0 0 0 1 2 (92144080685503) true).map Grid.toRows)
private def box21110_7_gram17_right : Option (Grid 12) := box21110_7_gram17_rightRows.map Grid.ofRows
private theorem box21110_7_gram17_right_eq : splitChild? row21110Orientation.signs box21110_7_gram17_run0 0 0 1 2 (92144080685503) true = box21110_7_gram17_right := by decide +kernel

private def box21110_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram17_left.bind (run row21110Orientation.signs 32 0xa8b6a690a8409640864086baa6b8a8b6a854a05484536052853280328271a690a490964086408540a6b8a854a0548453654360529042853281328032867182717621a4908640854063406140a0549273a4958453654360529342904295328532813280328271a05165219540634061405410a154927360526542823142316521732153215021712042103210))).map Grid.toRows)
private def box21110_7_gram18_run0 : Option (Grid 12) := box21110_7_gram18_run0Rows.map Grid.ofRows
private theorem box21110_7_gram18_run0_eq : (box21110_7_gram17_left.bind (run row21110Orientation.signs 32 0xa8b6a690a8409640864086baa6b8a8b6a854a05484536052853280328271a690a490964086408540a6b8a854a0548453654360529042853281328032867182717621a4908640854063406140a0549273a4958453654360529342904295328532813280328271a05165219540634061405410a154927360526542823142316521732153215021712042103210)) = box21110_7_gram18_run0 := by decide +kernel

private def box21110_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram18_run0.bind (run row21110Orientation.signs 32 0xa8b6a690a8409640864086baa6b8a8b6a854a05484536052853280328271a690a490964086408540a6b8a854a0548453654360529042853281328032867182717621a4908640854063406140))).map Grid.toRows)
private def box21110_7_gram18_run32 : Option (Grid 12) := box21110_7_gram18_run32Rows.map Grid.ofRows
private theorem box21110_7_gram18_run32_eq : (box21110_7_gram18_run0.bind (run row21110Orientation.signs 32 0xa8b6a690a8409640864086baa6b8a8b6a854a05484536052853280328271a690a490964086408540a6b8a854a0548453654360529042853281328032867182717621a4908640854063406140)) = box21110_7_gram18_run32 := by decide +kernel

private def box21110_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram18_run32.bind (run row21110Orientation.signs 6 0xa8b6a690a8409640864086ba))).map Grid.toRows)
private def box21110_7_gram18_run64 : Option (Grid 12) := box21110_7_gram18_run64Rows.map Grid.ofRows
private theorem box21110_7_gram18_run64_eq : (box21110_7_gram18_run32.bind (run row21110Orientation.signs 6 0xa8b6a690a8409640864086ba)) = box21110_7_gram18_run64 := by decide +kernel

private theorem box21110_7_gram18_run : box21110_7_gram17_left.bind (run row21110Orientation.signs 70 0xa8b6a690a8409640864086baa6b8a8b6a854a05484536052853280328271a690a490964086408540a6b8a854a0548453654360529042853281328032867182717621a4908640854063406140a0549273a4958453654360529342904295328532813280328271a05165219540634061405410a154927360526542823142316521732153215021712042103210) = box21110_7_gram18_run64 :=
  run_from_eq row21110Orientation.signs 32 38 0xa8b6a690a8409640864086baa6b8a8b6a854a05484536052853280328271a690a490964086408540a6b8a854a0548453654360529042853281328032867182717621a4908640854063406140a0549273a4958453654360529342904295328532813280328271a05165219540634061405410a154927360526542823142316521732153215021712042103210 box21110_7_gram18_run0_eq (run_from_eq row21110Orientation.signs 32 6 0xa8b6a690a8409640864086baa6b8a8b6a854a05484536052853280328271a690a490964086408540a6b8a854a0548453654360529042853281328032867182717621a4908640854063406140 box21110_7_gram18_run32_eq (box21110_7_gram18_run64_eq))

def box21110_7_gram18 : Tree 12 := .close 70 0xa8b6a690a8409640864086baa6b8a8b6a854a05484536052853280328271a690a490964086408540a6b8a854a0548453654360529042853281328032867182717621a4908640854063406140a0549273a4958453654360529342904295328532813280328271a05165219540634061405410a154927360526542823142316521732153215021712042103210
private theorem box21110_7_gram18_checked : box21110_7_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box21110_7_gram18_run (by decide +kernel)

private def box21110_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram17_right.bind (run row21110Orientation.signs 32 0xa0b6b084a05484536052853282715021a690a4909640b486a054845365436052904285328132b03286718271a05176216521532186406340614021307120541042103210a4959573927380738453605265429532853275325431823142316521732153215021213071203210))).map Grid.toRows)
private def box21110_7_gram19_run0 : Option (Grid 12) := box21110_7_gram19_run0Rows.map Grid.ofRows
private theorem box21110_7_gram19_run0_eq : (box21110_7_gram17_right.bind (run row21110Orientation.signs 32 0xa0b6b084a05484536052853282715021a690a4909640b486a054845365436052904285328132b03286718271a05176216521532186406340614021307120541042103210a4959573927380738453605265429532853275325431823142316521732153215021213071203210)) = box21110_7_gram19_run0 := by decide +kernel

private def box21110_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_7_gram19_run0.bind (run row21110Orientation.signs 22 0xa0b6b084a05484536052853282715021a690a4909640b486a054845365436052904285328132b03286718271))).map Grid.toRows)
private def box21110_7_gram19_run32 : Option (Grid 12) := box21110_7_gram19_run32Rows.map Grid.ofRows
private theorem box21110_7_gram19_run32_eq : (box21110_7_gram19_run0.bind (run row21110Orientation.signs 22 0xa0b6b084a05484536052853282715021a690a4909640b486a054845365436052904285328132b03286718271)) = box21110_7_gram19_run32 := by decide +kernel

private theorem box21110_7_gram19_run : box21110_7_gram17_right.bind (run row21110Orientation.signs 54 0xa0b6b084a05484536052853282715021a690a4909640b486a054845365436052904285328132b03286718271a05176216521532186406340614021307120541042103210a4959573927380738453605265429532853275325431823142316521732153215021213071203210) = box21110_7_gram19_run32 :=
  run_from_eq row21110Orientation.signs 32 22 0xa0b6b084a05484536052853282715021a690a4909640b486a054845365436052904285328132b03286718271a05176216521532186406340614021307120541042103210a4959573927380738453605265429532853275325431823142316521732153215021213071203210 box21110_7_gram19_run0_eq (box21110_7_gram19_run32_eq)

def box21110_7_gram19 : Tree 12 := .close 54 0xa0b6b084a05484536052853282715021a690a4909640b486a054845365436052904285328132b03286718271a05176216521532186406340614021307120541042103210a4959573927380738453605265429532853275325431823142316521732153215021213071203210
private theorem box21110_7_gram19_checked : box21110_7_gram19.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box21110_7_gram19_run (by decide +kernel)

def box21110_7_gram17 : Tree 12 := .split 1 0x6543 1 2 (92144080685503) box21110_7_gram18 box21110_7_gram19
private theorem box21110_7_gram17_checked : box21110_7_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram17_run box21110_7_gram17_left_eq box21110_7_gram17_right_eq box21110_7_gram18_checked box21110_7_gram19_checked

def box21110_7_gram15 : Tree 12 := .split 14 0x71329041913221305410321092737321502121307120321021303210 0 7 (146962079708026) box21110_7_gram16 box21110_7_gram17
private theorem box21110_7_gram15_checked : box21110_7_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_7_gram15_run box21110_7_gram15_left_eq box21110_7_gram15_right_eq box21110_7_gram16_checked box21110_7_gram17_checked

def box21110_7_gram5 : Tree 12 := .split 0 0x0 1 2 (81964124993125) box21110_7_gram6 box21110_7_gram15
theorem box21110_7_gram5_checked : box21110_7_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_7_gram5_run box21110_7_gram5_left_eq box21110_7_gram5_right_eq box21110_7_gram6_checked box21110_7_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
