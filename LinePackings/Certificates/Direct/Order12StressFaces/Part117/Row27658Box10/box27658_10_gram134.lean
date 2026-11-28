module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

/-! # Gram checks for row 27658 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram114_right.bind (run row27658Orientation.signs 2 0x76539731))).map Grid.toRows)
private def box27658_10_gram134_run0 : Option (Grid 12) := box27658_10_gram134_run0Rows.map Grid.ofRows
private theorem box27658_10_gram134_run0_eq : (box27658_10_gram114_right.bind (run row27658Orientation.signs 2 0x76539731)) = box27658_10_gram134_run0 := by decide +kernel

private theorem box27658_10_gram134_run : box27658_10_gram114_right.bind (run row27658Orientation.signs 2 0x76539731) = box27658_10_gram134_run0 :=
  box27658_10_gram134_run0_eq

private def box27658_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram134_run0 0 0 0 7 (102383735640850) false).map Grid.toRows)
private def box27658_10_gram134_left : Option (Grid 12) := box27658_10_gram134_leftRows.map Grid.ofRows
private theorem box27658_10_gram134_left_eq : splitChild? row27658Orientation.signs box27658_10_gram134_run0 0 0 0 7 (102383735640850) false = box27658_10_gram134_left := by decide +kernel

private def box27658_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram134_run0 0 0 0 7 (102383735640850) true).map Grid.toRows)
private def box27658_10_gram134_right : Option (Grid 12) := box27658_10_gram134_rightRows.map Grid.ofRows
private theorem box27658_10_gram134_right_eq : splitChild? row27658Orientation.signs box27658_10_gram134_run0 0 0 0 7 (102383735640850) true = box27658_10_gram134_right := by decide +kernel

private def box27658_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram134_left.bind (run row27658Orientation.signs 22 0x954032106152b281827152715071b2909270b1702170974042302130b0845074b08380734371407132707310))).map Grid.toRows)
private def box27658_10_gram135_run0 : Option (Grid 12) := box27658_10_gram135_run0Rows.map Grid.ofRows
private theorem box27658_10_gram135_run0_eq : (box27658_10_gram134_left.bind (run row27658Orientation.signs 22 0x954032106152b281827152715071b2909270b1702170974042302130b0845074b08380734371407132707310)) = box27658_10_gram135_run0 := by decide +kernel

private theorem box27658_10_gram135_run : box27658_10_gram134_left.bind (run row27658Orientation.signs 22 0x954032106152b281827152715071b2909270b1702170974042302130b0845074b08380734371407132707310) = box27658_10_gram135_run0 :=
  box27658_10_gram135_run0_eq

private def box27658_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram135_run0 0 0 1 7 (-75345417407993) false).map Grid.toRows)
private def box27658_10_gram135_left : Option (Grid 12) := box27658_10_gram135_leftRows.map Grid.ofRows
private theorem box27658_10_gram135_left_eq : splitChild? row27658Orientation.signs box27658_10_gram135_run0 0 0 1 7 (-75345417407993) false = box27658_10_gram135_left := by decide +kernel

private def box27658_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram135_run0 0 0 1 7 (-75345417407993) true).map Grid.toRows)
private def box27658_10_gram135_right : Option (Grid 12) := box27658_10_gram135_rightRows.map Grid.ofRows
private theorem box27658_10_gram135_right_eq : splitChild? row27658Orientation.signs box27658_10_gram135_run0 0 0 1 7 (-75345417407993) true = box27658_10_gram135_right := by decide +kernel

private def box27658_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram135_left.bind (run row27658Orientation.signs 31 0xb296b621b296b284b184615284718193925398409540917490538270b1709740954053103210b08480736132847154715271427180715071407121707310))).map Grid.toRows)
private def box27658_10_gram136_run0 : Option (Grid 12) := box27658_10_gram136_run0Rows.map Grid.ofRows
private theorem box27658_10_gram136_run0_eq : (box27658_10_gram135_left.bind (run row27658Orientation.signs 31 0xb296b621b296b284b184615284718193925398409540917490538270b1709740954053103210b08480736132847154715271427180715071407121707310)) = box27658_10_gram136_run0 := by decide +kernel

private theorem box27658_10_gram136_run : box27658_10_gram135_left.bind (run row27658Orientation.signs 31 0xb296b621b296b284b184615284718193925398409540917490538270b1709740954053103210b08480736132847154715271427180715071407121707310) = box27658_10_gram136_run0 :=
  box27658_10_gram136_run0_eq

private def box27658_10_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram136_run0 0 0 0 7 (96813877299664) false).map Grid.toRows)
private def box27658_10_gram136_left : Option (Grid 12) := box27658_10_gram136_leftRows.map Grid.ofRows
private theorem box27658_10_gram136_left_eq : splitChild? row27658Orientation.signs box27658_10_gram136_run0 0 0 0 7 (96813877299664) false = box27658_10_gram136_left := by decide +kernel

private def box27658_10_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram136_run0 0 0 0 7 (96813877299664) true).map Grid.toRows)
private def box27658_10_gram136_right : Option (Grid 12) := box27658_10_gram136_rightRows.map Grid.ofRows
private theorem box27658_10_gram136_right_eq : splitChild? row27658Orientation.signs box27658_10_gram136_run0 0 0 0 7 (96813877299664) true = box27658_10_gram136_right := by decide +kernel

private def box27658_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram136_left.bind (run row27658Orientation.signs 21 0xb182b172813282b1b2818270b740b296b184b08480739253813282715271b62153218470327021707310))).map Grid.toRows)
private def box27658_10_gram137_run0 : Option (Grid 12) := box27658_10_gram137_run0Rows.map Grid.ofRows
private theorem box27658_10_gram137_run0_eq : (box27658_10_gram136_left.bind (run row27658Orientation.signs 21 0xb182b172813282b1b2818270b740b296b184b08480739253813282715271b62153218470327021707310)) = box27658_10_gram137_run0 := by decide +kernel

private theorem box27658_10_gram137_run : box27658_10_gram136_left.bind (run row27658Orientation.signs 21 0xb182b172813282b1b2818270b740b296b184b08480739253813282715271b62153218470327021707310) = box27658_10_gram137_run0 :=
  box27658_10_gram137_run0_eq

def box27658_10_gram137 : Tree 12 := .close 21 0xb182b172813282b1b2818270b740b296b184b08480739253813282715271b62153218470327021707310
private theorem box27658_10_gram137_checked : box27658_10_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram136_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram137_run (by decide +kernel)

private def box27658_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram136_right.bind (run row27658Orientation.signs 22 0xb182b172813282b1b2818270b740b296b184b084807392538132527180714071b62153218270327021707310))).map Grid.toRows)
private def box27658_10_gram138_run0 : Option (Grid 12) := box27658_10_gram138_run0Rows.map Grid.ofRows
private theorem box27658_10_gram138_run0_eq : (box27658_10_gram136_right.bind (run row27658Orientation.signs 22 0xb182b172813282b1b2818270b740b296b184b084807392538132527180714071b62153218270327021707310)) = box27658_10_gram138_run0 := by decide +kernel

private theorem box27658_10_gram138_run : box27658_10_gram136_right.bind (run row27658Orientation.signs 22 0xb182b172813282b1b2818270b740b296b184b084807392538132527180714071b62153218270327021707310) = box27658_10_gram138_run0 :=
  box27658_10_gram138_run0_eq

def box27658_10_gram138 : Tree 12 := .close 22 0xb182b172813282b1b2818270b740b296b184b084807392538132527180714071b62153218270327021707310
private theorem box27658_10_gram138_checked : box27658_10_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram136_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram138_run (by decide +kernel)

def box27658_10_gram136 : Tree 12 := .split 31 0xb296b621b296b284b184615284718193925398409540917490538270b1709740954053103210b08480736132847154715271427180715071407121707310 0 7 (96813877299664) box27658_10_gram137 box27658_10_gram138
private theorem box27658_10_gram136_checked : box27658_10_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram135_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram136_run box27658_10_gram136_left_eq box27658_10_gram136_right_eq box27658_10_gram137_checked box27658_10_gram138_checked

private def box27658_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram135_right.bind (run row27658Orientation.signs 32 0xb16261526132b281827165ba63b932b8b397b387b174819391b2b1828271b721b621b5219840b187b296b284b184813284718271b721b621b740b296b18491749253813261328471b6218270b1709740954053103210b296b284b08480739253b643813261328471547143718271527142715071407153214370327021707310))).map Grid.toRows)
private def box27658_10_gram139_run0 : Option (Grid 12) := box27658_10_gram139_run0Rows.map Grid.ofRows
private theorem box27658_10_gram139_run0_eq : (box27658_10_gram135_right.bind (run row27658Orientation.signs 32 0xb16261526132b281827165ba63b932b8b397b387b174819391b2b1828271b721b621b5219840b187b296b284b184813284718271b721b621b740b296b18491749253813261328471b6218270b1709740954053103210b296b284b08480739253b643813261328471547143718271527142715071407153214370327021707310)) = box27658_10_gram139_run0 := by decide +kernel

private def box27658_10_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram139_run0.bind (run row27658Orientation.signs 32 0xb16261526132b281827165ba63b932b8b397b387b174819391b2b1828271b721b621b5219840b187b296b284b184813284718271b721b621b740b296b1849174))).map Grid.toRows)
private def box27658_10_gram139_run32 : Option (Grid 12) := box27658_10_gram139_run32Rows.map Grid.ofRows
private theorem box27658_10_gram139_run32_eq : (box27658_10_gram139_run0.bind (run row27658Orientation.signs 32 0xb16261526132b281827165ba63b932b8b397b387b174819391b2b1828271b721b621b5219840b187b296b284b184813284718271b721b621b740b296b1849174)) = box27658_10_gram139_run32 := by decide +kernel

private theorem box27658_10_gram139_run : box27658_10_gram135_right.bind (run row27658Orientation.signs 64 0xb16261526132b281827165ba63b932b8b397b387b174819391b2b1828271b721b621b5219840b187b296b284b184813284718271b721b621b740b296b18491749253813261328471b6218270b1709740954053103210b296b284b08480739253b643813261328471547143718271527142715071407153214370327021707310) = box27658_10_gram139_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0xb16261526132b281827165ba63b932b8b397b387b174819391b2b1828271b721b621b5219840b187b296b284b184813284718271b721b621b740b296b18491749253813261328471b6218270b1709740954053103210b296b284b08480739253b643813261328471547143718271527142715071407153214370327021707310 box27658_10_gram139_run0_eq (box27658_10_gram139_run32_eq)

def box27658_10_gram139 : Tree 12 := .close 64 0xb16261526132b281827165ba63b932b8b397b387b174819391b2b1828271b721b621b5219840b187b296b284b184813284718271b721b621b740b296b18491749253813261328471b6218270b1709740954053103210b296b284b08480739253b643813261328471547143718271527142715071407153214370327021707310
private theorem box27658_10_gram139_checked : box27658_10_gram139.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram135_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram139_run (by decide +kernel)

def box27658_10_gram135 : Tree 12 := .split 22 0x954032106152b281827152715071b2909270b1702170974042302130b0845074b08380734371407132707310 1 7 (-75345417407993) box27658_10_gram136 box27658_10_gram139
private theorem box27658_10_gram135_checked : box27658_10_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram134_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram135_run box27658_10_gram135_left_eq box27658_10_gram135_right_eq box27658_10_gram136_checked box27658_10_gram139_checked

private def box27658_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram134_right.bind (run row27658Orientation.signs 18 0xb193b283b38491408271407142314031217043502130b083807343718071507132707310))).map Grid.toRows)
private def box27658_10_gram140_run0 : Option (Grid 12) := box27658_10_gram140_run0Rows.map Grid.ofRows
private theorem box27658_10_gram140_run0_eq : (box27658_10_gram134_right.bind (run row27658Orientation.signs 18 0xb193b283b38491408271407142314031217043502130b083807343718071507132707310)) = box27658_10_gram140_run0 := by decide +kernel

private theorem box27658_10_gram140_run : box27658_10_gram134_right.bind (run row27658Orientation.signs 18 0xb193b283b38491408271407142314031217043502130b083807343718071507132707310) = box27658_10_gram140_run0 :=
  box27658_10_gram140_run0_eq

private def box27658_10_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram140_run0 0 0 1 7 (-75345417407993) false).map Grid.toRows)
private def box27658_10_gram140_left : Option (Grid 12) := box27658_10_gram140_leftRows.map Grid.ofRows
private theorem box27658_10_gram140_left_eq : splitChild? row27658Orientation.signs box27658_10_gram140_run0 0 0 1 7 (-75345417407993) false = box27658_10_gram140_left := by decide +kernel

private def box27658_10_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram140_run0 0 0 1 7 (-75345417407993) true).map Grid.toRows)
private def box27658_10_gram140_right : Option (Grid 12) := box27658_10_gram140_rightRows.map Grid.ofRows
private theorem box27658_10_gram140_right_eq : splitChild? row27658Orientation.signs box27658_10_gram140_run0 0 0 1 7 (-75345417407993) true = box27658_10_gram140_right := by decide +kernel

private def box27658_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram140_left.bind (run row27658Orientation.signs 7 0x95405074b2818471547182715271))).map Grid.toRows)
private def box27658_10_gram141_run0 : Option (Grid 12) := box27658_10_gram141_run0Rows.map Grid.ofRows
private theorem box27658_10_gram141_run0_eq : (box27658_10_gram140_left.bind (run row27658Orientation.signs 7 0x95405074b2818471547182715271)) = box27658_10_gram141_run0 := by decide +kernel

private theorem box27658_10_gram141_run : box27658_10_gram140_left.bind (run row27658Orientation.signs 7 0x95405074b2818471547182715271) = box27658_10_gram141_run0 :=
  box27658_10_gram141_run0_eq

private def box27658_10_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram141_run0 0 0 0 7 (107953593982036) false).map Grid.toRows)
private def box27658_10_gram141_left : Option (Grid 12) := box27658_10_gram141_leftRows.map Grid.ofRows
private theorem box27658_10_gram141_left_eq : splitChild? row27658Orientation.signs box27658_10_gram141_run0 0 0 0 7 (107953593982036) false = box27658_10_gram141_left := by decide +kernel

private def box27658_10_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram141_run0 0 0 0 7 (107953593982036) true).map Grid.toRows)
private def box27658_10_gram141_right : Option (Grid 12) := box27658_10_gram141_rightRows.map Grid.ofRows
private theorem box27658_10_gram141_right_eq : splitChild? row27658Orientation.signs box27658_10_gram141_run0 0 0 0 7 (107953593982036) true = box27658_10_gram141_right := by decide +kernel

private def box27658_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram141_left.bind (run row27658Orientation.signs 32 0xb48282b1b2818471b296b184925381328471b62182704270b170954081305310b296b284b0848273807392539053b6436472763261324371527142718071507140715321327021707310))).map Grid.toRows)
private def box27658_10_gram142_run0 : Option (Grid 12) := box27658_10_gram142_run0Rows.map Grid.ofRows
private theorem box27658_10_gram142_run0_eq : (box27658_10_gram141_left.bind (run row27658Orientation.signs 32 0xb48282b1b2818471b296b184925381328471b62182704270b170954081305310b296b284b0848273807392539053b6436472763261324371527142718071507140715321327021707310)) = box27658_10_gram142_run0 := by decide +kernel

private def box27658_10_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram142_run0.bind (run row27658Orientation.signs 5 0xb48282b1b2818471b296))).map Grid.toRows)
private def box27658_10_gram142_run32 : Option (Grid 12) := box27658_10_gram142_run32Rows.map Grid.ofRows
private theorem box27658_10_gram142_run32_eq : (box27658_10_gram142_run0.bind (run row27658Orientation.signs 5 0xb48282b1b2818471b296)) = box27658_10_gram142_run32 := by decide +kernel

private theorem box27658_10_gram142_run : box27658_10_gram141_left.bind (run row27658Orientation.signs 37 0xb48282b1b2818471b296b184925381328471b62182704270b170954081305310b296b284b0848273807392539053b6436472763261324371527142718071507140715321327021707310) = box27658_10_gram142_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb48282b1b2818471b296b184925381328471b62182704270b170954081305310b296b284b0848273807392539053b6436472763261324371527142718071507140715321327021707310 box27658_10_gram142_run0_eq (box27658_10_gram142_run32_eq)

def box27658_10_gram142 : Tree 12 := .close 37 0xb48282b1b2818471b296b184925381328471b62182704270b170954081305310b296b284b0848273807392539053b6436472763261324371527142718071507140715321327021707310
private theorem box27658_10_gram142_checked : box27658_10_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram141_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram142_run (by decide +kernel)

private def box27658_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram141_right.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b19386739562b35263528621954065ba86b96197b5a6b2969174b59392539053b621b321987098409740954065ba6197b296b284b1849174b6739253905365328471534182704270b170b7409740b5409540b384b0848173807390537632437152718071507140715321327021707310))).map Grid.toRows)
private def box27658_10_gram143_run0 : Option (Grid 12) := box27658_10_gram143_run0Rows.map Grid.ofRows
private theorem box27658_10_gram143_run0_eq : (box27658_10_gram141_right.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b19386739562b35263528621954065ba86b96197b5a6b2969174b59392539053b621b321987098409740954065ba6197b296b284b1849174b6739253905365328471534182704270b170b7409740b5409540b384b0848173807390537632437152718071507140715321327021707310)) = box27658_10_gram143_run0 := by decide +kernel

private def box27658_10_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram143_run0.bind (run row27658Orientation.signs 29 0xb186b176b6a56175b593b19386739562b35263528621954065ba86b96197b5a6b2969174b59392539053b621b321987098409740954065ba6197))).map Grid.toRows)
private def box27658_10_gram143_run32 : Option (Grid 12) := box27658_10_gram143_run32Rows.map Grid.ofRows
private theorem box27658_10_gram143_run32_eq : (box27658_10_gram143_run0.bind (run row27658Orientation.signs 29 0xb186b176b6a56175b593b19386739562b35263528621954065ba86b96197b5a6b2969174b59392539053b621b321987098409740954065ba6197)) = box27658_10_gram143_run32 := by decide +kernel

private theorem box27658_10_gram143_run : box27658_10_gram141_right.bind (run row27658Orientation.signs 61 0xb186b176b6a56175b593b19386739562b35263528621954065ba86b96197b5a6b2969174b59392539053b621b321987098409740954065ba6197b296b284b1849174b6739253905365328471534182704270b170b7409740b5409540b384b0848173807390537632437152718071507140715321327021707310) = box27658_10_gram143_run32 :=
  run_from_eq row27658Orientation.signs 32 29 0xb186b176b6a56175b593b19386739562b35263528621954065ba86b96197b5a6b2969174b59392539053b621b321987098409740954065ba6197b296b284b1849174b6739253905365328471534182704270b170b7409740b5409540b384b0848173807390537632437152718071507140715321327021707310 box27658_10_gram143_run0_eq (box27658_10_gram143_run32_eq)

def box27658_10_gram143 : Tree 12 := .close 61 0xb186b176b6a56175b593b19386739562b35263528621954065ba86b96197b5a6b2969174b59392539053b621b321987098409740954065ba6197b296b284b1849174b6739253905365328471534182704270b170b7409740b5409540b384b0848173807390537632437152718071507140715321327021707310
private theorem box27658_10_gram143_checked : box27658_10_gram143.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram141_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram143_run (by decide +kernel)

def box27658_10_gram141 : Tree 12 := .split 7 0x95405074b2818471547182715271 0 7 (107953593982036) box27658_10_gram142 box27658_10_gram143
private theorem box27658_10_gram141_checked : box27658_10_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram140_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram141_run box27658_10_gram141_left_eq box27658_10_gram141_right_eq box27658_10_gram142_checked box27658_10_gram143_checked

private def box27658_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram140_right.bind (run row27658Orientation.signs 32 0x86b96497b296b642647176219840974064976197b296917492539053b64264717621974095406497b2969053b64261326197b296b695b3849174925343509740b54095405310649790535071532197409540b284b084507480737632b2818471547182715271427150714071327021707310))).map Grid.toRows)
private def box27658_10_gram144_run0 : Option (Grid 12) := box27658_10_gram144_run0Rows.map Grid.ofRows
private theorem box27658_10_gram144_run0_eq : (box27658_10_gram140_right.bind (run row27658Orientation.signs 32 0x86b96497b296b642647176219840974064976197b296917492539053b64264717621974095406497b2969053b64261326197b296b695b3849174925343509740b54095405310649790535071532197409540b284b084507480737632b2818471547182715271427150714071327021707310)) = box27658_10_gram144_run0 := by decide +kernel

private def box27658_10_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram144_run0.bind (run row27658Orientation.signs 25 0x86b96497b296b642647176219840974064976197b296917492539053b64264717621974095406497b2969053b64261326197))).map Grid.toRows)
private def box27658_10_gram144_run32 : Option (Grid 12) := box27658_10_gram144_run32Rows.map Grid.ofRows
private theorem box27658_10_gram144_run32_eq : (box27658_10_gram144_run0.bind (run row27658Orientation.signs 25 0x86b96497b296b642647176219840974064976197b296917492539053b64264717621974095406497b2969053b64261326197)) = box27658_10_gram144_run32 := by decide +kernel

private theorem box27658_10_gram144_run : box27658_10_gram140_right.bind (run row27658Orientation.signs 57 0x86b96497b296b642647176219840974064976197b296917492539053b64264717621974095406497b2969053b64261326197b296b695b3849174925343509740b54095405310649790535071532197409540b284b084507480737632b2818471547182715271427150714071327021707310) = box27658_10_gram144_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x86b96497b296b642647176219840974064976197b296917492539053b64264717621974095406497b2969053b64261326197b296b695b3849174925343509740b54095405310649790535071532197409540b284b084507480737632b2818471547182715271427150714071327021707310 box27658_10_gram144_run0_eq (box27658_10_gram144_run32_eq)

private def box27658_10_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram144_run32 0 0 0 7 (107953593982036) false).map Grid.toRows)
private def box27658_10_gram144_left : Option (Grid 12) := box27658_10_gram144_leftRows.map Grid.ofRows
private theorem box27658_10_gram144_left_eq : splitChild? row27658Orientation.signs box27658_10_gram144_run32 0 0 0 7 (107953593982036) false = box27658_10_gram144_left := by decide +kernel

private def box27658_10_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram144_run32 0 0 0 7 (107953593982036) true).map Grid.toRows)
private def box27658_10_gram144_right : Option (Grid 12) := box27658_10_gram144_rightRows.map Grid.ofRows
private theorem box27658_10_gram144_right_eq : splitChild? row27658Orientation.signs box27658_10_gram144_run32 0 0 0 7 (107953593982036) true = box27658_10_gram144_right := by decide +kernel

private def box27658_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram144_left.bind (run row27658Orientation.signs 25 0xb082b07282b1b281b7218270b170b740b796b296b084b683867380739253b642763281328271527142718621327021707310))).map Grid.toRows)
private def box27658_10_gram145_run0 : Option (Grid 12) := box27658_10_gram145_run0Rows.map Grid.ofRows
private theorem box27658_10_gram145_run0_eq : (box27658_10_gram144_left.bind (run row27658Orientation.signs 25 0xb082b07282b1b281b7218270b170b740b796b296b084b683867380739253b642763281328271527142718621327021707310)) = box27658_10_gram145_run0 := by decide +kernel

private theorem box27658_10_gram145_run : box27658_10_gram144_left.bind (run row27658Orientation.signs 25 0xb082b07282b1b281b7218270b170b740b796b296b084b683867380739253b642763281328271527142718621327021707310) = box27658_10_gram145_run0 :=
  box27658_10_gram145_run0_eq

def box27658_10_gram145 : Tree 12 := .close 25 0xb082b07282b1b281b7218270b170b740b796b296b084b683867380739253b642763281328271527142718621327021707310
private theorem box27658_10_gram145_checked : box27658_10_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram144_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram145_run (by decide +kernel)

private def box27658_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram144_right.bind (run row27658Orientation.signs 23 0x108381b2b1828270b296b284b184b6838673827380739253763242718071b621862153213270b170217095407310))).map Grid.toRows)
private def box27658_10_gram146_run0 : Option (Grid 12) := box27658_10_gram146_run0Rows.map Grid.ofRows
private theorem box27658_10_gram146_run0_eq : (box27658_10_gram144_right.bind (run row27658Orientation.signs 23 0x108381b2b1828270b296b284b184b6838673827380739253763242718071b621862153213270b170217095407310)) = box27658_10_gram146_run0 := by decide +kernel

private theorem box27658_10_gram146_run : box27658_10_gram144_right.bind (run row27658Orientation.signs 23 0x108381b2b1828270b296b284b184b6838673827380739253763242718071b621862153213270b170217095407310) = box27658_10_gram146_run0 :=
  box27658_10_gram146_run0_eq

def box27658_10_gram146 : Tree 12 := .close 23 0x108381b2b1828270b296b284b184b6838673827380739253763242718071b621862153213270b170217095407310
private theorem box27658_10_gram146_checked : box27658_10_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram144_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram146_run (by decide +kernel)

def box27658_10_gram144 : Tree 12 := .split 57 0x86b96497b296b642647176219840974064976197b296917492539053b64264717621974095406497b2969053b64261326197b296b695b3849174925343509740b54095405310649790535071532197409540b284b084507480737632b2818471547182715271427150714071327021707310 0 7 (107953593982036) box27658_10_gram145 box27658_10_gram146
private theorem box27658_10_gram144_checked : box27658_10_gram144.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram140_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram144_run box27658_10_gram144_left_eq box27658_10_gram144_right_eq box27658_10_gram145_checked box27658_10_gram146_checked

def box27658_10_gram140 : Tree 12 := .split 18 0xb193b283b38491408271407142314031217043502130b083807343718071507132707310 1 7 (-75345417407993) box27658_10_gram141 box27658_10_gram144
private theorem box27658_10_gram140_checked : box27658_10_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram134_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram140_run box27658_10_gram140_left_eq box27658_10_gram140_right_eq box27658_10_gram141_checked box27658_10_gram144_checked

def box27658_10_gram134 : Tree 12 := .split 2 0x76539731 0 7 (102383735640850) box27658_10_gram135 box27658_10_gram140
theorem box27658_10_gram134_checked : box27658_10_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram114_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram134_run box27658_10_gram134_left_eq box27658_10_gram134_right_eq box27658_10_gram135_checked box27658_10_gram140_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
