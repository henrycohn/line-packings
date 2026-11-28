module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram129_right.bind (run row27658Orientation.signs 2 0x95405471))).map Grid.toRows)
private def box27658_6_gram139_run0 : Option (Grid 12) := box27658_6_gram139_run0Rows.map Grid.ofRows
private theorem box27658_6_gram139_run0_eq : (box27658_6_gram129_right.bind (run row27658Orientation.signs 2 0x95405471)) = box27658_6_gram139_run0 := by decide +kernel

private theorem box27658_6_gram139_run : box27658_6_gram129_right.bind (run row27658Orientation.signs 2 0x95405471) = box27658_6_gram139_run0 :=
  box27658_6_gram139_run0_eq

private def box27658_6_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram139_run0 0 0 0 7 (124691156340679) false).map Grid.toRows)
private def box27658_6_gram139_left : Option (Grid 12) := box27658_6_gram139_leftRows.map Grid.ofRows
private theorem box27658_6_gram139_left_eq : splitChild? row27658Orientation.signs box27658_6_gram139_run0 0 0 0 7 (124691156340679) false = box27658_6_gram139_left := by decide +kernel

private def box27658_6_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram139_run0 0 0 0 7 (124691156340679) true).map Grid.toRows)
private def box27658_6_gram139_right : Option (Grid 12) := box27658_6_gram139_rightRows.map Grid.ofRows
private theorem box27658_6_gram139_right_eq : splitChild? row27658Orientation.signs box27658_6_gram139_run0 0 0 0 7 (124691156340679) true = box27658_6_gram139_right := by decide +kernel

private def box27658_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram139_left.bind (run row27658Orientation.signs 1 0x9753))).map Grid.toRows)
private def box27658_6_gram140_run0 : Option (Grid 12) := box27658_6_gram140_run0Rows.map Grid.ofRows
private theorem box27658_6_gram140_run0_eq : (box27658_6_gram139_left.bind (run row27658Orientation.signs 1 0x9753)) = box27658_6_gram140_run0 := by decide +kernel

private theorem box27658_6_gram140_run : box27658_6_gram139_left.bind (run row27658Orientation.signs 1 0x9753) = box27658_6_gram140_run0 :=
  box27658_6_gram140_run0_eq

private def box27658_6_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram140_run0 0 0 1 7 (-72463746761279) false).map Grid.toRows)
private def box27658_6_gram140_left : Option (Grid 12) := box27658_6_gram140_leftRows.map Grid.ofRows
private theorem box27658_6_gram140_left_eq : splitChild? row27658Orientation.signs box27658_6_gram140_run0 0 0 1 7 (-72463746761279) false = box27658_6_gram140_left := by decide +kernel

private def box27658_6_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram140_run0 0 0 1 7 (-72463746761279) true).map Grid.toRows)
private def box27658_6_gram140_right : Option (Grid 12) := box27658_6_gram140_rightRows.map Grid.ofRows
private theorem box27658_6_gram140_right_eq : splitChild? row27658Orientation.signs box27658_6_gram140_run0 0 0 1 7 (-72463746761279) true = box27658_6_gram140_right := by decide +kernel

private def box27658_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram140_left.bind (run row27658Orientation.signs 11 0x90539540425353414031b08354714371507132707310))).map Grid.toRows)
private def box27658_6_gram141_run0 : Option (Grid 12) := box27658_6_gram141_run0Rows.map Grid.ofRows
private theorem box27658_6_gram141_run0_eq : (box27658_6_gram140_left.bind (run row27658Orientation.signs 11 0x90539540425353414031b08354714371507132707310)) = box27658_6_gram141_run0 := by decide +kernel

private theorem box27658_6_gram141_run : box27658_6_gram140_left.bind (run row27658Orientation.signs 11 0x90539540425353414031b08354714371507132707310) = box27658_6_gram141_run0 :=
  box27658_6_gram141_run0_eq

private def box27658_6_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram141_run0 0 0 0 7 (118878542548751) false).map Grid.toRows)
private def box27658_6_gram141_left : Option (Grid 12) := box27658_6_gram141_leftRows.map Grid.ofRows
private theorem box27658_6_gram141_left_eq : splitChild? row27658Orientation.signs box27658_6_gram141_run0 0 0 0 7 (118878542548751) false = box27658_6_gram141_left := by decide +kernel

private def box27658_6_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram141_run0 0 0 0 7 (118878542548751) true).map Grid.toRows)
private def box27658_6_gram141_right : Option (Grid 12) := box27658_6_gram141_rightRows.map Grid.ofRows
private theorem box27658_6_gram141_right_eq : splitChild? row27658Orientation.signs box27658_6_gram141_run0 0 0 0 7 (118878542548751) true = box27658_6_gram141_right := by decide +kernel

private def box27658_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram141_left.bind (run row27658Orientation.signs 27 0xb2a5a265b284526365bab6736532b281527142715341b290927082702170b150b740b5402130b384b084807376324371407132707310))).map Grid.toRows)
private def box27658_6_gram142_run0 : Option (Grid 12) := box27658_6_gram142_run0Rows.map Grid.ofRows
private theorem box27658_6_gram142_run0_eq : (box27658_6_gram141_left.bind (run row27658Orientation.signs 27 0xb2a5a265b284526365bab6736532b281527142715341b290927082702170b150b740b5402130b384b084807376324371407132707310)) = box27658_6_gram142_run0 := by decide +kernel

private theorem box27658_6_gram142_run : box27658_6_gram141_left.bind (run row27658Orientation.signs 27 0xb2a5a265b284526365bab6736532b281527142715341b290927082702170b150b740b5402130b384b084807376324371407132707310) = box27658_6_gram142_run0 :=
  box27658_6_gram142_run0_eq

def box27658_6_gram142 : Tree 12 := .close 27 0xb2a5a265b284526365bab6736532b281527142715341b290927082702170b150b740b5402130b384b084807376324371407132707310
private theorem box27658_6_gram142_checked : box27658_6_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram141_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram142_run (by decide +kernel)

private def box27658_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram141_right.bind (run row27658Orientation.signs 27 0xb5939740954021749053b781b29092704270b7409540b184b084b193407153414031b384917480738672763243718071507197407310))).map Grid.toRows)
private def box27658_6_gram143_run0 : Option (Grid 12) := box27658_6_gram143_run0Rows.map Grid.ofRows
private theorem box27658_6_gram143_run0_eq : (box27658_6_gram141_right.bind (run row27658Orientation.signs 27 0xb5939740954021749053b781b29092704270b7409540b184b084b193407153414031b384917480738672763243718071507197407310)) = box27658_6_gram143_run0 := by decide +kernel

private theorem box27658_6_gram143_run : box27658_6_gram141_right.bind (run row27658Orientation.signs 27 0xb5939740954021749053b781b29092704270b7409540b184b084b193407153414031b384917480738672763243718071507197407310) = box27658_6_gram143_run0 :=
  box27658_6_gram143_run0_eq

private def box27658_6_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram143_run0 0 0 1 7 (-75374837798796) false).map Grid.toRows)
private def box27658_6_gram143_left : Option (Grid 12) := box27658_6_gram143_leftRows.map Grid.ofRows
private theorem box27658_6_gram143_left_eq : splitChild? row27658Orientation.signs box27658_6_gram143_run0 0 0 1 7 (-75374837798796) false = box27658_6_gram143_left := by decide +kernel

private def box27658_6_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram143_run0 0 0 1 7 (-75374837798796) true).map Grid.toRows)
private def box27658_6_gram143_right : Option (Grid 12) := box27658_6_gram143_rightRows.map Grid.ofRows
private theorem box27658_6_gram143_right_eq : splitChild? row27658Orientation.signs box27658_6_gram143_run0 0 0 1 7 (-75374837798796) true = box27658_6_gram143_right := by decide +kernel

private def box27658_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram143_left.bind (run row27658Orientation.signs 32 0xb68386737653b362b652635286b1b681b2818671827165ba86b9b5a6b296b176b6a561752174b593b673527392536532b7815271534142709840954065ba6197b384b184917421745074b6739053763284715471437150714071327021707310))).map Grid.toRows)
private def box27658_6_gram144_run0 : Option (Grid 12) := box27658_6_gram144_run0Rows.map Grid.ofRows
private theorem box27658_6_gram144_run0_eq : (box27658_6_gram143_left.bind (run row27658Orientation.signs 32 0xb68386737653b362b652635286b1b681b2818671827165ba86b9b5a6b296b176b6a561752174b593b673527392536532b7815271534142709840954065ba6197b384b184917421745074b6739053763284715471437150714071327021707310)) = box27658_6_gram144_run0 := by decide +kernel

private def box27658_6_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram144_run0.bind (run row27658Orientation.signs 16 0xb68386737653b362b652635286b1b681b2818671827165ba86b9b5a6b296b176))).map Grid.toRows)
private def box27658_6_gram144_run32 : Option (Grid 12) := box27658_6_gram144_run32Rows.map Grid.ofRows
private theorem box27658_6_gram144_run32_eq : (box27658_6_gram144_run0.bind (run row27658Orientation.signs 16 0xb68386737653b362b652635286b1b681b2818671827165ba86b9b5a6b296b176)) = box27658_6_gram144_run32 := by decide +kernel

private theorem box27658_6_gram144_run : box27658_6_gram143_left.bind (run row27658Orientation.signs 48 0xb68386737653b362b652635286b1b681b2818671827165ba86b9b5a6b296b176b6a561752174b593b673527392536532b7815271534142709840954065ba6197b384b184917421745074b6739053763284715471437150714071327021707310) = box27658_6_gram144_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0xb68386737653b362b652635286b1b681b2818671827165ba86b9b5a6b296b176b6a561752174b593b673527392536532b7815271534142709840954065ba6197b384b184917421745074b6739053763284715471437150714071327021707310 box27658_6_gram144_run0_eq (box27658_6_gram144_run32_eq)

def box27658_6_gram144 : Tree 12 := .close 48 0xb68386737653b362b652635286b1b681b2818671827165ba86b9b5a6b296b176b6a561752174b593b673527392536532b7815271534142709840954065ba6197b384b184917421745074b6739053763284715471437150714071327021707310
private theorem box27658_6_gram144_checked : box27658_6_gram144.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram143_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram144_run (by decide +kernel)

private def box27658_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram143_right.bind (run row27658Orientation.signs 23 0xb2a5a265b284b5936532847182715341b32165bab296b673817392537632b781b281437182715271327021707310))).map Grid.toRows)
private def box27658_6_gram145_run0 : Option (Grid 12) := box27658_6_gram145_run0Rows.map Grid.ofRows
private theorem box27658_6_gram145_run0_eq : (box27658_6_gram143_right.bind (run row27658Orientation.signs 23 0xb2a5a265b284b5936532847182715341b32165bab296b673817392537632b781b281437182715271327021707310)) = box27658_6_gram145_run0 := by decide +kernel

private theorem box27658_6_gram145_run : box27658_6_gram143_right.bind (run row27658Orientation.signs 23 0xb2a5a265b284b5936532847182715341b32165bab296b673817392537632b781b281437182715271327021707310) = box27658_6_gram145_run0 :=
  box27658_6_gram145_run0_eq

def box27658_6_gram145 : Tree 12 := .close 23 0xb2a5a265b284b5936532847182715341b32165bab296b673817392537632b781b281437182715271327021707310
private theorem box27658_6_gram145_checked : box27658_6_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram143_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram145_run (by decide +kernel)

def box27658_6_gram143 : Tree 12 := .split 27 0xb5939740954021749053b781b29092704270b7409540b184b084b193407153414031b384917480738672763243718071507197407310 1 7 (-75374837798796) box27658_6_gram144 box27658_6_gram145
private theorem box27658_6_gram143_checked : box27658_6_gram143.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram141_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram143_run box27658_6_gram143_left_eq box27658_6_gram143_right_eq box27658_6_gram144_checked box27658_6_gram145_checked

def box27658_6_gram141 : Tree 12 := .split 11 0x90539540425353414031b08354714371507132707310 0 7 (118878542548751) box27658_6_gram142 box27658_6_gram143
private theorem box27658_6_gram141_checked : box27658_6_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram140_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram141_run box27658_6_gram141_left_eq box27658_6_gram141_right_eq box27658_6_gram142_checked box27658_6_gram143_checked

private def box27658_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram140_right.bind (run row27658Orientation.signs 32 0xb1936197917497409540b38490534350b54050719540b08450749053613240714251534140312170435095402130b08361738073763254714371507132707310))).map Grid.toRows)
private def box27658_6_gram146_run0 : Option (Grid 12) := box27658_6_gram146_run0Rows.map Grid.ofRows
private theorem box27658_6_gram146_run0_eq : (box27658_6_gram140_right.bind (run row27658Orientation.signs 32 0xb1936197917497409540b38490534350b54050719540b08450749053613240714251534140312170435095402130b08361738073763254714371507132707310)) = box27658_6_gram146_run0 := by decide +kernel

private theorem box27658_6_gram146_run : box27658_6_gram140_right.bind (run row27658Orientation.signs 32 0xb1936197917497409540b38490534350b54050719540b08450749053613240714251534140312170435095402130b08361738073763254714371507132707310) = box27658_6_gram146_run0 :=
  box27658_6_gram146_run0_eq

private def box27658_6_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram146_run0 0 0 0 7 (118878542548751) false).map Grid.toRows)
private def box27658_6_gram146_left : Option (Grid 12) := box27658_6_gram146_leftRows.map Grid.ofRows
private theorem box27658_6_gram146_left_eq : splitChild? row27658Orientation.signs box27658_6_gram146_run0 0 0 0 7 (118878542548751) false = box27658_6_gram146_left := by decide +kernel

private def box27658_6_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram146_run0 0 0 0 7 (118878542548751) true).map Grid.toRows)
private def box27658_6_gram146_right : Option (Grid 12) := box27658_6_gram146_rightRows.map Grid.ofRows
private theorem box27658_6_gram146_right_eq : splitChild? row27658Orientation.signs box27658_6_gram146_run0 0 0 0 7 (118878542548751) true = box27658_6_gram146_right := by decide +kernel

private def box27658_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram146_left.bind (run row27658Orientation.signs 32 0xb296b6a5b284b683925386326532b2818471827186215321b67082704270b740b540954065ba86b9b39761976097b296b184b084b1939873807392539053b64376328132647143718271527142715071407176215321987032709170217097407310))).map Grid.toRows)
private def box27658_6_gram147_run0 : Option (Grid 12) := box27658_6_gram147_run0Rows.map Grid.ofRows
private theorem box27658_6_gram147_run0_eq : (box27658_6_gram146_left.bind (run row27658Orientation.signs 32 0xb296b6a5b284b683925386326532b2818471827186215321b67082704270b740b540954065ba86b9b39761976097b296b184b084b1939873807392539053b64376328132647143718271527142715071407176215321987032709170217097407310)) = box27658_6_gram147_run0 := by decide +kernel

private def box27658_6_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram147_run0.bind (run row27658Orientation.signs 17 0xb296b6a5b284b683925386326532b2818471827186215321b67082704270b740b540))).map Grid.toRows)
private def box27658_6_gram147_run32 : Option (Grid 12) := box27658_6_gram147_run32Rows.map Grid.ofRows
private theorem box27658_6_gram147_run32_eq : (box27658_6_gram147_run0.bind (run row27658Orientation.signs 17 0xb296b6a5b284b683925386326532b2818471827186215321b67082704270b740b540)) = box27658_6_gram147_run32 := by decide +kernel

private theorem box27658_6_gram147_run : box27658_6_gram146_left.bind (run row27658Orientation.signs 49 0xb296b6a5b284b683925386326532b2818471827186215321b67082704270b740b540954065ba86b9b39761976097b296b184b084b1939873807392539053b64376328132647143718271527142715071407176215321987032709170217097407310) = box27658_6_gram147_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0xb296b6a5b284b683925386326532b2818471827186215321b67082704270b740b540954065ba86b9b39761976097b296b184b084b1939873807392539053b64376328132647143718271527142715071407176215321987032709170217097407310 box27658_6_gram147_run0_eq (box27658_6_gram147_run32_eq)

def box27658_6_gram147 : Tree 12 := .close 49 0xb296b6a5b284b683925386326532b2818471827186215321b67082704270b740b540954065ba86b9b39761976097b296b184b084b1939873807392539053b64376328132647143718271527142715071407176215321987032709170217097407310
private theorem box27658_6_gram147_checked : box27658_6_gram147.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram146_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram147_run (by decide +kernel)

private def box27658_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram146_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b18492536532813284718271b650b740b5409540531065ba6197b084b67380736073607276326532813261328271527180715071407132702170b7407310))).map Grid.toRows)
private def box27658_6_gram148_run0 : Option (Grid 12) := box27658_6_gram148_run0Rows.map Grid.ofRows
private theorem box27658_6_gram148_run0_eq : (box27658_6_gram146_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b18492536532813284718271b650b740b5409540531065ba6197b084b67380736073607276326532813261328271527180715071407132702170b7407310)) = box27658_6_gram148_run0 := by decide +kernel

private def box27658_6_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram148_run0.bind (run row27658Orientation.signs 3 0x21b8b296b176))).map Grid.toRows)
private def box27658_6_gram148_run32 : Option (Grid 12) := box27658_6_gram148_run32Rows.map Grid.ofRows
private theorem box27658_6_gram148_run32_eq : (box27658_6_gram148_run0.bind (run row27658Orientation.signs 3 0x21b8b296b176)) = box27658_6_gram148_run32 := by decide +kernel

private theorem box27658_6_gram148_run : box27658_6_gram146_right.bind (run row27658Orientation.signs 35 0x21b8b296b176b6a5b18492536532813284718271b650b740b5409540531065ba6197b084b67380736073607276326532813261328271527180715071407132702170b7407310) = box27658_6_gram148_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x21b8b296b176b6a5b18492536532813284718271b650b740b5409540531065ba6197b084b67380736073607276326532813261328271527180715071407132702170b7407310 box27658_6_gram148_run0_eq (box27658_6_gram148_run32_eq)

def box27658_6_gram148 : Tree 12 := .close 35 0x21b8b296b176b6a5b18492536532813284718271b650b740b5409540531065ba6197b084b67380736073607276326532813261328271527180715071407132702170b7407310
private theorem box27658_6_gram148_checked : box27658_6_gram148.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram146_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram148_run (by decide +kernel)

def box27658_6_gram146 : Tree 12 := .split 32 0xb1936197917497409540b38490534350b54050719540b08450749053613240714251534140312170435095402130b08361738073763254714371507132707310 0 7 (118878542548751) box27658_6_gram147 box27658_6_gram148
private theorem box27658_6_gram146_checked : box27658_6_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram140_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram146_run box27658_6_gram146_left_eq box27658_6_gram146_right_eq box27658_6_gram147_checked box27658_6_gram148_checked

def box27658_6_gram140 : Tree 12 := .split 1 0x9753 1 7 (-72463746761279) box27658_6_gram141 box27658_6_gram146
private theorem box27658_6_gram140_checked : box27658_6_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram139_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram140_run box27658_6_gram140_left_eq box27658_6_gram140_right_eq box27658_6_gram141_checked box27658_6_gram146_checked

private def box27658_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram139_right.bind (run row27658Orientation.signs 17 0x9740954090535341403143509540b083975390538672763243718071507132707310))).map Grid.toRows)
private def box27658_6_gram149_run0 : Option (Grid 12) := box27658_6_gram149_run0Rows.map Grid.ofRows
private theorem box27658_6_gram149_run0_eq : (box27658_6_gram139_right.bind (run row27658Orientation.signs 17 0x9740954090535341403143509540b083975390538672763243718071507132707310)) = box27658_6_gram149_run0 := by decide +kernel

private theorem box27658_6_gram149_run : box27658_6_gram139_right.bind (run row27658Orientation.signs 17 0x9740954090535341403143509540b083975390538672763243718071507132707310) = box27658_6_gram149_run0 :=
  box27658_6_gram149_run0_eq

private def box27658_6_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram149_run0 0 0 1 7 (-72463746761279) false).map Grid.toRows)
private def box27658_6_gram149_left : Option (Grid 12) := box27658_6_gram149_leftRows.map Grid.ofRows
private theorem box27658_6_gram149_left_eq : splitChild? row27658Orientation.signs box27658_6_gram149_run0 0 0 1 7 (-72463746761279) false = box27658_6_gram149_left := by decide +kernel

private def box27658_6_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram149_run0 0 0 1 7 (-72463746761279) true).map Grid.toRows)
private def box27658_6_gram149_right : Option (Grid 12) := box27658_6_gram149_rightRows.map Grid.ofRows
private theorem box27658_6_gram149_right_eq : splitChild? row27658Orientation.signs box27658_6_gram149_run0 0 0 1 7 (-72463746761279) true = box27658_6_gram149_right := by decide +kernel

private def box27658_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram149_left.bind (run row27658Orientation.signs 19 0xb5909540b184b084b19390535341403195409140b38491749053847154714371807150717310))).map Grid.toRows)
private def box27658_6_gram150_run0 : Option (Grid 12) := box27658_6_gram150_run0Rows.map Grid.ofRows
private theorem box27658_6_gram150_run0_eq : (box27658_6_gram149_left.bind (run row27658Orientation.signs 19 0xb5909540b184b084b19390535341403195409140b38491749053847154714371807150717310)) = box27658_6_gram150_run0 := by decide +kernel

private theorem box27658_6_gram150_run : box27658_6_gram149_left.bind (run row27658Orientation.signs 19 0xb5909540b184b084b19390535341403195409140b38491749053847154714371807150717310) = box27658_6_gram150_run0 :=
  box27658_6_gram150_run0_eq

private def box27658_6_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram150_run0 0 0 0 7 (130503770132607) false).map Grid.toRows)
private def box27658_6_gram150_left : Option (Grid 12) := box27658_6_gram150_leftRows.map Grid.ofRows
private theorem box27658_6_gram150_left_eq : splitChild? row27658Orientation.signs box27658_6_gram150_run0 0 0 0 7 (130503770132607) false = box27658_6_gram150_left := by decide +kernel

private def box27658_6_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram150_run0 0 0 0 7 (130503770132607) true).map Grid.toRows)
private def box27658_6_gram150_right : Option (Grid 12) := box27658_6_gram150_rightRows.map Grid.ofRows
private theorem box27658_6_gram150_right_eq : splitChild? row27658Orientation.signs box27658_6_gram150_run0 0 0 0 7 (130503770132607) true = box27658_6_gram150_right := by decide +kernel

private def box27658_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram150_left.bind (run row27658Orientation.signs 30 0xb763b6a565bab695b790b59098709840974065bab695954065ba90536532b5909540b695b0845273905353414031b384617376326532437132707310))).map Grid.toRows)
private def box27658_6_gram151_run0 : Option (Grid 12) := box27658_6_gram151_run0Rows.map Grid.ofRows
private theorem box27658_6_gram151_run0_eq : (box27658_6_gram150_left.bind (run row27658Orientation.signs 30 0xb763b6a565bab695b790b59098709840974065bab695954065ba90536532b5909540b695b0845273905353414031b384617376326532437132707310)) = box27658_6_gram151_run0 := by decide +kernel

private theorem box27658_6_gram151_run : box27658_6_gram150_left.bind (run row27658Orientation.signs 30 0xb763b6a565bab695b790b59098709840974065bab695954065ba90536532b5909540b695b0845273905353414031b384617376326532437132707310) = box27658_6_gram151_run0 :=
  box27658_6_gram151_run0_eq

private def box27658_6_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram151_run0 0 0 1 7 (-75374837798796) false).map Grid.toRows)
private def box27658_6_gram151_left : Option (Grid 12) := box27658_6_gram151_leftRows.map Grid.ofRows
private theorem box27658_6_gram151_left_eq : splitChild? row27658Orientation.signs box27658_6_gram151_run0 0 0 1 7 (-75374837798796) false = box27658_6_gram151_left := by decide +kernel

private def box27658_6_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram151_run0 0 0 1 7 (-75374837798796) true).map Grid.toRows)
private def box27658_6_gram151_right : Option (Grid 12) := box27658_6_gram151_rightRows.map Grid.ofRows
private theorem box27658_6_gram151_right_eq : splitChild? row27658Orientation.signs box27658_6_gram151_run0 0 0 1 7 (-75374837798796) true = box27658_6_gram151_right := by decide +kernel

private def box27658_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram151_left.bind (run row27658Orientation.signs 26 0xb186b1768176b6a5617586b4b6846532b78186716471b790974065ba86b961b9b6a5b69591746573527361737632407132707310))).map Grid.toRows)
private def box27658_6_gram152_run0 : Option (Grid 12) := box27658_6_gram152_run0Rows.map Grid.ofRows
private theorem box27658_6_gram152_run0_eq : (box27658_6_gram151_left.bind (run row27658Orientation.signs 26 0xb186b1768176b6a5617586b4b6846532b78186716471b790974065ba86b961b9b6a5b69591746573527361737632407132707310)) = box27658_6_gram152_run0 := by decide +kernel

private theorem box27658_6_gram152_run : box27658_6_gram151_left.bind (run row27658Orientation.signs 26 0xb186b1768176b6a5617586b4b6846532b78186716471b790974065ba86b961b9b6a5b69591746573527361737632407132707310) = box27658_6_gram152_run0 :=
  box27658_6_gram152_run0_eq

def box27658_6_gram152 : Tree 12 := .close 26 0xb186b1768176b6a5617586b4b6846532b78186716471b790974065ba86b961b9b6a5b69591746573527361737632407132707310
private theorem box27658_6_gram152_checked : box27658_6_gram152.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram151_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram152_run (by decide +kernel)

private def box27658_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram151_right.bind (run row27658Orientation.signs 27 0x61b881b6b176b6a5b69586756175b59365326132b7815341954065ba86b9b376b184b6739053b7818671857184715471437150712170))).map Grid.toRows)
private def box27658_6_gram153_run0 : Option (Grid 12) := box27658_6_gram153_run0Rows.map Grid.ofRows
private theorem box27658_6_gram153_run0_eq : (box27658_6_gram151_right.bind (run row27658Orientation.signs 27 0x61b881b6b176b6a5b69586756175b59365326132b7815341954065ba86b9b376b184b6739053b7818671857184715471437150712170)) = box27658_6_gram153_run0 := by decide +kernel

private theorem box27658_6_gram153_run : box27658_6_gram151_right.bind (run row27658Orientation.signs 27 0x61b881b6b176b6a5b69586756175b59365326132b7815341954065ba86b9b376b184b6739053b7818671857184715471437150712170) = box27658_6_gram153_run0 :=
  box27658_6_gram153_run0_eq

def box27658_6_gram153 : Tree 12 := .close 27 0x61b881b6b176b6a5b69586756175b59365326132b7815341954065ba86b9b376b184b6739053b7818671857184715471437150712170
private theorem box27658_6_gram153_checked : box27658_6_gram153.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram151_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram153_run (by decide +kernel)

def box27658_6_gram151 : Tree 12 := .split 30 0xb763b6a565bab695b790b59098709840974065bab695954065ba90536532b5909540b695b0845273905353414031b384617376326532437132707310 1 7 (-75374837798796) box27658_6_gram152 box27658_6_gram153
private theorem box27658_6_gram151_checked : box27658_6_gram151.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram150_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram151_run box27658_6_gram151_left_eq box27658_6_gram151_right_eq box27658_6_gram152_checked box27658_6_gram153_checked

private def box27658_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram150_right.bind (run row27658Orientation.signs 12 0x6532534165bab67352737632b7814371b790327097407310))).map Grid.toRows)
private def box27658_6_gram154_run0 : Option (Grid 12) := box27658_6_gram154_run0Rows.map Grid.ofRows
private theorem box27658_6_gram154_run0_eq : (box27658_6_gram150_right.bind (run row27658Orientation.signs 12 0x6532534165bab67352737632b7814371b790327097407310)) = box27658_6_gram154_run0 := by decide +kernel

private theorem box27658_6_gram154_run : box27658_6_gram150_right.bind (run row27658Orientation.signs 12 0x6532534165bab67352737632b7814371b790327097407310) = box27658_6_gram154_run0 :=
  box27658_6_gram154_run0_eq

def box27658_6_gram154 : Tree 12 := .close 12 0x6532534165bab67352737632b7814371b790327097407310
private theorem box27658_6_gram154_checked : box27658_6_gram154.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram150_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram154_run (by decide +kernel)

def box27658_6_gram150 : Tree 12 := .split 19 0xb5909540b184b084b19390535341403195409140b38491749053847154714371807150717310 0 7 (130503770132607) box27658_6_gram151 box27658_6_gram154
private theorem box27658_6_gram150_checked : box27658_6_gram150.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram149_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram150_run box27658_6_gram150_left_eq box27658_6_gram150_right_eq box27658_6_gram151_checked box27658_6_gram154_checked

private def box27658_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram149_right.bind (run row27658Orientation.signs 20 0x4031435042509540b184b1939053b384917497409540914090535341403195408571547143715071))).map Grid.toRows)
private def box27658_6_gram155_run0 : Option (Grid 12) := box27658_6_gram155_run0Rows.map Grid.ofRows
private theorem box27658_6_gram155_run0_eq : (box27658_6_gram149_right.bind (run row27658Orientation.signs 20 0x4031435042509540b184b1939053b384917497409540914090535341403195408571547143715071)) = box27658_6_gram155_run0 := by decide +kernel

private theorem box27658_6_gram155_run : box27658_6_gram149_right.bind (run row27658Orientation.signs 20 0x4031435042509540b184b1939053b384917497409540914090535341403195408571547143715071) = box27658_6_gram155_run0 :=
  box27658_6_gram155_run0_eq

private def box27658_6_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram155_run0 0 0 0 7 (130503770132607) false).map Grid.toRows)
private def box27658_6_gram155_left : Option (Grid 12) := box27658_6_gram155_leftRows.map Grid.ofRows
private theorem box27658_6_gram155_left_eq : splitChild? row27658Orientation.signs box27658_6_gram155_run0 0 0 0 7 (130503770132607) false = box27658_6_gram155_left := by decide +kernel

private def box27658_6_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram155_run0 0 0 0 7 (130503770132607) true).map Grid.toRows)
private def box27658_6_gram155_right : Option (Grid 12) := box27658_6_gram155_rightRows.map Grid.ofRows
private theorem box27658_6_gram155_right_eq : splitChild? row27658Orientation.signs box27658_6_gram155_run0 0 0 0 7 (130503770132607) true = box27658_6_gram155_right := by decide +kernel

private def box27658_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram155_left.bind (run row27658Orientation.signs 14 0xb781b590b74097409540b0849053407153414031b384807343717310))).map Grid.toRows)
private def box27658_6_gram156_run0 : Option (Grid 12) := box27658_6_gram156_run0Rows.map Grid.ofRows
private theorem box27658_6_gram156_run0_eq : (box27658_6_gram155_left.bind (run row27658Orientation.signs 14 0xb781b590b74097409540b0849053407153414031b384807343717310)) = box27658_6_gram156_run0 := by decide +kernel

private theorem box27658_6_gram156_run : box27658_6_gram155_left.bind (run row27658Orientation.signs 14 0xb781b590b74097409540b0849053407153414031b384807343717310) = box27658_6_gram156_run0 :=
  box27658_6_gram156_run0_eq

private def box27658_6_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram156_run0 0 0 1 7 (-69552655723762) false).map Grid.toRows)
private def box27658_6_gram156_left : Option (Grid 12) := box27658_6_gram156_leftRows.map Grid.ofRows
private theorem box27658_6_gram156_left_eq : splitChild? row27658Orientation.signs box27658_6_gram156_run0 0 0 1 7 (-69552655723762) false = box27658_6_gram156_left := by decide +kernel

private def box27658_6_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram156_run0 0 0 1 7 (-69552655723762) true).map Grid.toRows)
private def box27658_6_gram156_right : Option (Grid 12) := box27658_6_gram156_rightRows.map Grid.ofRows
private theorem box27658_6_gram156_right_eq : splitChild? row27658Orientation.signs box27658_6_gram156_run0 0 0 1 7 (-69552655723762) true = box27658_6_gram156_right := by decide +kernel

private def box27658_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram156_left.bind (run row27658Orientation.signs 32 0xb2a5a265b59352636352b28182715271954065bab296b376b176b6a561752174925390536532b6715341b5904270954065ba6197b184b08491745074b673807390537632847154714371807150714071327021707310))).map Grid.toRows)
private def box27658_6_gram157_run0 : Option (Grid 12) := box27658_6_gram157_run0Rows.map Grid.ofRows
private theorem box27658_6_gram157_run0_eq : (box27658_6_gram156_left.bind (run row27658Orientation.signs 32 0xb2a5a265b59352636352b28182715271954065bab296b376b176b6a561752174925390536532b6715341b5904270954065ba6197b184b08491745074b673807390537632847154714371807150714071327021707310)) = box27658_6_gram157_run0 := by decide +kernel

private def box27658_6_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram157_run0.bind (run row27658Orientation.signs 11 0xb2a5a265b59352636352b28182715271954065bab296))).map Grid.toRows)
private def box27658_6_gram157_run32 : Option (Grid 12) := box27658_6_gram157_run32Rows.map Grid.ofRows
private theorem box27658_6_gram157_run32_eq : (box27658_6_gram157_run0.bind (run row27658Orientation.signs 11 0xb2a5a265b59352636352b28182715271954065bab296)) = box27658_6_gram157_run32 := by decide +kernel

private theorem box27658_6_gram157_run : box27658_6_gram156_left.bind (run row27658Orientation.signs 43 0xb2a5a265b59352636352b28182715271954065bab296b376b176b6a561752174925390536532b6715341b5904270954065ba6197b184b08491745074b673807390537632847154714371807150714071327021707310) = box27658_6_gram157_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0xb2a5a265b59352636352b28182715271954065bab296b376b176b6a561752174925390536532b6715341b5904270954065ba6197b184b08491745074b673807390537632847154714371807150714071327021707310 box27658_6_gram157_run0_eq (box27658_6_gram157_run32_eq)

def box27658_6_gram157 : Tree 12 := .close 43 0xb2a5a265b59352636352b28182715271954065bab296b376b176b6a561752174925390536532b6715341b5904270954065ba6197b184b08491745074b673807390537632847154714371807150714071327021707310
private theorem box27658_6_gram157_checked : box27658_6_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram156_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram157_run (by decide +kernel)

private def box27658_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram156_right.bind (run row27658Orientation.signs 30 0xb2a5a265b2846532b28184718271527142715341b59021709540213065bab296b0845074b67381738073925390537632b78143715071407132707310))).map Grid.toRows)
private def box27658_6_gram158_run0 : Option (Grid 12) := box27658_6_gram158_run0Rows.map Grid.ofRows
private theorem box27658_6_gram158_run0_eq : (box27658_6_gram156_right.bind (run row27658Orientation.signs 30 0xb2a5a265b2846532b28184718271527142715341b59021709540213065bab296b0845074b67381738073925390537632b78143715071407132707310)) = box27658_6_gram158_run0 := by decide +kernel

private theorem box27658_6_gram158_run : box27658_6_gram156_right.bind (run row27658Orientation.signs 30 0xb2a5a265b2846532b28184718271527142715341b59021709540213065bab296b0845074b67381738073925390537632b78143715071407132707310) = box27658_6_gram158_run0 :=
  box27658_6_gram158_run0_eq

def box27658_6_gram158 : Tree 12 := .close 30 0xb2a5a265b2846532b28184718271527142715341b59021709540213065bab296b0845074b67381738073925390537632b78143715071407132707310
private theorem box27658_6_gram158_checked : box27658_6_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram156_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram158_run (by decide +kernel)

def box27658_6_gram156 : Tree 12 := .split 14 0xb781b590b74097409540b0849053407153414031b384807343717310 1 7 (-69552655723762) box27658_6_gram157 box27658_6_gram158
private theorem box27658_6_gram156_checked : box27658_6_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram155_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram156_run box27658_6_gram156_left_eq box27658_6_gram156_right_eq box27658_6_gram157_checked box27658_6_gram158_checked

private def box27658_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram155_right.bind (run row27658Orientation.signs 32 0x21b8b18781b6b296b176b6a58675617592656174b593b193b683b7639540914065ba86b964b9b5a6b376b6a586759174b6739053b590927098409740954065bab376b6a5b6739053b781b590b740954065bab695b08490536532867153414031b59082709540b384b0846173905376324371827180715071327021707310))).map Grid.toRows)
private def box27658_6_gram159_run0 : Option (Grid 12) := box27658_6_gram159_run0Rows.map Grid.ofRows
private theorem box27658_6_gram159_run0_eq : (box27658_6_gram155_right.bind (run row27658Orientation.signs 32 0x21b8b18781b6b296b176b6a58675617592656174b593b193b683b7639540914065ba86b964b9b5a6b376b6a586759174b6739053b590927098409740954065bab376b6a5b6739053b781b590b740954065bab695b08490536532867153414031b59082709540b384b0846173905376324371827180715071327021707310)) = box27658_6_gram159_run0 := by decide +kernel

private def box27658_6_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram159_run0.bind (run row27658Orientation.signs 31 0x21b8b18781b6b296b176b6a58675617592656174b593b193b683b7639540914065ba86b964b9b5a6b376b6a586759174b6739053b5909270984097409540))).map Grid.toRows)
private def box27658_6_gram159_run32 : Option (Grid 12) := box27658_6_gram159_run32Rows.map Grid.ofRows
private theorem box27658_6_gram159_run32_eq : (box27658_6_gram159_run0.bind (run row27658Orientation.signs 31 0x21b8b18781b6b296b176b6a58675617592656174b593b193b683b7639540914065ba86b964b9b5a6b376b6a586759174b6739053b5909270984097409540)) = box27658_6_gram159_run32 := by decide +kernel

private theorem box27658_6_gram159_run : box27658_6_gram155_right.bind (run row27658Orientation.signs 63 0x21b8b18781b6b296b176b6a58675617592656174b593b193b683b7639540914065ba86b964b9b5a6b376b6a586759174b6739053b590927098409740954065bab376b6a5b6739053b781b590b740954065bab695b08490536532867153414031b59082709540b384b0846173905376324371827180715071327021707310) = box27658_6_gram159_run32 :=
  run_from_eq row27658Orientation.signs 32 31 0x21b8b18781b6b296b176b6a58675617592656174b593b193b683b7639540914065ba86b964b9b5a6b376b6a586759174b6739053b590927098409740954065bab376b6a5b6739053b781b590b740954065bab695b08490536532867153414031b59082709540b384b0846173905376324371827180715071327021707310 box27658_6_gram159_run0_eq (box27658_6_gram159_run32_eq)

def box27658_6_gram159 : Tree 12 := .close 63 0x21b8b18781b6b296b176b6a58675617592656174b593b193b683b7639540914065ba86b964b9b5a6b376b6a586759174b6739053b590927098409740954065bab376b6a5b6739053b781b590b740954065bab695b08490536532867153414031b59082709540b384b0846173905376324371827180715071327021707310
private theorem box27658_6_gram159_checked : box27658_6_gram159.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram155_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram159_run (by decide +kernel)

def box27658_6_gram155 : Tree 12 := .split 20 0x4031435042509540b184b1939053b384917497409540914090535341403195408571547143715071 0 7 (130503770132607) box27658_6_gram156 box27658_6_gram159
private theorem box27658_6_gram155_checked : box27658_6_gram155.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram149_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram155_run box27658_6_gram155_left_eq box27658_6_gram155_right_eq box27658_6_gram156_checked box27658_6_gram159_checked

def box27658_6_gram149 : Tree 12 := .split 17 0x9740954090535341403143509540b083975390538672763243718071507132707310 1 7 (-72463746761279) box27658_6_gram150 box27658_6_gram155
private theorem box27658_6_gram149_checked : box27658_6_gram149.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram139_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram149_run box27658_6_gram149_left_eq box27658_6_gram149_right_eq box27658_6_gram150_checked box27658_6_gram155_checked

def box27658_6_gram139 : Tree 12 := .split 2 0x95405471 0 7 (124691156340679) box27658_6_gram140 box27658_6_gram149
theorem box27658_6_gram139_checked : box27658_6_gram139.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram129_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram139_run box27658_6_gram139_left_eq box27658_6_gram139_right_eq box27658_6_gram140_checked box27658_6_gram149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
