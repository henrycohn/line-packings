module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box13.Bounds

/-! # Gram checks for row 17149 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17149_13_gram5_run : box17149_13_gram1_right.bind (run row17149Orientation.signs 0 0x0) = box17149_13_gram1_right :=
  run_from_zero row17149Orientation.signs 0 box17149_13_gram1_right

private def box17149_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram1_right 0 0 4 5 (73001715535639) false).map Grid.toRows)
private def box17149_13_gram5_left : Option (Grid 12) := box17149_13_gram5_leftRows.map Grid.ofRows
private theorem box17149_13_gram5_left_eq : splitChild? row17149Orientation.signs box17149_13_gram1_right 0 0 4 5 (73001715535639) false = box17149_13_gram5_left := by decide +kernel

private def box17149_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram1_right 0 0 4 5 (73001715535639) true).map Grid.toRows)
private def box17149_13_gram5_right : Option (Grid 12) := box17149_13_gram5_rightRows.map Grid.ofRows
private theorem box17149_13_gram5_right_eq : splitChild? row17149Orientation.signs box17149_13_gram1_right 0 0 4 5 (73001715535639) true = box17149_13_gram5_right := by decide +kernel

private theorem box17149_13_gram6_run : box17149_13_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_13_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_13_gram5_left

private def box17149_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram5_left 0 0 5 6 (164003410272128) false).map Grid.toRows)
private def box17149_13_gram6_left : Option (Grid 12) := box17149_13_gram6_leftRows.map Grid.ofRows
private theorem box17149_13_gram6_left_eq : splitChild? row17149Orientation.signs box17149_13_gram5_left 0 0 5 6 (164003410272128) false = box17149_13_gram6_left := by decide +kernel

private def box17149_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram5_left 0 0 5 6 (164003410272128) true).map Grid.toRows)
private def box17149_13_gram6_right : Option (Grid 12) := box17149_13_gram6_rightRows.map Grid.ofRows
private theorem box17149_13_gram6_right_eq : splitChild? row17149Orientation.signs box17149_13_gram5_left 0 0 5 6 (164003410272128) true = box17149_13_gram6_right := by decide +kernel

private def box17149_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram6_left.bind (run row17149Orientation.signs 2 0x97625096))).map Grid.toRows)
private def box17149_13_gram7_run0 : Option (Grid 12) := box17149_13_gram7_run0Rows.map Grid.ofRows
private theorem box17149_13_gram7_run0_eq : (box17149_13_gram6_left.bind (run row17149Orientation.signs 2 0x97625096)) = box17149_13_gram7_run0 := by decide +kernel

private theorem box17149_13_gram7_run : box17149_13_gram6_left.bind (run row17149Orientation.signs 2 0x97625096) = box17149_13_gram7_run0 :=
  box17149_13_gram7_run0_eq

private def box17149_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram7_run0 0 0 4 5 (50342003818983) false).map Grid.toRows)
private def box17149_13_gram7_left : Option (Grid 12) := box17149_13_gram7_leftRows.map Grid.ofRows
private theorem box17149_13_gram7_left_eq : splitChild? row17149Orientation.signs box17149_13_gram7_run0 0 0 4 5 (50342003818983) false = box17149_13_gram7_left := by decide +kernel

private def box17149_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram7_run0 0 0 4 5 (50342003818983) true).map Grid.toRows)
private def box17149_13_gram7_right : Option (Grid 12) := box17149_13_gram7_rightRows.map Grid.ofRows
private theorem box17149_13_gram7_right_eq : splitChild? row17149Orientation.signs box17149_13_gram7_run0 0 0 4 5 (50342003818983) true = box17149_13_gram7_right := by decide +kernel

private theorem box17149_13_gram8_run : box17149_13_gram7_left.bind (run row17149Orientation.signs 0 0x0) = box17149_13_gram7_left :=
  run_from_zero row17149Orientation.signs 0 box17149_13_gram7_left

private def box17149_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram7_left 0 0 5 6 (144636077802007) false).map Grid.toRows)
private def box17149_13_gram8_left : Option (Grid 12) := box17149_13_gram8_leftRows.map Grid.ofRows
private theorem box17149_13_gram8_left_eq : splitChild? row17149Orientation.signs box17149_13_gram7_left 0 0 5 6 (144636077802007) false = box17149_13_gram8_left := by decide +kernel

private def box17149_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram7_left 0 0 5 6 (144636077802007) true).map Grid.toRows)
private def box17149_13_gram8_right : Option (Grid 12) := box17149_13_gram8_rightRows.map Grid.ofRows
private theorem box17149_13_gram8_right_eq : splitChild? row17149Orientation.signs box17149_13_gram7_left 0 0 5 6 (144636077802007) true = box17149_13_gram8_right := by decide +kernel

private def box17149_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram8_left.bind (run row17149Orientation.signs 19 0x74a6706576a474a676a474a676a474a676a474a676a4a562329074a6a2965096926550627652))).map Grid.toRows)
private def box17149_13_gram9_run0 : Option (Grid 12) := box17149_13_gram9_run0Rows.map Grid.ofRows
private theorem box17149_13_gram9_run0_eq : (box17149_13_gram8_left.bind (run row17149Orientation.signs 19 0x74a6706576a474a676a474a676a474a676a474a676a4a562329074a6a2965096926550627652)) = box17149_13_gram9_run0 := by decide +kernel

private theorem box17149_13_gram9_run : box17149_13_gram8_left.bind (run row17149Orientation.signs 19 0x74a6706576a474a676a474a676a474a676a474a676a4a562329074a6a2965096926550627652) = box17149_13_gram9_run0 :=
  box17149_13_gram9_run0_eq

private def box17149_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram9_run0 0 0 4 5 (39012147960655) false).map Grid.toRows)
private def box17149_13_gram9_left : Option (Grid 12) := box17149_13_gram9_leftRows.map Grid.ofRows
private theorem box17149_13_gram9_left_eq : splitChild? row17149Orientation.signs box17149_13_gram9_run0 0 0 4 5 (39012147960655) false = box17149_13_gram9_left := by decide +kernel

private def box17149_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram9_run0 0 0 4 5 (39012147960655) true).map Grid.toRows)
private def box17149_13_gram9_right : Option (Grid 12) := box17149_13_gram9_rightRows.map Grid.ofRows
private theorem box17149_13_gram9_right_eq : splitChild? row17149Orientation.signs box17149_13_gram9_run0 0 0 4 5 (39012147960655) true = box17149_13_gram9_right := by decide +kernel

private def box17149_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram9_left.bind (run row17149Orientation.signs 32 0x4071403171307310431074a676a476547154705440727562754273425142504240312140431074a6429650769465706576a47654407275424021214094a574a54265706571b476a4a564b75440724021))).map Grid.toRows)
private def box17149_13_gram10_run0 : Option (Grid 12) := box17149_13_gram10_run0Rows.map Grid.ofRows
private theorem box17149_13_gram10_run0_eq : (box17149_13_gram9_left.bind (run row17149Orientation.signs 32 0x4071403171307310431074a676a476547154705440727562754273425142504240312140431074a6429650769465706576a47654407275424021214094a574a54265706571b476a4a564b75440724021)) = box17149_13_gram10_run0 := by decide +kernel

private def box17149_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram10_run0.bind (run row17149Orientation.signs 8 0x4071403171307310431074a676a47654))).map Grid.toRows)
private def box17149_13_gram10_run32 : Option (Grid 12) := box17149_13_gram10_run32Rows.map Grid.ofRows
private theorem box17149_13_gram10_run32_eq : (box17149_13_gram10_run0.bind (run row17149Orientation.signs 8 0x4071403171307310431074a676a47654)) = box17149_13_gram10_run32 := by decide +kernel

private theorem box17149_13_gram10_run : box17149_13_gram9_left.bind (run row17149Orientation.signs 40 0x4071403171307310431074a676a476547154705440727562754273425142504240312140431074a6429650769465706576a47654407275424021214094a574a54265706571b476a4a564b75440724021) = box17149_13_gram10_run32 :=
  run_from_eq row17149Orientation.signs 32 8 0x4071403171307310431074a676a476547154705440727562754273425142504240312140431074a6429650769465706576a47654407275424021214094a574a54265706571b476a4a564b75440724021 box17149_13_gram10_run0_eq (box17149_13_gram10_run32_eq)

def box17149_13_gram10 : Tree 12 := .close 40 0x4071403171307310431074a676a476547154705440727562754273425142504240312140431074a6429650769465706576a47654407275424021214094a574a54265706571b476a4a564b75440724021
private theorem box17149_13_gram10_checked : box17149_13_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box17149_13_gram10_run (by decide +kernel)

private def box17149_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram9_right.bind (run row17149Orientation.signs 2 0x40212140))).map Grid.toRows)
private def box17149_13_gram11_run0 : Option (Grid 12) := box17149_13_gram11_run0Rows.map Grid.ofRows
private theorem box17149_13_gram11_run0_eq : (box17149_13_gram9_right.bind (run row17149Orientation.signs 2 0x40212140)) = box17149_13_gram11_run0 := by decide +kernel

private theorem box17149_13_gram11_run : box17149_13_gram9_right.bind (run row17149Orientation.signs 2 0x40212140) = box17149_13_gram11_run0 :=
  box17149_13_gram11_run0_eq

private def box17149_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram11_run0 0 0 5 6 (134952411566946) false).map Grid.toRows)
private def box17149_13_gram11_left : Option (Grid 12) := box17149_13_gram11_leftRows.map Grid.ofRows
private theorem box17149_13_gram11_left_eq : splitChild? row17149Orientation.signs box17149_13_gram11_run0 0 0 5 6 (134952411566946) false = box17149_13_gram11_left := by decide +kernel

private def box17149_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram11_run0 0 0 5 6 (134952411566946) true).map Grid.toRows)
private def box17149_13_gram11_right : Option (Grid 12) := box17149_13_gram11_rightRows.map Grid.ofRows
private theorem box17149_13_gram11_right_eq : splitChild? row17149Orientation.signs box17149_13_gram11_run0 0 0 5 6 (134952411566946) true = box17149_13_gram11_right := by decide +kernel

private def box17149_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram11_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a476547562754282712140713082a774a64296a2769465706576a4765471545092407294527542734251422140431074a5a8759265426571b4a564b7544072))).map Grid.toRows)
private def box17149_13_gram12_run0 : Option (Grid 12) := box17149_13_gram12_run0Rows.map Grid.ofRows
private theorem box17149_13_gram12_run0_eq : (box17149_13_gram11_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a476547562754282712140713082a774a64296a2769465706576a4765471545092407294527542734251422140431074a5a8759265426571b4a564b7544072)) = box17149_13_gram12_run0 := by decide +kernel

private def box17149_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram12_run0.bind (run row17149Orientation.signs 4 0x428774a642a6a276))).map Grid.toRows)
private def box17149_13_gram12_run32 : Option (Grid 12) := box17149_13_gram12_run32Rows.map Grid.ofRows
private theorem box17149_13_gram12_run32_eq : (box17149_13_gram12_run0.bind (run row17149Orientation.signs 4 0x428774a642a6a276)) = box17149_13_gram12_run32 := by decide +kernel

private theorem box17149_13_gram12_run : box17149_13_gram11_left.bind (run row17149Orientation.signs 36 0x428774a642a6a27676a476547562754282712140713082a774a64296a2769465706576a4765471545092407294527542734251422140431074a5a8759265426571b4a564b7544072) = box17149_13_gram12_run32 :=
  run_from_eq row17149Orientation.signs 32 4 0x428774a642a6a27676a476547562754282712140713082a774a64296a2769465706576a4765471545092407294527542734251422140431074a5a8759265426571b4a564b7544072 box17149_13_gram12_run0_eq (box17149_13_gram12_run32_eq)

def box17149_13_gram12 : Tree 12 := .close 36 0x428774a642a6a27676a476547562754282712140713082a774a64296a2769465706576a4765471545092407294527542734251422140431074a5a8759265426571b4a564b7544072
private theorem box17149_13_gram12_checked : box17149_13_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box17149_13_gram12_run (by decide +kernel)

private def box17149_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram11_right.bind (run row17149Orientation.signs 32 0x428774a57542843282713240214071304310428774a532747154407275627542734251427042403121407130431082a742a6a27674a5706576a4a87484b24072765275424031431074a5a295a564b25450924072a56240212140429674a5a2959465926542657065a564))).map Grid.toRows)
private def box17149_13_gram13_run0 : Option (Grid 12) := box17149_13_gram13_run0Rows.map Grid.ofRows
private theorem box17149_13_gram13_run0_eq : (box17149_13_gram11_right.bind (run row17149Orientation.signs 32 0x428774a57542843282713240214071304310428774a532747154407275627542734251427042403121407130431082a742a6a27674a5706576a4a87484b24072765275424031431074a5a295a564b25450924072a56240212140429674a5a2959465926542657065a564)) = box17149_13_gram13_run0 := by decide +kernel

private def box17149_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram13_run0.bind (run row17149Orientation.signs 21 0x428774a57542843282713240214071304310428774a53274715440727562754273425142704240312140))).map Grid.toRows)
private def box17149_13_gram13_run32 : Option (Grid 12) := box17149_13_gram13_run32Rows.map Grid.ofRows
private theorem box17149_13_gram13_run32_eq : (box17149_13_gram13_run0.bind (run row17149Orientation.signs 21 0x428774a57542843282713240214071304310428774a53274715440727562754273425142704240312140)) = box17149_13_gram13_run32 := by decide +kernel

private theorem box17149_13_gram13_run : box17149_13_gram11_right.bind (run row17149Orientation.signs 53 0x428774a57542843282713240214071304310428774a532747154407275627542734251427042403121407130431082a742a6a27674a5706576a4a87484b24072765275424031431074a5a295a564b25450924072a56240212140429674a5a2959465926542657065a564) = box17149_13_gram13_run32 :=
  run_from_eq row17149Orientation.signs 32 21 0x428774a57542843282713240214071304310428774a532747154407275627542734251427042403121407130431082a742a6a27674a5706576a4a87484b24072765275424031431074a5a295a564b25450924072a56240212140429674a5a2959465926542657065a564 box17149_13_gram13_run0_eq (box17149_13_gram13_run32_eq)

def box17149_13_gram13 : Tree 12 := .close 53 0x428774a57542843282713240214071304310428774a532747154407275627542734251427042403121407130431082a742a6a27674a5706576a4a87484b24072765275424031431074a5a295a564b25450924072a56240212140429674a5a2959465926542657065a564
private theorem box17149_13_gram13_checked : box17149_13_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram13_run (by decide +kernel)

def box17149_13_gram11 : Tree 12 := .split 2 0x40212140 5 6 (134952411566946) box17149_13_gram12 box17149_13_gram13
private theorem box17149_13_gram11_checked : box17149_13_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box17149_13_gram11_run box17149_13_gram11_left_eq box17149_13_gram11_right_eq box17149_13_gram12_checked box17149_13_gram13_checked

def box17149_13_gram9 : Tree 12 := .split 19 0x74a6706576a474a676a474a676a474a676a474a676a4a562329074a6a2965096926550627652 4 5 (39012147960655) box17149_13_gram10 box17149_13_gram11
private theorem box17149_13_gram9_checked : box17149_13_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box17149_13_gram9_run box17149_13_gram9_left_eq box17149_13_gram9_right_eq box17149_13_gram10_checked box17149_13_gram11_checked

private def box17149_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram8_right.bind (run row17149Orientation.signs 6 0x40212140a562a2969265a564))).map Grid.toRows)
private def box17149_13_gram14_run0 : Option (Grid 12) := box17149_13_gram14_run0Rows.map Grid.ofRows
private theorem box17149_13_gram14_run0_eq : (box17149_13_gram8_right.bind (run row17149Orientation.signs 6 0x40212140a562a2969265a564)) = box17149_13_gram14_run0 := by decide +kernel

private theorem box17149_13_gram14_run : box17149_13_gram8_right.bind (run row17149Orientation.signs 6 0x40212140a562a2969265a564) = box17149_13_gram14_run0 :=
  box17149_13_gram14_run0_eq

private def box17149_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram14_run0 0 0 4 5 (39012147960655) false).map Grid.toRows)
private def box17149_13_gram14_left : Option (Grid 12) := box17149_13_gram14_leftRows.map Grid.ofRows
private theorem box17149_13_gram14_left_eq : splitChild? row17149Orientation.signs box17149_13_gram14_run0 0 0 4 5 (39012147960655) false = box17149_13_gram14_left := by decide +kernel

private def box17149_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram14_run0 0 0 4 5 (39012147960655) true).map Grid.toRows)
private def box17149_13_gram14_right : Option (Grid 12) := box17149_13_gram14_rightRows.map Grid.ofRows
private theorem box17149_13_gram14_right_eq : splitChild? row17149Orientation.signs box17149_13_gram14_run0 0 0 4 5 (39012147960655) true = box17149_13_gram14_right := by decide +kernel

private def box17149_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram14_left.bind (run row17149Orientation.signs 32 0x72407420428774a54072a562754270428432827140312140712043104287a27684b574a576a43274715470544072a562856273425142403121404310321082a7a27674a576a4a8744072a562754240312140431074a5a254705486724072a562754274a576a4a254705486b284b2a562754274a571b4a564b754b254a254b1545142))).map Grid.toRows)
private def box17149_13_gram15_run0 : Option (Grid 12) := box17149_13_gram15_run0Rows.map Grid.ofRows
private theorem box17149_13_gram15_run0_eq : (box17149_13_gram14_left.bind (run row17149Orientation.signs 32 0x72407420428774a54072a562754270428432827140312140712043104287a27684b574a576a43274715470544072a562856273425142403121404310321082a7a27674a576a4a8744072a562754240312140431074a5a254705486724072a562754274a576a4a254705486b284b2a562754274a571b4a564b754b254a254b1545142)) = box17149_13_gram15_run0 := by decide +kernel

private def box17149_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram15_run0.bind (run row17149Orientation.signs 32 0x72407420428774a54072a562754270428432827140312140712043104287a27684b574a576a43274715470544072a562856273425142403121404310321082a7a276))).map Grid.toRows)
private def box17149_13_gram15_run32 : Option (Grid 12) := box17149_13_gram15_run32Rows.map Grid.ofRows
private theorem box17149_13_gram15_run32_eq : (box17149_13_gram15_run0.bind (run row17149Orientation.signs 32 0x72407420428774a54072a562754270428432827140312140712043104287a27684b574a576a43274715470544072a562856273425142403121404310321082a7a276)) = box17149_13_gram15_run32 := by decide +kernel

private def box17149_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram15_run32.bind (run row17149Orientation.signs 1 0x7240))).map Grid.toRows)
private def box17149_13_gram15_run64 : Option (Grid 12) := box17149_13_gram15_run64Rows.map Grid.ofRows
private theorem box17149_13_gram15_run64_eq : (box17149_13_gram15_run32.bind (run row17149Orientation.signs 1 0x7240)) = box17149_13_gram15_run64 := by decide +kernel

private theorem box17149_13_gram15_run : box17149_13_gram14_left.bind (run row17149Orientation.signs 65 0x72407420428774a54072a562754270428432827140312140712043104287a27684b574a576a43274715470544072a562856273425142403121404310321082a7a27674a576a4a8744072a562754240312140431074a5a254705486724072a562754274a576a4a254705486b284b2a562754274a571b4a564b754b254a254b1545142) = box17149_13_gram15_run64 :=
  run_from_eq row17149Orientation.signs 32 33 0x72407420428774a54072a562754270428432827140312140712043104287a27684b574a576a43274715470544072a562856273425142403121404310321082a7a27674a576a4a8744072a562754240312140431074a5a254705486724072a562754274a576a4a254705486b284b2a562754274a571b4a564b754b254a254b1545142 box17149_13_gram15_run0_eq (run_from_eq row17149Orientation.signs 32 1 0x72407420428774a54072a562754270428432827140312140712043104287a27684b574a576a43274715470544072a562856273425142403121404310321082a7a276 box17149_13_gram15_run32_eq (box17149_13_gram15_run64_eq))

def box17149_13_gram15 : Tree 12 := .close 65 0x72407420428774a54072a562754270428432827140312140712043104287a27684b574a576a43274715470544072a562856273425142403121404310321082a7a27674a576a4a8744072a562754240312140431074a5a254705486724072a562754274a576a4a254705486b284b2a562754274a571b4a564b754b254a254b1545142
private theorem box17149_13_gram15_checked : box17149_13_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box17149_13_gram15_run (by decide +kernel)

private def box17149_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram14_right.bind (run row17149Orientation.signs 32 0x70424271403121407130742073104310428774a57154407275425142704284324031214071204310428774a5327470544072a5627542734240314310321082a774a5a874a2544072a562754240312140431074a5a25470544072a56274a5a254705484b2a562429674a5a2959465a564))).map Grid.toRows)
private def box17149_13_gram16_run0 : Option (Grid 12) := box17149_13_gram16_run0Rows.map Grid.ofRows
private theorem box17149_13_gram16_run0_eq : (box17149_13_gram14_right.bind (run row17149Orientation.signs 32 0x70424271403121407130742073104310428774a57154407275425142704284324031214071204310428774a5327470544072a5627542734240314310321082a774a5a874a2544072a562754240312140431074a5a25470544072a56274a5a254705484b2a562429674a5a2959465a564)) = box17149_13_gram16_run0 := by decide +kernel

private def box17149_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram16_run0.bind (run row17149Orientation.signs 24 0x70424271403121407130742073104310428774a57154407275425142704284324031214071204310428774a532747054))).map Grid.toRows)
private def box17149_13_gram16_run32 : Option (Grid 12) := box17149_13_gram16_run32Rows.map Grid.ofRows
private theorem box17149_13_gram16_run32_eq : (box17149_13_gram16_run0.bind (run row17149Orientation.signs 24 0x70424271403121407130742073104310428774a57154407275425142704284324031214071204310428774a532747054)) = box17149_13_gram16_run32 := by decide +kernel

private theorem box17149_13_gram16_run : box17149_13_gram14_right.bind (run row17149Orientation.signs 56 0x70424271403121407130742073104310428774a57154407275425142704284324031214071204310428774a5327470544072a5627542734240314310321082a774a5a874a2544072a562754240312140431074a5a25470544072a56274a5a254705484b2a562429674a5a2959465a564) = box17149_13_gram16_run32 :=
  run_from_eq row17149Orientation.signs 32 24 0x70424271403121407130742073104310428774a57154407275425142704284324031214071204310428774a5327470544072a5627542734240314310321082a774a5a874a2544072a562754240312140431074a5a25470544072a56274a5a254705484b2a562429674a5a2959465a564 box17149_13_gram16_run0_eq (box17149_13_gram16_run32_eq)

def box17149_13_gram16 : Tree 12 := .close 56 0x70424271403121407130742073104310428774a57154407275425142704284324031214071204310428774a5327470544072a5627542734240314310321082a774a5a874a2544072a562754240312140431074a5a25470544072a56274a5a254705484b2a562429674a5a2959465a564
private theorem box17149_13_gram16_checked : box17149_13_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram16_run (by decide +kernel)

def box17149_13_gram14 : Tree 12 := .split 6 0x40212140a562a2969265a564 4 5 (39012147960655) box17149_13_gram15 box17149_13_gram16
private theorem box17149_13_gram14_checked : box17149_13_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box17149_13_gram14_run box17149_13_gram14_left_eq box17149_13_gram14_right_eq box17149_13_gram15_checked box17149_13_gram16_checked

def box17149_13_gram8 : Tree 12 := .split 0 0x0 5 6 (144636077802007) box17149_13_gram9 box17149_13_gram14
private theorem box17149_13_gram8_checked : box17149_13_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box17149_13_gram8_run box17149_13_gram8_left_eq box17149_13_gram8_right_eq box17149_13_gram9_checked box17149_13_gram14_checked

private theorem box17149_13_gram17_run : box17149_13_gram7_right.bind (run row17149Orientation.signs 0 0x0) = box17149_13_gram7_right :=
  run_from_zero row17149Orientation.signs 0 box17149_13_gram7_right

private def box17149_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram7_right 0 0 5 6 (144636077802007) false).map Grid.toRows)
private def box17149_13_gram17_left : Option (Grid 12) := box17149_13_gram17_leftRows.map Grid.ofRows
private theorem box17149_13_gram17_left_eq : splitChild? row17149Orientation.signs box17149_13_gram7_right 0 0 5 6 (144636077802007) false = box17149_13_gram17_left := by decide +kernel

private def box17149_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram7_right 0 0 5 6 (144636077802007) true).map Grid.toRows)
private def box17149_13_gram17_right : Option (Grid 12) := box17149_13_gram17_rightRows.map Grid.ofRows
private theorem box17149_13_gram17_right_eq : splitChild? row17149Orientation.signs box17149_13_gram7_right 0 0 5 6 (144636077802007) true = box17149_13_gram17_right := by decide +kernel

private def box17149_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram17_left.bind (run row17149Orientation.signs 2 0x32909265))).map Grid.toRows)
private def box17149_13_gram18_run0 : Option (Grid 12) := box17149_13_gram18_run0Rows.map Grid.ofRows
private theorem box17149_13_gram18_run0_eq : (box17149_13_gram17_left.bind (run row17149Orientation.signs 2 0x32909265)) = box17149_13_gram18_run0 := by decide +kernel

private theorem box17149_13_gram18_run : box17149_13_gram17_left.bind (run row17149Orientation.signs 2 0x32909265) = box17149_13_gram18_run0 :=
  box17149_13_gram18_run0_eq

private def box17149_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram18_run0 0 0 4 5 (61671859677311) false).map Grid.toRows)
private def box17149_13_gram18_left : Option (Grid 12) := box17149_13_gram18_leftRows.map Grid.ofRows
private theorem box17149_13_gram18_left_eq : splitChild? row17149Orientation.signs box17149_13_gram18_run0 0 0 4 5 (61671859677311) false = box17149_13_gram18_left := by decide +kernel

private def box17149_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram18_run0 0 0 4 5 (61671859677311) true).map Grid.toRows)
private def box17149_13_gram18_right : Option (Grid 12) := box17149_13_gram18_rightRows.map Grid.ofRows
private theorem box17149_13_gram18_right_eq : splitChild? row17149Orientation.signs box17149_13_gram18_run0 0 0 4 5 (61671859677311) true = box17149_13_gram18_right := by decide +kernel

private def box17149_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram18_left.bind (run row17149Orientation.signs 3 0xa2949465a564))).map Grid.toRows)
private def box17149_13_gram19_run0 : Option (Grid 12) := box17149_13_gram19_run0Rows.map Grid.ofRows
private theorem box17149_13_gram19_run0_eq : (box17149_13_gram18_left.bind (run row17149Orientation.signs 3 0xa2949465a564)) = box17149_13_gram19_run0 := by decide +kernel

private theorem box17149_13_gram19_run : box17149_13_gram18_left.bind (run row17149Orientation.signs 3 0xa2949465a564) = box17149_13_gram19_run0 :=
  box17149_13_gram19_run0_eq

private def box17149_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram19_run0 0 0 5 6 (134952411566946) false).map Grid.toRows)
private def box17149_13_gram19_left : Option (Grid 12) := box17149_13_gram19_leftRows.map Grid.ofRows
private theorem box17149_13_gram19_left_eq : splitChild? row17149Orientation.signs box17149_13_gram19_run0 0 0 5 6 (134952411566946) false = box17149_13_gram19_left := by decide +kernel

private def box17149_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram19_run0 0 0 5 6 (134952411566946) true).map Grid.toRows)
private def box17149_13_gram19_right : Option (Grid 12) := box17149_13_gram19_rightRows.map Grid.ofRows
private theorem box17149_13_gram19_right_eq : splitChild? row17149Orientation.signs box17149_13_gram19_run0 0 0 5 6 (134952411566946) true = box17149_13_gram19_right := by decide +kernel

private def box17149_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram19_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a4764284328271214074204310428774a58432827140312140713043103274715440727562734251427042403121407130431082a7a27674a5706576a4a874407275624031431074a576a4a5644072a5624021214074a57065a2545092a562a29592654265))).map Grid.toRows)
private def box17149_13_gram20_run0 : Option (Grid 12) := box17149_13_gram20_run0Rows.map Grid.ofRows
private theorem box17149_13_gram20_run0_eq : (box17149_13_gram19_left.bind (run row17149Orientation.signs 32 0x428774a642a6a27676a4764284328271214074204310428774a58432827140312140713043103274715440727562734251427042403121407130431082a7a27674a5706576a4a874407275624031431074a576a4a5644072a5624021214074a57065a2545092a562a29592654265)) = box17149_13_gram20_run0 := by decide +kernel

private def box17149_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram20_run0.bind (run row17149Orientation.signs 23 0x428774a642a6a27676a4764284328271214074204310428774a58432827140312140713043103274715440727562))).map Grid.toRows)
private def box17149_13_gram20_run32 : Option (Grid 12) := box17149_13_gram20_run32Rows.map Grid.ofRows
private theorem box17149_13_gram20_run32_eq : (box17149_13_gram20_run0.bind (run row17149Orientation.signs 23 0x428774a642a6a27676a4764284328271214074204310428774a58432827140312140713043103274715440727562)) = box17149_13_gram20_run32 := by decide +kernel

private theorem box17149_13_gram20_run : box17149_13_gram19_left.bind (run row17149Orientation.signs 55 0x428774a642a6a27676a4764284328271214074204310428774a58432827140312140713043103274715440727562734251427042403121407130431082a7a27674a5706576a4a874407275624031431074a576a4a5644072a5624021214074a57065a2545092a562a29592654265) = box17149_13_gram20_run32 :=
  run_from_eq row17149Orientation.signs 32 23 0x428774a642a6a27676a4764284328271214074204310428774a58432827140312140713043103274715440727562734251427042403121407130431082a7a27674a5706576a4a874407275624031431074a576a4a5644072a5624021214074a57065a2545092a562a29592654265 box17149_13_gram20_run0_eq (box17149_13_gram20_run32_eq)

def box17149_13_gram20 : Tree 12 := .close 55 0x428774a642a6a27676a4764284328271214074204310428774a58432827140312140713043103274715440727562734251427042403121407130431082a7a27674a5706576a4a874407275624031431074a576a4a5644072a5624021214074a57065a2545092a562a29592654265
private theorem box17149_13_gram20_checked : box17149_13_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box17149_13_gram20_run (by decide +kernel)

private def box17149_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram19_right.bind (run row17149Orientation.signs 32 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a532747154705475627342514240312140431082a774a576a4a8744072a56274a5706576a471a4a25484b2a5624021429674a5a29594659265a564a562))).map Grid.toRows)
private def box17149_13_gram21_run0 : Option (Grid 12) := box17149_13_gram21_run0Rows.map Grid.ofRows
private theorem box17149_13_gram21_run0_eq : (box17149_13_gram19_right.bind (run row17149Orientation.signs 32 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a532747154705475627342514240312140431082a774a576a4a8744072a56274a5706576a471a4a25484b2a5624021429674a5a29594659265a564a562)) = box17149_13_gram21_run0 := by decide +kernel

private def box17149_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram21_run0.bind (run row17149Orientation.signs 20 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310))).map Grid.toRows)
private def box17149_13_gram21_run32 : Option (Grid 12) := box17149_13_gram21_run32Rows.map Grid.ofRows
private theorem box17149_13_gram21_run32_eq : (box17149_13_gram21_run0.bind (run row17149Orientation.signs 20 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310)) = box17149_13_gram21_run32 := by decide +kernel

private theorem box17149_13_gram21_run : box17149_13_gram19_right.bind (run row17149Orientation.signs 52 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a532747154705475627342514240312140431082a774a576a4a8744072a56274a5706576a471a4a25484b2a5624021429674a5a29594659265a564a562) = box17149_13_gram21_run32 :=
  run_from_eq row17149Orientation.signs 32 20 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a532747154705475627342514240312140431082a774a576a4a8744072a56274a5706576a471a4a25484b2a5624021429674a5a29594659265a564a562 box17149_13_gram21_run0_eq (box17149_13_gram21_run32_eq)

def box17149_13_gram21 : Tree 12 := .close 52 0x7042427140312140713073104310428774a571544072754251427042843282714031214071204310428774a532747154705475627342514240312140431082a774a576a4a8744072a56274a5706576a471a4a25484b2a5624021429674a5a29594659265a564a562
private theorem box17149_13_gram21_checked : box17149_13_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram21_run (by decide +kernel)

def box17149_13_gram19 : Tree 12 := .split 3 0xa2949465a564 5 6 (134952411566946) box17149_13_gram20 box17149_13_gram21
private theorem box17149_13_gram19_checked : box17149_13_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box17149_13_gram19_run box17149_13_gram19_left_eq box17149_13_gram19_right_eq box17149_13_gram20_checked box17149_13_gram21_checked

private def box17149_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram18_right.bind (run row17149Orientation.signs 32 0x51a94031431040724031431074a59143a562756240319460431076a4a25440724031431074a54072a56275624031431074a576a4a2544072a56275624031431074a5706571b476a4b754a2544072a56251424021214074a5706576a4a254a56274a5a294a562402194602140a2959465a564))).map Grid.toRows)
private def box17149_13_gram22_run0 : Option (Grid 12) := box17149_13_gram22_run0Rows.map Grid.ofRows
private theorem box17149_13_gram22_run0_eq : (box17149_13_gram18_right.bind (run row17149Orientation.signs 32 0x51a94031431040724031431074a59143a562756240319460431076a4a25440724031431074a54072a56275624031431074a576a4a2544072a56275624031431074a5706571b476a4b754a2544072a56251424021214074a5706576a4a254a56274a5a294a562402194602140a2959465a564)) = box17149_13_gram22_run0 := by decide +kernel

private def box17149_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram22_run0.bind (run row17149Orientation.signs 25 0x51a94031431040724031431074a59143a562756240319460431076a4a25440724031431074a54072a56275624031431074a5))).map Grid.toRows)
private def box17149_13_gram22_run32 : Option (Grid 12) := box17149_13_gram22_run32Rows.map Grid.ofRows
private theorem box17149_13_gram22_run32_eq : (box17149_13_gram22_run0.bind (run row17149Orientation.signs 25 0x51a94031431040724031431074a59143a562756240319460431076a4a25440724031431074a54072a56275624031431074a5)) = box17149_13_gram22_run32 := by decide +kernel

private theorem box17149_13_gram22_run : box17149_13_gram18_right.bind (run row17149Orientation.signs 57 0x51a94031431040724031431074a59143a562756240319460431076a4a25440724031431074a54072a56275624031431074a576a4a2544072a56275624031431074a5706571b476a4b754a2544072a56251424021214074a5706576a4a254a56274a5a294a562402194602140a2959465a564) = box17149_13_gram22_run32 :=
  run_from_eq row17149Orientation.signs 32 25 0x51a94031431040724031431074a59143a562756240319460431076a4a25440724031431074a54072a56275624031431074a576a4a2544072a56275624031431074a5706571b476a4b754a2544072a56251424021214074a5706576a4a254a56274a5a294a562402194602140a2959465a564 box17149_13_gram22_run0_eq (box17149_13_gram22_run32_eq)

private def box17149_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram22_run32 0 0 5 6 (134952411566946) false).map Grid.toRows)
private def box17149_13_gram22_left : Option (Grid 12) := box17149_13_gram22_leftRows.map Grid.ofRows
private theorem box17149_13_gram22_left_eq : splitChild? row17149Orientation.signs box17149_13_gram22_run32 0 0 5 6 (134952411566946) false = box17149_13_gram22_left := by decide +kernel

private def box17149_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram22_run32 0 0 5 6 (134952411566946) true).map Grid.toRows)
private def box17149_13_gram22_right : Option (Grid 12) := box17149_13_gram22_rightRows.map Grid.ofRows
private theorem box17149_13_gram22_right_eq : splitChild? row17149Orientation.signs box17149_13_gram22_run32 0 0 5 6 (134952411566946) true = box17149_13_gram22_right := by decide +kernel

private def box17149_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram22_left.bind (run row17149Orientation.signs 32 0xa18781a571a5a5b485b45174a854a154ba4384b2b382ba627542b34251428432a5718271742132405140214071304310a387428750963274a364a264b2547154407285626052734251427042843282714031a8216340214071304310428774a5706586724072a562756284328271403121407130431082a7507674a5706576a4a294a8743274715450924072a562431051a94296507674a594659265a254a562756276527342403191404310))).map Grid.toRows)
private def box17149_13_gram23_run0 : Option (Grid 12) := box17149_13_gram23_run0Rows.map Grid.ofRows
private theorem box17149_13_gram23_run0_eq : (box17149_13_gram22_left.bind (run row17149Orientation.signs 32 0xa18781a571a5a5b485b45174a854a154ba4384b2b382ba627542b34251428432a5718271742132405140214071304310a387428750963274a364a264b2547154407285626052734251427042843282714031a8216340214071304310428774a5706586724072a562756284328271403121407130431082a7507674a5706576a4a294a8743274715450924072a562431051a94296507674a594659265a254a562756276527342403191404310)) = box17149_13_gram23_run0 := by decide +kernel

private def box17149_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram23_run0.bind (run row17149Orientation.signs 32 0xa18781a571a5a5b485b45174a854a154ba4384b2b382ba627542b34251428432a5718271742132405140214071304310a387428750963274a364a264b2547154407285626052734251427042843282714031a8216340214071304310428774a5706586724072a56275628432))).map Grid.toRows)
private def box17149_13_gram23_run32 : Option (Grid 12) := box17149_13_gram23_run32Rows.map Grid.ofRows
private theorem box17149_13_gram23_run32_eq : (box17149_13_gram23_run0.bind (run row17149Orientation.signs 32 0xa18781a571a5a5b485b45174a854a154ba4384b2b382ba627542b34251428432a5718271742132405140214071304310a387428750963274a364a264b2547154407285626052734251427042843282714031a8216340214071304310428774a5706586724072a56275628432)) = box17149_13_gram23_run32 := by decide +kernel

private def box17149_13_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram23_run32.bind (run row17149Orientation.signs 22 0xa18781a571a5a5b485b45174a854a154ba4384b2b382ba627542b34251428432a57182717421324051402140))).map Grid.toRows)
private def box17149_13_gram23_run64 : Option (Grid 12) := box17149_13_gram23_run64Rows.map Grid.ofRows
private theorem box17149_13_gram23_run64_eq : (box17149_13_gram23_run32.bind (run row17149Orientation.signs 22 0xa18781a571a5a5b485b45174a854a154ba4384b2b382ba627542b34251428432a57182717421324051402140)) = box17149_13_gram23_run64 := by decide +kernel

private theorem box17149_13_gram23_run : box17149_13_gram22_left.bind (run row17149Orientation.signs 86 0xa18781a571a5a5b485b45174a854a154ba4384b2b382ba627542b34251428432a5718271742132405140214071304310a387428750963274a364a264b2547154407285626052734251427042843282714031a8216340214071304310428774a5706586724072a562756284328271403121407130431082a7507674a5706576a4a294a8743274715450924072a562431051a94296507674a594659265a254a562756276527342403191404310) = box17149_13_gram23_run64 :=
  run_from_eq row17149Orientation.signs 32 54 0xa18781a571a5a5b485b45174a854a154ba4384b2b382ba627542b34251428432a5718271742132405140214071304310a387428750963274a364a264b2547154407285626052734251427042843282714031a8216340214071304310428774a5706586724072a562756284328271403121407130431082a7507674a5706576a4a294a8743274715450924072a562431051a94296507674a594659265a254a562756276527342403191404310 box17149_13_gram23_run0_eq (run_from_eq row17149Orientation.signs 32 22 0xa18781a571a5a5b485b45174a854a154ba4384b2b382ba627542b34251428432a5718271742132405140214071304310a387428750963274a364a264b2547154407285626052734251427042843282714031a8216340214071304310428774a5706586724072a56275628432 box17149_13_gram23_run32_eq (box17149_13_gram23_run64_eq))

def box17149_13_gram23 : Tree 12 := .close 86 0xa18781a571a5a5b485b45174a854a154ba4384b2b382ba627542b34251428432a5718271742132405140214071304310a387428750963274a364a264b2547154407285626052734251427042843282714031a8216340214071304310428774a5706586724072a562756284328271403121407130431082a7507674a5706576a4a294a8743274715450924072a562431051a94296507674a594659265a254a562756276527342403191404310
private theorem box17149_13_gram23_checked : box17149_13_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box17149_13_gram23_run (by decide +kernel)

private def box17149_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram22_right.bind (run row17149Orientation.signs 32 0x40727462765275a14031514071307310431051a94287509674a57094a9645064715497434072a5627562974251428432827191402140712051a982a7429676a574a571a59465a26592653274a564a562734291402140))).map Grid.toRows)
private def box17149_13_gram24_run0 : Option (Grid 12) := box17149_13_gram24_run0Rows.map Grid.ofRows
private theorem box17149_13_gram24_run0_eq : (box17149_13_gram22_right.bind (run row17149Orientation.signs 32 0x40727462765275a14031514071307310431051a94287509674a57094a9645064715497434072a5627562974251428432827191402140712051a982a7429676a574a571a59465a26592653274a564a562734291402140)) = box17149_13_gram24_run0 := by decide +kernel

private def box17149_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram24_run0.bind (run row17149Orientation.signs 11 0x40727462765275a14031514071307310431051a94287))).map Grid.toRows)
private def box17149_13_gram24_run32 : Option (Grid 12) := box17149_13_gram24_run32Rows.map Grid.ofRows
private theorem box17149_13_gram24_run32_eq : (box17149_13_gram24_run0.bind (run row17149Orientation.signs 11 0x40727462765275a14031514071307310431051a94287)) = box17149_13_gram24_run32 := by decide +kernel

private theorem box17149_13_gram24_run : box17149_13_gram22_right.bind (run row17149Orientation.signs 43 0x40727462765275a14031514071307310431051a94287509674a57094a9645064715497434072a5627562974251428432827191402140712051a982a7429676a574a571a59465a26592653274a564a562734291402140) = box17149_13_gram24_run32 :=
  run_from_eq row17149Orientation.signs 32 11 0x40727462765275a14031514071307310431051a94287509674a57094a9645064715497434072a5627562974251428432827191402140712051a982a7429676a574a571a59465a26592653274a564a562734291402140 box17149_13_gram24_run0_eq (box17149_13_gram24_run32_eq)

def box17149_13_gram24 : Tree 12 := .close 43 0x40727462765275a14031514071307310431051a94287509674a57094a9645064715497434072a5627562974251428432827191402140712051a982a7429676a574a571a59465a26592653274a564a562734291402140
private theorem box17149_13_gram24_checked : box17149_13_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram24_run (by decide +kernel)

def box17149_13_gram22 : Tree 12 := .split 57 0x51a94031431040724031431074a59143a562756240319460431076a4a25440724031431074a54072a56275624031431074a576a4a2544072a56275624031431074a5706571b476a4b754a2544072a56251424021214074a5706576a4a254a56274a5a294a562402194602140a2959465a564 5 6 (134952411566946) box17149_13_gram23 box17149_13_gram24
private theorem box17149_13_gram22_checked : box17149_13_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box17149_13_gram22_run box17149_13_gram22_left_eq box17149_13_gram22_right_eq box17149_13_gram23_checked box17149_13_gram24_checked

def box17149_13_gram18 : Tree 12 := .split 2 0x32909265 4 5 (61671859677311) box17149_13_gram19 box17149_13_gram22
private theorem box17149_13_gram18_checked : box17149_13_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box17149_13_gram18_run box17149_13_gram18_left_eq box17149_13_gram18_right_eq box17149_13_gram19_checked box17149_13_gram22_checked

private def box17149_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram17_right.bind (run row17149Orientation.signs 32 0x417274627652714275a151402140a13071307420a097a3874287509674a5a364a06497439043a072a5626052734251427042843282714031a82194606340324021407120431071a53274a264506470544072974273425142403121404310321082a74287a8745064705440724021214082a774a571b4a874b75470544072a5624021214074a5a264a254705484b2a562504240212140429674a5a29594659265a564))).map Grid.toRows)
private def box17149_13_gram25_run0 : Option (Grid 12) := box17149_13_gram25_run0Rows.map Grid.ofRows
private theorem box17149_13_gram25_run0_eq : (box17149_13_gram17_right.bind (run row17149Orientation.signs 32 0x417274627652714275a151402140a13071307420a097a3874287509674a5a364a06497439043a072a5626052734251427042843282714031a82194606340324021407120431071a53274a264506470544072974273425142403121404310321082a74287a8745064705440724021214082a774a571b4a874b75470544072a5624021214074a5a264a254705484b2a562504240212140429674a5a29594659265a564)) = box17149_13_gram25_run0 := by decide +kernel

private def box17149_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram25_run0.bind (run row17149Orientation.signs 32 0x417274627652714275a151402140a13071307420a097a3874287509674a5a364a06497439043a072a5626052734251427042843282714031a82194606340324021407120431071a53274a264506470544072974273425142403121404310321082a7))).map Grid.toRows)
private def box17149_13_gram25_run32 : Option (Grid 12) := box17149_13_gram25_run32Rows.map Grid.ofRows
private theorem box17149_13_gram25_run32_eq : (box17149_13_gram25_run0.bind (run row17149Orientation.signs 32 0x417274627652714275a151402140a13071307420a097a3874287509674a5a364a06497439043a072a5626052734251427042843282714031a82194606340324021407120431071a53274a264506470544072974273425142403121404310321082a7)) = box17149_13_gram25_run32 := by decide +kernel

private def box17149_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram25_run32.bind (run row17149Orientation.signs 17 0x417274627652714275a151402140a13071307420a097a3874287509674a5a364a064))).map Grid.toRows)
private def box17149_13_gram25_run64 : Option (Grid 12) := box17149_13_gram25_run64Rows.map Grid.ofRows
private theorem box17149_13_gram25_run64_eq : (box17149_13_gram25_run32.bind (run row17149Orientation.signs 17 0x417274627652714275a151402140a13071307420a097a3874287509674a5a364a064)) = box17149_13_gram25_run64 := by decide +kernel

private theorem box17149_13_gram25_run : box17149_13_gram17_right.bind (run row17149Orientation.signs 81 0x417274627652714275a151402140a13071307420a097a3874287509674a5a364a06497439043a072a5626052734251427042843282714031a82194606340324021407120431071a53274a264506470544072974273425142403121404310321082a74287a8745064705440724021214082a774a571b4a874b75470544072a5624021214074a5a264a254705484b2a562504240212140429674a5a29594659265a564) = box17149_13_gram25_run64 :=
  run_from_eq row17149Orientation.signs 32 49 0x417274627652714275a151402140a13071307420a097a3874287509674a5a364a06497439043a072a5626052734251427042843282714031a82194606340324021407120431071a53274a264506470544072974273425142403121404310321082a74287a8745064705440724021214082a774a571b4a874b75470544072a5624021214074a5a264a254705484b2a562504240212140429674a5a29594659265a564 box17149_13_gram25_run0_eq (run_from_eq row17149Orientation.signs 32 17 0x417274627652714275a151402140a13071307420a097a3874287509674a5a364a06497439043a072a5626052734251427042843282714031a82194606340324021407120431071a53274a264506470544072974273425142403121404310321082a7 box17149_13_gram25_run32_eq (box17149_13_gram25_run64_eq))

def box17149_13_gram25 : Tree 12 := .close 81 0x417274627652714275a151402140a13071307420a097a3874287509674a5a364a06497439043a072a5626052734251427042843282714031a82194606340324021407120431071a53274a264506470544072974273425142403121404310321082a74287a8745064705440724021214082a774a571b4a874b75470544072a5624021214074a5a264a254705484b2a562504240212140429674a5a29594659265a564
private theorem box17149_13_gram25_checked : box17149_13_gram25.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram25_run (by decide +kernel)

def box17149_13_gram17 : Tree 12 := .split 0 0x0 5 6 (144636077802007) box17149_13_gram18 box17149_13_gram25
private theorem box17149_13_gram17_checked : box17149_13_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box17149_13_gram17_run box17149_13_gram17_left_eq box17149_13_gram17_right_eq box17149_13_gram18_checked box17149_13_gram25_checked

def box17149_13_gram7 : Tree 12 := .split 2 0x97625096 4 5 (50342003818983) box17149_13_gram8 box17149_13_gram17
private theorem box17149_13_gram7_checked : box17149_13_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box17149_13_gram7_run box17149_13_gram7_left_eq box17149_13_gram7_right_eq box17149_13_gram8_checked box17149_13_gram17_checked

private theorem box17149_13_gram26_run : box17149_13_gram6_right.bind (run row17149Orientation.signs 0 0x0) = box17149_13_gram6_right :=
  run_from_zero row17149Orientation.signs 0 box17149_13_gram6_right

private def box17149_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram6_right 0 0 4 5 (47576759142868) false).map Grid.toRows)
private def box17149_13_gram26_left : Option (Grid 12) := box17149_13_gram26_leftRows.map Grid.ofRows
private theorem box17149_13_gram26_left_eq : splitChild? row17149Orientation.signs box17149_13_gram6_right 0 0 4 5 (47576759142868) false = box17149_13_gram26_left := by decide +kernel

private def box17149_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram6_right 0 0 4 5 (47576759142868) true).map Grid.toRows)
private def box17149_13_gram26_right : Option (Grid 12) := box17149_13_gram26_rightRows.map Grid.ofRows
private theorem box17149_13_gram26_right_eq : splitChild? row17149Orientation.signs box17149_13_gram6_right 0 0 4 5 (47576759142868) true = box17149_13_gram26_right := by decide +kernel

private theorem box17149_13_gram27_run : box17149_13_gram26_left.bind (run row17149Orientation.signs 0 0x0) = box17149_13_gram26_left :=
  run_from_zero row17149Orientation.signs 0 box17149_13_gram26_left

private def box17149_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram26_left 0 0 5 6 (183370742742249) false).map Grid.toRows)
private def box17149_13_gram27_left : Option (Grid 12) := box17149_13_gram27_leftRows.map Grid.ofRows
private theorem box17149_13_gram27_left_eq : splitChild? row17149Orientation.signs box17149_13_gram26_left 0 0 5 6 (183370742742249) false = box17149_13_gram27_left := by decide +kernel

private def box17149_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram26_left 0 0 5 6 (183370742742249) true).map Grid.toRows)
private def box17149_13_gram27_right : Option (Grid 12) := box17149_13_gram27_rightRows.map Grid.ofRows
private theorem box17149_13_gram27_right_eq : splitChild? row17149Orientation.signs box17149_13_gram26_left 0 0 5 6 (183370742742249) true = box17149_13_gram27_right := by decide +kernel

private def box17149_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram27_left.bind (run row17149Orientation.signs 18 0x5264428774a582a7a874a254a56274a5a25484b2a5624296b295a295b96594659265a564))).map Grid.toRows)
private def box17149_13_gram28_run0 : Option (Grid 12) := box17149_13_gram28_run0Rows.map Grid.ofRows
private theorem box17149_13_gram28_run0_eq : (box17149_13_gram27_left.bind (run row17149Orientation.signs 18 0x5264428774a582a7a874a254a56274a5a25484b2a5624296b295a295b96594659265a564)) = box17149_13_gram28_run0 := by decide +kernel

private theorem box17149_13_gram28_run : box17149_13_gram27_left.bind (run row17149Orientation.signs 18 0x5264428774a582a7a874a254a56274a5a25484b2a5624296b295a295b96594659265a564) = box17149_13_gram28_run0 :=
  box17149_13_gram28_run0_eq

def box17149_13_gram28 : Tree 12 := .close 18 0x5264428774a582a7a874a254a56274a5a25484b2a5624296b295a295b96594659265a564
private theorem box17149_13_gram28_checked : box17149_13_gram28.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box17149_13_gram28_run (by decide +kernel)

private def box17149_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram27_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_13_gram29_run0 : Option (Grid 12) := box17149_13_gram29_run0Rows.map Grid.ofRows
private theorem box17149_13_gram29_run0_eq : (box17149_13_gram27_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_13_gram29_run0 := by decide +kernel

private theorem box17149_13_gram29_run : box17149_13_gram27_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_13_gram29_run0 :=
  box17149_13_gram29_run0_eq

def box17149_13_gram29 : Tree 12 := .close 1 0x6054
private theorem box17149_13_gram29_checked : box17149_13_gram29.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram29_run (by decide +kernel)

def box17149_13_gram27 : Tree 12 := .split 0 0x0 5 6 (183370742742249) box17149_13_gram28 box17149_13_gram29
private theorem box17149_13_gram27_checked : box17149_13_gram27.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box17149_13_gram27_run box17149_13_gram27_left_eq box17149_13_gram27_right_eq box17149_13_gram28_checked box17149_13_gram29_checked

private def box17149_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram26_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_13_gram30_run0 : Option (Grid 12) := box17149_13_gram30_run0Rows.map Grid.ofRows
private theorem box17149_13_gram30_run0_eq : (box17149_13_gram26_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_13_gram30_run0 := by decide +kernel

private theorem box17149_13_gram30_run : box17149_13_gram26_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_13_gram30_run0 :=
  box17149_13_gram30_run0_eq

def box17149_13_gram30 : Tree 12 := .close 1 0x6054
private theorem box17149_13_gram30_checked : box17149_13_gram30.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram30_run (by decide +kernel)

def box17149_13_gram26 : Tree 12 := .split 0 0x0 4 5 (47576759142868) box17149_13_gram27 box17149_13_gram30
private theorem box17149_13_gram26_checked : box17149_13_gram26.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box17149_13_gram26_run box17149_13_gram26_left_eq box17149_13_gram26_right_eq box17149_13_gram27_checked box17149_13_gram30_checked

def box17149_13_gram6 : Tree 12 := .split 0 0x0 5 6 (164003410272128) box17149_13_gram7 box17149_13_gram26
private theorem box17149_13_gram6_checked : box17149_13_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_13_gram6_run box17149_13_gram6_left_eq box17149_13_gram6_right_eq box17149_13_gram7_checked box17149_13_gram26_checked

private theorem box17149_13_gram31_run : box17149_13_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_13_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_13_gram5_right

private def box17149_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram5_right 0 0 4 5 (95661427252294) false).map Grid.toRows)
private def box17149_13_gram31_left : Option (Grid 12) := box17149_13_gram31_leftRows.map Grid.ofRows
private theorem box17149_13_gram31_left_eq : splitChild? row17149Orientation.signs box17149_13_gram5_right 0 0 4 5 (95661427252294) false = box17149_13_gram31_left := by decide +kernel

private def box17149_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram5_right 0 0 4 5 (95661427252294) true).map Grid.toRows)
private def box17149_13_gram31_right : Option (Grid 12) := box17149_13_gram31_rightRows.map Grid.ofRows
private theorem box17149_13_gram31_right_eq : splitChild? row17149Orientation.signs box17149_13_gram5_right 0 0 4 5 (95661427252294) true = box17149_13_gram31_right := by decide +kernel

private def box17149_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram31_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_13_gram32_run0 : Option (Grid 12) := box17149_13_gram32_run0Rows.map Grid.ofRows
private theorem box17149_13_gram32_run0_eq : (box17149_13_gram31_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_13_gram32_run0 := by decide +kernel

private theorem box17149_13_gram32_run : box17149_13_gram31_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_13_gram32_run0 :=
  box17149_13_gram32_run0_eq

private def box17149_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram32_run0 0 0 5 6 (146857327045578) false).map Grid.toRows)
private def box17149_13_gram32_left : Option (Grid 12) := box17149_13_gram32_leftRows.map Grid.ofRows
private theorem box17149_13_gram32_left_eq : splitChild? row17149Orientation.signs box17149_13_gram32_run0 0 0 5 6 (146857327045578) false = box17149_13_gram32_left := by decide +kernel

private def box17149_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram32_run0 0 0 5 6 (146857327045578) true).map Grid.toRows)
private def box17149_13_gram32_right : Option (Grid 12) := box17149_13_gram32_rightRows.map Grid.ofRows
private theorem box17149_13_gram32_right_eq : splitChild? row17149Orientation.signs box17149_13_gram32_run0 0 0 5 6 (146857327045578) true = box17149_13_gram32_right := by decide +kernel

private def box17149_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram32_left.bind (run row17149Orientation.signs 27 0x40319460431040727562403143104296403194604310407274a5706576a471a4a562402174a5a294a562329021405096a29594659265))).map Grid.toRows)
private def box17149_13_gram33_run0 : Option (Grid 12) := box17149_13_gram33_run0Rows.map Grid.ofRows
private theorem box17149_13_gram33_run0_eq : (box17149_13_gram32_left.bind (run row17149Orientation.signs 27 0x40319460431040727562403143104296403194604310407274a5706576a471a4a562402174a5a294a562329021405096a29594659265)) = box17149_13_gram33_run0 := by decide +kernel

private theorem box17149_13_gram33_run : box17149_13_gram32_left.bind (run row17149Orientation.signs 27 0x40319460431040727562403143104296403194604310407274a5706576a471a4a562402174a5a294a562329021405096a29594659265) = box17149_13_gram33_run0 :=
  box17149_13_gram33_run0_eq

private def box17149_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram33_run0 0 0 4 5 (84331571393966) false).map Grid.toRows)
private def box17149_13_gram33_left : Option (Grid 12) := box17149_13_gram33_leftRows.map Grid.ofRows
private theorem box17149_13_gram33_left_eq : splitChild? row17149Orientation.signs box17149_13_gram33_run0 0 0 4 5 (84331571393966) false = box17149_13_gram33_left := by decide +kernel

private def box17149_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_13_gram33_run0 0 0 4 5 (84331571393966) true).map Grid.toRows)
private def box17149_13_gram33_right : Option (Grid 12) := box17149_13_gram33_rightRows.map Grid.ofRows
private theorem box17149_13_gram33_right_eq : splitChild? row17149Orientation.signs box17149_13_gram33_run0 0 0 4 5 (84331571393966) true = box17149_13_gram33_right := by decide +kernel

private def box17149_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram33_left.bind (run row17149Orientation.signs 32 0x76a4764274204287429674a57562843282714031946021407130431082a776a47094a874327471549743407297425142403121404310429674a59465a5649743734240314310))).map Grid.toRows)
private def box17149_13_gram34_run0 : Option (Grid 12) := box17149_13_gram34_run0Rows.map Grid.ofRows
private theorem box17149_13_gram34_run0_eq : (box17149_13_gram33_left.bind (run row17149Orientation.signs 32 0x76a4764274204287429674a57562843282714031946021407130431082a776a47094a874327471549743407297425142403121404310429674a59465a5649743734240314310)) = box17149_13_gram34_run0 := by decide +kernel

private def box17149_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram34_run0.bind (run row17149Orientation.signs 3 0x76a476427420))).map Grid.toRows)
private def box17149_13_gram34_run32 : Option (Grid 12) := box17149_13_gram34_run32Rows.map Grid.ofRows
private theorem box17149_13_gram34_run32_eq : (box17149_13_gram34_run0.bind (run row17149Orientation.signs 3 0x76a476427420)) = box17149_13_gram34_run32 := by decide +kernel

private theorem box17149_13_gram34_run : box17149_13_gram33_left.bind (run row17149Orientation.signs 35 0x76a4764274204287429674a57562843282714031946021407130431082a776a47094a874327471549743407297425142403121404310429674a59465a5649743734240314310) = box17149_13_gram34_run32 :=
  run_from_eq row17149Orientation.signs 32 3 0x76a4764274204287429674a57562843282714031946021407130431082a776a47094a874327471549743407297425142403121404310429674a59465a5649743734240314310 box17149_13_gram34_run0_eq (box17149_13_gram34_run32_eq)

def box17149_13_gram34 : Tree 12 := .close 35 0x76a4764274204287429674a57562843282714031946021407130431082a776a47094a874327471549743407297425142403121404310429674a59465a5649743734240314310
private theorem box17149_13_gram34_checked : box17149_13_gram34.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box17149_13_gram34_run (by decide +kernel)

private def box17149_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram33_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_13_gram35_run0 : Option (Grid 12) := box17149_13_gram35_run0Rows.map Grid.ofRows
private theorem box17149_13_gram35_run0_eq : (box17149_13_gram33_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_13_gram35_run0 := by decide +kernel

private theorem box17149_13_gram35_run : box17149_13_gram33_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_13_gram35_run0 :=
  box17149_13_gram35_run0_eq

def box17149_13_gram35 : Tree 12 := .close 1 0x6054
private theorem box17149_13_gram35_checked : box17149_13_gram35.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram35_run (by decide +kernel)

def box17149_13_gram33 : Tree 12 := .split 27 0x40319460431040727562403143104296403194604310407274a5706576a471a4a562402174a5a294a562329021405096a29594659265 4 5 (84331571393966) box17149_13_gram34 box17149_13_gram35
private theorem box17149_13_gram33_checked : box17149_13_gram33.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box17149_13_gram33_run box17149_13_gram33_left_eq box17149_13_gram33_right_eq box17149_13_gram34_checked box17149_13_gram35_checked

private def box17149_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram32_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_13_gram36_run0 : Option (Grid 12) := box17149_13_gram36_run0Rows.map Grid.ofRows
private theorem box17149_13_gram36_run0_eq : (box17149_13_gram32_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_13_gram36_run0 := by decide +kernel

private theorem box17149_13_gram36_run : box17149_13_gram32_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_13_gram36_run0 :=
  box17149_13_gram36_run0_eq

def box17149_13_gram36 : Tree 12 := .close 1 0x6054
private theorem box17149_13_gram36_checked : box17149_13_gram36.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram36_run (by decide +kernel)

def box17149_13_gram32 : Tree 12 := .split 1 0xa564 5 6 (146857327045578) box17149_13_gram33 box17149_13_gram36
private theorem box17149_13_gram32_checked : box17149_13_gram32.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box17149_13_gram32_run box17149_13_gram32_left_eq box17149_13_gram32_right_eq box17149_13_gram33_checked box17149_13_gram36_checked

private def box17149_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_13_gram31_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_13_gram37_run0 : Option (Grid 12) := box17149_13_gram37_run0Rows.map Grid.ofRows
private theorem box17149_13_gram37_run0_eq : (box17149_13_gram31_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_13_gram37_run0 := by decide +kernel

private theorem box17149_13_gram37_run : box17149_13_gram31_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_13_gram37_run0 :=
  box17149_13_gram37_run0_eq

def box17149_13_gram37 : Tree 12 := .close 1 0x6054
private theorem box17149_13_gram37_checked : box17149_13_gram37.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box17149_13_gram37_run (by decide +kernel)

def box17149_13_gram31 : Tree 12 := .split 0 0x0 4 5 (95661427252294) box17149_13_gram32 box17149_13_gram37
private theorem box17149_13_gram31_checked : box17149_13_gram31.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_13_gram31_run box17149_13_gram31_left_eq box17149_13_gram31_right_eq box17149_13_gram32_checked box17149_13_gram37_checked

def box17149_13_gram5 : Tree 12 := .split 0 0x0 4 5 (73001715535639) box17149_13_gram6 box17149_13_gram31
theorem box17149_13_gram5_checked : box17149_13_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_13_gram5_run box17149_13_gram5_left_eq box17149_13_gram5_right_eq box17149_13_gram6_checked box17149_13_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
