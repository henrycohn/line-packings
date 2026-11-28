module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.Bounds

/-! # Gram checks for row 22007 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram16_left.bind (run row22007Orientation.signs 6 0x742065425432532143213210))).map Grid.toRows)
private def box22007_9_gram17_run0 : Option (Grid 12) := box22007_9_gram17_run0Rows.map Grid.ofRows
private theorem box22007_9_gram17_run0_eq : (box22007_9_gram16_left.bind (run row22007Orientation.signs 6 0x742065425432532143213210)) = box22007_9_gram17_run0 := by decide +kernel

private theorem box22007_9_gram17_run : box22007_9_gram16_left.bind (run row22007Orientation.signs 6 0x742065425432532143213210) = box22007_9_gram17_run0 :=
  box22007_9_gram17_run0_eq

private def box22007_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram17_run0 0 0 0 7 (188003920092686) false).map Grid.toRows)
private def box22007_9_gram17_left : Option (Grid 12) := box22007_9_gram17_leftRows.map Grid.ofRows
private theorem box22007_9_gram17_left_eq : splitChild? row22007Orientation.signs box22007_9_gram17_run0 0 0 0 7 (188003920092686) false = box22007_9_gram17_left := by decide +kernel

private def box22007_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram17_run0 0 0 0 7 (188003920092686) true).map Grid.toRows)
private def box22007_9_gram17_right : Option (Grid 12) := box22007_9_gram17_rightRows.map Grid.ofRows
private theorem box22007_9_gram17_right_eq : splitChild? row22007Orientation.signs box22007_9_gram17_run0 0 0 0 7 (188003920092686) true = box22007_9_gram17_right := by decide +kernel

private theorem box22007_9_gram18_run : box22007_9_gram17_left.bind (run row22007Orientation.signs 0 0x0) = box22007_9_gram17_left :=
  run_from_zero row22007Orientation.signs 0 box22007_9_gram17_left

private def box22007_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram17_left 0 0 1 2 (68257064537602) false).map Grid.toRows)
private def box22007_9_gram18_left : Option (Grid 12) := box22007_9_gram18_leftRows.map Grid.ofRows
private theorem box22007_9_gram18_left_eq : splitChild? row22007Orientation.signs box22007_9_gram17_left 0 0 1 2 (68257064537602) false = box22007_9_gram18_left := by decide +kernel

private def box22007_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram17_left 0 0 1 2 (68257064537602) true).map Grid.toRows)
private def box22007_9_gram18_right : Option (Grid 12) := box22007_9_gram18_rightRows.map Grid.ofRows
private theorem box22007_9_gram18_right_eq : splitChild? row22007Orientation.signs box22007_9_gram17_left 0 0 1 2 (68257064537602) true = box22007_9_gram18_right := by decide +kernel

private def box22007_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram18_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_9_gram19_run0 : Option (Grid 12) := box22007_9_gram19_run0Rows.map Grid.ofRows
private theorem box22007_9_gram19_run0_eq : (box22007_9_gram18_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_9_gram19_run0 := by decide +kernel

private theorem box22007_9_gram19_run : box22007_9_gram18_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_9_gram19_run0 :=
  box22007_9_gram19_run0_eq

def box22007_9_gram19 : Tree 12 := .close 2 0x31203251
private theorem box22007_9_gram19_checked : box22007_9_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram19_run (by decide +kernel)

private def box22007_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram18_right.bind (run row22007Orientation.signs 6 0x863282715021632071203210))).map Grid.toRows)
private def box22007_9_gram20_run0 : Option (Grid 12) := box22007_9_gram20_run0Rows.map Grid.ofRows
private theorem box22007_9_gram20_run0_eq : (box22007_9_gram18_right.bind (run row22007Orientation.signs 6 0x863282715021632071203210)) = box22007_9_gram20_run0 := by decide +kernel

private theorem box22007_9_gram20_run : box22007_9_gram18_right.bind (run row22007Orientation.signs 6 0x863282715021632071203210) = box22007_9_gram20_run0 :=
  box22007_9_gram20_run0_eq

private def box22007_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram20_run0 0 0 0 7 (178264759035109) false).map Grid.toRows)
private def box22007_9_gram20_left : Option (Grid 12) := box22007_9_gram20_leftRows.map Grid.ofRows
private theorem box22007_9_gram20_left_eq : splitChild? row22007Orientation.signs box22007_9_gram20_run0 0 0 0 7 (178264759035109) false = box22007_9_gram20_left := by decide +kernel

private def box22007_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram20_run0 0 0 0 7 (178264759035109) true).map Grid.toRows)
private def box22007_9_gram20_right : Option (Grid 12) := box22007_9_gram20_rightRows.map Grid.ofRows
private theorem box22007_9_gram20_right_eq : splitChild? row22007Orientation.signs box22007_9_gram20_run0 0 0 0 7 (178264759035109) true = box22007_9_gram20_right := by decide +kernel

private def box22007_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram20_left.bind (run row22007Orientation.signs 32 0x4276a674a76490434051542143219460746042769043405154219460746042769043405154214321946074604276904340515421946074604276405154217460652061726072))).map Grid.toRows)
private def box22007_9_gram21_run0 : Option (Grid 12) := box22007_9_gram21_run0Rows.map Grid.ofRows
private theorem box22007_9_gram21_run0_eq : (box22007_9_gram20_left.bind (run row22007Orientation.signs 32 0x4276a674a76490434051542143219460746042769043405154219460746042769043405154214321946074604276904340515421946074604276405154217460652061726072)) = box22007_9_gram21_run0 := by decide +kernel

private def box22007_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram21_run0.bind (run row22007Orientation.signs 3 0x4276a674a764))).map Grid.toRows)
private def box22007_9_gram21_run32 : Option (Grid 12) := box22007_9_gram21_run32Rows.map Grid.ofRows
private theorem box22007_9_gram21_run32_eq : (box22007_9_gram21_run0.bind (run row22007Orientation.signs 3 0x4276a674a764)) = box22007_9_gram21_run32 := by decide +kernel

private theorem box22007_9_gram21_run : box22007_9_gram20_left.bind (run row22007Orientation.signs 35 0x4276a674a76490434051542143219460746042769043405154219460746042769043405154214321946074604276904340515421946074604276405154217460652061726072) = box22007_9_gram21_run32 :=
  run_from_eq row22007Orientation.signs 32 3 0x4276a674a76490434051542143219460746042769043405154219460746042769043405154214321946074604276904340515421946074604276405154217460652061726072 box22007_9_gram21_run0_eq (box22007_9_gram21_run32_eq)

private def box22007_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram21_run32 0 0 1 2 (75882818832029) false).map Grid.toRows)
private def box22007_9_gram21_left : Option (Grid 12) := box22007_9_gram21_leftRows.map Grid.ofRows
private theorem box22007_9_gram21_left_eq : splitChild? row22007Orientation.signs box22007_9_gram21_run32 0 0 1 2 (75882818832029) false = box22007_9_gram21_left := by decide +kernel

private def box22007_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram21_run32 0 0 1 2 (75882818832029) true).map Grid.toRows)
private def box22007_9_gram21_right : Option (Grid 12) := box22007_9_gram21_rightRows.map Grid.ofRows
private theorem box22007_9_gram21_right_eq : splitChild? row22007Orientation.signs box22007_9_gram21_run32 0 0 1 2 (75882818832029) true = box22007_9_gram21_right := by decide +kernel

private def box22007_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram21_left.bind (run row22007Orientation.signs 32 0x908698b586b5b865b8a4849385328432987182714321b4a0b690b490976095609460a0b9a0864276a9b58675b065a06591439043b05281328271956094607460a940a64075206520a586a086b6958675b265a684a064954390438532753284328132803286718271405165415421732153214321502195609460712061203210))).map Grid.toRows)
private def box22007_9_gram22_run0 : Option (Grid 12) := box22007_9_gram22_run0Rows.map Grid.ofRows
private theorem box22007_9_gram22_run0_eq : (box22007_9_gram21_left.bind (run row22007Orientation.signs 32 0x908698b586b5b865b8a4849385328432987182714321b4a0b690b490976095609460a0b9a0864276a9b58675b065a06591439043b05281328271956094607460a940a64075206520a586a086b6958675b265a684a064954390438532753284328132803286718271405165415421732153214321502195609460712061203210)) = box22007_9_gram22_run0 := by decide +kernel

private def box22007_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram22_run0.bind (run row22007Orientation.signs 32 0x908698b586b5b865b8a4849385328432987182714321b4a0b690b490976095609460a0b9a0864276a9b58675b065a06591439043b05281328271956094607460))).map Grid.toRows)
private def box22007_9_gram22_run32 : Option (Grid 12) := box22007_9_gram22_run32Rows.map Grid.ofRows
private theorem box22007_9_gram22_run32_eq : (box22007_9_gram22_run0.bind (run row22007Orientation.signs 32 0x908698b586b5b865b8a4849385328432987182714321b4a0b690b490976095609460a0b9a0864276a9b58675b065a06591439043b05281328271956094607460)) = box22007_9_gram22_run32 := by decide +kernel

private theorem box22007_9_gram22_run : box22007_9_gram21_left.bind (run row22007Orientation.signs 64 0x908698b586b5b865b8a4849385328432987182714321b4a0b690b490976095609460a0b9a0864276a9b58675b065a06591439043b05281328271956094607460a940a64075206520a586a086b6958675b265a684a064954390438532753284328132803286718271405165415421732153214321502195609460712061203210) = box22007_9_gram22_run32 :=
  run_from_eq row22007Orientation.signs 32 32 0x908698b586b5b865b8a4849385328432987182714321b4a0b690b490976095609460a0b9a0864276a9b58675b065a06591439043b05281328271956094607460a940a64075206520a586a086b6958675b265a684a064954390438532753284328132803286718271405165415421732153214321502195609460712061203210 box22007_9_gram22_run0_eq (box22007_9_gram22_run32_eq)

def box22007_9_gram22 : Tree 12 := .close 64 0x908698b586b5b865b8a4849385328432987182714321b4a0b690b490976095609460a0b9a0864276a9b58675b065a06591439043b05281328271956094607460a940a64075206520a586a086b6958675b265a684a064954390438532753284328132803286718271405165415421732153214321502195609460712061203210
private theorem box22007_9_gram22_checked : box22007_9_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram22_run (by decide +kernel)

private def box22007_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram21_right.bind (run row22007Orientation.signs 32 0xa9b59560a94095baa5b9a586a086a9b5a0659543904385328671827140515421432195609460a940a640a586a0864276a06590438532813286718271405154214321946074604260a6406520a586a086a684a06485328432813280328671827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_9_gram23_run0 : Option (Grid 12) := box22007_9_gram23_run0Rows.map Grid.ofRows
private theorem box22007_9_gram23_run0_eq : (box22007_9_gram21_right.bind (run row22007Orientation.signs 32 0xa9b59560a94095baa5b9a586a086a9b5a0659543904385328671827140515421432195609460a940a640a586a0864276a06590438532813286718271405154214321946074604260a6406520a586a086a684a06485328432813280328671827140515421532143215021712061203210)) = box22007_9_gram23_run0 := by decide +kernel

private def box22007_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram23_run0.bind (run row22007Orientation.signs 24 0xa9b59560a94095baa5b9a586a086a9b5a0659543904385328671827140515421432195609460a940a640a586a0864276))).map Grid.toRows)
private def box22007_9_gram23_run32 : Option (Grid 12) := box22007_9_gram23_run32Rows.map Grid.ofRows
private theorem box22007_9_gram23_run32_eq : (box22007_9_gram23_run0.bind (run row22007Orientation.signs 24 0xa9b59560a94095baa5b9a586a086a9b5a0659543904385328671827140515421432195609460a940a640a586a0864276)) = box22007_9_gram23_run32 := by decide +kernel

private theorem box22007_9_gram23_run : box22007_9_gram21_right.bind (run row22007Orientation.signs 56 0xa9b59560a94095baa5b9a586a086a9b5a0659543904385328671827140515421432195609460a940a640a586a0864276a06590438532813286718271405154214321946074604260a6406520a586a086a684a06485328432813280328671827140515421532143215021712061203210) = box22007_9_gram23_run32 :=
  run_from_eq row22007Orientation.signs 32 24 0xa9b59560a94095baa5b9a586a086a9b5a0659543904385328671827140515421432195609460a940a640a586a0864276a06590438532813286718271405154214321946074604260a6406520a586a086a684a06485328432813280328671827140515421532143215021712061203210 box22007_9_gram23_run0_eq (box22007_9_gram23_run32_eq)

def box22007_9_gram23 : Tree 12 := .close 56 0xa9b59560a94095baa5b9a586a086a9b5a0659543904385328671827140515421432195609460a940a640a586a0864276a06590438532813286718271405154214321946074604260a6406520a586a086a684a06485328432813280328671827140515421532143215021712061203210
private theorem box22007_9_gram23_checked : box22007_9_gram23.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box22007_9_gram23_run (by decide +kernel)

def box22007_9_gram21 : Tree 12 := .split 35 0x4276a674a76490434051542143219460746042769043405154219460746042769043405154214321946074604276904340515421946074604276405154217460652061726072 1 2 (75882818832029) box22007_9_gram22 box22007_9_gram23
private theorem box22007_9_gram21_checked : box22007_9_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box22007_9_gram21_run box22007_9_gram21_left_eq box22007_9_gram21_right_eq box22007_9_gram22_checked box22007_9_gram23_checked

private def box22007_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram20_right.bind (run row22007Orientation.signs 32 0x4276a684904384328132867182719460746090438132827140515421432194604276904381328271946074609043813282714051542143219460813282714276b0659043813282719460746065206120607281328271405154217120))).map Grid.toRows)
private def box22007_9_gram24_run0 : Option (Grid 12) := box22007_9_gram24_run0Rows.map Grid.ofRows
private theorem box22007_9_gram24_run0_eq : (box22007_9_gram20_right.bind (run row22007Orientation.signs 32 0x4276a684904384328132867182719460746090438132827140515421432194604276904381328271946074609043813282714051542143219460813282714276b0659043813282719460746065206120607281328271405154217120)) = box22007_9_gram24_run0 := by decide +kernel

private def box22007_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram24_run0.bind (run row22007Orientation.signs 14 0x4276a684904384328132867182719460746090438132827140515421))).map Grid.toRows)
private def box22007_9_gram24_run32 : Option (Grid 12) := box22007_9_gram24_run32Rows.map Grid.ofRows
private theorem box22007_9_gram24_run32_eq : (box22007_9_gram24_run0.bind (run row22007Orientation.signs 14 0x4276a684904384328132867182719460746090438132827140515421)) = box22007_9_gram24_run32 := by decide +kernel

private theorem box22007_9_gram24_run : box22007_9_gram20_right.bind (run row22007Orientation.signs 46 0x4276a684904384328132867182719460746090438132827140515421432194604276904381328271946074609043813282714051542143219460813282714276b0659043813282719460746065206120607281328271405154217120) = box22007_9_gram24_run32 :=
  run_from_eq row22007Orientation.signs 32 14 0x4276a684904384328132867182719460746090438132827140515421432194604276904381328271946074609043813282714051542143219460813282714276b0659043813282719460746065206120607281328271405154217120 box22007_9_gram24_run0_eq (box22007_9_gram24_run32_eq)

private def box22007_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram24_run32 0 0 1 2 (75882818832029) false).map Grid.toRows)
private def box22007_9_gram24_left : Option (Grid 12) := box22007_9_gram24_leftRows.map Grid.ofRows
private theorem box22007_9_gram24_left_eq : splitChild? row22007Orientation.signs box22007_9_gram24_run32 0 0 1 2 (75882818832029) false = box22007_9_gram24_left := by decide +kernel

private def box22007_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram24_run32 0 0 1 2 (75882818832029) true).map Grid.toRows)
private def box22007_9_gram24_right : Option (Grid 12) := box22007_9_gram24_rightRows.map Grid.ofRows
private theorem box22007_9_gram24_right_eq : splitChild? row22007Orientation.signs box22007_9_gram24_run32 0 0 1 2 (75882818832029) true = box22007_9_gram24_right := by decide +kernel

private def box22007_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram24_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b58532867182719560a940a640a586a086a06590438532813280328671827180219460a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_9_gram25_run0 : Option (Grid 12) := box22007_9_gram25_run0Rows.map Grid.ofRows
private theorem box22007_9_gram25_run0_eq : (box22007_9_gram24_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b58532867182719560a940a640a586a086a06590438532813280328671827180219460a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210)) = box22007_9_gram25_run0 := by decide +kernel

private def box22007_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram25_run0.bind (run row22007Orientation.signs 11 0xa5b9a586a9b58532867182719560a940a640a586a086))).map Grid.toRows)
private def box22007_9_gram25_run32 : Option (Grid 12) := box22007_9_gram25_run32Rows.map Grid.ofRows
private theorem box22007_9_gram25_run32_eq : (box22007_9_gram25_run0.bind (run row22007Orientation.signs 11 0xa5b9a586a9b58532867182719560a940a640a586a086)) = box22007_9_gram25_run32 := by decide +kernel

private theorem box22007_9_gram25_run : box22007_9_gram24_left.bind (run row22007Orientation.signs 43 0xa5b9a586a9b58532867182719560a940a640a586a086a06590438532813280328671827180219460a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210) = box22007_9_gram25_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0xa5b9a586a9b58532867182719560a940a640a586a086a06590438532813280328671827180219460a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210 box22007_9_gram25_run0_eq (box22007_9_gram25_run32_eq)

def box22007_9_gram25 : Tree 12 := .close 43 0xa5b9a586a9b58532867182719560a940a640a586a086a06590438532813280328671827180219460a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210
private theorem box22007_9_gram25_checked : box22007_9_gram25.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram25_run (by decide +kernel)

private def box22007_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram24_right.bind (run row22007Orientation.signs 32 0xba85b865b8a485a454a3a382a3528532843286718271a251b4a0b6906590b490946095baa5b9a0b9b0a9a586a286a186a086a9b5a2b5b065a065a154904385328132803286718271405154214321b69095609460a940a640a586a0864276b695a0659043b052853281328032867182718021956094607460a6406520a586a086b265a684a0649043617285328432813280328671827140515421532143215021b6909460712061203210))).map Grid.toRows)
private def box22007_9_gram26_run0 : Option (Grid 12) := box22007_9_gram26_run0Rows.map Grid.ofRows
private theorem box22007_9_gram26_run0_eq : (box22007_9_gram24_right.bind (run row22007Orientation.signs 32 0xba85b865b8a485a454a3a382a3528532843286718271a251b4a0b6906590b490946095baa5b9a0b9b0a9a586a286a186a086a9b5a2b5b065a065a154904385328132803286718271405154214321b69095609460a940a640a586a0864276b695a0659043b052853281328032867182718021956094607460a6406520a586a086b265a684a0649043617285328432813280328671827140515421532143215021b6909460712061203210)) = box22007_9_gram26_run0 := by decide +kernel

private def box22007_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram26_run0.bind (run row22007Orientation.signs 32 0xba85b865b8a485a454a3a382a3528532843286718271a251b4a0b6906590b490946095baa5b9a0b9b0a9a586a286a186a086a9b5a2b5b065a065a154904385328132803286718271405154214321b69095609460a940a640a586a0864276b695a0659043b05285328132))).map Grid.toRows)
private def box22007_9_gram26_run32 : Option (Grid 12) := box22007_9_gram26_run32Rows.map Grid.ofRows
private theorem box22007_9_gram26_run32_eq : (box22007_9_gram26_run0.bind (run row22007Orientation.signs 32 0xba85b865b8a485a454a3a382a3528532843286718271a251b4a0b6906590b490946095baa5b9a0b9b0a9a586a286a186a086a9b5a2b5b065a065a154904385328132803286718271405154214321b69095609460a940a640a586a0864276b695a0659043b05285328132)) = box22007_9_gram26_run32 := by decide +kernel

private def box22007_9_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram26_run32.bind (run row22007Orientation.signs 21 0xba85b865b8a485a454a3a382a3528532843286718271a251b4a0b6906590b490946095baa5b9a0b9b0a9))).map Grid.toRows)
private def box22007_9_gram26_run64 : Option (Grid 12) := box22007_9_gram26_run64Rows.map Grid.ofRows
private theorem box22007_9_gram26_run64_eq : (box22007_9_gram26_run32.bind (run row22007Orientation.signs 21 0xba85b865b8a485a454a3a382a3528532843286718271a251b4a0b6906590b490946095baa5b9a0b9b0a9)) = box22007_9_gram26_run64 := by decide +kernel

private theorem box22007_9_gram26_run : box22007_9_gram24_right.bind (run row22007Orientation.signs 85 0xba85b865b8a485a454a3a382a3528532843286718271a251b4a0b6906590b490946095baa5b9a0b9b0a9a586a286a186a086a9b5a2b5b065a065a154904385328132803286718271405154214321b69095609460a940a640a586a0864276b695a0659043b052853281328032867182718021956094607460a6406520a586a086b265a684a0649043617285328432813280328671827140515421532143215021b6909460712061203210) = box22007_9_gram26_run64 :=
  run_from_eq row22007Orientation.signs 32 53 0xba85b865b8a485a454a3a382a3528532843286718271a251b4a0b6906590b490946095baa5b9a0b9b0a9a586a286a186a086a9b5a2b5b065a065a154904385328132803286718271405154214321b69095609460a940a640a586a0864276b695a0659043b052853281328032867182718021956094607460a6406520a586a086b265a684a0649043617285328432813280328671827140515421532143215021b6909460712061203210 box22007_9_gram26_run0_eq (run_from_eq row22007Orientation.signs 32 21 0xba85b865b8a485a454a3a382a3528532843286718271a251b4a0b6906590b490946095baa5b9a0b9b0a9a586a286a186a086a9b5a2b5b065a065a154904385328132803286718271405154214321b69095609460a940a640a586a0864276b695a0659043b05285328132 box22007_9_gram26_run32_eq (box22007_9_gram26_run64_eq))

def box22007_9_gram26 : Tree 12 := .close 85 0xba85b865b8a485a454a3a382a3528532843286718271a251b4a0b6906590b490946095baa5b9a0b9b0a9a586a286a186a086a9b5a2b5b065a065a154904385328132803286718271405154214321b69095609460a940a640a586a0864276b695a0659043b052853281328032867182718021956094607460a6406520a586a086b265a684a0649043617285328432813280328671827140515421532143215021b6909460712061203210
private theorem box22007_9_gram26_checked : box22007_9_gram26.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box22007_9_gram26_run (by decide +kernel)

def box22007_9_gram24 : Tree 12 := .split 46 0x4276a684904384328132867182719460746090438132827140515421432194604276904381328271946074609043813282714051542143219460813282714276b0659043813282719460746065206120607281328271405154217120 1 2 (75882818832029) box22007_9_gram25 box22007_9_gram26
private theorem box22007_9_gram24_checked : box22007_9_gram24.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram24_run box22007_9_gram24_left_eq box22007_9_gram24_right_eq box22007_9_gram25_checked box22007_9_gram26_checked

def box22007_9_gram20 : Tree 12 := .split 6 0x863282715021632071203210 0 7 (178264759035109) box22007_9_gram21 box22007_9_gram24
private theorem box22007_9_gram20_checked : box22007_9_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram20_run box22007_9_gram20_left_eq box22007_9_gram20_right_eq box22007_9_gram21_checked box22007_9_gram24_checked

def box22007_9_gram18 : Tree 12 := .split 0 0x0 1 2 (68257064537602) box22007_9_gram19 box22007_9_gram20
private theorem box22007_9_gram18_checked : box22007_9_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box22007_9_gram18_run box22007_9_gram18_left_eq box22007_9_gram18_right_eq box22007_9_gram19_checked box22007_9_gram20_checked

private def box22007_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram17_right.bind (run row22007Orientation.signs 4 0x6072863282717120))).map Grid.toRows)
private def box22007_9_gram27_run0 : Option (Grid 12) := box22007_9_gram27_run0Rows.map Grid.ofRows
private theorem box22007_9_gram27_run0_eq : (box22007_9_gram17_right.bind (run row22007Orientation.signs 4 0x6072863282717120)) = box22007_9_gram27_run0 := by decide +kernel

private theorem box22007_9_gram27_run : box22007_9_gram17_right.bind (run row22007Orientation.signs 4 0x6072863282717120) = box22007_9_gram27_run0 :=
  box22007_9_gram27_run0_eq

private def box22007_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram27_run0 0 0 1 2 (68257064537602) false).map Grid.toRows)
private def box22007_9_gram27_left : Option (Grid 12) := box22007_9_gram27_leftRows.map Grid.ofRows
private theorem box22007_9_gram27_left_eq : splitChild? row22007Orientation.signs box22007_9_gram27_run0 0 0 1 2 (68257064537602) false = box22007_9_gram27_left := by decide +kernel

private def box22007_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram27_run0 0 0 1 2 (68257064537602) true).map Grid.toRows)
private def box22007_9_gram27_right : Option (Grid 12) := box22007_9_gram27_rightRows.map Grid.ofRows
private theorem box22007_9_gram27_right_eq : splitChild? row22007Orientation.signs box22007_9_gram27_run0 0 0 1 2 (68257064537602) true = box22007_9_gram27_right := by decide +kernel

private def box22007_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram27_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_9_gram28_run0 : Option (Grid 12) := box22007_9_gram28_run0Rows.map Grid.ofRows
private theorem box22007_9_gram28_run0_eq : (box22007_9_gram27_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_9_gram28_run0 := by decide +kernel

private theorem box22007_9_gram28_run : box22007_9_gram27_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_9_gram28_run0 :=
  box22007_9_gram28_run0_eq

def box22007_9_gram28 : Tree 12 := .close 2 0x31203251
private theorem box22007_9_gram28_checked : box22007_9_gram28.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram28_run (by decide +kernel)

private def box22007_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram27_right.bind (run row22007Orientation.signs 13 0x8675853282716520753281328271542173215321502171203210))).map Grid.toRows)
private def box22007_9_gram29_run0 : Option (Grid 12) := box22007_9_gram29_run0Rows.map Grid.ofRows
private theorem box22007_9_gram29_run0_eq : (box22007_9_gram27_right.bind (run row22007Orientation.signs 13 0x8675853282716520753281328271542173215321502171203210)) = box22007_9_gram29_run0 := by decide +kernel

private theorem box22007_9_gram29_run : box22007_9_gram27_right.bind (run row22007Orientation.signs 13 0x8675853282716520753281328271542173215321502171203210) = box22007_9_gram29_run0 :=
  box22007_9_gram29_run0_eq

private def box22007_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram29_run0 0 0 0 7 (197743081150263) false).map Grid.toRows)
private def box22007_9_gram29_left : Option (Grid 12) := box22007_9_gram29_leftRows.map Grid.ofRows
private theorem box22007_9_gram29_left_eq : splitChild? row22007Orientation.signs box22007_9_gram29_run0 0 0 0 7 (197743081150263) false = box22007_9_gram29_left := by decide +kernel

private def box22007_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram29_run0 0 0 0 7 (197743081150263) true).map Grid.toRows)
private def box22007_9_gram29_right : Option (Grid 12) := box22007_9_gram29_rightRows.map Grid.ofRows
private theorem box22007_9_gram29_right_eq : splitChild? row22007Orientation.signs box22007_9_gram29_run0 0 0 0 7 (197743081150263) true = box22007_9_gram29_right := by decide +kernel

private def box22007_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram29_left.bind (run row22007Orientation.signs 32 0xb0659043b6909460b065a06490438271b6909460b065a6849043813286718271b6909460b0659043813282714321946042769043813282719460746090438132827140514321946054764276904384328132827194607460904381328271405143215476427694607460652061206072813240517120))).map Grid.toRows)
private def box22007_9_gram30_run0 : Option (Grid 12) := box22007_9_gram30_run0Rows.map Grid.ofRows
private theorem box22007_9_gram30_run0_eq : (box22007_9_gram29_left.bind (run row22007Orientation.signs 32 0xb0659043b6909460b065a06490438271b6909460b065a6849043813286718271b6909460b0659043813282714321946042769043813282719460746090438132827140514321946054764276904384328132827194607460904381328271405143215476427694607460652061206072813240517120)) = box22007_9_gram30_run0 := by decide +kernel

private def box22007_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram30_run0.bind (run row22007Orientation.signs 27 0xb0659043b6909460b065a06490438271b6909460b065a6849043813286718271b6909460b06590438132827143219460427690438132))).map Grid.toRows)
private def box22007_9_gram30_run32 : Option (Grid 12) := box22007_9_gram30_run32Rows.map Grid.ofRows
private theorem box22007_9_gram30_run32_eq : (box22007_9_gram30_run0.bind (run row22007Orientation.signs 27 0xb0659043b6909460b065a06490438271b6909460b065a6849043813286718271b6909460b06590438132827143219460427690438132)) = box22007_9_gram30_run32 := by decide +kernel

private theorem box22007_9_gram30_run : box22007_9_gram29_left.bind (run row22007Orientation.signs 59 0xb0659043b6909460b065a06490438271b6909460b065a6849043813286718271b6909460b0659043813282714321946042769043813282719460746090438132827140514321946054764276904384328132827194607460904381328271405143215476427694607460652061206072813240517120) = box22007_9_gram30_run32 :=
  run_from_eq row22007Orientation.signs 32 27 0xb0659043b6909460b065a06490438271b6909460b065a6849043813286718271b6909460b0659043813282714321946042769043813282719460746090438132827140514321946054764276904384328132827194607460904381328271405143215476427694607460652061206072813240517120 box22007_9_gram30_run0_eq (box22007_9_gram30_run32_eq)

private def box22007_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram30_run32 0 0 1 2 (75882818832029) false).map Grid.toRows)
private def box22007_9_gram30_left : Option (Grid 12) := box22007_9_gram30_leftRows.map Grid.ofRows
private theorem box22007_9_gram30_left_eq : splitChild? row22007Orientation.signs box22007_9_gram30_run32 0 0 1 2 (75882818832029) false = box22007_9_gram30_left := by decide +kernel

private def box22007_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram30_run32 0 0 1 2 (75882818832029) true).map Grid.toRows)
private def box22007_9_gram30_right : Option (Grid 12) := box22007_9_gram30_rightRows.map Grid.ofRows
private theorem box22007_9_gram30_right_eq : splitChild? row22007Orientation.signs box22007_9_gram30_run32 0 0 1 2 (75882818832029) true = box22007_9_gram30_right := by decide +kernel

private def box22007_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram30_left.bind (run row22007Orientation.signs 32 0xba85b865b8a485a454a3a3828532843286718271b4a0b690b4909460a5b9b0a9a586a286a086a9b5a2b5b265b065a065904361828532813286718271405143218021b69095609460a940a640a586a08654764276b065a0659043b652b05285328132867182718021b69094607460a64075206520a586a0868675b265b065a68490436572617285327532843281328032867182714051542173215321432180215021b6909460712061203210))).map Grid.toRows)
private def box22007_9_gram31_run0 : Option (Grid 12) := box22007_9_gram31_run0Rows.map Grid.ofRows
private theorem box22007_9_gram31_run0_eq : (box22007_9_gram30_left.bind (run row22007Orientation.signs 32 0xba85b865b8a485a454a3a3828532843286718271b4a0b690b4909460a5b9b0a9a586a286a086a9b5a2b5b265b065a065904361828532813286718271405143218021b69095609460a940a640a586a08654764276b065a0659043b652b05285328132867182718021b69094607460a64075206520a586a0868675b265b065a68490436572617285327532843281328032867182714051542173215321432180215021b6909460712061203210)) = box22007_9_gram31_run0 := by decide +kernel

private def box22007_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram31_run0.bind (run row22007Orientation.signs 32 0xba85b865b8a485a454a3a3828532843286718271b4a0b690b4909460a5b9b0a9a586a286a086a9b5a2b5b265b065a065904361828532813286718271405143218021b69095609460a940a640a586a08654764276b065a0659043b652b05285328132867182718021b6909460))).map Grid.toRows)
private def box22007_9_gram31_run32 : Option (Grid 12) := box22007_9_gram31_run32Rows.map Grid.ofRows
private theorem box22007_9_gram31_run32_eq : (box22007_9_gram31_run0.bind (run row22007Orientation.signs 32 0xba85b865b8a485a454a3a3828532843286718271b4a0b690b4909460a5b9b0a9a586a286a086a9b5a2b5b265b065a065904361828532813286718271405143218021b69095609460a940a640a586a08654764276b065a0659043b652b05285328132867182718021b6909460)) = box22007_9_gram31_run32 := by decide +kernel

private def box22007_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram31_run32.bind (run row22007Orientation.signs 22 0xba85b865b8a485a454a3a3828532843286718271b4a0b690b4909460a5b9b0a9a586a286a086a9b5a2b5b265))).map Grid.toRows)
private def box22007_9_gram31_run64 : Option (Grid 12) := box22007_9_gram31_run64Rows.map Grid.ofRows
private theorem box22007_9_gram31_run64_eq : (box22007_9_gram31_run32.bind (run row22007Orientation.signs 22 0xba85b865b8a485a454a3a3828532843286718271b4a0b690b4909460a5b9b0a9a586a286a086a9b5a2b5b265)) = box22007_9_gram31_run64 := by decide +kernel

private theorem box22007_9_gram31_run : box22007_9_gram30_left.bind (run row22007Orientation.signs 86 0xba85b865b8a485a454a3a3828532843286718271b4a0b690b4909460a5b9b0a9a586a286a086a9b5a2b5b265b065a065904361828532813286718271405143218021b69095609460a940a640a586a08654764276b065a0659043b652b05285328132867182718021b69094607460a64075206520a586a0868675b265b065a68490436572617285327532843281328032867182714051542173215321432180215021b6909460712061203210) = box22007_9_gram31_run64 :=
  run_from_eq row22007Orientation.signs 32 54 0xba85b865b8a485a454a3a3828532843286718271b4a0b690b4909460a5b9b0a9a586a286a086a9b5a2b5b265b065a065904361828532813286718271405143218021b69095609460a940a640a586a08654764276b065a0659043b652b05285328132867182718021b69094607460a64075206520a586a0868675b265b065a68490436572617285327532843281328032867182714051542173215321432180215021b6909460712061203210 box22007_9_gram31_run0_eq (run_from_eq row22007Orientation.signs 32 22 0xba85b865b8a485a454a3a3828532843286718271b4a0b690b4909460a5b9b0a9a586a286a086a9b5a2b5b265b065a065904361828532813286718271405143218021b69095609460a940a640a586a08654764276b065a0659043b652b05285328132867182718021b6909460 box22007_9_gram31_run32_eq (box22007_9_gram31_run64_eq))

def box22007_9_gram31 : Tree 12 := .close 86 0xba85b865b8a485a454a3a3828532843286718271b4a0b690b4909460a5b9b0a9a586a286a086a9b5a2b5b265b065a065904361828532813286718271405143218021b69095609460a940a640a586a08654764276b065a0659043b652b05285328132867182718021b69094607460a64075206520a586a0868675b265b065a68490436572617285327532843281328032867182714051542173215321432180215021b6909460712061203210
private theorem box22007_9_gram31_checked : box22007_9_gram31.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram31_run (by decide +kernel)

private def box22007_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram30_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b59560a940a64095baa5b9a586a086a9b5a0659043432195609460a940a640a586a0864276a0659043853280328671827194607460a6406520a586a086a684904361728432813280328671827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_9_gram32_run0 : Option (Grid 12) := box22007_9_gram32_run0Rows.map Grid.ofRows
private theorem box22007_9_gram32_run0_eq : (box22007_9_gram30_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b59560a940a64095baa5b9a586a086a9b5a0659043432195609460a940a640a586a0864276a0659043853280328671827194607460a6406520a586a086a684904361728432813280328671827140515421532143215021712061203210)) = box22007_9_gram32_run0 := by decide +kernel

private def box22007_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram32_run0.bind (run row22007Orientation.signs 17 0xa5b9a586a9b59560a940a64095baa5b9a586a086a9b5a0659043432195609460a940))).map Grid.toRows)
private def box22007_9_gram32_run32 : Option (Grid 12) := box22007_9_gram32_run32Rows.map Grid.ofRows
private theorem box22007_9_gram32_run32_eq : (box22007_9_gram32_run0.bind (run row22007Orientation.signs 17 0xa5b9a586a9b59560a940a64095baa5b9a586a086a9b5a0659043432195609460a940)) = box22007_9_gram32_run32 := by decide +kernel

private theorem box22007_9_gram32_run : box22007_9_gram30_right.bind (run row22007Orientation.signs 49 0xa5b9a586a9b59560a940a64095baa5b9a586a086a9b5a0659043432195609460a940a640a586a0864276a0659043853280328671827194607460a6406520a586a086a684904361728432813280328671827140515421532143215021712061203210) = box22007_9_gram32_run32 :=
  run_from_eq row22007Orientation.signs 32 17 0xa5b9a586a9b59560a940a64095baa5b9a586a086a9b5a0659043432195609460a940a640a586a0864276a0659043853280328671827194607460a6406520a586a086a684904361728432813280328671827140515421532143215021712061203210 box22007_9_gram32_run0_eq (box22007_9_gram32_run32_eq)

def box22007_9_gram32 : Tree 12 := .close 49 0xa5b9a586a9b59560a940a64095baa5b9a586a086a9b5a0659043432195609460a940a640a586a0864276a0659043853280328671827194607460a6406520a586a086a684904361728432813280328671827140515421532143215021712061203210
private theorem box22007_9_gram32_checked : box22007_9_gram32.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box22007_9_gram32_run (by decide +kernel)

def box22007_9_gram30 : Tree 12 := .split 59 0xb0659043b6909460b065a06490438271b6909460b065a6849043813286718271b6909460b0659043813282714321946042769043813282719460746090438132827140514321946054764276904384328132827194607460904381328271405143215476427694607460652061206072813240517120 1 2 (75882818832029) box22007_9_gram31 box22007_9_gram32
private theorem box22007_9_gram30_checked : box22007_9_gram30.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box22007_9_gram30_run box22007_9_gram30_left_eq box22007_9_gram30_right_eq box22007_9_gram31_checked box22007_9_gram32_checked

private def box22007_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram29_right.bind (run row22007Orientation.signs 32 0x9043a5865476427694607460b065a684a0649043843281328271405154214321b69054764276b065a68494607460853284328132827140514321652054768675607281328271745175207120))).map Grid.toRows)
private def box22007_9_gram33_run0 : Option (Grid 12) := box22007_9_gram33_run0Rows.map Grid.ofRows
private theorem box22007_9_gram33_run0_eq : (box22007_9_gram29_right.bind (run row22007Orientation.signs 32 0x9043a5865476427694607460b065a684a0649043843281328271405154214321b69054764276b065a68494607460853284328132827140514321652054768675607281328271745175207120)) = box22007_9_gram33_run0 := by decide +kernel

private def box22007_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram33_run0.bind (run row22007Orientation.signs 6 0x9043a5865476427694607460))).map Grid.toRows)
private def box22007_9_gram33_run32 : Option (Grid 12) := box22007_9_gram33_run32Rows.map Grid.ofRows
private theorem box22007_9_gram33_run32_eq : (box22007_9_gram33_run0.bind (run row22007Orientation.signs 6 0x9043a5865476427694607460)) = box22007_9_gram33_run32 := by decide +kernel

private theorem box22007_9_gram33_run : box22007_9_gram29_right.bind (run row22007Orientation.signs 38 0x9043a5865476427694607460b065a684a0649043843281328271405154214321b69054764276b065a68494607460853284328132827140514321652054768675607281328271745175207120) = box22007_9_gram33_run32 :=
  run_from_eq row22007Orientation.signs 32 6 0x9043a5865476427694607460b065a684a0649043843281328271405154214321b69054764276b065a68494607460853284328132827140514321652054768675607281328271745175207120 box22007_9_gram33_run0_eq (box22007_9_gram33_run32_eq)

private def box22007_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram33_run32 0 0 1 2 (75882818832029) false).map Grid.toRows)
private def box22007_9_gram33_left : Option (Grid 12) := box22007_9_gram33_leftRows.map Grid.ofRows
private theorem box22007_9_gram33_left_eq : splitChild? row22007Orientation.signs box22007_9_gram33_run32 0 0 1 2 (75882818832029) false = box22007_9_gram33_left := by decide +kernel

private def box22007_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_9_gram33_run32 0 0 1 2 (75882818832029) true).map Grid.toRows)
private def box22007_9_gram33_right : Option (Grid 12) := box22007_9_gram33_rightRows.map Grid.ofRows
private theorem box22007_9_gram33_right_eq : splitChild? row22007Orientation.signs box22007_9_gram33_run32 0 0 1 2 (75882818832029) true = box22007_9_gram33_right := by decide +kernel

private def box22007_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram33_left.bind (run row22007Orientation.signs 32 0xa28585a482a4a58454a342a3a253a24384a243a2a382a342853284328271542143214276a2b5b265a543a243a38281328271745154214321b6907520652054764276a2b5b265b065a584a284a28365728532843281328271745175215421532143215021b69071203210))).map Grid.toRows)
private def box22007_9_gram34_run0 : Option (Grid 12) := box22007_9_gram34_run0Rows.map Grid.ofRows
private theorem box22007_9_gram34_run0_eq : (box22007_9_gram33_left.bind (run row22007Orientation.signs 32 0xa28585a482a4a58454a342a3a253a24384a243a2a382a342853284328271542143214276a2b5b265a543a243a38281328271745154214321b6907520652054764276a2b5b265b065a584a284a28365728532843281328271745175215421532143215021b69071203210)) = box22007_9_gram34_run0 := by decide +kernel

private def box22007_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram34_run0.bind (run row22007Orientation.signs 21 0xa28585a482a4a58454a342a3a253a24384a243a2a382a342853284328271542143214276a2b5b265a543))).map Grid.toRows)
private def box22007_9_gram34_run32 : Option (Grid 12) := box22007_9_gram34_run32Rows.map Grid.ofRows
private theorem box22007_9_gram34_run32_eq : (box22007_9_gram34_run0.bind (run row22007Orientation.signs 21 0xa28585a482a4a58454a342a3a253a24384a243a2a382a342853284328271542143214276a2b5b265a543)) = box22007_9_gram34_run32 := by decide +kernel

private theorem box22007_9_gram34_run : box22007_9_gram33_left.bind (run row22007Orientation.signs 53 0xa28585a482a4a58454a342a3a253a24384a243a2a382a342853284328271542143214276a2b5b265a543a243a38281328271745154214321b6907520652054764276a2b5b265b065a584a284a28365728532843281328271745175215421532143215021b69071203210) = box22007_9_gram34_run32 :=
  run_from_eq row22007Orientation.signs 32 21 0xa28585a482a4a58454a342a3a253a24384a243a2a382a342853284328271542143214276a2b5b265a543a243a38281328271745154214321b6907520652054764276a2b5b265b065a584a284a28365728532843281328271745175215421532143215021b69071203210 box22007_9_gram34_run0_eq (box22007_9_gram34_run32_eq)

def box22007_9_gram34 : Tree 12 := .close 53 0xa28585a482a4a58454a342a3a253a24384a243a2a382a342853284328271542143214276a2b5b265a543a243a38281328271745154214321b6907520652054764276a2b5b265b065a584a284a28365728532843281328271745175215421532143215021b69071203210
private theorem box22007_9_gram34_checked : box22007_9_gram34.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram34_run (by decide +kernel)

private def box22007_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram33_right.bind (run row22007Orientation.signs 32 0xa0b9a08686b5b065b8a4904385328432b4a0b690b4909460a940a640a0b9a086b06590434051542143218021b6909460a940a640a08654764276a0659043b652b052813280328671827174514051432194607460a6406520a586a08654764276b265a6849043617275328432813280328671827174514051542173215321432180215021b6909460712061203210))).map Grid.toRows)
private def box22007_9_gram35_run0 : Option (Grid 12) := box22007_9_gram35_run0Rows.map Grid.ofRows
private theorem box22007_9_gram35_run0_eq : (box22007_9_gram33_right.bind (run row22007Orientation.signs 32 0xa0b9a08686b5b065b8a4904385328432b4a0b690b4909460a940a640a0b9a086b06590434051542143218021b6909460a940a640a08654764276a0659043b652b052813280328671827174514051432194607460a6406520a586a08654764276b265a6849043617275328432813280328671827174514051542173215321432180215021b6909460712061203210)) = box22007_9_gram35_run0 := by decide +kernel

private def box22007_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram35_run0.bind (run row22007Orientation.signs 32 0xa0b9a08686b5b065b8a4904385328432b4a0b690b4909460a940a640a0b9a086b06590434051542143218021b6909460a940a640a08654764276a0659043b652b052813280328671827174514051))).map Grid.toRows)
private def box22007_9_gram35_run32 : Option (Grid 12) := box22007_9_gram35_run32Rows.map Grid.ofRows
private theorem box22007_9_gram35_run32_eq : (box22007_9_gram35_run0.bind (run row22007Orientation.signs 32 0xa0b9a08686b5b065b8a4904385328432b4a0b690b4909460a940a640a0b9a086b06590434051542143218021b6909460a940a640a08654764276a0659043b652b052813280328671827174514051)) = box22007_9_gram35_run32 := by decide +kernel

private def box22007_9_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram35_run32.bind (run row22007Orientation.signs 7 0xa0b9a08686b5b065b8a490438532))).map Grid.toRows)
private def box22007_9_gram35_run64 : Option (Grid 12) := box22007_9_gram35_run64Rows.map Grid.ofRows
private theorem box22007_9_gram35_run64_eq : (box22007_9_gram35_run32.bind (run row22007Orientation.signs 7 0xa0b9a08686b5b065b8a490438532)) = box22007_9_gram35_run64 := by decide +kernel

private theorem box22007_9_gram35_run : box22007_9_gram33_right.bind (run row22007Orientation.signs 71 0xa0b9a08686b5b065b8a4904385328432b4a0b690b4909460a940a640a0b9a086b06590434051542143218021b6909460a940a640a08654764276a0659043b652b052813280328671827174514051432194607460a6406520a586a08654764276b265a6849043617275328432813280328671827174514051542173215321432180215021b6909460712061203210) = box22007_9_gram35_run64 :=
  run_from_eq row22007Orientation.signs 32 39 0xa0b9a08686b5b065b8a4904385328432b4a0b690b4909460a940a640a0b9a086b06590434051542143218021b6909460a940a640a08654764276a0659043b652b052813280328671827174514051432194607460a6406520a586a08654764276b265a6849043617275328432813280328671827174514051542173215321432180215021b6909460712061203210 box22007_9_gram35_run0_eq (run_from_eq row22007Orientation.signs 32 7 0xa0b9a08686b5b065b8a4904385328432b4a0b690b4909460a940a640a0b9a086b06590434051542143218021b6909460a940a640a08654764276a0659043b652b052813280328671827174514051 box22007_9_gram35_run32_eq (box22007_9_gram35_run64_eq))

def box22007_9_gram35 : Tree 12 := .close 71 0xa0b9a08686b5b065b8a4904385328432b4a0b690b4909460a940a640a0b9a086b06590434051542143218021b6909460a940a640a08654764276a0659043b652b052813280328671827174514051432194607460a6406520a586a08654764276b265a6849043617275328432813280328671827174514051542173215321432180215021b6909460712061203210
private theorem box22007_9_gram35_checked : box22007_9_gram35.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box22007_9_gram35_run (by decide +kernel)

def box22007_9_gram33 : Tree 12 := .split 38 0x9043a5865476427694607460b065a684a0649043843281328271405154214321b69054764276b065a68494607460853284328132827140514321652054768675607281328271745175207120 1 2 (75882818832029) box22007_9_gram34 box22007_9_gram35
private theorem box22007_9_gram33_checked : box22007_9_gram33.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram33_run box22007_9_gram33_left_eq box22007_9_gram33_right_eq box22007_9_gram34_checked box22007_9_gram35_checked

def box22007_9_gram29 : Tree 12 := .split 13 0x8675853282716520753281328271542173215321502171203210 0 7 (197743081150263) box22007_9_gram30 box22007_9_gram33
private theorem box22007_9_gram29_checked : box22007_9_gram29.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram29_run box22007_9_gram29_left_eq box22007_9_gram29_right_eq box22007_9_gram30_checked box22007_9_gram33_checked

def box22007_9_gram27 : Tree 12 := .split 4 0x6072863282717120 1 2 (68257064537602) box22007_9_gram28 box22007_9_gram29
private theorem box22007_9_gram27_checked : box22007_9_gram27.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box22007_9_gram27_run box22007_9_gram27_left_eq box22007_9_gram27_right_eq box22007_9_gram28_checked box22007_9_gram29_checked

def box22007_9_gram17 : Tree 12 := .split 6 0x742065425432532143213210 0 7 (188003920092686) box22007_9_gram18 box22007_9_gram27
theorem box22007_9_gram17_checked : box22007_9_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box22007_9_gram17_run box22007_9_gram17_left_eq box22007_9_gram17_right_eq box22007_9_gram18_checked box22007_9_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
