module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04.Bounds

/-! # Gram checks for row 12077 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_4_gram15_run : box12077_4_gram14_left.bind (run row12077Orientation.signs 0 0x0) = box12077_4_gram14_left :=
  run_from_zero row12077Orientation.signs 0 box12077_4_gram14_left

private def box12077_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram14_left 0 0 8 10 (-64837470614227) false).map Grid.toRows)
private def box12077_4_gram15_left : Option (Grid 12) := box12077_4_gram15_leftRows.map Grid.ofRows
private theorem box12077_4_gram15_left_eq : splitChild? row12077Orientation.signs box12077_4_gram14_left 0 0 8 10 (-64837470614227) false = box12077_4_gram15_left := by decide +kernel

private def box12077_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram14_left 0 0 8 10 (-64837470614227) true).map Grid.toRows)
private def box12077_4_gram15_right : Option (Grid 12) := box12077_4_gram15_rightRows.map Grid.ofRows
private theorem box12077_4_gram15_right_eq : splitChild? row12077Orientation.signs box12077_4_gram14_left 0 0 8 10 (-64837470614227) true = box12077_4_gram15_right := by decide +kernel

private def box12077_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram15_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_4_gram16_run0 : Option (Grid 12) := box12077_4_gram16_run0Rows.map Grid.ofRows
private theorem box12077_4_gram16_run0_eq : (box12077_4_gram15_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_4_gram16_run0 := by decide +kernel

private theorem box12077_4_gram16_run : box12077_4_gram15_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_4_gram16_run0 :=
  box12077_4_gram16_run0_eq

private def box12077_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram16_run0 0 0 10 11 (-158702531986861) false).map Grid.toRows)
private def box12077_4_gram16_left : Option (Grid 12) := box12077_4_gram16_leftRows.map Grid.ofRows
private theorem box12077_4_gram16_left_eq : splitChild? row12077Orientation.signs box12077_4_gram16_run0 0 0 10 11 (-158702531986861) false = box12077_4_gram16_left := by decide +kernel

private def box12077_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram16_run0 0 0 10 11 (-158702531986861) true).map Grid.toRows)
private def box12077_4_gram16_right : Option (Grid 12) := box12077_4_gram16_rightRows.map Grid.ofRows
private theorem box12077_4_gram16_right_eq : splitChild? row12077Orientation.signs box12077_4_gram16_run0 0 0 10 11 (-158702531986861) true = box12077_4_gram16_right := by decide +kernel

private def box12077_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram16_left.bind (run row12077Orientation.signs 9 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7))).map Grid.toRows)
private def box12077_4_gram17_run0 : Option (Grid 12) := box12077_4_gram17_run0Rows.map Grid.ofRows
private theorem box12077_4_gram17_run0_eq : (box12077_4_gram16_left.bind (run row12077Orientation.signs 9 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7)) = box12077_4_gram17_run0 := by decide +kernel

private theorem box12077_4_gram17_run : box12077_4_gram16_left.bind (run row12077Orientation.signs 9 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7) = box12077_4_gram17_run0 :=
  box12077_4_gram17_run0_eq

private def box12077_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram17_run0 0 0 8 10 (-88303735957386) false).map Grid.toRows)
private def box12077_4_gram17_left : Option (Grid 12) := box12077_4_gram17_leftRows.map Grid.ofRows
private theorem box12077_4_gram17_left_eq : splitChild? row12077Orientation.signs box12077_4_gram17_run0 0 0 8 10 (-88303735957386) false = box12077_4_gram17_left := by decide +kernel

private def box12077_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram17_run0 0 0 8 10 (-88303735957386) true).map Grid.toRows)
private def box12077_4_gram17_right : Option (Grid 12) := box12077_4_gram17_rightRows.map Grid.ofRows
private theorem box12077_4_gram17_right_eq : splitChild? row12077Orientation.signs box12077_4_gram17_run0 0 0 8 10 (-88303735957386) true = box12077_4_gram17_right := by decide +kernel

private def box12077_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram17_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_4_gram18_run0 : Option (Grid 12) := box12077_4_gram18_run0Rows.map Grid.ofRows
private theorem box12077_4_gram18_run0_eq : (box12077_4_gram17_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_4_gram18_run0 := by decide +kernel

private theorem box12077_4_gram18_run : box12077_4_gram17_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_4_gram18_run0 :=
  box12077_4_gram18_run0_eq

private def box12077_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram18_run0 0 0 10 11 (-182168797330019) false).map Grid.toRows)
private def box12077_4_gram18_left : Option (Grid 12) := box12077_4_gram18_leftRows.map Grid.ofRows
private theorem box12077_4_gram18_left_eq : splitChild? row12077Orientation.signs box12077_4_gram18_run0 0 0 10 11 (-182168797330019) false = box12077_4_gram18_left := by decide +kernel

private def box12077_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram18_run0 0 0 10 11 (-182168797330019) true).map Grid.toRows)
private def box12077_4_gram18_right : Option (Grid 12) := box12077_4_gram18_rightRows.map Grid.ofRows
private theorem box12077_4_gram18_right_eq : splitChild? row12077Orientation.signs box12077_4_gram18_run0 0 0 10 11 (-182168797330019) true = box12077_4_gram18_right := by decide +kernel

private def box12077_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram18_left.bind (run row12077Orientation.signs 4 0x97baa9b8a6b8a9b7))).map Grid.toRows)
private def box12077_4_gram19_run0 : Option (Grid 12) := box12077_4_gram19_run0Rows.map Grid.ofRows
private theorem box12077_4_gram19_run0_eq : (box12077_4_gram18_left.bind (run row12077Orientation.signs 4 0x97baa9b8a6b8a9b7)) = box12077_4_gram19_run0 := by decide +kernel

private theorem box12077_4_gram19_run : box12077_4_gram18_left.bind (run row12077Orientation.signs 4 0x97baa9b8a6b8a9b7) = box12077_4_gram19_run0 :=
  box12077_4_gram19_run0_eq

private def box12077_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram19_run0 0 0 8 10 (-100036868628965) false).map Grid.toRows)
private def box12077_4_gram19_left : Option (Grid 12) := box12077_4_gram19_leftRows.map Grid.ofRows
private theorem box12077_4_gram19_left_eq : splitChild? row12077Orientation.signs box12077_4_gram19_run0 0 0 8 10 (-100036868628965) false = box12077_4_gram19_left := by decide +kernel

private def box12077_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram19_run0 0 0 8 10 (-100036868628965) true).map Grid.toRows)
private def box12077_4_gram19_right : Option (Grid 12) := box12077_4_gram19_rightRows.map Grid.ofRows
private theorem box12077_4_gram19_right_eq : splitChild? row12077Orientation.signs box12077_4_gram19_run0 0 0 8 10 (-100036868628965) true = box12077_4_gram19_right := by decide +kernel

private def box12077_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram19_left.bind (run row12077Orientation.signs 32 0x61a4a69461949174617464a37483a1637643a361436161a96198a3b7b3a791a781a7a197a1946174a36491a261a2213043206120321042a64286a285a194608491a2403121303210a197219743a682a6a194917276b972a9a6b8a3b7b3a797ba87ba74baa6b984b9b4a9a9b8a3b8a9b784a6a285))).map Grid.toRows)
private def box12077_4_gram20_run0 : Option (Grid 12) := box12077_4_gram20_run0Rows.map Grid.ofRows
private theorem box12077_4_gram20_run0_eq : (box12077_4_gram19_left.bind (run row12077Orientation.signs 32 0x61a4a69461949174617464a37483a1637643a361436161a96198a3b7b3a791a781a7a197a1946174a36491a261a2213043206120321042a64286a285a194608491a2403121303210a197219743a682a6a194917276b972a9a6b8a3b7b3a797ba87ba74baa6b984b9b4a9a9b8a3b8a9b784a6a285)) = box12077_4_gram20_run0 := by decide +kernel

private def box12077_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram20_run0.bind (run row12077Orientation.signs 26 0x61a4a69461949174617464a37483a1637643a361436161a96198a3b7b3a791a781a7a197a1946174a36491a261a2213043206120))).map Grid.toRows)
private def box12077_4_gram20_run32 : Option (Grid 12) := box12077_4_gram20_run32Rows.map Grid.ofRows
private theorem box12077_4_gram20_run32_eq : (box12077_4_gram20_run0.bind (run row12077Orientation.signs 26 0x61a4a69461949174617464a37483a1637643a361436161a96198a3b7b3a791a781a7a197a1946174a36491a261a2213043206120)) = box12077_4_gram20_run32 := by decide +kernel

private theorem box12077_4_gram20_run : box12077_4_gram19_left.bind (run row12077Orientation.signs 58 0x61a4a69461949174617464a37483a1637643a361436161a96198a3b7b3a791a781a7a197a1946174a36491a261a2213043206120321042a64286a285a194608491a2403121303210a197219743a682a6a194917276b972a9a6b8a3b7b3a797ba87ba74baa6b984b9b4a9a9b8a3b8a9b784a6a285) = box12077_4_gram20_run32 :=
  run_from_eq row12077Orientation.signs 32 26 0x61a4a69461949174617464a37483a1637643a361436161a96198a3b7b3a791a781a7a197a1946174a36491a261a2213043206120321042a64286a285a194608491a2403121303210a197219743a682a6a194917276b972a9a6b8a3b7b3a797ba87ba74baa6b984b9b4a9a9b8a3b8a9b784a6a285 box12077_4_gram20_run0_eq (box12077_4_gram20_run32_eq)

def box12077_4_gram20 : Tree 12 := .close 58 0x61a4a69461949174617464a37483a1637643a361436161a96198a3b7b3a791a781a7a197a1946174a36491a261a2213043206120321042a64286a285a194608491a2403121303210a197219743a682a6a194917276b972a9a6b8a3b7b3a797ba87ba74baa6b984b9b4a9a9b8a3b8a9b784a6a285
private theorem box12077_4_gram20_checked : box12077_4_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram20_run (by decide +kernel)

private def box12077_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram19_right.bind (run row12077Orientation.signs 32 0xa1b7b1a7b1a6b194a1947194617461a261302130321091a721977295a285a19491a260322130321072a9219792b6b286b29582957295a2858265a19491a295b865b8b5a8b586a19465a86582917282a6729572a9a6b876b875a897ba87ba74baa6b9b4a9a9b8a9b7))).map Grid.toRows)
private def box12077_4_gram21_run0 : Option (Grid 12) := box12077_4_gram21_run0Rows.map Grid.ofRows
private theorem box12077_4_gram21_run0_eq : (box12077_4_gram19_right.bind (run row12077Orientation.signs 32 0xa1b7b1a7b1a6b194a1947194617461a261302130321091a721977295a285a19491a260322130321072a9219792b6b286b29582957295a2858265a19491a295b865b8b5a8b586a19465a86582917282a6729572a9a6b876b875a897ba87ba74baa6b9b4a9a9b8a9b7)) = box12077_4_gram21_run0 := by decide +kernel

private def box12077_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram21_run0.bind (run row12077Orientation.signs 20 0xa1b7b1a7b1a6b194a1947194617461a261302130321091a721977295a285a19491a2603221303210))).map Grid.toRows)
private def box12077_4_gram21_run32 : Option (Grid 12) := box12077_4_gram21_run32Rows.map Grid.ofRows
private theorem box12077_4_gram21_run32_eq : (box12077_4_gram21_run0.bind (run row12077Orientation.signs 20 0xa1b7b1a7b1a6b194a1947194617461a261302130321091a721977295a285a19491a2603221303210)) = box12077_4_gram21_run32 := by decide +kernel

private theorem box12077_4_gram21_run : box12077_4_gram19_right.bind (run row12077Orientation.signs 52 0xa1b7b1a7b1a6b194a1947194617461a261302130321091a721977295a285a19491a260322130321072a9219792b6b286b29582957295a2858265a19491a295b865b8b5a8b586a19465a86582917282a6729572a9a6b876b875a897ba87ba74baa6b9b4a9a9b8a9b7) = box12077_4_gram21_run32 :=
  run_from_eq row12077Orientation.signs 32 20 0xa1b7b1a7b1a6b194a1947194617461a261302130321091a721977295a285a19491a260322130321072a9219792b6b286b29582957295a2858265a19491a295b865b8b5a8b586a19465a86582917282a6729572a9a6b876b875a897ba87ba74baa6b9b4a9a9b8a9b7 box12077_4_gram21_run0_eq (box12077_4_gram21_run32_eq)

def box12077_4_gram21 : Tree 12 := .close 52 0xa1b7b1a7b1a6b194a1947194617461a261302130321091a721977295a285a19491a260322130321072a9219792b6b286b29582957295a2858265a19491a295b865b8b5a8b586a19465a86582917282a6729572a9a6b876b875a897ba87ba74baa6b9b4a9a9b8a9b7
private theorem box12077_4_gram21_checked : box12077_4_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram21_run (by decide +kernel)

def box12077_4_gram19 : Tree 12 := .split 4 0x97baa9b8a6b8a9b7 8 10 (-100036868628965) box12077_4_gram20 box12077_4_gram21
private theorem box12077_4_gram19_checked : box12077_4_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram19_run box12077_4_gram19_left_eq box12077_4_gram19_right_eq box12077_4_gram20_checked box12077_4_gram21_checked

private def box12077_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram18_right.bind (run row12077Orientation.signs 32 0x312032b8b3a721977295a3855362321072a9219792b682b6b286b2958295729572a995b865b8b5a892b6b586b28665a882a6a685658282a6a6b875a897ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_4_gram22_run0 : Option (Grid 12) := box12077_4_gram22_run0Rows.map Grid.ofRows
private theorem box12077_4_gram22_run0_eq : (box12077_4_gram18_right.bind (run row12077Orientation.signs 32 0x312032b8b3a721977295a3855362321072a9219792b682b6b286b2958295729572a995b865b8b5a892b6b586b28665a882a6a685658282a6a6b875a897ba87baa6b9a9b8)) = box12077_4_gram22_run0 := by decide +kernel

private def box12077_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram22_run0.bind (run row12077Orientation.signs 2 0x312032b8))).map Grid.toRows)
private def box12077_4_gram22_run32 : Option (Grid 12) := box12077_4_gram22_run32Rows.map Grid.ofRows
private theorem box12077_4_gram22_run32_eq : (box12077_4_gram22_run0.bind (run row12077Orientation.signs 2 0x312032b8)) = box12077_4_gram22_run32 := by decide +kernel

private theorem box12077_4_gram22_run : box12077_4_gram18_right.bind (run row12077Orientation.signs 34 0x312032b8b3a721977295a3855362321072a9219792b682b6b286b2958295729572a995b865b8b5a892b6b586b28665a882a6a685658282a6a6b875a897ba87baa6b9a9b8) = box12077_4_gram22_run32 :=
  run_from_eq row12077Orientation.signs 32 2 0x312032b8b3a721977295a3855362321072a9219792b682b6b286b2958295729572a995b865b8b5a892b6b586b28665a882a6a685658282a6a6b875a897ba87baa6b9a9b8 box12077_4_gram22_run0_eq (box12077_4_gram22_run32_eq)

def box12077_4_gram22 : Tree 12 := .close 34 0x312032b8b3a721977295a3855362321072a9219792b682b6b286b2958295729572a995b865b8b5a892b6b586b28665a882a6a685658282a6a6b875a897ba87baa6b9a9b8
private theorem box12077_4_gram22_checked : box12077_4_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram22_run (by decide +kernel)

def box12077_4_gram18 : Tree 12 := .split 1 0xa285 10 11 (-182168797330019) box12077_4_gram19 box12077_4_gram22
private theorem box12077_4_gram18_checked : box12077_4_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram18_run box12077_4_gram18_left_eq box12077_4_gram18_right_eq box12077_4_gram19_checked box12077_4_gram22_checked

private theorem box12077_4_gram23_run : box12077_4_gram17_right.bind (run row12077Orientation.signs 0 0x0) = box12077_4_gram17_right :=
  run_from_zero row12077Orientation.signs 0 box12077_4_gram17_right

private def box12077_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram17_right 0 0 10 11 (-182168797330019) false).map Grid.toRows)
private def box12077_4_gram23_left : Option (Grid 12) := box12077_4_gram23_leftRows.map Grid.ofRows
private theorem box12077_4_gram23_left_eq : splitChild? row12077Orientation.signs box12077_4_gram17_right 0 0 10 11 (-182168797330019) false = box12077_4_gram23_left := by decide +kernel

private def box12077_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram17_right 0 0 10 11 (-182168797330019) true).map Grid.toRows)
private def box12077_4_gram23_right : Option (Grid 12) := box12077_4_gram23_rightRows.map Grid.ofRows
private theorem box12077_4_gram23_right_eq : splitChild? row12077Orientation.signs box12077_4_gram17_right 0 0 10 11 (-182168797330019) true = box12077_4_gram23_right := by decide +kernel

private def box12077_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_4_gram24_run0 : Option (Grid 12) := box12077_4_gram24_run0Rows.map Grid.ofRows
private theorem box12077_4_gram24_run0_eq : (box12077_4_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_4_gram24_run0 := by decide +kernel

private theorem box12077_4_gram24_run : box12077_4_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_4_gram24_run0 :=
  box12077_4_gram24_run0_eq

private def box12077_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram24_run0 0 0 8 10 (-76570603285807) false).map Grid.toRows)
private def box12077_4_gram24_left : Option (Grid 12) := box12077_4_gram24_leftRows.map Grid.ofRows
private theorem box12077_4_gram24_left_eq : splitChild? row12077Orientation.signs box12077_4_gram24_run0 0 0 8 10 (-76570603285807) false = box12077_4_gram24_left := by decide +kernel

private def box12077_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram24_run0 0 0 8 10 (-76570603285807) true).map Grid.toRows)
private def box12077_4_gram24_right : Option (Grid 12) := box12077_4_gram24_rightRows.map Grid.ofRows
private theorem box12077_4_gram24_right_eq : splitChild? row12077Orientation.signs box12077_4_gram24_run0 0 0 8 10 (-76570603285807) true = box12077_4_gram24_right := by decide +kernel

private def box12077_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram24_left.bind (run row12077Orientation.signs 32 0x6043403143606430432063b843b8b3a8a3b7b3a7a364604360324031432043a6403132604320a3b7b3a743a66084a36440314320a3b7b3a7a36440314320403143204031432042864031431042b9b286403184a643a682a6a6b8a6b9b4a9a9b8a285))).map Grid.toRows)
private def box12077_4_gram25_run0 : Option (Grid 12) := box12077_4_gram25_run0Rows.map Grid.ofRows
private theorem box12077_4_gram25_run0_eq : (box12077_4_gram24_left.bind (run row12077Orientation.signs 32 0x6043403143606430432063b843b8b3a8a3b7b3a7a364604360324031432043a6403132604320a3b7b3a743a66084a36440314320a3b7b3a7a36440314320403143204031432042864031431042b9b286403184a643a682a6a6b8a6b9b4a9a9b8a285)) = box12077_4_gram25_run0 := by decide +kernel

private def box12077_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram25_run0.bind (run row12077Orientation.signs 17 0x6043403143606430432063b843b8b3a8a3b7b3a7a364604360324031432043a64031))).map Grid.toRows)
private def box12077_4_gram25_run32 : Option (Grid 12) := box12077_4_gram25_run32Rows.map Grid.ofRows
private theorem box12077_4_gram25_run32_eq : (box12077_4_gram25_run0.bind (run row12077Orientation.signs 17 0x6043403143606430432063b843b8b3a8a3b7b3a7a364604360324031432043a64031)) = box12077_4_gram25_run32 := by decide +kernel

private theorem box12077_4_gram25_run : box12077_4_gram24_left.bind (run row12077Orientation.signs 49 0x6043403143606430432063b843b8b3a8a3b7b3a7a364604360324031432043a6403132604320a3b7b3a743a66084a36440314320a3b7b3a7a36440314320403143204031432042864031431042b9b286403184a643a682a6a6b8a6b9b4a9a9b8a285) = box12077_4_gram25_run32 :=
  run_from_eq row12077Orientation.signs 32 17 0x6043403143606430432063b843b8b3a8a3b7b3a7a364604360324031432043a6403132604320a3b7b3a743a66084a36440314320a3b7b3a7a36440314320403143204031432042864031431042b9b286403184a643a682a6a6b8a6b9b4a9a9b8a285 box12077_4_gram25_run0_eq (box12077_4_gram25_run32_eq)

def box12077_4_gram25 : Tree 12 := .close 49 0x6043403143606430432063b843b8b3a8a3b7b3a7a364604360324031432043a6403132604320a3b7b3a743a66084a36440314320a3b7b3a7a36440314320403143204031432042864031431042b9b286403184a643a682a6a6b8a6b9b4a9a9b8a285
private theorem box12077_4_gram25_checked : box12077_4_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram25_run (by decide +kernel)

private def box12077_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram24_right.bind (run row12077Orientation.signs 8 0x403184a643a6a6b876b887baa6b9a9b8))).map Grid.toRows)
private def box12077_4_gram26_run0 : Option (Grid 12) := box12077_4_gram26_run0Rows.map Grid.ofRows
private theorem box12077_4_gram26_run0_eq : (box12077_4_gram24_right.bind (run row12077Orientation.signs 8 0x403184a643a6a6b876b887baa6b9a9b8)) = box12077_4_gram26_run0 := by decide +kernel

private theorem box12077_4_gram26_run : box12077_4_gram24_right.bind (run row12077Orientation.signs 8 0x403184a643a6a6b876b887baa6b9a9b8) = box12077_4_gram26_run0 :=
  box12077_4_gram26_run0_eq

private def box12077_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram26_run0 0 0 10 11 (-193901930001598) false).map Grid.toRows)
private def box12077_4_gram26_left : Option (Grid 12) := box12077_4_gram26_leftRows.map Grid.ofRows
private theorem box12077_4_gram26_left_eq : splitChild? row12077Orientation.signs box12077_4_gram26_run0 0 0 10 11 (-193901930001598) false = box12077_4_gram26_left := by decide +kernel

private def box12077_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram26_run0 0 0 10 11 (-193901930001598) true).map Grid.toRows)
private def box12077_4_gram26_right : Option (Grid 12) := box12077_4_gram26_rightRows.map Grid.ofRows
private theorem box12077_4_gram26_right_eq : splitChild? row12077Orientation.signs box12077_4_gram26_run0 0 0 10 11 (-193901930001598) true = box12077_4_gram26_right := by decide +kernel

private def box12077_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram26_left.bind (run row12077Orientation.signs 14 0x619491746174613097ba74ba64b9b4a9a9b860846032403132604310))).map Grid.toRows)
private def box12077_4_gram27_run0 : Option (Grid 12) := box12077_4_gram27_run0Rows.map Grid.ofRows
private theorem box12077_4_gram27_run0_eq : (box12077_4_gram26_left.bind (run row12077Orientation.signs 14 0x619491746174613097ba74ba64b9b4a9a9b860846032403132604310)) = box12077_4_gram27_run0 := by decide +kernel

private theorem box12077_4_gram27_run : box12077_4_gram26_left.bind (run row12077Orientation.signs 14 0x619491746174613097ba74ba64b9b4a9a9b860846032403132604310) = box12077_4_gram27_run0 :=
  box12077_4_gram27_run0_eq

def box12077_4_gram27 : Tree 12 := .close 14 0x619491746174613097ba74ba64b9b4a9a9b860846032403132604310
private theorem box12077_4_gram27_checked : box12077_4_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram27_run (by decide +kernel)

private def box12077_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram26_right.bind (run row12077Orientation.signs 10 0x619491746174613097ba74ba64b9b4a9a9b86084))).map Grid.toRows)
private def box12077_4_gram28_run0 : Option (Grid 12) := box12077_4_gram28_run0Rows.map Grid.ofRows
private theorem box12077_4_gram28_run0_eq : (box12077_4_gram26_right.bind (run row12077Orientation.signs 10 0x619491746174613097ba74ba64b9b4a9a9b86084)) = box12077_4_gram28_run0 := by decide +kernel

private theorem box12077_4_gram28_run : box12077_4_gram26_right.bind (run row12077Orientation.signs 10 0x619491746174613097ba74ba64b9b4a9a9b86084) = box12077_4_gram28_run0 :=
  box12077_4_gram28_run0_eq

def box12077_4_gram28 : Tree 12 := .close 10 0x619491746174613097ba74ba64b9b4a9a9b86084
private theorem box12077_4_gram28_checked : box12077_4_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram28_run (by decide +kernel)

def box12077_4_gram26 : Tree 12 := .split 8 0x403184a643a6a6b876b887baa6b9a9b8 10 11 (-193901930001598) box12077_4_gram27 box12077_4_gram28
private theorem box12077_4_gram26_checked : box12077_4_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram26_run box12077_4_gram26_left_eq box12077_4_gram26_right_eq box12077_4_gram27_checked box12077_4_gram28_checked

def box12077_4_gram24 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-76570603285807) box12077_4_gram25 box12077_4_gram26
private theorem box12077_4_gram24_checked : box12077_4_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram24_run box12077_4_gram24_left_eq box12077_4_gram24_right_eq box12077_4_gram25_checked box12077_4_gram26_checked

private def box12077_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram23_right.bind (run row12077Orientation.signs 5 0xb5a775a887baa6b9a9b8))).map Grid.toRows)
private def box12077_4_gram29_run0 : Option (Grid 12) := box12077_4_gram29_run0Rows.map Grid.ofRows
private theorem box12077_4_gram29_run0_eq : (box12077_4_gram23_right.bind (run row12077Orientation.signs 5 0xb5a775a887baa6b9a9b8)) = box12077_4_gram29_run0 := by decide +kernel

private theorem box12077_4_gram29_run : box12077_4_gram23_right.bind (run row12077Orientation.signs 5 0xb5a775a887baa6b9a9b8) = box12077_4_gram29_run0 :=
  box12077_4_gram29_run0_eq

private def box12077_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram29_run0 0 0 8 10 (-76570603285807) false).map Grid.toRows)
private def box12077_4_gram29_left : Option (Grid 12) := box12077_4_gram29_leftRows.map Grid.ofRows
private theorem box12077_4_gram29_left_eq : splitChild? row12077Orientation.signs box12077_4_gram29_run0 0 0 8 10 (-76570603285807) false = box12077_4_gram29_left := by decide +kernel

private def box12077_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram29_run0 0 0 8 10 (-76570603285807) true).map Grid.toRows)
private def box12077_4_gram29_right : Option (Grid 12) := box12077_4_gram29_rightRows.map Grid.ofRows
private theorem box12077_4_gram29_right_eq : splitChild? row12077Orientation.signs box12077_4_gram29_run0 0 0 8 10 (-76570603285807) true = box12077_4_gram29_right := by decide +kernel

private def box12077_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram29_left.bind (run row12077Orientation.signs 29 0x304140212130321032a82197a38792b682b642b687a643a6b286b29582957295a685a28591a497ba87ba75ba65b9b4a9a9b8a6b895b876a8b5a8))).map Grid.toRows)
private def box12077_4_gram30_run0 : Option (Grid 12) := box12077_4_gram30_run0Rows.map Grid.ofRows
private theorem box12077_4_gram30_run0_eq : (box12077_4_gram29_left.bind (run row12077Orientation.signs 29 0x304140212130321032a82197a38792b682b642b687a643a6b286b29582957295a685a28591a497ba87ba75ba65b9b4a9a9b8a6b895b876a8b5a8)) = box12077_4_gram30_run0 := by decide +kernel

private theorem box12077_4_gram30_run : box12077_4_gram29_left.bind (run row12077Orientation.signs 29 0x304140212130321032a82197a38792b682b642b687a643a6b286b29582957295a685a28591a497ba87ba75ba65b9b4a9a9b8a6b895b876a8b5a8) = box12077_4_gram30_run0 :=
  box12077_4_gram30_run0_eq

def box12077_4_gram30 : Tree 12 := .close 29 0x304140212130321032a82197a38792b682b642b687a643a6b286b29582957295a685a28591a497ba87ba75ba65b9b4a9a9b8a6b895b876a8b5a8
private theorem box12077_4_gram30_checked : box12077_4_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram30_run (by decide +kernel)

private def box12077_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram29_right.bind (run row12077Orientation.signs 26 0xb1a7b1a6b1a4a19461749172613063a872a892b682b6b286a286b2958295826597ba87ba74ba65b9b4a9a9b8a6b895b876a8b5a8))).map Grid.toRows)
private def box12077_4_gram31_run0 : Option (Grid 12) := box12077_4_gram31_run0Rows.map Grid.ofRows
private theorem box12077_4_gram31_run0_eq : (box12077_4_gram29_right.bind (run row12077Orientation.signs 26 0xb1a7b1a6b1a4a19461749172613063a872a892b682b6b286a286b2958295826597ba87ba74ba65b9b4a9a9b8a6b895b876a8b5a8)) = box12077_4_gram31_run0 := by decide +kernel

private theorem box12077_4_gram31_run : box12077_4_gram29_right.bind (run row12077Orientation.signs 26 0xb1a7b1a6b1a4a19461749172613063a872a892b682b6b286a286b2958295826597ba87ba74ba65b9b4a9a9b8a6b895b876a8b5a8) = box12077_4_gram31_run0 :=
  box12077_4_gram31_run0_eq

def box12077_4_gram31 : Tree 12 := .close 26 0xb1a7b1a6b1a4a19461749172613063a872a892b682b6b286a286b2958295826597ba87ba74ba65b9b4a9a9b8a6b895b876a8b5a8
private theorem box12077_4_gram31_checked : box12077_4_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram31_run (by decide +kernel)

def box12077_4_gram29 : Tree 12 := .split 5 0xb5a775a887baa6b9a9b8 8 10 (-76570603285807) box12077_4_gram30 box12077_4_gram31
private theorem box12077_4_gram29_checked : box12077_4_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram29_run box12077_4_gram29_left_eq box12077_4_gram29_right_eq box12077_4_gram30_checked box12077_4_gram31_checked

def box12077_4_gram23 : Tree 12 := .split 0 0x0 10 11 (-182168797330019) box12077_4_gram24 box12077_4_gram29
private theorem box12077_4_gram23_checked : box12077_4_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram23_run box12077_4_gram23_left_eq box12077_4_gram23_right_eq box12077_4_gram24_checked box12077_4_gram29_checked

def box12077_4_gram17 : Tree 12 := .split 9 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7 8 10 (-88303735957386) box12077_4_gram18 box12077_4_gram23
private theorem box12077_4_gram17_checked : box12077_4_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram17_run box12077_4_gram17_left_eq box12077_4_gram17_right_eq box12077_4_gram18_checked box12077_4_gram23_checked

private def box12077_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8))).map Grid.toRows)
private def box12077_4_gram32_run0 : Option (Grid 12) := box12077_4_gram32_run0Rows.map Grid.ofRows
private theorem box12077_4_gram32_run0_eq : (box12077_4_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8)) = box12077_4_gram32_run0 := by decide +kernel

private theorem box12077_4_gram32_run : box12077_4_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8) = box12077_4_gram32_run0 :=
  box12077_4_gram32_run0_eq

private def box12077_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram32_run0 0 0 8 10 (-88303735957386) false).map Grid.toRows)
private def box12077_4_gram32_left : Option (Grid 12) := box12077_4_gram32_leftRows.map Grid.ofRows
private theorem box12077_4_gram32_left_eq : splitChild? row12077Orientation.signs box12077_4_gram32_run0 0 0 8 10 (-88303735957386) false = box12077_4_gram32_left := by decide +kernel

private def box12077_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram32_run0 0 0 8 10 (-88303735957386) true).map Grid.toRows)
private def box12077_4_gram32_right : Option (Grid 12) := box12077_4_gram32_rightRows.map Grid.ofRows
private theorem box12077_4_gram32_right_eq : splitChild? row12077Orientation.signs box12077_4_gram32_run0 0 0 8 10 (-88303735957386) true = box12077_4_gram32_right := by decide +kernel

private def box12077_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram32_left.bind (run row12077Orientation.signs 9 0xb5a8a8b6ba86b586a685658282a6a685a285))).map Grid.toRows)
private def box12077_4_gram33_run0 : Option (Grid 12) := box12077_4_gram33_run0Rows.map Grid.ofRows
private theorem box12077_4_gram33_run0_eq : (box12077_4_gram32_left.bind (run row12077Orientation.signs 9 0xb5a8a8b6ba86b586a685658282a6a685a285)) = box12077_4_gram33_run0 := by decide +kernel

private theorem box12077_4_gram33_run : box12077_4_gram32_left.bind (run row12077Orientation.signs 9 0xb5a8a8b6ba86b586a685658282a6a685a285) = box12077_4_gram33_run0 :=
  box12077_4_gram33_run0_eq

def box12077_4_gram33 : Tree 12 := .close 9 0xb5a8a8b6ba86b586a685658282a6a685a285
private theorem box12077_4_gram33_checked : box12077_4_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram33_run (by decide +kernel)

private def box12077_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram32_right.bind (run row12077Orientation.signs 32 0x30414021213043bab4a9a9b8b3a832a8a3b7b3a782b642b6a8b5b295ba8595b8b5a8b3a8a38787a6b58687bab4a976a865a8ba86a986b286a376a6856582a6b882a6a286a685))).map Grid.toRows)
private def box12077_4_gram34_run0 : Option (Grid 12) := box12077_4_gram34_run0Rows.map Grid.ofRows
private theorem box12077_4_gram34_run0_eq : (box12077_4_gram32_right.bind (run row12077Orientation.signs 32 0x30414021213043bab4a9a9b8b3a832a8a3b7b3a782b642b6a8b5b295ba8595b8b5a8b3a8a38787a6b58687bab4a976a865a8ba86a986b286a376a6856582a6b882a6a286a685)) = box12077_4_gram34_run0 := by decide +kernel

private def box12077_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram34_run0.bind (run row12077Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box12077_4_gram34_run32 : Option (Grid 12) := box12077_4_gram34_run32Rows.map Grid.ofRows
private theorem box12077_4_gram34_run32_eq : (box12077_4_gram34_run0.bind (run row12077Orientation.signs 3 0x304140212130)) = box12077_4_gram34_run32 := by decide +kernel

private theorem box12077_4_gram34_run : box12077_4_gram32_right.bind (run row12077Orientation.signs 35 0x30414021213043bab4a9a9b8b3a832a8a3b7b3a782b642b6a8b5b295ba8595b8b5a8b3a8a38787a6b58687bab4a976a865a8ba86a986b286a376a6856582a6b882a6a286a685) = box12077_4_gram34_run32 :=
  run_from_eq row12077Orientation.signs 32 3 0x30414021213043bab4a9a9b8b3a832a8a3b7b3a782b642b6a8b5b295ba8595b8b5a8b3a8a38787a6b58687bab4a976a865a8ba86a986b286a376a6856582a6b882a6a286a685 box12077_4_gram34_run0_eq (box12077_4_gram34_run32_eq)

def box12077_4_gram34 : Tree 12 := .close 35 0x30414021213043bab4a9a9b8b3a832a8a3b7b3a782b642b6a8b5b295ba8595b8b5a8b3a8a38787a6b58687bab4a976a865a8ba86a986b286a376a6856582a6b882a6a286a685
private theorem box12077_4_gram34_checked : box12077_4_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram34_run (by decide +kernel)

def box12077_4_gram32 : Tree 12 := .split 3 0xa6b8a6b9a9b8 8 10 (-88303735957386) box12077_4_gram33 box12077_4_gram34
private theorem box12077_4_gram32_checked : box12077_4_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram32_run box12077_4_gram32_left_eq box12077_4_gram32_right_eq box12077_4_gram33_checked box12077_4_gram34_checked

def box12077_4_gram16 : Tree 12 := .split 1 0xa285 10 11 (-158702531986861) box12077_4_gram17 box12077_4_gram32
private theorem box12077_4_gram16_checked : box12077_4_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram16_run box12077_4_gram16_left_eq box12077_4_gram16_right_eq box12077_4_gram17_checked box12077_4_gram32_checked

private theorem box12077_4_gram35_run : box12077_4_gram15_right.bind (run row12077Orientation.signs 0 0x0) = box12077_4_gram15_right :=
  run_from_zero row12077Orientation.signs 0 box12077_4_gram15_right

private def box12077_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram15_right 0 0 10 11 (-158702531986861) false).map Grid.toRows)
private def box12077_4_gram35_left : Option (Grid 12) := box12077_4_gram35_leftRows.map Grid.ofRows
private theorem box12077_4_gram35_left_eq : splitChild? row12077Orientation.signs box12077_4_gram15_right 0 0 10 11 (-158702531986861) false = box12077_4_gram35_left := by decide +kernel

private def box12077_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram15_right 0 0 10 11 (-158702531986861) true).map Grid.toRows)
private def box12077_4_gram35_right : Option (Grid 12) := box12077_4_gram35_rightRows.map Grid.ofRows
private theorem box12077_4_gram35_right_eq : splitChild? row12077Orientation.signs box12077_4_gram15_right 0 0 10 11 (-158702531986861) true = box12077_4_gram35_right := by decide +kernel

private def box12077_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram35_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7))).map Grid.toRows)
private def box12077_4_gram36_run0 : Option (Grid 12) := box12077_4_gram36_run0Rows.map Grid.ofRows
private theorem box12077_4_gram36_run0_eq : (box12077_4_gram35_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7)) = box12077_4_gram36_run0 := by decide +kernel

private theorem box12077_4_gram36_run : box12077_4_gram35_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7) = box12077_4_gram36_run0 :=
  box12077_4_gram36_run0_eq

private def box12077_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram36_run0 0 0 8 10 (-41371205271069) false).map Grid.toRows)
private def box12077_4_gram36_left : Option (Grid 12) := box12077_4_gram36_leftRows.map Grid.ofRows
private theorem box12077_4_gram36_left_eq : splitChild? row12077Orientation.signs box12077_4_gram36_run0 0 0 8 10 (-41371205271069) false = box12077_4_gram36_left := by decide +kernel

private def box12077_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram36_run0 0 0 8 10 (-41371205271069) true).map Grid.toRows)
private def box12077_4_gram36_right : Option (Grid 12) := box12077_4_gram36_rightRows.map Grid.ofRows
private theorem box12077_4_gram36_right_eq : splitChild? row12077Orientation.signs box12077_4_gram36_run0 0 0 8 10 (-41371205271069) true = box12077_4_gram36_right := by decide +kernel

private theorem box12077_4_gram37_run : box12077_4_gram36_left.bind (run row12077Orientation.signs 0 0x0) = box12077_4_gram36_left :=
  run_from_zero row12077Orientation.signs 0 box12077_4_gram36_left

private def box12077_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram36_left 0 0 10 11 (-182168797330019) false).map Grid.toRows)
private def box12077_4_gram37_left : Option (Grid 12) := box12077_4_gram37_leftRows.map Grid.ofRows
private theorem box12077_4_gram37_left_eq : splitChild? row12077Orientation.signs box12077_4_gram36_left 0 0 10 11 (-182168797330019) false = box12077_4_gram37_left := by decide +kernel

private def box12077_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram36_left 0 0 10 11 (-182168797330019) true).map Grid.toRows)
private def box12077_4_gram37_right : Option (Grid 12) := box12077_4_gram37_rightRows.map Grid.ofRows
private theorem box12077_4_gram37_right_eq : splitChild? row12077Orientation.signs box12077_4_gram36_left 0 0 10 11 (-182168797330019) true = box12077_4_gram37_right := by decide +kernel

private def box12077_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram37_left.bind (run row12077Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12077_4_gram38_run0 : Option (Grid 12) := box12077_4_gram38_run0Rows.map Grid.ofRows
private theorem box12077_4_gram38_run0_eq : (box12077_4_gram37_left.bind (run row12077Orientation.signs 1 0x87ba)) = box12077_4_gram38_run0 := by decide +kernel

private theorem box12077_4_gram38_run : box12077_4_gram37_left.bind (run row12077Orientation.signs 1 0x87ba) = box12077_4_gram38_run0 :=
  box12077_4_gram38_run0_eq

private def box12077_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram38_run0 0 0 8 10 (-53104337942648) false).map Grid.toRows)
private def box12077_4_gram38_left : Option (Grid 12) := box12077_4_gram38_leftRows.map Grid.ofRows
private theorem box12077_4_gram38_left_eq : splitChild? row12077Orientation.signs box12077_4_gram38_run0 0 0 8 10 (-53104337942648) false = box12077_4_gram38_left := by decide +kernel

private def box12077_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram38_run0 0 0 8 10 (-53104337942648) true).map Grid.toRows)
private def box12077_4_gram38_right : Option (Grid 12) := box12077_4_gram38_rightRows.map Grid.ofRows
private theorem box12077_4_gram38_right_eq : splitChild? row12077Orientation.signs box12077_4_gram38_run0 0 0 8 10 (-53104337942648) true = box12077_4_gram38_right := by decide +kernel

private def box12077_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram38_left.bind (run row12077Orientation.signs 21 0x91b7b1a791a7b1a4a1949172213032102197729591a497bab4a9a9b895b8b5a8a9b7b5a797b875a887ba))).map Grid.toRows)
private def box12077_4_gram39_run0 : Option (Grid 12) := box12077_4_gram39_run0Rows.map Grid.ofRows
private theorem box12077_4_gram39_run0_eq : (box12077_4_gram38_left.bind (run row12077Orientation.signs 21 0x91b7b1a791a7b1a4a1949172213032102197729591a497bab4a9a9b895b8b5a8a9b7b5a797b875a887ba)) = box12077_4_gram39_run0 := by decide +kernel

private theorem box12077_4_gram39_run : box12077_4_gram38_left.bind (run row12077Orientation.signs 21 0x91b7b1a791a7b1a4a1949172213032102197729591a497bab4a9a9b895b8b5a8a9b7b5a797b875a887ba) = box12077_4_gram39_run0 :=
  box12077_4_gram39_run0_eq

def box12077_4_gram39 : Tree 12 := .close 21 0x91b7b1a791a7b1a4a1949172213032102197729591a497bab4a9a9b895b8b5a8a9b7b5a797b875a887ba
private theorem box12077_4_gram39_checked : box12077_4_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram39_run (by decide +kernel)

private def box12077_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram38_right.bind (run row12077Orientation.signs 32 0xa194a1838163913261322130321093b863a8a3b761a72197729591a4a194917297baa9b8a6b876b8b3a8a3b7a9867295a68565b997b8b5a875a8b3a8b5a7b3a7a38787a387baa6b875a8a387))).map Grid.toRows)
private def box12077_4_gram40_run0 : Option (Grid 12) := box12077_4_gram40_run0Rows.map Grid.ofRows
private theorem box12077_4_gram40_run0_eq : (box12077_4_gram38_right.bind (run row12077Orientation.signs 32 0xa194a1838163913261322130321093b863a8a3b761a72197729591a4a194917297baa9b8a6b876b8b3a8a3b7a9867295a68565b997b8b5a875a8b3a8b5a7b3a7a38787a387baa6b875a8a387)) = box12077_4_gram40_run0 := by decide +kernel

private def box12077_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram40_run0.bind (run row12077Orientation.signs 6 0xa194a1838163913261322130))).map Grid.toRows)
private def box12077_4_gram40_run32 : Option (Grid 12) := box12077_4_gram40_run32Rows.map Grid.ofRows
private theorem box12077_4_gram40_run32_eq : (box12077_4_gram40_run0.bind (run row12077Orientation.signs 6 0xa194a1838163913261322130)) = box12077_4_gram40_run32 := by decide +kernel

private theorem box12077_4_gram40_run : box12077_4_gram38_right.bind (run row12077Orientation.signs 38 0xa194a1838163913261322130321093b863a8a3b761a72197729591a4a194917297baa9b8a6b876b8b3a8a3b7a9867295a68565b997b8b5a875a8b3a8b5a7b3a7a38787a387baa6b875a8a387) = box12077_4_gram40_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0xa194a1838163913261322130321093b863a8a3b761a72197729591a4a194917297baa9b8a6b876b8b3a8a3b7a9867295a68565b997b8b5a875a8b3a8b5a7b3a7a38787a387baa6b875a8a387 box12077_4_gram40_run0_eq (box12077_4_gram40_run32_eq)

def box12077_4_gram40 : Tree 12 := .close 38 0xa194a1838163913261322130321093b863a8a3b761a72197729591a4a194917297baa9b8a6b876b8b3a8a3b7a9867295a68565b997b8b5a875a8b3a8b5a7b3a7a38787a387baa6b875a8a387
private theorem box12077_4_gram40_checked : box12077_4_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram40_run (by decide +kernel)

def box12077_4_gram38 : Tree 12 := .split 1 0x87ba 8 10 (-53104337942648) box12077_4_gram39 box12077_4_gram40
private theorem box12077_4_gram38_checked : box12077_4_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram38_run box12077_4_gram38_left_eq box12077_4_gram38_right_eq box12077_4_gram39_checked box12077_4_gram40_checked

private def box12077_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram37_right.bind (run row12077Orientation.signs 32 0x21972196729591a461a4a19461749164a1838163613097ba74bab4a9a9b895b876a8b5a863a8a3b7b5a7a986a6b875a8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7))).map Grid.toRows)
private def box12077_4_gram41_run0 : Option (Grid 12) := box12077_4_gram41_run0Rows.map Grid.ofRows
private theorem box12077_4_gram41_run0_eq : (box12077_4_gram37_right.bind (run row12077Orientation.signs 32 0x21972196729591a461a4a19461749164a1838163613097ba74bab4a9a9b895b876a8b5a863a8a3b7b5a7a986a6b875a8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7)) = box12077_4_gram41_run0 := by decide +kernel

private def box12077_4_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram41_run0.bind (run row12077Orientation.signs 1 0x2197))).map Grid.toRows)
private def box12077_4_gram41_run32 : Option (Grid 12) := box12077_4_gram41_run32Rows.map Grid.ofRows
private theorem box12077_4_gram41_run32_eq : (box12077_4_gram41_run0.bind (run row12077Orientation.signs 1 0x2197)) = box12077_4_gram41_run32 := by decide +kernel

private theorem box12077_4_gram41_run : box12077_4_gram37_right.bind (run row12077Orientation.signs 33 0x21972196729591a461a4a19461749164a1838163613097ba74bab4a9a9b895b876a8b5a863a8a3b7b5a7a986a6b875a8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7) = box12077_4_gram41_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0x21972196729591a461a4a19461749164a1838163613097ba74bab4a9a9b895b876a8b5a863a8a3b7b5a7a986a6b875a8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7 box12077_4_gram41_run0_eq (box12077_4_gram41_run32_eq)

def box12077_4_gram41 : Tree 12 := .close 33 0x21972196729591a461a4a19461749164a1838163613097ba74bab4a9a9b895b876a8b5a863a8a3b7b5a7a986a6b875a8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7
private theorem box12077_4_gram41_checked : box12077_4_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram41_run (by decide +kernel)

def box12077_4_gram37 : Tree 12 := .split 0 0x0 10 11 (-182168797330019) box12077_4_gram38 box12077_4_gram41
private theorem box12077_4_gram37_checked : box12077_4_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram37_run box12077_4_gram37_left_eq box12077_4_gram37_right_eq box12077_4_gram38_checked box12077_4_gram41_checked

private def box12077_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram36_right.bind (run row12077Orientation.signs 16 0xb3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a7a3b7b3a7a6b8a985a085))).map Grid.toRows)
private def box12077_4_gram42_run0 : Option (Grid 12) := box12077_4_gram42_run0Rows.map Grid.ofRows
private theorem box12077_4_gram42_run0_eq : (box12077_4_gram36_right.bind (run row12077Orientation.signs 16 0xb3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a7a3b7b3a7a6b8a985a085)) = box12077_4_gram42_run0 := by decide +kernel

private theorem box12077_4_gram42_run : box12077_4_gram36_right.bind (run row12077Orientation.signs 16 0xb3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a7a3b7b3a7a6b8a985a085) = box12077_4_gram42_run0 :=
  box12077_4_gram42_run0_eq

private def box12077_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram42_run0 0 0 10 11 (-182168797330019) false).map Grid.toRows)
private def box12077_4_gram42_left : Option (Grid 12) := box12077_4_gram42_leftRows.map Grid.ofRows
private theorem box12077_4_gram42_left_eq : splitChild? row12077Orientation.signs box12077_4_gram42_run0 0 0 10 11 (-182168797330019) false = box12077_4_gram42_left := by decide +kernel

private def box12077_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram42_run0 0 0 10 11 (-182168797330019) true).map Grid.toRows)
private def box12077_4_gram42_right : Option (Grid 12) := box12077_4_gram42_rightRows.map Grid.ofRows
private theorem box12077_4_gram42_right_eq : splitChild? row12077Orientation.signs box12077_4_gram42_run0 0 0 10 11 (-182168797330019) true = box12077_4_gram42_right := by decide +kernel

private def box12077_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram42_left.bind (run row12077Orientation.signs 16 0xa3b7b5a7b3a7729574ba65b976b875a8a3b7b5a787a375a8b3a8a3b7b3a787ba))).map Grid.toRows)
private def box12077_4_gram43_run0 : Option (Grid 12) := box12077_4_gram43_run0Rows.map Grid.ofRows
private theorem box12077_4_gram43_run0_eq : (box12077_4_gram42_left.bind (run row12077Orientation.signs 16 0xa3b7b5a7b3a7729574ba65b976b875a8a3b7b5a787a375a8b3a8a3b7b3a787ba)) = box12077_4_gram43_run0 := by decide +kernel

private theorem box12077_4_gram43_run : box12077_4_gram42_left.bind (run row12077Orientation.signs 16 0xa3b7b5a7b3a7729574ba65b976b875a8a3b7b5a787a375a8b3a8a3b7b3a787ba) = box12077_4_gram43_run0 :=
  box12077_4_gram43_run0_eq

private def box12077_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram43_run0 0 0 8 10 (-29638072599490) false).map Grid.toRows)
private def box12077_4_gram43_left : Option (Grid 12) := box12077_4_gram43_leftRows.map Grid.ofRows
private theorem box12077_4_gram43_left_eq : splitChild? row12077Orientation.signs box12077_4_gram43_run0 0 0 8 10 (-29638072599490) false = box12077_4_gram43_left := by decide +kernel

private def box12077_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram43_run0 0 0 8 10 (-29638072599490) true).map Grid.toRows)
private def box12077_4_gram43_right : Option (Grid 12) := box12077_4_gram43_rightRows.map Grid.ofRows
private theorem box12077_4_gram43_right_eq : splitChild? row12077Orientation.signs box12077_4_gram43_run0 0 0 8 10 (-29638072599490) true = box12077_4_gram43_right := by decide +kernel

private def box12077_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram43_left.bind (run row12077Orientation.signs 13 0xa074a0647064a0634031a6b863a874a643a6a685a6b865b8b5a8))).map Grid.toRows)
private def box12077_4_gram44_run0 : Option (Grid 12) := box12077_4_gram44_run0Rows.map Grid.ofRows
private theorem box12077_4_gram44_run0_eq : (box12077_4_gram43_left.bind (run row12077Orientation.signs 13 0xa074a0647064a0634031a6b863a874a643a6a685a6b865b8b5a8)) = box12077_4_gram44_run0 := by decide +kernel

private theorem box12077_4_gram44_run : box12077_4_gram43_left.bind (run row12077Orientation.signs 13 0xa074a0647064a0634031a6b863a874a643a6a685a6b865b8b5a8) = box12077_4_gram44_run0 :=
  box12077_4_gram44_run0_eq

def box12077_4_gram44 : Tree 12 := .close 13 0xa074a0647064a0634031a6b863a874a643a6a685a6b865b8b5a8
private theorem box12077_4_gram44_checked : box12077_4_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram44_run (by decide +kernel)

private def box12077_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram43_right.bind (run row12077Orientation.signs 15 0x31202197729591a4a194a1838173917297baa9b895b8b5a875a887a5a985))).map Grid.toRows)
private def box12077_4_gram45_run0 : Option (Grid 12) := box12077_4_gram45_run0Rows.map Grid.ofRows
private theorem box12077_4_gram45_run0_eq : (box12077_4_gram43_right.bind (run row12077Orientation.signs 15 0x31202197729591a4a194a1838173917297baa9b895b8b5a875a887a5a985)) = box12077_4_gram45_run0 := by decide +kernel

private theorem box12077_4_gram45_run : box12077_4_gram43_right.bind (run row12077Orientation.signs 15 0x31202197729591a4a194a1838173917297baa9b895b8b5a875a887a5a985) = box12077_4_gram45_run0 :=
  box12077_4_gram45_run0_eq

def box12077_4_gram45 : Tree 12 := .close 15 0x31202197729591a4a194a1838173917297baa9b895b8b5a875a887a5a985
private theorem box12077_4_gram45_checked : box12077_4_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram45_run (by decide +kernel)

def box12077_4_gram43 : Tree 12 := .split 16 0xa3b7b5a7b3a7729574ba65b976b875a8a3b7b5a787a375a8b3a8a3b7b3a787ba 8 10 (-29638072599490) box12077_4_gram44 box12077_4_gram45
private theorem box12077_4_gram43_checked : box12077_4_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram43_run box12077_4_gram43_left_eq box12077_4_gram43_right_eq box12077_4_gram44_checked box12077_4_gram45_checked

private def box12077_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram42_right.bind (run row12077Orientation.signs 21 0x431043a640a6a074706476a3403174bab4a9a9b8a6b8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b083))).map Grid.toRows)
private def box12077_4_gram46_run0 : Option (Grid 12) := box12077_4_gram46_run0Rows.map Grid.ofRows
private theorem box12077_4_gram46_run0_eq : (box12077_4_gram42_right.bind (run row12077Orientation.signs 21 0x431043a640a6a074706476a3403174bab4a9a9b8a6b8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b083)) = box12077_4_gram46_run0 := by decide +kernel

private theorem box12077_4_gram46_run : box12077_4_gram42_right.bind (run row12077Orientation.signs 21 0x431043a640a6a074706476a3403174bab4a9a9b8a6b8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b083) = box12077_4_gram46_run0 :=
  box12077_4_gram46_run0_eq

def box12077_4_gram46 : Tree 12 := .close 21 0x431043a640a6a074706476a3403174bab4a9a9b8a6b8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b083
private theorem box12077_4_gram46_checked : box12077_4_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram46_run (by decide +kernel)

def box12077_4_gram42 : Tree 12 := .split 16 0xb3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a8a3b7b3a7a3b7b3a7a6b8a985a085 10 11 (-182168797330019) box12077_4_gram43 box12077_4_gram46
private theorem box12077_4_gram42_checked : box12077_4_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram42_run box12077_4_gram42_left_eq box12077_4_gram42_right_eq box12077_4_gram43_checked box12077_4_gram46_checked

def box12077_4_gram36 : Tree 12 := .split 2 0xa3b7b3a7 8 10 (-41371205271069) box12077_4_gram37 box12077_4_gram42
private theorem box12077_4_gram36_checked : box12077_4_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram35_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram36_run box12077_4_gram36_left_eq box12077_4_gram36_right_eq box12077_4_gram37_checked box12077_4_gram42_checked

private def box12077_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram35_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a887baa6b9a9b8))).map Grid.toRows)
private def box12077_4_gram47_run0 : Option (Grid 12) := box12077_4_gram47_run0Rows.map Grid.ofRows
private theorem box12077_4_gram47_run0_eq : (box12077_4_gram35_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a887baa6b9a9b8)) = box12077_4_gram47_run0 := by decide +kernel

private theorem box12077_4_gram47_run : box12077_4_gram35_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a887baa6b9a9b8) = box12077_4_gram47_run0 :=
  box12077_4_gram47_run0_eq

private def box12077_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram47_run0 0 0 8 10 (-41371205271069) false).map Grid.toRows)
private def box12077_4_gram47_left : Option (Grid 12) := box12077_4_gram47_leftRows.map Grid.ofRows
private theorem box12077_4_gram47_left_eq : splitChild? row12077Orientation.signs box12077_4_gram47_run0 0 0 8 10 (-41371205271069) false = box12077_4_gram47_left := by decide +kernel

private def box12077_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram47_run0 0 0 8 10 (-41371205271069) true).map Grid.toRows)
private def box12077_4_gram47_right : Option (Grid 12) := box12077_4_gram47_rightRows.map Grid.ofRows
private theorem box12077_4_gram47_right_eq : splitChild? row12077Orientation.signs box12077_4_gram47_run0 0 0 8 10 (-41371205271069) true = box12077_4_gram47_right := by decide +kernel

private def box12077_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram47_left.bind (run row12077Orientation.signs 32 0x60436032436164314031326060b863a86198a3b743a6b085608591a49164a183816350626130b3a863a8a3b7a68560855062603265b8b5a8b3a860a8a3b7b5a7a083a052326065b975a8b3a860a8b5a7a38787a6a37687baa9b8a6b876a875a8a685a083))).map Grid.toRows)
private def box12077_4_gram48_run0 : Option (Grid 12) := box12077_4_gram48_run0Rows.map Grid.ofRows
private theorem box12077_4_gram48_run0_eq : (box12077_4_gram47_left.bind (run row12077Orientation.signs 32 0x60436032436164314031326060b863a86198a3b743a6b085608591a49164a183816350626130b3a863a8a3b7a68560855062603265b8b5a8b3a860a8a3b7b5a7a083a052326065b975a8b3a860a8b5a7a38787a6a37687baa9b8a6b876a875a8a685a083)) = box12077_4_gram48_run0 := by decide +kernel

private def box12077_4_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram48_run0.bind (run row12077Orientation.signs 18 0x60436032436164314031326060b863a86198a3b743a6b085608591a49164a18381635062))).map Grid.toRows)
private def box12077_4_gram48_run32 : Option (Grid 12) := box12077_4_gram48_run32Rows.map Grid.ofRows
private theorem box12077_4_gram48_run32_eq : (box12077_4_gram48_run0.bind (run row12077Orientation.signs 18 0x60436032436164314031326060b863a86198a3b743a6b085608591a49164a18381635062)) = box12077_4_gram48_run32 := by decide +kernel

private theorem box12077_4_gram48_run : box12077_4_gram47_left.bind (run row12077Orientation.signs 50 0x60436032436164314031326060b863a86198a3b743a6b085608591a49164a183816350626130b3a863a8a3b7a68560855062603265b8b5a8b3a860a8a3b7b5a7a083a052326065b975a8b3a860a8b5a7a38787a6a37687baa9b8a6b876a875a8a685a083) = box12077_4_gram48_run32 :=
  run_from_eq row12077Orientation.signs 32 18 0x60436032436164314031326060b863a86198a3b743a6b085608591a49164a183816350626130b3a863a8a3b7a68560855062603265b8b5a8b3a860a8a3b7b5a7a083a052326065b975a8b3a860a8b5a7a38787a6a37687baa9b8a6b876a875a8a685a083 box12077_4_gram48_run0_eq (box12077_4_gram48_run32_eq)

def box12077_4_gram48 : Tree 12 := .close 50 0x60436032436164314031326060b863a86198a3b743a6b085608591a49164a183816350626130b3a863a8a3b7a68560855062603265b8b5a8b3a860a8a3b7b5a7a083a052326065b975a8b3a860a8b5a7a38787a6a37687baa9b8a6b876a875a8a685a083
private theorem box12077_4_gram48_checked : box12077_4_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram48_run (by decide +kernel)

private def box12077_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram47_right.bind (run row12077Orientation.signs 32 0xb310b3a8a3b7b1a7b1a6b195b095b1a491a490a4a1949164a183518381635163a0635062603240313260613095b865b8b3a863a853a8a3b7b5a790b643a6b08550626032326065b975a8b3a863a860a8a3b7b5a787baa9b8a6b8a0b875a8b3a8a38787a5a085a083))).map Grid.toRows)
private def box12077_4_gram49_run0 : Option (Grid 12) := box12077_4_gram49_run0Rows.map Grid.ofRows
private theorem box12077_4_gram49_run0_eq : (box12077_4_gram47_right.bind (run row12077Orientation.signs 32 0xb310b3a8a3b7b1a7b1a6b195b095b1a491a490a4a1949164a183518381635163a0635062603240313260613095b865b8b3a863a853a8a3b7b5a790b643a6b08550626032326065b975a8b3a863a860a8a3b7b5a787baa9b8a6b8a0b875a8b3a8a38787a5a085a083)) = box12077_4_gram49_run0 := by decide +kernel

private def box12077_4_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram49_run0.bind (run row12077Orientation.signs 20 0xb310b3a8a3b7b1a7b1a6b195b095b1a491a490a4a1949164a183518381635163a063506260324031))).map Grid.toRows)
private def box12077_4_gram49_run32 : Option (Grid 12) := box12077_4_gram49_run32Rows.map Grid.ofRows
private theorem box12077_4_gram49_run32_eq : (box12077_4_gram49_run0.bind (run row12077Orientation.signs 20 0xb310b3a8a3b7b1a7b1a6b195b095b1a491a490a4a1949164a183518381635163a063506260324031)) = box12077_4_gram49_run32 := by decide +kernel

private theorem box12077_4_gram49_run : box12077_4_gram47_right.bind (run row12077Orientation.signs 52 0xb310b3a8a3b7b1a7b1a6b195b095b1a491a490a4a1949164a183518381635163a0635062603240313260613095b865b8b3a863a853a8a3b7b5a790b643a6b08550626032326065b975a8b3a863a860a8a3b7b5a787baa9b8a6b8a0b875a8b3a8a38787a5a085a083) = box12077_4_gram49_run32 :=
  run_from_eq row12077Orientation.signs 32 20 0xb310b3a8a3b7b1a7b1a6b195b095b1a491a490a4a1949164a183518381635163a0635062603240313260613095b865b8b3a863a853a8a3b7b5a790b643a6b08550626032326065b975a8b3a863a860a8a3b7b5a787baa9b8a6b8a0b875a8b3a8a38787a5a085a083 box12077_4_gram49_run0_eq (box12077_4_gram49_run32_eq)

def box12077_4_gram49 : Tree 12 := .close 52 0xb310b3a8a3b7b1a7b1a6b195b095b1a491a490a4a1949164a183518381635163a0635062603240313260613095b865b8b3a863a853a8a3b7b5a790b643a6b08550626032326065b975a8b3a863a860a8a3b7b5a787baa9b8a6b8a0b875a8b3a8a38787a5a085a083
private theorem box12077_4_gram49_checked : box12077_4_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram49_run (by decide +kernel)

def box12077_4_gram47 : Tree 12 := .split 6 0x65b9b5a775a887baa6b9a9b8 8 10 (-41371205271069) box12077_4_gram48 box12077_4_gram49
private theorem box12077_4_gram47_checked : box12077_4_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram35_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram47_run box12077_4_gram47_left_eq box12077_4_gram47_right_eq box12077_4_gram48_checked box12077_4_gram49_checked

def box12077_4_gram35 : Tree 12 := .split 0 0x0 10 11 (-158702531986861) box12077_4_gram36 box12077_4_gram47
private theorem box12077_4_gram35_checked : box12077_4_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram35_run box12077_4_gram35_left_eq box12077_4_gram35_right_eq box12077_4_gram36_checked box12077_4_gram47_checked

def box12077_4_gram15 : Tree 12 := .split 0 0x0 8 10 (-64837470614227) box12077_4_gram16 box12077_4_gram35
theorem box12077_4_gram15_checked : box12077_4_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram15_run box12077_4_gram15_left_eq box12077_4_gram15_right_eq box12077_4_gram16_checked box12077_4_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
