module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box07.Bounds

/-! # Gram checks for row 17457 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17457_7_gram2_run : box17457_7_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_7_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_7_gram0_right

private def box17457_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram0_right 0 0 0 5 (112847268576926) false).map Grid.toRows)
private def box17457_7_gram2_left : Option (Grid 12) := box17457_7_gram2_leftRows.map Grid.ofRows
private theorem box17457_7_gram2_left_eq : splitChild? row17457Orientation.signs box17457_7_gram0_right 0 0 0 5 (112847268576926) false = box17457_7_gram2_left := by decide +kernel

private def box17457_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram0_right 0 0 0 5 (112847268576926) true).map Grid.toRows)
private def box17457_7_gram2_right : Option (Grid 12) := box17457_7_gram2_rightRows.map Grid.ofRows
private theorem box17457_7_gram2_right_eq : splitChild? row17457Orientation.signs box17457_7_gram0_right 0 0 0 5 (112847268576926) true = box17457_7_gram2_right := by decide +kernel

private theorem box17457_7_gram3_run : box17457_7_gram2_left.bind (run row17457Orientation.signs 0 0x0) = box17457_7_gram2_left :=
  run_from_zero row17457Orientation.signs 0 box17457_7_gram2_left

private def box17457_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram2_left 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box17457_7_gram3_left : Option (Grid 12) := box17457_7_gram3_leftRows.map Grid.ofRows
private theorem box17457_7_gram3_left_eq : splitChild? row17457Orientation.signs box17457_7_gram2_left 0 0 3 5 (-67545793703079) false = box17457_7_gram3_left := by decide +kernel

private def box17457_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram2_left 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box17457_7_gram3_right : Option (Grid 12) := box17457_7_gram3_rightRows.map Grid.ofRows
private theorem box17457_7_gram3_right_eq : splitChild? row17457Orientation.signs box17457_7_gram2_left 0 0 3 5 (-67545793703079) true = box17457_7_gram3_right := by decide +kernel

private def box17457_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram3_left.bind (run row17457Orientation.signs 4 0xba75a3544253b543))).map Grid.toRows)
private def box17457_7_gram4_run0 : Option (Grid 12) := box17457_7_gram4_run0Rows.map Grid.ofRows
private theorem box17457_7_gram4_run0_eq : (box17457_7_gram3_left.bind (run row17457Orientation.signs 4 0xba75a3544253b543)) = box17457_7_gram4_run0 := by decide +kernel

private theorem box17457_7_gram4_run : box17457_7_gram3_left.bind (run row17457Orientation.signs 4 0xba75a3544253b543) = box17457_7_gram4_run0 :=
  box17457_7_gram4_run0_eq

private def box17457_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram4_run0 0 0 0 5 (69191741970469) false).map Grid.toRows)
private def box17457_7_gram4_left : Option (Grid 12) := box17457_7_gram4_leftRows.map Grid.ofRows
private theorem box17457_7_gram4_left_eq : splitChild? row17457Orientation.signs box17457_7_gram4_run0 0 0 0 5 (69191741970469) false = box17457_7_gram4_left := by decide +kernel

private def box17457_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram4_run0 0 0 0 5 (69191741970469) true).map Grid.toRows)
private def box17457_7_gram4_right : Option (Grid 12) := box17457_7_gram4_rightRows.map Grid.ofRows
private theorem box17457_7_gram4_right_eq : splitChild? row17457Orientation.signs box17457_7_gram4_run0 0 0 0 5 (69191741970469) true = box17457_7_gram4_right := by decide +kernel

private def box17457_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram4_left.bind (run row17457Orientation.signs 14 0x50315390519053709130732090657062506270526052659076506520))).map Grid.toRows)
private def box17457_7_gram5_run0 : Option (Grid 12) := box17457_7_gram5_run0Rows.map Grid.ofRows
private theorem box17457_7_gram5_run0_eq : (box17457_7_gram4_left.bind (run row17457Orientation.signs 14 0x50315390519053709130732090657062506270526052659076506520)) = box17457_7_gram5_run0 := by decide +kernel

private theorem box17457_7_gram5_run : box17457_7_gram4_left.bind (run row17457Orientation.signs 14 0x50315390519053709130732090657062506270526052659076506520) = box17457_7_gram5_run0 :=
  box17457_7_gram5_run0_eq

def box17457_7_gram5 : Tree 12 := .close 14 0x50315390519053709130732090657062506270526052659076506520
private theorem box17457_7_gram5_checked : box17457_7_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box17457_7_gram5_run (by decide +kernel)

private def box17457_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram4_right.bind (run row17457Orientation.signs 1 0x7650))).map Grid.toRows)
private def box17457_7_gram6_run0 : Option (Grid 12) := box17457_7_gram6_run0Rows.map Grid.ofRows
private theorem box17457_7_gram6_run0_eq : (box17457_7_gram4_right.bind (run row17457Orientation.signs 1 0x7650)) = box17457_7_gram6_run0 := by decide +kernel

private theorem box17457_7_gram6_run : box17457_7_gram4_right.bind (run row17457Orientation.signs 1 0x7650) = box17457_7_gram6_run0 :=
  box17457_7_gram6_run0_eq

private def box17457_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram6_run0 0 0 3 5 (-90745389818229) false).map Grid.toRows)
private def box17457_7_gram6_left : Option (Grid 12) := box17457_7_gram6_leftRows.map Grid.ofRows
private theorem box17457_7_gram6_left_eq : splitChild? row17457Orientation.signs box17457_7_gram6_run0 0 0 3 5 (-90745389818229) false = box17457_7_gram6_left := by decide +kernel

private def box17457_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram6_run0 0 0 3 5 (-90745389818229) true).map Grid.toRows)
private def box17457_7_gram6_right : Option (Grid 12) := box17457_7_gram6_rightRows.map Grid.ofRows
private theorem box17457_7_gram6_right_eq : splitChild? row17457Orientation.signs box17457_7_gram6_run0 0 0 3 5 (-90745389818229) true = box17457_7_gram6_right := by decide +kernel

private def box17457_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram6_left.bind (run row17457Orientation.signs 27 0x87959762928140312130431097a5a985a875a8b491434031849032404310403142504310ba4240314310985342538053405340314350))).map Grid.toRows)
private def box17457_7_gram7_run0 : Option (Grid 12) := box17457_7_gram7_run0Rows.map Grid.ofRows
private theorem box17457_7_gram7_run0_eq : (box17457_7_gram6_left.bind (run row17457Orientation.signs 27 0x87959762928140312130431097a5a985a875a8b491434031849032404310403142504310ba4240314310985342538053405340314350)) = box17457_7_gram7_run0 := by decide +kernel

private theorem box17457_7_gram7_run : box17457_7_gram6_left.bind (run row17457Orientation.signs 27 0x87959762928140312130431097a5a985a875a8b491434031849032404310403142504310ba4240314310985342538053405340314350) = box17457_7_gram7_run0 :=
  box17457_7_gram7_run0_eq

private def box17457_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram7_run0 0 0 0 5 (91019505273697) false).map Grid.toRows)
private def box17457_7_gram7_left : Option (Grid 12) := box17457_7_gram7_leftRows.map Grid.ofRows
private theorem box17457_7_gram7_left_eq : splitChild? row17457Orientation.signs box17457_7_gram7_run0 0 0 0 5 (91019505273697) false = box17457_7_gram7_left := by decide +kernel

private def box17457_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram7_run0 0 0 0 5 (91019505273697) true).map Grid.toRows)
private def box17457_7_gram7_right : Option (Grid 12) := box17457_7_gram7_rightRows.map Grid.ofRows
private theorem box17457_7_gram7_right_eq : splitChild? row17457Orientation.signs box17457_7_gram7_run0 0 0 0 5 (91019505273697) true = box17457_7_gram7_right := by decide +kernel

private def box17457_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram7_left.bind (run row17457Orientation.signs 32 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7b28797a587958295a98587b297627562705292817650a8b7b28797a587958295a98587b29762756270529281765021303210a8b7b28797a587958295a985a8757065a8b487b2976275629281a04184907650213065203210b28797a58795a985a8757065a8b4a154914397626052403165908490765021505130652071204310))).map Grid.toRows)
private def box17457_7_gram8_run0 : Option (Grid 12) := box17457_7_gram8_run0Rows.map Grid.ofRows
private theorem box17457_7_gram8_run0_eq : (box17457_7_gram7_left.bind (run row17457Orientation.signs 32 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7b28797a587958295a98587b297627562705292817650a8b7b28797a587958295a98587b29762756270529281765021303210a8b7b28797a587958295a985a8757065a8b487b2976275629281a04184907650213065203210b28797a58795a985a8757065a8b4a154914397626052403165908490765021505130652071204310)) = box17457_7_gram8_run0 := by decide +kernel

private def box17457_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram8_run0.bind (run row17457Orientation.signs 32 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7b28797a587958295a98587b297627562705292817650a8b7b28797a587958295a98587b29762756270529281765021303210a8b7b28797a587958295a985a875))).map Grid.toRows)
private def box17457_7_gram8_run32 : Option (Grid 12) := box17457_7_gram8_run32Rows.map Grid.ofRows
private theorem box17457_7_gram8_run32_eq : (box17457_7_gram8_run0.bind (run row17457Orientation.signs 32 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7b28797a587958295a98587b297627562705292817650a8b7b28797a587958295a98587b29762756270529281765021303210a8b7b28797a587958295a985a875)) = box17457_7_gram8_run32 := by decide +kernel

private def box17457_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram8_run32.bind (run row17457Orientation.signs 32 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7))).map Grid.toRows)
private def box17457_7_gram8_run64 : Option (Grid 12) := box17457_7_gram8_run64Rows.map Grid.ofRows
private theorem box17457_7_gram8_run64_eq : (box17457_7_gram8_run32.bind (run row17457Orientation.signs 32 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7)) = box17457_7_gram8_run64 := by decide +kernel

private def box17457_7_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram8_run64.bind (run row17457Orientation.signs 3 0x987587b197a6))).map Grid.toRows)
private def box17457_7_gram8_run96 : Option (Grid 12) := box17457_7_gram8_run96Rows.map Grid.ofRows
private theorem box17457_7_gram8_run96_eq : (box17457_7_gram8_run64.bind (run row17457Orientation.signs 3 0x987587b197a6)) = box17457_7_gram8_run96 := by decide +kernel

private theorem box17457_7_gram8_run : box17457_7_gram7_left.bind (run row17457Orientation.signs 99 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7b28797a587958295a98587b297627562705292817650a8b7b28797a587958295a98587b29762756270529281765021303210a8b7b28797a587958295a985a8757065a8b487b2976275629281a04184907650213065203210b28797a58795a985a8757065a8b4a154914397626052403165908490765021505130652071204310) = box17457_7_gram8_run96 :=
  run_from_eq row17457Orientation.signs 32 67 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7b28797a587958295a98587b297627562705292817650a8b7b28797a587958295a98587b29762756270529281765021303210a8b7b28797a587958295a985a8757065a8b487b2976275629281a04184907650213065203210b28797a58795a985a8757065a8b4a154914397626052403165908490765021505130652071204310 box17457_7_gram8_run0_eq (run_from_eq row17457Orientation.signs 32 35 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7b28797a587958295a98587b297627562705292817650a8b7b28797a587958295a98587b29762756270529281765021303210a8b7b28797a587958295a985a875 box17457_7_gram8_run32_eq (run_from_eq row17457Orientation.signs 32 3 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7 box17457_7_gram8_run64_eq (box17457_7_gram8_run96_eq)))

def box17457_7_gram8 : Tree 12 := .close 99 0x987587b197a671a5a985a960a1507150a8b7a0968795a0757562a0627052a296a985928197507650a8b797a58795a985a87587b2a8b7b28797a58795a98587b221303210a8b7b28797a587958295a98587b297627562705292817650a8b7b28797a587958295a98587b29762756270529281765021303210a8b7b28797a587958295a985a8757065a8b487b2976275629281a04184907650213065203210b28797a58795a985a8757065a8b4a154914397626052403165908490765021505130652071204310
private theorem box17457_7_gram8_checked : box17457_7_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box17457_7_gram8_run (by decide +kernel)

private def box17457_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram7_right.bind (run row17457Orientation.signs 32 0x60b8b6a780a6a096a9b4a8b4b094a964b0548493b943b54390435043b6428632b981ba51b541a0414031b321869064907650215063403240914051402140642043108695b9859485a15484938453805340539043405284328091b581b24132414031659091804350425021505130))).map Grid.toRows)
private def box17457_7_gram9_run0 : Option (Grid 12) := box17457_7_gram9_run0Rows.map Grid.ofRows
private theorem box17457_7_gram9_run0_eq : (box17457_7_gram7_right.bind (run row17457Orientation.signs 32 0x60b8b6a780a6a096a9b4a8b4b094a964b0548493b943b54390435043b6428632b981ba51b541a0414031b321869064907650215063403240914051402140642043108695b9859485a15484938453805340539043405284328091b581b24132414031659091804350425021505130)) = box17457_7_gram9_run0 := by decide +kernel

private def box17457_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram9_run0.bind (run row17457Orientation.signs 23 0x60b8b6a780a6a096a9b4a8b4b094a964b0548493b943b54390435043b6428632b981ba51b541a0414031b3218690))).map Grid.toRows)
private def box17457_7_gram9_run32 : Option (Grid 12) := box17457_7_gram9_run32Rows.map Grid.ofRows
private theorem box17457_7_gram9_run32_eq : (box17457_7_gram9_run0.bind (run row17457Orientation.signs 23 0x60b8b6a780a6a096a9b4a8b4b094a964b0548493b943b54390435043b6428632b981ba51b541a0414031b3218690)) = box17457_7_gram9_run32 := by decide +kernel

private theorem box17457_7_gram9_run : box17457_7_gram7_right.bind (run row17457Orientation.signs 55 0x60b8b6a780a6a096a9b4a8b4b094a964b0548493b943b54390435043b6428632b981ba51b541a0414031b321869064907650215063403240914051402140642043108695b9859485a15484938453805340539043405284328091b581b24132414031659091804350425021505130) = box17457_7_gram9_run32 :=
  run_from_eq row17457Orientation.signs 32 23 0x60b8b6a780a6a096a9b4a8b4b094a964b0548493b943b54390435043b6428632b981ba51b541a0414031b321869064907650215063403240914051402140642043108695b9859485a15484938453805340539043405284328091b581b24132414031659091804350425021505130 box17457_7_gram9_run0_eq (box17457_7_gram9_run32_eq)

def box17457_7_gram9 : Tree 12 := .close 55 0x60b8b6a780a6a096a9b4a8b4b094a964b0548493b943b54390435043b6428632b981ba51b541a0414031b321869064907650215063403240914051402140642043108695b9859485a15484938453805340539043405284328091b581b24132414031659091804350425021505130
private theorem box17457_7_gram9_checked : box17457_7_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box17457_7_gram9_run (by decide +kernel)

def box17457_7_gram7 : Tree 12 := .split 27 0x87959762928140312130431097a5a985a875a8b491434031849032404310403142504310ba4240314310985342538053405340314350 0 5 (91019505273697) box17457_7_gram8 box17457_7_gram9
private theorem box17457_7_gram7_checked : box17457_7_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box17457_7_gram7_run box17457_7_gram7_left_eq box17457_7_gram7_right_eq box17457_7_gram8_checked box17457_7_gram9_checked

private def box17457_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram6_right.bind (run row17457Orientation.signs 1 0x9853))).map Grid.toRows)
private def box17457_7_gram10_run0 : Option (Grid 12) := box17457_7_gram10_run0Rows.map Grid.ofRows
private theorem box17457_7_gram10_run0_eq : (box17457_7_gram6_right.bind (run row17457Orientation.signs 1 0x9853)) = box17457_7_gram10_run0 := by decide +kernel

private theorem box17457_7_gram10_run : box17457_7_gram6_right.bind (run row17457Orientation.signs 1 0x9853) = box17457_7_gram10_run0 :=
  box17457_7_gram10_run0_eq

private def box17457_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram10_run0 0 0 0 5 (91019505273697) false).map Grid.toRows)
private def box17457_7_gram10_left : Option (Grid 12) := box17457_7_gram10_leftRows.map Grid.ofRows
private theorem box17457_7_gram10_left_eq : splitChild? row17457Orientation.signs box17457_7_gram10_run0 0 0 0 5 (91019505273697) false = box17457_7_gram10_left := by decide +kernel

private def box17457_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram10_run0 0 0 0 5 (91019505273697) true).map Grid.toRows)
private def box17457_7_gram10_right : Option (Grid 12) := box17457_7_gram10_rightRows.map Grid.ofRows
private theorem box17457_7_gram10_right_eq : splitChild? row17457Orientation.signs box17457_7_gram10_run0 0 0 0 5 (91019505273697) true = box17457_7_gram10_right := by decide +kernel

private def box17457_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram10_left.bind (run row17457Orientation.signs 32 0x907676a560a5a0959785a075a5b4ba94b983b58390838053ba82b382b9627562803287b1b981b681b671b571b271b321a960a8607150615021305120321071b8a8b7b6a7b287a27692768795869582959785a8759875a0758065a094ba7474537682867297627562803287b1926076509250715021306520732071205120321086959265706261526052659076502130652032107065905360526590215051306520))).map Grid.toRows)
private def box17457_7_gram11_run0 : Option (Grid 12) := box17457_7_gram11_run0Rows.map Grid.ofRows
private theorem box17457_7_gram11_run0_eq : (box17457_7_gram10_left.bind (run row17457Orientation.signs 32 0x907676a560a5a0959785a075a5b4ba94b983b58390838053ba82b382b9627562803287b1b981b681b671b571b271b321a960a8607150615021305120321071b8a8b7b6a7b287a27692768795869582959785a8759875a0758065a094ba7474537682867297627562803287b1926076509250715021306520732071205120321086959265706261526052659076502130652032107065905360526590215051306520)) = box17457_7_gram11_run0 := by decide +kernel

private def box17457_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram11_run0.bind (run row17457Orientation.signs 32 0x907676a560a5a0959785a075a5b4ba94b983b58390838053ba82b382b9627562803287b1b981b681b671b571b271b321a960a8607150615021305120321071b8a8b7b6a7b287a27692768795869582959785a8759875a0758065a094ba7474537682))).map Grid.toRows)
private def box17457_7_gram11_run32 : Option (Grid 12) := box17457_7_gram11_run32Rows.map Grid.ofRows
private theorem box17457_7_gram11_run32_eq : (box17457_7_gram11_run0.bind (run row17457Orientation.signs 32 0x907676a560a5a0959785a075a5b4ba94b983b58390838053ba82b382b9627562803287b1b981b681b671b571b271b321a960a8607150615021305120321071b8a8b7b6a7b287a27692768795869582959785a8759875a0758065a094ba7474537682)) = box17457_7_gram11_run32 := by decide +kernel

private def box17457_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram11_run32.bind (run row17457Orientation.signs 17 0x907676a560a5a0959785a075a5b4ba94b983b58390838053ba82b382b96275628032))).map Grid.toRows)
private def box17457_7_gram11_run64 : Option (Grid 12) := box17457_7_gram11_run64Rows.map Grid.ofRows
private theorem box17457_7_gram11_run64_eq : (box17457_7_gram11_run32.bind (run row17457Orientation.signs 17 0x907676a560a5a0959785a075a5b4ba94b983b58390838053ba82b382b96275628032)) = box17457_7_gram11_run64 := by decide +kernel

private theorem box17457_7_gram11_run : box17457_7_gram10_left.bind (run row17457Orientation.signs 81 0x907676a560a5a0959785a075a5b4ba94b983b58390838053ba82b382b9627562803287b1b981b681b671b571b271b321a960a8607150615021305120321071b8a8b7b6a7b287a27692768795869582959785a8759875a0758065a094ba7474537682867297627562803287b1926076509250715021306520732071205120321086959265706261526052659076502130652032107065905360526590215051306520) = box17457_7_gram11_run64 :=
  run_from_eq row17457Orientation.signs 32 49 0x907676a560a5a0959785a075a5b4ba94b983b58390838053ba82b382b9627562803287b1b981b681b671b571b271b321a960a8607150615021305120321071b8a8b7b6a7b287a27692768795869582959785a8759875a0758065a094ba7474537682867297627562803287b1926076509250715021306520732071205120321086959265706261526052659076502130652032107065905360526590215051306520 box17457_7_gram11_run0_eq (run_from_eq row17457Orientation.signs 32 17 0x907676a560a5a0959785a075a5b4ba94b983b58390838053ba82b382b9627562803287b1b981b681b671b571b271b321a960a8607150615021305120321071b8a8b7b6a7b287a27692768795869582959785a8759875a0758065a094ba7474537682 box17457_7_gram11_run32_eq (box17457_7_gram11_run64_eq))

def box17457_7_gram11 : Tree 12 := .close 81 0x907676a560a5a0959785a075a5b4ba94b983b58390838053ba82b382b9627562803287b1b981b681b671b571b271b321a960a8607150615021305120321071b8a8b7b6a7b287a27692768795869582959785a8759875a0758065a094ba7474537682867297627562803287b1926076509250715021306520732071205120321086959265706261526052659076502130652032107065905360526590215051306520
private theorem box17457_7_gram11_checked : box17457_7_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box17457_7_gram11_run (by decide +kernel)

private def box17457_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram10_right.bind (run row17457Orientation.signs 13 0x40314310403143104031431040314310a1544053403165905130))).map Grid.toRows)
private def box17457_7_gram12_run0 : Option (Grid 12) := box17457_7_gram12_run0Rows.map Grid.ofRows
private theorem box17457_7_gram12_run0_eq : (box17457_7_gram10_right.bind (run row17457Orientation.signs 13 0x40314310403143104031431040314310a1544053403165905130)) = box17457_7_gram12_run0 := by decide +kernel

private theorem box17457_7_gram12_run : box17457_7_gram10_right.bind (run row17457Orientation.signs 13 0x40314310403143104031431040314310a1544053403165905130) = box17457_7_gram12_run0 :=
  box17457_7_gram12_run0_eq

private def box17457_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram12_run0 0 0 3 5 (-79145591760654) false).map Grid.toRows)
private def box17457_7_gram12_left : Option (Grid 12) := box17457_7_gram12_leftRows.map Grid.ofRows
private theorem box17457_7_gram12_left_eq : splitChild? row17457Orientation.signs box17457_7_gram12_run0 0 0 3 5 (-79145591760654) false = box17457_7_gram12_left := by decide +kernel

private def box17457_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram12_run0 0 0 3 5 (-79145591760654) true).map Grid.toRows)
private def box17457_7_gram12_right : Option (Grid 12) := box17457_7_gram12_rightRows.map Grid.ofRows
private theorem box17457_7_gram12_right_eq : splitChild? row17457Orientation.signs box17457_7_gram12_run0 0 0 3 5 (-79145591760654) true = box17457_7_gram12_right := by decide +kernel

private def box17457_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram12_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b98176503240a2968295b985a9859485a875a8b484539253ba42b281a0414031425032404310829581939253914392814031849091804250215032404310a354a154b05498534253805340534031435042505130))).map Grid.toRows)
private def box17457_7_gram13_run0 : Option (Grid 12) := box17457_7_gram13_run0Rows.map Grid.ofRows
private theorem box17457_7_gram13_run0_eq : (box17457_7_gram12_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b98176503240a2968295b985a9859485a875a8b484539253ba42b281a0414031425032404310829581939253914392814031849091804250215032404310a354a154b05498534253805340534031435042505130)) = box17457_7_gram13_run0 := by decide +kernel

private def box17457_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram13_run0.bind (run row17457Orientation.signs 23 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b98176503240a2968295b985a9859485a875a8b4))).map Grid.toRows)
private def box17457_7_gram13_run32 : Option (Grid 12) := box17457_7_gram13_run32Rows.map Grid.ofRows
private theorem box17457_7_gram13_run32_eq : (box17457_7_gram13_run0.bind (run row17457Orientation.signs 23 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b98176503240a2968295b985a9859485a875a8b4)) = box17457_7_gram13_run32 := by decide +kernel

private theorem box17457_7_gram13_run : box17457_7_gram12_left.bind (run row17457Orientation.signs 55 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b98176503240a2968295b985a9859485a875a8b484539253ba42b281a0414031425032404310829581939253914392814031849091804250215032404310a354a154b05498534253805340534031435042505130) = box17457_7_gram13_run32 :=
  run_from_eq row17457Orientation.signs 32 23 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b98176503240a2968295b985a9859485a875a8b484539253ba42b281a0414031425032404310829581939253914392814031849091804250215032404310a354a154b05498534253805340534031435042505130 box17457_7_gram13_run0_eq (box17457_7_gram13_run32_eq)

def box17457_7_gram13 : Tree 12 := .close 55 0xa096a9b4b9a4a094ba90a960a975b094a0539043a3829762b091b98176503240a2968295b985a9859485a875a8b484539253ba42b281a0414031425032404310829581939253914392814031849091804250215032404310a354a154b05498534253805340534031435042505130
private theorem box17457_7_gram13_checked : box17457_7_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_7_gram13_run (by decide +kernel)

private def box17457_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram12_right.bind (run row17457Orientation.signs 23 0x829592509265925360524031869065906490619091804310321086958095b9859853905380534031215051304310))).map Grid.toRows)
private def box17457_7_gram14_run0 : Option (Grid 12) := box17457_7_gram14_run0Rows.map Grid.ofRows
private theorem box17457_7_gram14_run0_eq : (box17457_7_gram12_right.bind (run row17457Orientation.signs 23 0x829592509265925360524031869065906490619091804310321086958095b9859853905380534031215051304310)) = box17457_7_gram14_run0 := by decide +kernel

private theorem box17457_7_gram14_run : box17457_7_gram12_right.bind (run row17457Orientation.signs 23 0x829592509265925360524031869065906490619091804310321086958095b9859853905380534031215051304310) = box17457_7_gram14_run0 :=
  box17457_7_gram14_run0_eq

private def box17457_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram14_run0 0 0 0 5 (101933386925311) false).map Grid.toRows)
private def box17457_7_gram14_left : Option (Grid 12) := box17457_7_gram14_leftRows.map Grid.ofRows
private theorem box17457_7_gram14_left_eq : splitChild? row17457Orientation.signs box17457_7_gram14_run0 0 0 0 5 (101933386925311) false = box17457_7_gram14_left := by decide +kernel

private def box17457_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram14_run0 0 0 0 5 (101933386925311) true).map Grid.toRows)
private def box17457_7_gram14_right : Option (Grid 12) := box17457_7_gram14_rightRows.map Grid.ofRows
private theorem box17457_7_gram14_right_eq : splitChild? row17457Orientation.signs box17457_7_gram14_run0 0 0 0 5 (101933386925311) true = box17457_7_gram14_right := by decide +kernel

private def box17457_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram14_left.bind (run row17457Orientation.signs 32 0x876287b186b1b691b981b97186909180975071506150813065207120b6a7829570658053914387b297626052b642432165907650925042503250215051306520))).map Grid.toRows)
private def box17457_7_gram15_run0 : Option (Grid 12) := box17457_7_gram15_run0Rows.map Grid.ofRows
private theorem box17457_7_gram15_run0_eq : (box17457_7_gram14_left.bind (run row17457Orientation.signs 32 0x876287b186b1b691b981b97186909180975071506150813065207120b6a7829570658053914387b297626052b642432165907650925042503250215051306520)) = box17457_7_gram15_run0 := by decide +kernel

private theorem box17457_7_gram15_run : box17457_7_gram14_left.bind (run row17457Orientation.signs 32 0x876287b186b1b691b981b97186909180975071506150813065207120b6a7829570658053914387b297626052b642432165907650925042503250215051306520) = box17457_7_gram15_run0 :=
  box17457_7_gram15_run0_eq

def box17457_7_gram15 : Tree 12 := .close 32 0x876287b186b1b691b981b97186909180975071506150813065207120b6a7829570658053914387b297626052b642432165907650925042503250215051306520
private theorem box17457_7_gram15_checked : box17457_7_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_7_gram15_run (by decide +kernel)

private def box17457_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram14_right.bind (run row17457Orientation.signs 32 0x43a6a396a9b4b9a463a4a394a3826352ba91b9814321659064909180a9604250a29682958095a9859485a975a875a8b4a094a15484539253905380534053914397628762ba4284328132b281a051a0414031432176504250325021505130))).map Grid.toRows)
private def box17457_7_gram16_run0 : Option (Grid 12) := box17457_7_gram16_run0Rows.map Grid.ofRows
private theorem box17457_7_gram16_run0_eq : (box17457_7_gram14_right.bind (run row17457Orientation.signs 32 0x43a6a396a9b4b9a463a4a394a3826352ba91b9814321659064909180a9604250a29682958095a9859485a975a875a8b4a094a15484539253905380534053914397628762ba4284328132b281a051a0414031432176504250325021505130)) = box17457_7_gram16_run0 := by decide +kernel

private def box17457_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram16_run0.bind (run row17457Orientation.signs 15 0x43a6a396a9b4b9a463a4a394a3826352ba91b9814321659064909180a960))).map Grid.toRows)
private def box17457_7_gram16_run32 : Option (Grid 12) := box17457_7_gram16_run32Rows.map Grid.ofRows
private theorem box17457_7_gram16_run32_eq : (box17457_7_gram16_run0.bind (run row17457Orientation.signs 15 0x43a6a396a9b4b9a463a4a394a3826352ba91b9814321659064909180a960)) = box17457_7_gram16_run32 := by decide +kernel

private theorem box17457_7_gram16_run : box17457_7_gram14_right.bind (run row17457Orientation.signs 47 0x43a6a396a9b4b9a463a4a394a3826352ba91b9814321659064909180a9604250a29682958095a9859485a975a875a8b4a094a15484539253905380534053914397628762ba4284328132b281a051a0414031432176504250325021505130) = box17457_7_gram16_run32 :=
  run_from_eq row17457Orientation.signs 32 15 0x43a6a396a9b4b9a463a4a394a3826352ba91b9814321659064909180a9604250a29682958095a9859485a975a875a8b4a094a15484539253905380534053914397628762ba4284328132b281a051a0414031432176504250325021505130 box17457_7_gram16_run0_eq (box17457_7_gram16_run32_eq)

def box17457_7_gram16 : Tree 12 := .close 47 0x43a6a396a9b4b9a463a4a394a3826352ba91b9814321659064909180a9604250a29682958095a9859485a975a875a8b4a094a15484539253905380534053914397628762ba4284328132b281a051a0414031432176504250325021505130
private theorem box17457_7_gram16_checked : box17457_7_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box17457_7_gram16_run (by decide +kernel)

def box17457_7_gram14 : Tree 12 := .split 23 0x829592509265925360524031869065906490619091804310321086958095b9859853905380534031215051304310 0 5 (101933386925311) box17457_7_gram15 box17457_7_gram16
private theorem box17457_7_gram14_checked : box17457_7_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_7_gram14_run box17457_7_gram14_left_eq box17457_7_gram14_right_eq box17457_7_gram15_checked box17457_7_gram16_checked

def box17457_7_gram12 : Tree 12 := .split 13 0x40314310403143104031431040314310a1544053403165905130 3 5 (-79145591760654) box17457_7_gram13 box17457_7_gram14
private theorem box17457_7_gram12_checked : box17457_7_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box17457_7_gram12_run box17457_7_gram12_left_eq box17457_7_gram12_right_eq box17457_7_gram13_checked box17457_7_gram14_checked

def box17457_7_gram10 : Tree 12 := .split 1 0x9853 0 5 (91019505273697) box17457_7_gram11 box17457_7_gram12
private theorem box17457_7_gram10_checked : box17457_7_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_7_gram10_run box17457_7_gram10_left_eq box17457_7_gram10_right_eq box17457_7_gram11_checked box17457_7_gram12_checked

def box17457_7_gram6 : Tree 12 := .split 1 0x7650 3 5 (-90745389818229) box17457_7_gram7 box17457_7_gram10
private theorem box17457_7_gram6_checked : box17457_7_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_7_gram6_run box17457_7_gram6_left_eq box17457_7_gram6_right_eq box17457_7_gram7_checked box17457_7_gram10_checked

def box17457_7_gram4 : Tree 12 := .split 4 0xba75a3544253b543 0 5 (69191741970469) box17457_7_gram5 box17457_7_gram6
private theorem box17457_7_gram4_checked : box17457_7_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box17457_7_gram4_run box17457_7_gram4_left_eq box17457_7_gram4_right_eq box17457_7_gram5_checked box17457_7_gram6_checked

private def box17457_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram3_right.bind (run row17457Orientation.signs 8 0x539898535398b9859853b54353989853))).map Grid.toRows)
private def box17457_7_gram17_run0 : Option (Grid 12) := box17457_7_gram17_run0Rows.map Grid.ofRows
private theorem box17457_7_gram17_run0_eq : (box17457_7_gram3_right.bind (run row17457Orientation.signs 8 0x539898535398b9859853b54353989853)) = box17457_7_gram17_run0 := by decide +kernel

private theorem box17457_7_gram17_run : box17457_7_gram3_right.bind (run row17457Orientation.signs 8 0x539898535398b9859853b54353989853) = box17457_7_gram17_run0 :=
  box17457_7_gram17_run0_eq

private def box17457_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram17_run0 0 0 0 5 (69191741970469) false).map Grid.toRows)
private def box17457_7_gram17_left : Option (Grid 12) := box17457_7_gram17_leftRows.map Grid.ofRows
private theorem box17457_7_gram17_left_eq : splitChild? row17457Orientation.signs box17457_7_gram17_run0 0 0 0 5 (69191741970469) false = box17457_7_gram17_left := by decide +kernel

private def box17457_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram17_run0 0 0 0 5 (69191741970469) true).map Grid.toRows)
private def box17457_7_gram17_right : Option (Grid 12) := box17457_7_gram17_rightRows.map Grid.ofRows
private theorem box17457_7_gram17_right_eq : splitChild? row17457Orientation.signs box17457_7_gram17_run0 0 0 0 5 (69191741970469) true = box17457_7_gram17_right := by decide +kernel

private def box17457_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram17_left.bind (run row17457Orientation.signs 5 0x90659053506265906520))).map Grid.toRows)
private def box17457_7_gram18_run0 : Option (Grid 12) := box17457_7_gram18_run0Rows.map Grid.ofRows
private theorem box17457_7_gram18_run0_eq : (box17457_7_gram17_left.bind (run row17457Orientation.signs 5 0x90659053506265906520)) = box17457_7_gram18_run0 := by decide +kernel

private theorem box17457_7_gram18_run : box17457_7_gram17_left.bind (run row17457Orientation.signs 5 0x90659053506265906520) = box17457_7_gram18_run0 :=
  box17457_7_gram18_run0_eq

def box17457_7_gram18 : Tree 12 := .close 5 0x90659053506265906520
private theorem box17457_7_gram18_checked : box17457_7_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box17457_7_gram18_run (by decide +kernel)

private def box17457_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram17_right.bind (run row17457Orientation.signs 31 0x5398b28798534253905387626052403186906590765021303210539892657065985390538053439165902130321053988695809598539053215051306520))).map Grid.toRows)
private def box17457_7_gram19_run0 : Option (Grid 12) := box17457_7_gram19_run0Rows.map Grid.ofRows
private theorem box17457_7_gram19_run0_eq : (box17457_7_gram17_right.bind (run row17457Orientation.signs 31 0x5398b28798534253905387626052403186906590765021303210539892657065985390538053439165902130321053988695809598539053215051306520)) = box17457_7_gram19_run0 := by decide +kernel

private theorem box17457_7_gram19_run : box17457_7_gram17_right.bind (run row17457Orientation.signs 31 0x5398b28798534253905387626052403186906590765021303210539892657065985390538053439165902130321053988695809598539053215051306520) = box17457_7_gram19_run0 :=
  box17457_7_gram19_run0_eq

private def box17457_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram19_run0 0 0 0 5 (91019505273697) false).map Grid.toRows)
private def box17457_7_gram19_left : Option (Grid 12) := box17457_7_gram19_leftRows.map Grid.ofRows
private theorem box17457_7_gram19_left_eq : splitChild? row17457Orientation.signs box17457_7_gram19_run0 0 0 0 5 (91019505273697) false = box17457_7_gram19_left := by decide +kernel

private def box17457_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram19_run0 0 0 0 5 (91019505273697) true).map Grid.toRows)
private def box17457_7_gram19_right : Option (Grid 12) := box17457_7_gram19_rightRows.map Grid.ofRows
private theorem box17457_7_gram19_right_eq : splitChild? row17457Orientation.signs box17457_7_gram19_run0 0 0 0 5 (91019505273697) true = box17457_7_gram19_right := by decide +kernel

private def box17457_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram19_left.bind (run row17457Orientation.signs 16 0x873287b173508230813073207120321080537062705260526590765021505130))).map Grid.toRows)
private def box17457_7_gram20_run0 : Option (Grid 12) := box17457_7_gram20_run0Rows.map Grid.ofRows
private theorem box17457_7_gram20_run0_eq : (box17457_7_gram19_left.bind (run row17457Orientation.signs 16 0x873287b173508230813073207120321080537062705260526590765021505130)) = box17457_7_gram20_run0 := by decide +kernel

private theorem box17457_7_gram20_run : box17457_7_gram19_left.bind (run row17457Orientation.signs 16 0x873287b173508230813073207120321080537062705260526590765021505130) = box17457_7_gram20_run0 :=
  box17457_7_gram20_run0_eq

def box17457_7_gram20 : Tree 12 := .close 16 0x873287b173508230813073207120321080537062705260526590765021505130
private theorem box17457_7_gram20_checked : box17457_7_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box17457_7_gram20_run (by decide +kernel)

private def box17457_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram19_right.bind (run row17457Orientation.signs 32 0xb086b0949453b6726052b642b981b281b08140314321869065906490918081302130b287829590839253425391538053405387b2403143214250325021505130))).map Grid.toRows)
private def box17457_7_gram21_run0 : Option (Grid 12) := box17457_7_gram21_run0Rows.map Grid.ofRows
private theorem box17457_7_gram21_run0_eq : (box17457_7_gram19_right.bind (run row17457Orientation.signs 32 0xb086b0949453b6726052b642b981b281b08140314321869065906490918081302130b287829590839253425391538053405387b2403143214250325021505130)) = box17457_7_gram21_run0 := by decide +kernel

private theorem box17457_7_gram21_run : box17457_7_gram19_right.bind (run row17457Orientation.signs 32 0xb086b0949453b6726052b642b981b281b08140314321869065906490918081302130b287829590839253425391538053405387b2403143214250325021505130) = box17457_7_gram21_run0 :=
  box17457_7_gram21_run0_eq

def box17457_7_gram21 : Tree 12 := .close 32 0xb086b0949453b6726052b642b981b281b08140314321869065906490918081302130b287829590839253425391538053405387b2403143214250325021505130
private theorem box17457_7_gram21_checked : box17457_7_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box17457_7_gram21_run (by decide +kernel)

def box17457_7_gram19 : Tree 12 := .split 31 0x5398b28798534253905387626052403186906590765021303210539892657065985390538053439165902130321053988695809598539053215051306520 0 5 (91019505273697) box17457_7_gram20 box17457_7_gram21
private theorem box17457_7_gram19_checked : box17457_7_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box17457_7_gram19_run box17457_7_gram19_left_eq box17457_7_gram19_right_eq box17457_7_gram20_checked box17457_7_gram21_checked

def box17457_7_gram17 : Tree 12 := .split 8 0x539898535398b9859853b54353989853 0 5 (69191741970469) box17457_7_gram18 box17457_7_gram19
private theorem box17457_7_gram17_checked : box17457_7_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box17457_7_gram17_run box17457_7_gram17_left_eq box17457_7_gram17_right_eq box17457_7_gram18_checked box17457_7_gram19_checked

def box17457_7_gram3 : Tree 12 := .split 0 0x0 3 5 (-67545793703079) box17457_7_gram4 box17457_7_gram17
private theorem box17457_7_gram3_checked : box17457_7_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box17457_7_gram3_run box17457_7_gram3_left_eq box17457_7_gram3_right_eq box17457_7_gram4_checked box17457_7_gram17_checked

private def box17457_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram2_right.bind (run row17457Orientation.signs 7 0x4031431040314310403140956590))).map Grid.toRows)
private def box17457_7_gram22_run0 : Option (Grid 12) := box17457_7_gram22_run0Rows.map Grid.ofRows
private theorem box17457_7_gram22_run0_eq : (box17457_7_gram2_right.bind (run row17457Orientation.signs 7 0x4031431040314310403140956590)) = box17457_7_gram22_run0 := by decide +kernel

private theorem box17457_7_gram22_run : box17457_7_gram2_right.bind (run row17457Orientation.signs 7 0x4031431040314310403140956590) = box17457_7_gram22_run0 :=
  box17457_7_gram22_run0_eq

private def box17457_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram22_run0 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box17457_7_gram22_left : Option (Grid 12) := box17457_7_gram22_leftRows.map Grid.ofRows
private theorem box17457_7_gram22_left_eq : splitChild? row17457Orientation.signs box17457_7_gram22_run0 0 0 3 5 (-67545793703079) false = box17457_7_gram22_left := by decide +kernel

private def box17457_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram22_run0 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box17457_7_gram22_right : Option (Grid 12) := box17457_7_gram22_rightRows.map Grid.ofRows
private theorem box17457_7_gram22_right_eq : splitChild? row17457Orientation.signs box17457_7_gram22_run0 0 0 3 5 (-67545793703079) true = box17457_7_gram22_right := by decide +kernel

private def box17457_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram22_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba91b9819180a960a950b985a15498538053b543914390438132a0414031b3212150534032405140214051304310a15450434031425051304310504340314310a09442534053))).map Grid.toRows)
private def box17457_7_gram23_run0 : Option (Grid 12) := box17457_7_gram23_run0Rows.map Grid.ofRows
private theorem box17457_7_gram23_run0_eq : (box17457_7_gram22_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba91b9819180a960a950b985a15498538053b543914390438132a0414031b3212150534032405140214051304310a15450434031425051304310504340314310a09442534053)) = box17457_7_gram23_run0 := by decide +kernel

private def box17457_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram23_run0.bind (run row17457Orientation.signs 7 0xa096a9b4b9a4a094ba91b9819180))).map Grid.toRows)
private def box17457_7_gram23_run32 : Option (Grid 12) := box17457_7_gram23_run32Rows.map Grid.ofRows
private theorem box17457_7_gram23_run32_eq : (box17457_7_gram23_run0.bind (run row17457Orientation.signs 7 0xa096a9b4b9a4a094ba91b9819180)) = box17457_7_gram23_run32 := by decide +kernel

private theorem box17457_7_gram23_run : box17457_7_gram22_left.bind (run row17457Orientation.signs 39 0xa096a9b4b9a4a094ba91b9819180a960a950b985a15498538053b543914390438132a0414031b3212150534032405140214051304310a15450434031425051304310504340314310a09442534053) = box17457_7_gram23_run32 :=
  run_from_eq row17457Orientation.signs 32 7 0xa096a9b4b9a4a094ba91b9819180a960a950b985a15498538053b543914390438132a0414031b3212150534032405140214051304310a15450434031425051304310504340314310a09442534053 box17457_7_gram23_run0_eq (box17457_7_gram23_run32_eq)

def box17457_7_gram23 : Tree 12 := .close 39 0xa096a9b4b9a4a094ba91b9819180a960a950b985a15498538053b543914390438132a0414031b3212150534032405140214051304310a15450434031425051304310504340314310a09442534053
private theorem box17457_7_gram23_checked : box17457_7_gram23.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box17457_7_gram23_run (by decide +kernel)

private def box17457_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram22_right.bind (run row17457Orientation.signs 32 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310b6985398b28782959485b094a15481935193985384539253425380534053914387b28091b981b2819281b081903140318690918021804250324043105398509894858193985384534253805340539143809140318490918042504310539850988695b985985380534053b5438091403191804310539898538053914340314310))).map Grid.toRows)
private def box17457_7_gram24_run0 : Option (Grid 12) := box17457_7_gram24_run0Rows.map Grid.ofRows
private theorem box17457_7_gram24_run0_eq : (box17457_7_gram22_right.bind (run row17457Orientation.signs 32 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310b6985398b28782959485b094a15481935193985384539253425380534053914387b28091b981b2819281b081903140318690918021804250324043105398509894858193985384534253805340539143809140318490918042504310539850988695b985985380534053b5438091403191804310539898538053914340314310)) = box17457_7_gram24_run0 := by decide +kernel

private def box17457_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram24_run0.bind (run row17457Orientation.signs 32 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310b6985398b28782959485b094a15481935193985384539253425380534053914387b28091b981b2819281b0819031403186909180218042503240431053985098))).map Grid.toRows)
private def box17457_7_gram24_run32 : Option (Grid 12) := box17457_7_gram24_run32Rows.map Grid.ofRows
private theorem box17457_7_gram24_run32_eq : (box17457_7_gram24_run0.bind (run row17457Orientation.signs 32 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310b6985398b28782959485b094a15481935193985384539253425380534053914387b28091b981b2819281b0819031403186909180218042503240431053985098)) = box17457_7_gram24_run32 := by decide +kernel

private def box17457_7_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram24_run32.bind (run row17457Orientation.signs 32 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310))).map Grid.toRows)
private def box17457_7_gram24_run64 : Option (Grid 12) := box17457_7_gram24_run64Rows.map Grid.ofRows
private theorem box17457_7_gram24_run64_eq : (box17457_7_gram24_run32.bind (run row17457Orientation.signs 32 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310)) = box17457_7_gram24_run64 := by decide +kernel

private def box17457_7_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_gram24_run64.bind (run row17457Orientation.signs 14 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840))).map Grid.toRows)
private def box17457_7_gram24_run96 : Option (Grid 12) := box17457_7_gram24_run96Rows.map Grid.ofRows
private theorem box17457_7_gram24_run96_eq : (box17457_7_gram24_run64.bind (run row17457Orientation.signs 14 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840)) = box17457_7_gram24_run96 := by decide +kernel

private theorem box17457_7_gram24_run : box17457_7_gram22_right.bind (run row17457Orientation.signs 110 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310b6985398b28782959485b094a15481935193985384539253425380534053914387b28091b981b2819281b081903140318690918021804250324043105398509894858193985384534253805340539143809140318490918042504310539850988695b985985380534053b5438091403191804310539898538053914340314310) = box17457_7_gram24_run96 :=
  run_from_eq row17457Orientation.signs 32 78 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310b6985398b28782959485b094a15481935193985384539253425380534053914387b28091b981b2819281b081903140318690918021804250324043105398509894858193985384534253805340539143809140318490918042504310539850988695b985985380534053b5438091403191804310539898538053914340314310 box17457_7_gram24_run0_eq (run_from_eq row17457Orientation.signs 32 46 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310b6985398b28782959485b094a15481935193985384539253425380534053914387b28091b981b2819281b0819031403186909180218042503240431053985098 box17457_7_gram24_run32_eq (run_from_eq row17457Orientation.signs 32 14 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310 box17457_7_gram24_run64_eq (box17457_7_gram24_run96_eq)))

def box17457_7_gram24 : Tree 12 := .close 110 0xb6a464b2ba72b6727642ba81b281a281b69064902180a8604250a840b287a29682959485a9b4a8b4b094a094a1548193519398538453925342538053405391439043504387b2ba428091b981b281a0414031b6809180218032404310b6985398b28782959485b094a15481935193985384539253425380534053914387b28091b981b2819281b081903140318690918021804250324043105398509894858193985384534253805340539143809140318490918042504310539850988695b985985380534053b5438091403191804310539898538053914340314310
private theorem box17457_7_gram24_checked : box17457_7_gram24.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box17457_7_gram24_run (by decide +kernel)

def box17457_7_gram22 : Tree 12 := .split 7 0x4031431040314310403140956590 3 5 (-67545793703079) box17457_7_gram23 box17457_7_gram24
private theorem box17457_7_gram22_checked : box17457_7_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box17457_7_gram22_run box17457_7_gram22_left_eq box17457_7_gram22_right_eq box17457_7_gram23_checked box17457_7_gram24_checked

def box17457_7_gram2 : Tree 12 := .split 0 0x0 0 5 (112847268576926) box17457_7_gram3 box17457_7_gram22
theorem box17457_7_gram2_checked : box17457_7_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_7_gram2_run box17457_7_gram2_left_eq box17457_7_gram2_right_eq box17457_7_gram3_checked box17457_7_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
