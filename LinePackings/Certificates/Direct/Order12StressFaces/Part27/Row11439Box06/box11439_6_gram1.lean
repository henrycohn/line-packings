module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds

/-! # Gram checks for row 11439 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram0_left.bind (run row11439Orientation.signs 1 0x4253))).map Grid.toRows)
private def box11439_6_gram1_run0 : Option (Grid 12) := box11439_6_gram1_run0Rows.map Grid.ofRows
private theorem box11439_6_gram1_run0_eq : (box11439_6_gram0_left.bind (run row11439Orientation.signs 1 0x4253)) = box11439_6_gram1_run0 := by decide +kernel

private theorem box11439_6_gram1_run : box11439_6_gram0_left.bind (run row11439Orientation.signs 1 0x4253) = box11439_6_gram1_run0 :=
  box11439_6_gram1_run0_eq

private def box11439_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram1_run0 0 0 3 10 (-115737047192621) false).map Grid.toRows)
private def box11439_6_gram1_left : Option (Grid 12) := box11439_6_gram1_leftRows.map Grid.ofRows
private theorem box11439_6_gram1_left_eq : splitChild? row11439Orientation.signs box11439_6_gram1_run0 0 0 3 10 (-115737047192621) false = box11439_6_gram1_left := by decide +kernel

private def box11439_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram1_run0 0 0 3 10 (-115737047192621) true).map Grid.toRows)
private def box11439_6_gram1_right : Option (Grid 12) := box11439_6_gram1_rightRows.map Grid.ofRows
private theorem box11439_6_gram1_right_eq : splitChild? row11439Orientation.signs box11439_6_gram1_run0 0 0 3 10 (-115737047192621) true = box11439_6_gram1_right := by decide +kernel

private def box11439_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram1_left.bind (run row11439Orientation.signs 32 0x50434031432053105043324140314320531040312130432050433241403121304320324140312130432032414031213043203241403121304320324140314320403121304320324140314320))).map Grid.toRows)
private def box11439_6_gram2_run0 : Option (Grid 12) := box11439_6_gram2_run0Rows.map Grid.ofRows
private theorem box11439_6_gram2_run0_eq : (box11439_6_gram1_left.bind (run row11439Orientation.signs 32 0x50434031432053105043324140314320531040312130432050433241403121304320324140312130432032414031213043203241403121304320324140314320403121304320324140314320)) = box11439_6_gram2_run0 := by decide +kernel

private def box11439_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram2_run0.bind (run row11439Orientation.signs 6 0x504340314320531050433241))).map Grid.toRows)
private def box11439_6_gram2_run32 : Option (Grid 12) := box11439_6_gram2_run32Rows.map Grid.ofRows
private theorem box11439_6_gram2_run32_eq : (box11439_6_gram2_run0.bind (run row11439Orientation.signs 6 0x504340314320531050433241)) = box11439_6_gram2_run32 := by decide +kernel

private theorem box11439_6_gram2_run : box11439_6_gram1_left.bind (run row11439Orientation.signs 38 0x50434031432053105043324140314320531040312130432050433241403121304320324140312130432032414031213043203241403121304320324140314320403121304320324140314320) = box11439_6_gram2_run32 :=
  run_from_eq row11439Orientation.signs 32 6 0x50434031432053105043324140314320531040312130432050433241403121304320324140312130432032414031213043203241403121304320324140314320403121304320324140314320 box11439_6_gram2_run0_eq (box11439_6_gram2_run32_eq)

private def box11439_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram2_run32 0 0 0 5 (71954132290691) false).map Grid.toRows)
private def box11439_6_gram2_left : Option (Grid 12) := box11439_6_gram2_leftRows.map Grid.ofRows
private theorem box11439_6_gram2_left_eq : splitChild? row11439Orientation.signs box11439_6_gram2_run32 0 0 0 5 (71954132290691) false = box11439_6_gram2_left := by decide +kernel

private def box11439_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram2_run32 0 0 0 5 (71954132290691) true).map Grid.toRows)
private def box11439_6_gram2_right : Option (Grid 12) := box11439_6_gram2_rightRows.map Grid.ofRows
private theorem box11439_6_gram2_right_eq : splitChild? row11439Orientation.signs box11439_6_gram2_run32 0 0 0 5 (71954132290691) true = box11439_6_gram2_right := by decide +kernel

private def box11439_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram2_left.bind (run row11439Orientation.signs 11 0x51327032402182302130321021303210215085305310))).map Grid.toRows)
private def box11439_6_gram3_run0 : Option (Grid 12) := box11439_6_gram3_run0Rows.map Grid.ofRows
private theorem box11439_6_gram3_run0_eq : (box11439_6_gram2_left.bind (run row11439Orientation.signs 11 0x51327032402182302130321021303210215085305310)) = box11439_6_gram3_run0 := by decide +kernel

private theorem box11439_6_gram3_run : box11439_6_gram2_left.bind (run row11439Orientation.signs 11 0x51327032402182302130321021303210215085305310) = box11439_6_gram3_run0 :=
  box11439_6_gram3_run0_eq

private def box11439_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram3_run0 0 0 3 10 (-161055490839832) false).map Grid.toRows)
private def box11439_6_gram3_left : Option (Grid 12) := box11439_6_gram3_leftRows.map Grid.ofRows
private theorem box11439_6_gram3_left_eq : splitChild? row11439Orientation.signs box11439_6_gram3_run0 0 0 3 10 (-161055490839832) false = box11439_6_gram3_left := by decide +kernel

private def box11439_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram3_run0 0 0 3 10 (-161055490839832) true).map Grid.toRows)
private def box11439_6_gram3_right : Option (Grid 12) := box11439_6_gram3_rightRows.map Grid.ofRows
private theorem box11439_6_gram3_right_eq : splitChild? row11439Orientation.signs box11439_6_gram3_run0 0 0 3 10 (-161055490839832) true = box11439_6_gram3_right := by decide +kernel

private def box11439_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram3_left.bind (run row11439Orientation.signs 23 0xa183a1528732a2718231815085a0a043a152a271a183a0734320a783a083708387538732823140318150432085a3))).map Grid.toRows)
private def box11439_6_gram4_run0 : Option (Grid 12) := box11439_6_gram4_run0Rows.map Grid.ofRows
private theorem box11439_6_gram4_run0_eq : (box11439_6_gram3_left.bind (run row11439Orientation.signs 23 0xa183a1528732a2718231815085a0a043a152a271a183a0734320a783a083708387538732823140318150432085a3)) = box11439_6_gram4_run0 := by decide +kernel

private theorem box11439_6_gram4_run : box11439_6_gram3_left.bind (run row11439Orientation.signs 23 0xa183a1528732a2718231815085a0a043a152a271a183a0734320a783a083708387538732823140318150432085a3) = box11439_6_gram4_run0 :=
  box11439_6_gram4_run0_eq

private def box11439_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram4_run0 0 0 3 5 (-143493566091693) false).map Grid.toRows)
private def box11439_6_gram4_left : Option (Grid 12) := box11439_6_gram4_leftRows.map Grid.ofRows
private theorem box11439_6_gram4_left_eq : splitChild? row11439Orientation.signs box11439_6_gram4_run0 0 0 3 5 (-143493566091693) false = box11439_6_gram4_left := by decide +kernel

private def box11439_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram4_run0 0 0 3 5 (-143493566091693) true).map Grid.toRows)
private def box11439_6_gram4_right : Option (Grid 12) := box11439_6_gram4_rightRows.map Grid.ofRows
private theorem box11439_6_gram4_right_eq : splitChild? row11439Orientation.signs box11439_6_gram4_run0 0 0 3 5 (-143493566091693) true = box11439_6_gram4_right := by decide +kernel

private def box11439_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram4_left.bind (run row11439Orientation.signs 6 0x80a5a0835083807387538530))).map Grid.toRows)
private def box11439_6_gram5_run0 : Option (Grid 12) := box11439_6_gram5_run0Rows.map Grid.ofRows
private theorem box11439_6_gram5_run0_eq : (box11439_6_gram4_left.bind (run row11439Orientation.signs 6 0x80a5a0835083807387538530)) = box11439_6_gram5_run0 := by decide +kernel

private theorem box11439_6_gram5_run : box11439_6_gram4_left.bind (run row11439Orientation.signs 6 0x80a5a0835083807387538530) = box11439_6_gram5_run0 :=
  box11439_6_gram5_run0_eq

def box11439_6_gram5 : Tree 12 := .close 6 0x80a5a0835083807387538530
private theorem box11439_6_gram5_checked : box11439_6_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram5_run (by decide +kernel)

private def box11439_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram4_right.bind (run row11439Orientation.signs 32 0xa875a783875387328532823185a0213032102187a08782a572a5a783a0837083508380738753873285327032827185a08130713072a5a783a08370838073875387328532a2718271a071813085a370838073a7538753))).map Grid.toRows)
private def box11439_6_gram6_run0 : Option (Grid 12) := box11439_6_gram6_run0Rows.map Grid.ofRows
private theorem box11439_6_gram6_run0_eq : (box11439_6_gram4_right.bind (run row11439Orientation.signs 32 0xa875a783875387328532823185a0213032102187a08782a572a5a783a0837083508380738753873285327032827185a08130713072a5a783a08370838073875387328532a2718271a071813085a370838073a7538753)) = box11439_6_gram6_run0 := by decide +kernel

private def box11439_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram6_run0.bind (run row11439Orientation.signs 11 0xa875a783875387328532823185a0213032102187a087))).map Grid.toRows)
private def box11439_6_gram6_run32 : Option (Grid 12) := box11439_6_gram6_run32Rows.map Grid.ofRows
private theorem box11439_6_gram6_run32_eq : (box11439_6_gram6_run0.bind (run row11439Orientation.signs 11 0xa875a783875387328532823185a0213032102187a087)) = box11439_6_gram6_run32 := by decide +kernel

private theorem box11439_6_gram6_run : box11439_6_gram4_right.bind (run row11439Orientation.signs 43 0xa875a783875387328532823185a0213032102187a08782a572a5a783a0837083508380738753873285327032827185a08130713072a5a783a08370838073875387328532a2718271a071813085a370838073a7538753) = box11439_6_gram6_run32 :=
  run_from_eq row11439Orientation.signs 32 11 0xa875a783875387328532823185a0213032102187a08782a572a5a783a0837083508380738753873285327032827185a08130713072a5a783a08370838073875387328532a2718271a071813085a370838073a7538753 box11439_6_gram6_run0_eq (box11439_6_gram6_run32_eq)

def box11439_6_gram6 : Tree 12 := .close 43 0xa875a783875387328532823185a0213032102187a08782a572a5a783a0837083508380738753873285327032827185a08130713072a5a783a08370838073875387328532a2718271a071813085a370838073a7538753
private theorem box11439_6_gram6_checked : box11439_6_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram6_run (by decide +kernel)

def box11439_6_gram4 : Tree 12 := .split 23 0xa183a1528732a2718231815085a0a043a152a271a183a0734320a783a083708387538732823140318150432085a3 3 5 (-143493566091693) box11439_6_gram5 box11439_6_gram6
private theorem box11439_6_gram4_checked : box11439_6_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram4_run box11439_6_gram4_left_eq box11439_6_gram4_right_eq box11439_6_gram5_checked box11439_6_gram6_checked

private def box11439_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram3_right.bind (run row11439Orientation.signs 2 0x85a3a243))).map Grid.toRows)
private def box11439_6_gram7_run0 : Option (Grid 12) := box11439_6_gram7_run0Rows.map Grid.ofRows
private theorem box11439_6_gram7_run0_eq : (box11439_6_gram3_right.bind (run row11439Orientation.signs 2 0x85a3a243)) = box11439_6_gram7_run0 := by decide +kernel

private theorem box11439_6_gram7_run : box11439_6_gram3_right.bind (run row11439Orientation.signs 2 0x85a3a243) = box11439_6_gram7_run0 :=
  box11439_6_gram7_run0_eq

private def box11439_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram7_run0 0 0 3 5 (-143493566091693) false).map Grid.toRows)
private def box11439_6_gram7_left : Option (Grid 12) := box11439_6_gram7_leftRows.map Grid.ofRows
private theorem box11439_6_gram7_left_eq : splitChild? row11439Orientation.signs box11439_6_gram7_run0 0 0 3 5 (-143493566091693) false = box11439_6_gram7_left := by decide +kernel

private def box11439_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram7_run0 0 0 3 5 (-143493566091693) true).map Grid.toRows)
private def box11439_6_gram7_right : Option (Grid 12) := box11439_6_gram7_rightRows.map Grid.ofRows
private theorem box11439_6_gram7_right_eq : splitChild? row11439Orientation.signs box11439_6_gram7_run0 0 0 3 5 (-143493566091693) true = box11439_6_gram7_right := by decide +kernel

private def box11439_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram7_left.bind (run row11439Orientation.signs 6 0x312021a5a183513281505130))).map Grid.toRows)
private def box11439_6_gram8_run0 : Option (Grid 12) := box11439_6_gram8_run0Rows.map Grid.ofRows
private theorem box11439_6_gram8_run0_eq : (box11439_6_gram7_left.bind (run row11439Orientation.signs 6 0x312021a5a183513281505130)) = box11439_6_gram8_run0 := by decide +kernel

private theorem box11439_6_gram8_run : box11439_6_gram7_left.bind (run row11439Orientation.signs 6 0x312021a5a183513281505130) = box11439_6_gram8_run0 :=
  box11439_6_gram8_run0_eq

def box11439_6_gram8 : Tree 12 := .close 6 0x312021a5a183513281505130
private theorem box11439_6_gram8_checked : box11439_6_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram8_run (by decide +kernel)

private def box11439_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram7_right.bind (run row11439Orientation.signs 13 0x72a1a2712130321021a5a183a1728172a15282a587a385a3a753))).map Grid.toRows)
private def box11439_6_gram9_run0 : Option (Grid 12) := box11439_6_gram9_run0Rows.map Grid.ofRows
private theorem box11439_6_gram9_run0_eq : (box11439_6_gram7_right.bind (run row11439Orientation.signs 13 0x72a1a2712130321021a5a183a1728172a15282a587a385a3a753)) = box11439_6_gram9_run0 := by decide +kernel

private theorem box11439_6_gram9_run : box11439_6_gram7_right.bind (run row11439Orientation.signs 13 0x72a1a2712130321021a5a183a1728172a15282a587a385a3a753) = box11439_6_gram9_run0 :=
  box11439_6_gram9_run0_eq

def box11439_6_gram9 : Tree 12 := .close 13 0x72a1a2712130321021a5a183a1728172a15282a587a385a3a753
private theorem box11439_6_gram9_checked : box11439_6_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram9_run (by decide +kernel)

def box11439_6_gram7 : Tree 12 := .split 2 0x85a3a243 3 5 (-143493566091693) box11439_6_gram8 box11439_6_gram9
private theorem box11439_6_gram7_checked : box11439_6_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram7_run box11439_6_gram7_left_eq box11439_6_gram7_right_eq box11439_6_gram8_checked box11439_6_gram9_checked

def box11439_6_gram3 : Tree 12 := .split 11 0x51327032402182302130321021303210215085305310 3 10 (-161055490839832) box11439_6_gram4 box11439_6_gram7
private theorem box11439_6_gram3_checked : box11439_6_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram3_run box11439_6_gram3_left_eq box11439_6_gram3_right_eq box11439_6_gram4_checked box11439_6_gram7_checked

private def box11439_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram2_right.bind (run row11439Orientation.signs 3 0x53a885305310))).map Grid.toRows)
private def box11439_6_gram10_run0 : Option (Grid 12) := box11439_6_gram10_run0Rows.map Grid.ofRows
private theorem box11439_6_gram10_run0_eq : (box11439_6_gram2_right.bind (run row11439Orientation.signs 3 0x53a885305310)) = box11439_6_gram10_run0 := by decide +kernel

private theorem box11439_6_gram10_run : box11439_6_gram2_right.bind (run row11439Orientation.signs 3 0x53a885305310) = box11439_6_gram10_run0 :=
  box11439_6_gram10_run0_eq

def box11439_6_gram10 : Tree 12 := .close 3 0x53a885305310
private theorem box11439_6_gram10_checked : box11439_6_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram10_run (by decide +kernel)

def box11439_6_gram2 : Tree 12 := .split 38 0x50434031432053105043324140314320531040312130432050433241403121304320324140312130432032414031213043203241403121304320324140314320403121304320324140314320 0 5 (71954132290691) box11439_6_gram3 box11439_6_gram10
private theorem box11439_6_gram2_checked : box11439_6_gram2.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram2_run box11439_6_gram2_left_eq box11439_6_gram2_right_eq box11439_6_gram3_checked box11439_6_gram10_checked

private def box11439_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram1_right.bind (run row11439Orientation.signs 21 0xa354a2435043324140312130432042103241403121304320324140312130432040314320324140314320))).map Grid.toRows)
private def box11439_6_gram11_run0 : Option (Grid 12) := box11439_6_gram11_run0Rows.map Grid.ofRows
private theorem box11439_6_gram11_run0_eq : (box11439_6_gram1_right.bind (run row11439Orientation.signs 21 0xa354a2435043324140312130432042103241403121304320324140312130432040314320324140314320)) = box11439_6_gram11_run0 := by decide +kernel

private theorem box11439_6_gram11_run : box11439_6_gram1_right.bind (run row11439Orientation.signs 21 0xa354a2435043324140312130432042103241403121304320324140312130432040314320324140314320) = box11439_6_gram11_run0 :=
  box11439_6_gram11_run0_eq

private def box11439_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram11_run0 0 0 0 5 (71954132290691) false).map Grid.toRows)
private def box11439_6_gram11_left : Option (Grid 12) := box11439_6_gram11_leftRows.map Grid.ofRows
private theorem box11439_6_gram11_left_eq : splitChild? row11439Orientation.signs box11439_6_gram11_run0 0 0 0 5 (71954132290691) false = box11439_6_gram11_left := by decide +kernel

private def box11439_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram11_run0 0 0 0 5 (71954132290691) true).map Grid.toRows)
private def box11439_6_gram11_right : Option (Grid 12) := box11439_6_gram11_rightRows.map Grid.ofRows
private theorem box11439_6_gram11_right_eq : splitChild? row11439Orientation.signs box11439_6_gram11_run0 0 0 0 5 (71954132290691) true = box11439_6_gram11_right := by decide +kernel

private def box11439_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram11_left.bind (run row11439Orientation.signs 12 0x513240318230213043203210213032104031215043205310))).map Grid.toRows)
private def box11439_6_gram12_run0 : Option (Grid 12) := box11439_6_gram12_run0Rows.map Grid.ofRows
private theorem box11439_6_gram12_run0_eq : (box11439_6_gram11_left.bind (run row11439Orientation.signs 12 0x513240318230213043203210213032104031215043205310)) = box11439_6_gram12_run0 := by decide +kernel

private theorem box11439_6_gram12_run : box11439_6_gram11_left.bind (run row11439Orientation.signs 12 0x513240318230213043203210213032104031215043205310) = box11439_6_gram12_run0 :=
  box11439_6_gram12_run0_eq

private def box11439_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram12_run0 0 0 3 10 (-74563806273934) false).map Grid.toRows)
private def box11439_6_gram12_left : Option (Grid 12) := box11439_6_gram12_leftRows.map Grid.ofRows
private theorem box11439_6_gram12_left_eq : splitChild? row11439Orientation.signs box11439_6_gram12_run0 0 0 3 10 (-74563806273934) false = box11439_6_gram12_left := by decide +kernel

private def box11439_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram12_run0 0 0 3 10 (-74563806273934) true).map Grid.toRows)
private def box11439_6_gram12_right : Option (Grid 12) := box11439_6_gram12_rightRows.map Grid.ofRows
private theorem box11439_6_gram12_right_eq : splitChild? row11439Orientation.signs box11439_6_gram12_run0 0 0 3 10 (-74563806273934) true = box11439_6_gram12_right := by decide +kernel

private def box11439_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram12_left.bind (run row11439Orientation.signs 15 0xa372a73272a1a7212130321021a7a183a1728172a15282a587a385a3a753))).map Grid.toRows)
private def box11439_6_gram13_run0 : Option (Grid 12) := box11439_6_gram13_run0Rows.map Grid.ofRows
private theorem box11439_6_gram13_run0_eq : (box11439_6_gram12_left.bind (run row11439Orientation.signs 15 0xa372a73272a1a7212130321021a7a183a1728172a15282a587a385a3a753)) = box11439_6_gram13_run0 := by decide +kernel

private theorem box11439_6_gram13_run : box11439_6_gram12_left.bind (run row11439Orientation.signs 15 0xa372a73272a1a7212130321021a7a183a1728172a15282a587a385a3a753) = box11439_6_gram13_run0 :=
  box11439_6_gram13_run0_eq

def box11439_6_gram13 : Tree 12 := .close 15 0xa372a73272a1a7212130321021a7a183a1728172a15282a587a385a3a753
private theorem box11439_6_gram13_checked : box11439_6_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram13_run (by decide +kernel)

private def box11439_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram12_right.bind (run row11439Orientation.signs 7 0x312032a553a4a354a243a4324210))).map Grid.toRows)
private def box11439_6_gram14_run0 : Option (Grid 12) := box11439_6_gram14_run0Rows.map Grid.ofRows
private theorem box11439_6_gram14_run0_eq : (box11439_6_gram12_right.bind (run row11439Orientation.signs 7 0x312032a553a4a354a243a4324210)) = box11439_6_gram14_run0 := by decide +kernel

private theorem box11439_6_gram14_run : box11439_6_gram12_right.bind (run row11439Orientation.signs 7 0x312032a553a4a354a243a4324210) = box11439_6_gram14_run0 :=
  box11439_6_gram14_run0_eq

def box11439_6_gram14 : Tree 12 := .close 7 0x312032a553a4a354a243a4324210
private theorem box11439_6_gram14_checked : box11439_6_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram14_run (by decide +kernel)

def box11439_6_gram12 : Tree 12 := .split 12 0x513240318230213043203210213032104031215043205310 3 10 (-74563806273934) box11439_6_gram13 box11439_6_gram14
private theorem box11439_6_gram12_checked : box11439_6_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram12_run box11439_6_gram12_left_eq box11439_6_gram12_right_eq box11439_6_gram13_checked box11439_6_gram14_checked

private def box11439_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram11_right.bind (run row11439Orientation.signs 5 0xa043a052405240314350))).map Grid.toRows)
private def box11439_6_gram15_run0 : Option (Grid 12) := box11439_6_gram15_run0Rows.map Grid.ofRows
private theorem box11439_6_gram15_run0_eq : (box11439_6_gram11_right.bind (run row11439Orientation.signs 5 0xa043a052405240314350)) = box11439_6_gram15_run0 := by decide +kernel

private theorem box11439_6_gram15_run : box11439_6_gram11_right.bind (run row11439Orientation.signs 5 0xa043a052405240314350) = box11439_6_gram15_run0 :=
  box11439_6_gram15_run0_eq

def box11439_6_gram15 : Tree 12 := .close 5 0xa043a052405240314350
private theorem box11439_6_gram15_checked : box11439_6_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram15_run (by decide +kernel)

def box11439_6_gram11 : Tree 12 := .split 21 0xa354a2435043324140312130432042103241403121304320324140312130432040314320324140314320 0 5 (71954132290691) box11439_6_gram12 box11439_6_gram15
private theorem box11439_6_gram11_checked : box11439_6_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram11_run box11439_6_gram11_left_eq box11439_6_gram11_right_eq box11439_6_gram12_checked box11439_6_gram15_checked

def box11439_6_gram1 : Tree 12 := .split 1 0x4253 3 10 (-115737047192621) box11439_6_gram2 box11439_6_gram11
theorem box11439_6_gram1_checked : box11439_6_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram1_run box11439_6_gram1_left_eq box11439_6_gram1_right_eq box11439_6_gram2_checked box11439_6_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
