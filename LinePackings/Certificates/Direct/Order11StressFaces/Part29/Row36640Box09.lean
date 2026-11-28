module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36640 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36640_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36640Pattern row36640Cuts (198086519524310, 198516384590305)))).map Grid.toRows)
private def box36640_9_start : Option (Grid 11) := box36640_9_startRows.map Grid.ofRows
private theorem box36640_9_start_eq : (some (angleStart row36640Pattern row36640Cuts (198086519524310, 198516384590305))) = box36640_9_start := by decide +kernel

private def box36640_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_start.bind (run row36640Orientation.signs 4 0x9387879393879042))).map Grid.toRows)
private def box36640_9_gram0_run0 : Option (Grid 11) := box36640_9_gram0_run0Rows.map Grid.ofRows
private theorem box36640_9_gram0_run0_eq : (box36640_9_start.bind (run row36640Orientation.signs 4 0x9387879393879042)) = box36640_9_gram0_run0 := by decide +kernel

private theorem box36640_9_gram0_run : box36640_9_start.bind (run row36640Orientation.signs 4 0x9387879393879042) = box36640_9_gram0_run0 :=
  box36640_9_gram0_run0_eq

private def box36640_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram0_run0 0 0 4 5 (100485953602793) false).map Grid.toRows)
private def box36640_9_gram0_left : Option (Grid 11) := box36640_9_gram0_leftRows.map Grid.ofRows
private theorem box36640_9_gram0_left_eq : splitChild? row36640Orientation.signs box36640_9_gram0_run0 0 0 4 5 (100485953602793) false = box36640_9_gram0_left := by decide +kernel

private def box36640_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram0_run0 0 0 4 5 (100485953602793) true).map Grid.toRows)
private def box36640_9_gram0_right : Option (Grid 11) := box36640_9_gram0_rightRows.map Grid.ofRows
private theorem box36640_9_gram0_right_eq : splitChild? row36640Orientation.signs box36640_9_gram0_run0 0 0 4 5 (100485953602793) true = box36640_9_gram0_right := by decide +kernel

private theorem box36640_9_gram1_run : box36640_9_gram0_left.bind (run row36640Orientation.signs 0 0x0) = box36640_9_gram0_left :=
  run_from_zero row36640Orientation.signs 0 box36640_9_gram0_left

private def box36640_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram0_left 0 0 5 6 (100485953602793) false).map Grid.toRows)
private def box36640_9_gram1_left : Option (Grid 11) := box36640_9_gram1_leftRows.map Grid.ofRows
private theorem box36640_9_gram1_left_eq : splitChild? row36640Orientation.signs box36640_9_gram0_left 0 0 5 6 (100485953602793) false = box36640_9_gram1_left := by decide +kernel

private def box36640_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram0_left 0 0 5 6 (100485953602793) true).map Grid.toRows)
private def box36640_9_gram1_right : Option (Grid 11) := box36640_9_gram1_rightRows.map Grid.ofRows
private theorem box36640_9_gram1_right_eq : splitChild? row36640Orientation.signs box36640_9_gram0_left 0 0 5 6 (100485953602793) true = box36640_9_gram1_right := by decide +kernel

private def box36640_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram1_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_9_gram2_run0 : Option (Grid 11) := box36640_9_gram2_run0Rows.map Grid.ofRows
private theorem box36640_9_gram2_run0_eq : (box36640_9_gram1_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_9_gram2_run0 := by decide +kernel

private theorem box36640_9_gram2_run : box36640_9_gram1_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_9_gram2_run0 :=
  box36640_9_gram2_run0_eq

private def box36640_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram2_run0 0 0 4 5 (51470738109037) false).map Grid.toRows)
private def box36640_9_gram2_left : Option (Grid 11) := box36640_9_gram2_leftRows.map Grid.ofRows
private theorem box36640_9_gram2_left_eq : splitChild? row36640Orientation.signs box36640_9_gram2_run0 0 0 4 5 (51470738109037) false = box36640_9_gram2_left := by decide +kernel

private def box36640_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram2_run0 0 0 4 5 (51470738109037) true).map Grid.toRows)
private def box36640_9_gram2_right : Option (Grid 11) := box36640_9_gram2_rightRows.map Grid.ofRows
private theorem box36640_9_gram2_right_eq : splitChild? row36640Orientation.signs box36640_9_gram2_run0 0 0 4 5 (51470738109037) true = box36640_9_gram2_right := by decide +kernel

private def box36640_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram2_left.bind (run row36640Orientation.signs 8 0x90413120321092545491405150219154215454919154549121949154a452))).map Grid.toRows)
private def box36640_9_gram3_run0 : Option (Grid 11) := box36640_9_gram3_run0Rows.map Grid.ofRows
private theorem box36640_9_gram3_run0_eq : (box36640_9_gram2_left.bind (run row36640Orientation.signs 8 0x90413120321092545491405150219154215454919154549121949154a452)) = box36640_9_gram3_run0 := by decide +kernel

private def box36640_9_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram3_run0.bind (run row36640Orientation.signs 7 0x9041312032109254549140515021))).map Grid.toRows)
private def box36640_9_gram3_run8 : Option (Grid 11) := box36640_9_gram3_run8Rows.map Grid.ofRows
private theorem box36640_9_gram3_run8_eq : (box36640_9_gram3_run0.bind (run row36640Orientation.signs 7 0x9041312032109254549140515021)) = box36640_9_gram3_run8 := by decide +kernel

private theorem box36640_9_gram3_run : box36640_9_gram2_left.bind (run row36640Orientation.signs 15 0x90413120321092545491405150219154215454919154549121949154a452) = box36640_9_gram3_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x90413120321092545491405150219154215454919154549121949154a452 box36640_9_gram3_run0_eq (box36640_9_gram3_run8_eq)

private def box36640_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram3_run8 0 0 5 6 (51470738109037) false).map Grid.toRows)
private def box36640_9_gram3_left : Option (Grid 11) := box36640_9_gram3_leftRows.map Grid.ofRows
private theorem box36640_9_gram3_left_eq : splitChild? row36640Orientation.signs box36640_9_gram3_run8 0 0 5 6 (51470738109037) false = box36640_9_gram3_left := by decide +kernel

private def box36640_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram3_run8 0 0 5 6 (51470738109037) true).map Grid.toRows)
private def box36640_9_gram3_right : Option (Grid 11) := box36640_9_gram3_rightRows.map Grid.ofRows
private theorem box36640_9_gram3_right_eq : splitChild? row36640Orientation.signs box36640_9_gram3_run8 0 0 5 6 (51470738109037) true = box36640_9_gram3_right := by decide +kernel

private def box36640_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram3_left.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76187a982a971a9a265a165a964708365a2a0928092a062a452984282a9a265a96496549651))).map Grid.toRows)
private def box36640_9_gram4_run0 : Option (Grid 11) := box36640_9_gram4_run0Rows.map Grid.ofRows
private theorem box36640_9_gram4_run0_eq : (box36640_9_gram3_left.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76187a982a971a9a265a165a964708365a2a0928092a062a452984282a9a265a96496549651)) = box36640_9_gram4_run0 := by decide +kernel

private def box36640_9_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram4_run0.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76187a982a971a9a265a165a964708365a2a0928092))).map Grid.toRows)
private def box36640_9_gram4_run8 : Option (Grid 11) := box36640_9_gram4_run8Rows.map Grid.ofRows
private theorem box36640_9_gram4_run8_eq : (box36640_9_gram4_run0.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76187a982a971a9a265a165a964708365a2a0928092)) = box36640_9_gram4_run8 := by decide +kernel

private def box36640_9_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram4_run8.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76187a982a9))).map Grid.toRows)
private def box36640_9_gram4_run16 : Option (Grid 11) := box36640_9_gram4_run16Rows.map Grid.ofRows
private theorem box36640_9_gram4_run16_eq : (box36640_9_gram4_run8.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76187a982a9)) = box36640_9_gram4_run16 := by decide +kernel

private theorem box36640_9_gram4_run : box36640_9_gram3_left.bind (run row36640Orientation.signs 24 0x80738092984290a170a1a76187a982a971a9a265a165a964708365a2a0928092a062a452984282a9a265a96496549651) = box36640_9_gram4_run16 :=
  run_from_eq row36640Orientation.signs 8 16 0x80738092984290a170a1a76187a982a971a9a265a165a964708365a2a0928092a062a452984282a9a265a96496549651 box36640_9_gram4_run0_eq (run_from_eq row36640Orientation.signs 8 8 0x80738092984290a170a1a76187a982a971a9a265a165a964708365a2a0928092 box36640_9_gram4_run8_eq (box36640_9_gram4_run16_eq))

def box36640_9_gram4 : Tree 11 := .close 24 0x80738092984290a170a1a76187a982a971a9a265a165a964708365a2a0928092a062a452984282a9a265a96496549651
private theorem box36640_9_gram4_checked : box36640_9_gram4.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram4_run (by decide +kernel)

private def box36640_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram3_right.bind (run row36640Orientation.signs 6 0xa964a4656194965486549651))).map Grid.toRows)
private def box36640_9_gram5_run0 : Option (Grid 11) := box36640_9_gram5_run0Rows.map Grid.ofRows
private theorem box36640_9_gram5_run0_eq : (box36640_9_gram3_right.bind (run row36640Orientation.signs 6 0xa964a4656194965486549651)) = box36640_9_gram5_run0 := by decide +kernel

private theorem box36640_9_gram5_run : box36640_9_gram3_right.bind (run row36640Orientation.signs 6 0xa964a4656194965486549651) = box36640_9_gram5_run0 :=
  box36640_9_gram5_run0_eq

private def box36640_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram5_run0 0 0 5 6 (75978345855915) false).map Grid.toRows)
private def box36640_9_gram5_left : Option (Grid 11) := box36640_9_gram5_leftRows.map Grid.ofRows
private theorem box36640_9_gram5_left_eq : splitChild? row36640Orientation.signs box36640_9_gram5_run0 0 0 5 6 (75978345855915) false = box36640_9_gram5_left := by decide +kernel

private def box36640_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram5_run0 0 0 5 6 (75978345855915) true).map Grid.toRows)
private def box36640_9_gram5_right : Option (Grid 11) := box36640_9_gram5_rightRows.map Grid.ofRows
private theorem box36640_9_gram5_right_eq : splitChild? row36640Orientation.signs box36640_9_gram5_run0 0 0 5 6 (75978345855915) true = box36640_9_gram5_right := by decide +kernel

private def box36640_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram5_left.bind (run row36640Orientation.signs 8 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a0928092a052a761405150213120321082a971a982a6a465a26521656194a9649654))).map Grid.toRows)
private def box36640_9_gram6_run0 : Option (Grid 11) := box36640_9_gram6_run0Rows.map Grid.ofRows
private theorem box36640_9_gram6_run0_eq : (box36640_9_gram5_left.bind (run row36640Orientation.signs 8 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a0928092a052a761405150213120321082a971a982a6a465a26521656194a9649654)) = box36640_9_gram6_run0 := by decide +kernel

private def box36640_9_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram6_run0.bind (run row36640Orientation.signs 8 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a0928092a052a761405150213120321082a9))).map Grid.toRows)
private def box36640_9_gram6_run8 : Option (Grid 11) := box36640_9_gram6_run8Rows.map Grid.ofRows
private theorem box36640_9_gram6_run8_eq : (box36640_9_gram6_run0.bind (run row36640Orientation.signs 8 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a0928092a052a761405150213120321082a9)) = box36640_9_gram6_run8 := by decide +kernel

private def box36640_9_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram6_run8.bind (run row36640Orientation.signs 8 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a092))).map Grid.toRows)
private def box36640_9_gram6_run16 : Option (Grid 11) := box36640_9_gram6_run16Rows.map Grid.ofRows
private theorem box36640_9_gram6_run16_eq : (box36640_9_gram6_run8.bind (run row36640Orientation.signs 8 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a092)) = box36640_9_gram6_run16 := by decide +kernel

private def box36640_9_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram6_run16.bind (run row36640Orientation.signs 8 0x10a7a08370838073a092809270a1a371a76190413120))).map Grid.toRows)
private def box36640_9_gram6_run24 : Option (Grid 11) := box36640_9_gram6_run24Rows.map Grid.ofRows
private theorem box36640_9_gram6_run24_eq : (box36640_9_gram6_run16.bind (run row36640Orientation.signs 8 0x10a7a08370838073a092809270a1a371a76190413120)) = box36640_9_gram6_run24 := by decide +kernel

private def box36640_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram6_run24.bind (run row36640Orientation.signs 3 0x10a7a0837083))).map Grid.toRows)
private def box36640_9_gram6_run32 : Option (Grid 11) := box36640_9_gram6_run32Rows.map Grid.ofRows
private theorem box36640_9_gram6_run32_eq : (box36640_9_gram6_run24.bind (run row36640Orientation.signs 3 0x10a7a0837083)) = box36640_9_gram6_run32 := by decide +kernel

private theorem box36640_9_gram6_run : box36640_9_gram5_left.bind (run row36640Orientation.signs 35 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a0928092a052a761405150213120321082a971a982a6a465a26521656194a9649654) = box36640_9_gram6_run32 :=
  run_from_eq row36640Orientation.signs 8 27 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a0928092a052a761405150213120321082a971a982a6a465a26521656194a9649654 box36640_9_gram6_run0_eq (run_from_eq row36640Orientation.signs 8 19 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a0928092a052a761405150213120321082a9 box36640_9_gram6_run8_eq (run_from_eq row36640Orientation.signs 8 11 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a092 box36640_9_gram6_run16_eq (run_from_eq row36640Orientation.signs 8 3 0x10a7a08370838073a092809270a1a371a76190413120 box36640_9_gram6_run24_eq (box36640_9_gram6_run32_eq))))

def box36640_9_gram6 : Tree 11 := .close 35 0x10a7a08370838073a092809270a1a371a76190413120321087a982a971a9a398a098a964a0928092a052a761405150213120321082a971a982a6a465a26521656194a9649654
private theorem box36640_9_gram6_checked : box36640_9_gram6.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram6_run (by decide +kernel)

private def box36640_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram5_right.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a05240529051405150213120321082a982a642a6a465a265a1652165619496545061))).map Grid.toRows)
private def box36640_9_gram7_run0 : Option (Grid 11) := box36640_9_gram7_run0Rows.map Grid.ofRows
private theorem box36640_9_gram7_run0_eq : (box36640_9_gram5_right.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a05240529051405150213120321082a982a642a6a465a265a1652165619496545061)) = box36640_9_gram7_run0 := by decide +kernel

private def box36640_9_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram7_run0.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a05240529051405150213120321082a982a6))).map Grid.toRows)
private def box36640_9_gram7_run8 : Option (Grid 11) := box36640_9_gram7_run8Rows.map Grid.ofRows
private theorem box36640_9_gram7_run8_eq : (box36640_9_gram7_run0.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a05240529051405150213120321082a982a6)) = box36640_9_gram7_run8 := by decide +kernel

private def box36640_9_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram7_run8.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a052))).map Grid.toRows)
private def box36640_9_gram7_run16 : Option (Grid 11) := box36640_9_gram7_run16Rows.map Grid.ofRows
private theorem box36640_9_gram7_run16_eq : (box36640_9_gram7_run8.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a052)) = box36640_9_gram7_run16 := by decide +kernel

private def box36640_9_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram7_run16.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a76190418290))).map Grid.toRows)
private def box36640_9_gram7_run24 : Option (Grid 11) := box36640_9_gram7_run24Rows.map Grid.ofRows
private theorem box36640_9_gram7_run24_eq : (box36640_9_gram7_run16.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a76190418290)) = box36640_9_gram7_run24 := by decide +kernel

private def box36640_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram7_run24.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a083))).map Grid.toRows)
private def box36640_9_gram7_run32 : Option (Grid 11) := box36640_9_gram7_run32Rows.map Grid.ofRows
private theorem box36640_9_gram7_run32_eq : (box36640_9_gram7_run24.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a083)) = box36640_9_gram7_run32 := by decide +kernel

private def box36640_9_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram7_run32.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a9))).map Grid.toRows)
private def box36640_9_gram7_run40 : Option (Grid 11) := box36640_9_gram7_run40Rows.map Grid.ofRows
private theorem box36640_9_gram7_run40_eq : (box36640_9_gram7_run32.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a9)) = box36640_9_gram7_run40 := by decide +kernel

private def box36640_9_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram7_run40.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a7617561))).map Grid.toRows)
private def box36640_9_gram7_run48 : Option (Grid 11) := box36640_9_gram7_run48Rows.map Grid.ofRows
private theorem box36640_9_gram7_run48_eq : (box36640_9_gram7_run40.bind (run row36640Orientation.signs 8 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a7617561)) = box36640_9_gram7_run48 := by decide +kernel

private def box36640_9_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram7_run48.bind (run row36640Orientation.signs 8 0xa09790a5a983a08370838073875385928092))).map Grid.toRows)
private def box36640_9_gram7_run56 : Option (Grid 11) := box36640_9_gram7_run56Rows.map Grid.ofRows
private theorem box36640_9_gram7_run56_eq : (box36640_9_gram7_run48.bind (run row36640Orientation.signs 8 0xa09790a5a983a08370838073875385928092)) = box36640_9_gram7_run56 := by decide +kernel

private def box36640_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram7_run56.bind (run row36640Orientation.signs 1 0xa097))).map Grid.toRows)
private def box36640_9_gram7_run64 : Option (Grid 11) := box36640_9_gram7_run64Rows.map Grid.ofRows
private theorem box36640_9_gram7_run64_eq : (box36640_9_gram7_run56.bind (run row36640Orientation.signs 1 0xa097)) = box36640_9_gram7_run64 := by decide +kernel

private theorem box36640_9_gram7_run : box36640_9_gram5_right.bind (run row36640Orientation.signs 65 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a05240529051405150213120321082a982a642a6a465a265a1652165619496545061) = box36640_9_gram7_run64 :=
  run_from_eq row36640Orientation.signs 8 57 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a05240529051405150213120321082a982a642a6a465a265a1652165619496545061 box36640_9_gram7_run0_eq (run_from_eq row36640Orientation.signs 8 49 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a05240529051405150213120321082a982a6 box36640_9_gram7_run8_eq (run_from_eq row36640Orientation.signs 8 41 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a052 box36640_9_gram7_run16_eq (run_from_eq row36640Orientation.signs 8 33 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a76190418290 box36640_9_gram7_run24_eq (run_from_eq row36640Orientation.signs 8 25 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a083 box36640_9_gram7_run32_eq (run_from_eq row36640Orientation.signs 8 17 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a9 box36640_9_gram7_run40_eq (run_from_eq row36640Orientation.signs 8 9 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a7617561 box36640_9_gram7_run48_eq (run_from_eq row36640Orientation.signs 8 1 0xa09790a5a983a08370838073875385928092 box36640_9_gram7_run56_eq (box36640_9_gram7_run64_eq))))))))

def box36640_9_gram7 : Tree 11 := .close 65 0xa09790a5a983a0837083807387538592809298428542534290a170a1a371a761756153619341534171a082903120321071a943a8a3983298a098639793878793a08390837083a39280929382a761904182903120321082a971a9a96492548092a05240529051405150213120321082a982a642a6a465a265a1652165619496545061
private theorem box36640_9_gram7_checked : box36640_9_gram7.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram7_run (by decide +kernel)

def box36640_9_gram5 : Tree 11 := .split 6 0xa964a4656194965486549651 5 6 (75978345855915) box36640_9_gram6 box36640_9_gram7
private theorem box36640_9_gram5_checked : box36640_9_gram5.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram5_run box36640_9_gram5_left_eq box36640_9_gram5_right_eq box36640_9_gram6_checked box36640_9_gram7_checked

def box36640_9_gram3 : Tree 11 := .split 15 0x90413120321092545491405150219154215454919154549121949154a452 5 6 (51470738109037) box36640_9_gram4 box36640_9_gram5
private theorem box36640_9_gram3_checked : box36640_9_gram3.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram3_run box36640_9_gram3_left_eq box36640_9_gram3_right_eq box36640_9_gram4_checked box36640_9_gram5_checked

private def box36640_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram2_right.bind (run row36640Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box36640_9_gram8_run0 : Option (Grid 11) := box36640_9_gram8_run0Rows.map Grid.ofRows
private theorem box36640_9_gram8_run0_eq : (box36640_9_gram2_right.bind (run row36640Orientation.signs 2 0x21949154)) = box36640_9_gram8_run0 := by decide +kernel

private theorem box36640_9_gram8_run : box36640_9_gram2_right.bind (run row36640Orientation.signs 2 0x21949154) = box36640_9_gram8_run0 :=
  box36640_9_gram8_run0_eq

private def box36640_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram8_run0 0 0 5 6 (51470738109037) false).map Grid.toRows)
private def box36640_9_gram8_left : Option (Grid 11) := box36640_9_gram8_leftRows.map Grid.ofRows
private theorem box36640_9_gram8_left_eq : splitChild? row36640Orientation.signs box36640_9_gram8_run0 0 0 5 6 (51470738109037) false = box36640_9_gram8_left := by decide +kernel

private def box36640_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram8_run0 0 0 5 6 (51470738109037) true).map Grid.toRows)
private def box36640_9_gram8_right : Option (Grid 11) := box36640_9_gram8_rightRows.map Grid.ofRows
private theorem box36640_9_gram8_right_eq : splitChild? row36640Orientation.signs box36640_9_gram8_run0 0 0 5 6 (51470738109037) true = box36640_9_gram8_right := by decide +kernel

private def box36640_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram8_left.bind (run row36640Orientation.signs 8 0x31203210a06260525021216565a282a6a26565a2a2659651))).map Grid.toRows)
private def box36640_9_gram9_run0 : Option (Grid 11) := box36640_9_gram9_run0Rows.map Grid.ofRows
private theorem box36640_9_gram9_run0_eq : (box36640_9_gram8_left.bind (run row36640Orientation.signs 8 0x31203210a06260525021216565a282a6a26565a2a2659651)) = box36640_9_gram9_run0 := by decide +kernel

private def box36640_9_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram9_run0.bind (run row36640Orientation.signs 4 0x31203210a0626052))).map Grid.toRows)
private def box36640_9_gram9_run8 : Option (Grid 11) := box36640_9_gram9_run8Rows.map Grid.ofRows
private theorem box36640_9_gram9_run8_eq : (box36640_9_gram9_run0.bind (run row36640Orientation.signs 4 0x31203210a0626052)) = box36640_9_gram9_run8 := by decide +kernel

private theorem box36640_9_gram9_run : box36640_9_gram8_left.bind (run row36640Orientation.signs 12 0x31203210a06260525021216565a282a6a26565a2a2659651) = box36640_9_gram9_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x31203210a06260525021216565a282a6a26565a2a2659651 box36640_9_gram9_run0_eq (box36640_9_gram9_run8_eq)

private def box36640_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram9_run8 0 0 4 5 (75978345855915) false).map Grid.toRows)
private def box36640_9_gram9_left : Option (Grid 11) := box36640_9_gram9_leftRows.map Grid.ofRows
private theorem box36640_9_gram9_left_eq : splitChild? row36640Orientation.signs box36640_9_gram9_run8 0 0 4 5 (75978345855915) false = box36640_9_gram9_left := by decide +kernel

private def box36640_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram9_run8 0 0 4 5 (75978345855915) true).map Grid.toRows)
private def box36640_9_gram9_right : Option (Grid 11) := box36640_9_gram9_rightRows.map Grid.ofRows
private theorem box36640_9_gram9_right_eq : splitChild? row36640Orientation.signs box36640_9_gram9_run8 0 0 4 5 (75978345855915) true = box36640_9_gram9_right := by decide +kernel

private def box36640_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram9_left.bind (run row36640Orientation.signs 8 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a0928092984290a170a1904182a971a942a6a465a1657194a964965491546154a452))).map Grid.toRows)
private def box36640_9_gram10_run0 : Option (Grid 11) := box36640_9_gram10_run0Rows.map Grid.ofRows
private theorem box36640_9_gram10_run0_eq : (box36640_9_gram9_left.bind (run row36640Orientation.signs 8 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a0928092984290a170a1904182a971a942a6a465a1657194a964965491546154a452)) = box36640_9_gram10_run0 := by decide +kernel

private def box36640_9_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram10_run0.bind (run row36640Orientation.signs 8 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a0928092984290a170a1904182a971a942a6))).map Grid.toRows)
private def box36640_9_gram10_run8 : Option (Grid 11) := box36640_9_gram10_run8Rows.map Grid.ofRows
private theorem box36640_9_gram10_run8_eq : (box36640_9_gram10_run0.bind (run row36640Orientation.signs 8 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a0928092984290a170a1904182a971a942a6)) = box36640_9_gram10_run8 := by decide +kernel

private def box36640_9_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram10_run8.bind (run row36640Orientation.signs 8 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a092))).map Grid.toRows)
private def box36640_9_gram10_run16 : Option (Grid 11) := box36640_9_gram10_run16Rows.map Grid.ofRows
private theorem box36640_9_gram10_run16_eq : (box36640_9_gram10_run8.bind (run row36640Orientation.signs 8 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a092)) = box36640_9_gram10_run16 := by decide +kernel

private def box36640_9_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram10_run16.bind (run row36640Orientation.signs 8 0xa761a73171a03120321071a931a9a398))).map Grid.toRows)
private def box36640_9_gram10_run24 : Option (Grid 11) := box36640_9_gram10_run24Rows.map Grid.ofRows
private theorem box36640_9_gram10_run24_eq : (box36640_9_gram10_run16.bind (run row36640Orientation.signs 8 0xa761a73171a03120321071a931a9a398)) = box36640_9_gram10_run24 := by decide +kernel

private theorem box36640_9_gram10_run : box36640_9_gram9_left.bind (run row36640Orientation.signs 32 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a0928092984290a170a1904182a971a942a6a465a1657194a964965491546154a452) = box36640_9_gram10_run24 :=
  run_from_eq row36640Orientation.signs 8 24 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a0928092984290a170a1904182a971a942a6a465a1657194a964965491546154a452 box36640_9_gram10_run0_eq (run_from_eq row36640Orientation.signs 8 16 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a0928092984290a170a1904182a971a942a6 box36640_9_gram10_run8_eq (run_from_eq row36640Orientation.signs 8 8 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a092 box36640_9_gram10_run16_eq (box36640_9_gram10_run24_eq)))

def box36640_9_gram10 : Tree 11 := .close 32 0xa761a73171a03120321071a931a9a3983298a098a9642154908370838073a0928092984290a170a1904182a971a942a6a465a1657194a964965491546154a452
private theorem box36640_9_gram10_checked : box36640_9_gram10.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram10_run (by decide +kernel)

private def box36640_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram9_right.bind (run row36640Orientation.signs 8 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6a465a16571946194a96496549154a452))).map Grid.toRows)
private def box36640_9_gram11_run0 : Option (Grid 11) := box36640_9_gram11_run0Rows.map Grid.ofRows
private theorem box36640_9_gram11_run0_eq : (box36640_9_gram9_right.bind (run row36640Orientation.signs 8 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6a465a16571946194a96496549154a452)) = box36640_9_gram11_run0 := by decide +kernel

private def box36640_9_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram11_run0.bind (run row36640Orientation.signs 8 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6))).map Grid.toRows)
private def box36640_9_gram11_run8 : Option (Grid 11) := box36640_9_gram11_run8Rows.map Grid.ofRows
private theorem box36640_9_gram11_run8_eq : (box36640_9_gram11_run0.bind (run row36640Orientation.signs 8 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6)) = box36640_9_gram11_run8 := by decide +kernel

private def box36640_9_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram11_run8.bind (run row36640Orientation.signs 8 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964))).map Grid.toRows)
private def box36640_9_gram11_run16 : Option (Grid 11) := box36640_9_gram11_run16Rows.map Grid.ofRows
private theorem box36640_9_gram11_run16_eq : (box36640_9_gram11_run8.bind (run row36640Orientation.signs 8 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964)) = box36640_9_gram11_run16 := by decide +kernel

private def box36640_9_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram11_run16.bind (run row36640Orientation.signs 8 0x65949643439293824382984263a163717130))).map Grid.toRows)
private def box36640_9_gram11_run24 : Option (Grid 11) := box36640_9_gram11_run24Rows.map Grid.ofRows
private theorem box36640_9_gram11_run24_eq : (box36640_9_gram11_run16.bind (run row36640Orientation.signs 8 0x65949643439293824382984263a163717130)) = box36640_9_gram11_run24 := by decide +kernel

private def box36640_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram11_run24.bind (run row36640Orientation.signs 1 0x6594))).map Grid.toRows)
private def box36640_9_gram11_run32 : Option (Grid 11) := box36640_9_gram11_run32Rows.map Grid.ofRows
private theorem box36640_9_gram11_run32_eq : (box36640_9_gram11_run24.bind (run row36640Orientation.signs 1 0x6594)) = box36640_9_gram11_run32 := by decide +kernel

private theorem box36640_9_gram11_run : box36640_9_gram9_right.bind (run row36640Orientation.signs 33 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6a465a16571946194a96496549154a452) = box36640_9_gram11_run32 :=
  run_from_eq row36640Orientation.signs 8 25 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6a465a16571946194a96496549154a452 box36640_9_gram11_run0_eq (run_from_eq row36640Orientation.signs 8 17 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6 box36640_9_gram11_run8_eq (run_from_eq row36640Orientation.signs 8 9 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964 box36640_9_gram11_run16_eq (run_from_eq row36640Orientation.signs 8 1 0x65949643439293824382984263a163717130 box36640_9_gram11_run24_eq (box36640_9_gram11_run32_eq))))

def box36640_9_gram11 : Tree 11 := .close 33 0x65949643439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6a465a16571946194a96496549154a452
private theorem box36640_9_gram11_checked : box36640_9_gram11.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram11_run (by decide +kernel)

def box36640_9_gram9 : Tree 11 := .split 12 0x31203210a06260525021216565a282a6a26565a2a2659651 4 5 (75978345855915) box36640_9_gram10 box36640_9_gram11
private theorem box36640_9_gram9_checked : box36640_9_gram9.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram9_run box36640_9_gram9_left_eq box36640_9_gram9_right_eq box36640_9_gram10_checked box36640_9_gram11_checked

private theorem box36640_9_gram12_run : box36640_9_gram8_right.bind (run row36640Orientation.signs 0 0x0) = box36640_9_gram8_right :=
  run_from_zero row36640Orientation.signs 0 box36640_9_gram8_right

private def box36640_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram8_right 0 0 4 5 (75978345855915) false).map Grid.toRows)
private def box36640_9_gram12_left : Option (Grid 11) := box36640_9_gram12_leftRows.map Grid.ofRows
private theorem box36640_9_gram12_left_eq : splitChild? row36640Orientation.signs box36640_9_gram8_right 0 0 4 5 (75978345855915) false = box36640_9_gram12_left := by decide +kernel

private def box36640_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram8_right 0 0 4 5 (75978345855915) true).map Grid.toRows)
private def box36640_9_gram12_right : Option (Grid 11) := box36640_9_gram12_rightRows.map Grid.ofRows
private theorem box36640_9_gram12_right_eq : splitChild? row36640Orientation.signs box36640_9_gram8_right 0 0 4 5 (75978345855915) true = box36640_9_gram12_right := by decide +kernel

private def box36640_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram12_left.bind (run row36640Orientation.signs 8 0x96513120321082a6865491542154a452))).map Grid.toRows)
private def box36640_9_gram13_run0 : Option (Grid 11) := box36640_9_gram13_run0Rows.map Grid.ofRows
private theorem box36640_9_gram13_run0_eq : (box36640_9_gram12_left.bind (run row36640Orientation.signs 8 0x96513120321082a6865491542154a452)) = box36640_9_gram13_run0 := by decide +kernel

private theorem box36640_9_gram13_run : box36640_9_gram12_left.bind (run row36640Orientation.signs 8 0x96513120321082a6865491542154a452) = box36640_9_gram13_run0 :=
  box36640_9_gram13_run0_eq

private def box36640_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram13_run0 0 0 5 6 (75978345855915) false).map Grid.toRows)
private def box36640_9_gram13_left : Option (Grid 11) := box36640_9_gram13_leftRows.map Grid.ofRows
private theorem box36640_9_gram13_left_eq : splitChild? row36640Orientation.signs box36640_9_gram13_run0 0 0 5 6 (75978345855915) false = box36640_9_gram13_left := by decide +kernel

private def box36640_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram13_run0 0 0 5 6 (75978345855915) true).map Grid.toRows)
private def box36640_9_gram13_right : Option (Grid 11) := box36640_9_gram13_rightRows.map Grid.ofRows
private theorem box36640_9_gram13_right_eq : splitChild? row36640Orientation.signs box36640_9_gram13_run0 0 0 5 6 (75978345855915) true = box36640_9_gram13_right := by decide +kernel

private def box36640_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram13_left.bind (run row36640Orientation.signs 8 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120321032983120321082a971a9a3987194a96442a67496a465a265216561949654))).map Grid.toRows)
private def box36640_9_gram14_run0 : Option (Grid 11) := box36640_9_gram14_run0Rows.map Grid.ofRows
private theorem box36640_9_gram14_run0_eq : (box36640_9_gram13_left.bind (run row36640Orientation.signs 8 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120321032983120321082a971a9a3987194a96442a67496a465a265216561949654)) = box36640_9_gram14_run0 := by decide +kernel

private def box36640_9_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram14_run0.bind (run row36640Orientation.signs 8 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120321032983120321082a971a9a3987194))).map Grid.toRows)
private def box36640_9_gram14_run8 : Option (Grid 11) := box36640_9_gram14_run8Rows.map Grid.ofRows
private theorem box36640_9_gram14_run8_eq : (box36640_9_gram14_run0.bind (run row36640Orientation.signs 8 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120321032983120321082a971a9a3987194)) = box36640_9_gram14_run8 := by decide +kernel

private def box36640_9_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram14_run8.bind (run row36640Orientation.signs 8 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120))).map Grid.toRows)
private def box36640_9_gram14_run16 : Option (Grid 11) := box36640_9_gram14_run16Rows.map Grid.ofRows
private theorem box36640_9_gram14_run16_eq : (box36640_9_gram14_run8.bind (run row36640Orientation.signs 8 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120)) = box36640_9_gram14_run16 := by decide +kernel

private def box36640_9_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram14_run16.bind (run row36640Orientation.signs 8 0x964343a863979364a36143a863979342a36131203210))).map Grid.toRows)
private def box36640_9_gram14_run24 : Option (Grid 11) := box36640_9_gram14_run24Rows.map Grid.ofRows
private theorem box36640_9_gram14_run24_eq : (box36640_9_gram14_run16.bind (run row36640Orientation.signs 8 0x964343a863979364a36143a863979342a36131203210)) = box36640_9_gram14_run24 := by decide +kernel

private def box36640_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram14_run24.bind (run row36640Orientation.signs 3 0x964343a86397))).map Grid.toRows)
private def box36640_9_gram14_run32 : Option (Grid 11) := box36640_9_gram14_run32Rows.map Grid.ofRows
private theorem box36640_9_gram14_run32_eq : (box36640_9_gram14_run24.bind (run row36640Orientation.signs 3 0x964343a86397)) = box36640_9_gram14_run32 := by decide +kernel

private theorem box36640_9_gram14_run : box36640_9_gram13_left.bind (run row36640Orientation.signs 35 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120321032983120321082a971a9a3987194a96442a67496a465a265216561949654) = box36640_9_gram14_run32 :=
  run_from_eq row36640Orientation.signs 8 27 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120321032983120321082a971a9a3987194a96442a67496a465a265216561949654 box36640_9_gram14_run0_eq (run_from_eq row36640Orientation.signs 8 19 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120321032983120321082a971a9a3987194 box36640_9_gram14_run8_eq (run_from_eq row36640Orientation.signs 8 11 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120 box36640_9_gram14_run16_eq (run_from_eq row36640Orientation.signs 8 3 0x964343a863979364a36143a863979342a36131203210 box36640_9_gram14_run24_eq (box36640_9_gram14_run32_eq))))

def box36640_9_gram14 : Tree 11 := .close 35 0x964343a863979364a36143a863979342a3613120321043a832986397938787a393a1a3713120321032983120321082a971a9a3987194a96442a67496a465a265216561949654
private theorem box36640_9_gram14_checked : box36640_9_gram14.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram14_run (by decide +kernel)

private def box36640_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram13_right.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210938742a6a96487a3a392a452a9423120321042a6a465a265a165216561949654))).map Grid.toRows)
private def box36640_9_gram15_run0 : Option (Grid 11) := box36640_9_gram15_run0Rows.map Grid.ofRows
private theorem box36640_9_gram15_run0_eq : (box36640_9_gram13_right.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210938742a6a96487a3a392a452a9423120321042a6a465a265a165216561949654)) = box36640_9_gram15_run0 := by decide +kernel

private def box36640_9_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram15_run0.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210938742a6a96487a3a392a452a9423120))).map Grid.toRows)
private def box36640_9_gram15_run8 : Option (Grid 11) := box36640_9_gram15_run8Rows.map Grid.ofRows
private theorem box36640_9_gram15_run8_eq : (box36640_9_gram15_run0.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210938742a6a96487a3a392a452a9423120)) = box36640_9_gram15_run8 := by decide +kernel

private def box36640_9_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram15_run8.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210))).map Grid.toRows)
private def box36640_9_gram15_run16 : Option (Grid 11) := box36640_9_gram15_run16Rows.map Grid.ofRows
private theorem box36640_9_gram15_run16_eq : (box36640_9_gram15_run8.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210)) = box36640_9_gram15_run16 := by decide +kernel

private def box36640_9_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram15_run16.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a4529342))).map Grid.toRows)
private def box36640_9_gram15_run24 : Option (Grid 11) := box36640_9_gram15_run24Rows.map Grid.ofRows
private theorem box36640_9_gram15_run24_eq : (box36640_9_gram15_run16.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a4529342)) = box36640_9_gram15_run24 := by decide +kernel

private def box36640_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram15_run24.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a86397))).map Grid.toRows)
private def box36640_9_gram15_run32 : Option (Grid 11) := box36640_9_gram15_run32Rows.map Grid.ofRows
private theorem box36640_9_gram15_run32_eq : (box36640_9_gram15_run24.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a86397)) = box36640_9_gram15_run32 := by decide +kernel

private def box36640_9_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram15_run32.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a863979387))).map Grid.toRows)
private def box36640_9_gram15_run40 : Option (Grid 11) := box36640_9_gram15_run40Rows.map Grid.ofRows
private theorem box36640_9_gram15_run40_eq : (box36640_9_gram15_run32.bind (run row36640Orientation.signs 8 0x964343a86397a3879364a452a36143a863979387)) = box36640_9_gram15_run40 := by decide +kernel

private def box36640_9_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram15_run40.bind (run row36640Orientation.signs 2 0x964343a8))).map Grid.toRows)
private def box36640_9_gram15_run48 : Option (Grid 11) := box36640_9_gram15_run48Rows.map Grid.ofRows
private theorem box36640_9_gram15_run48_eq : (box36640_9_gram15_run40.bind (run row36640Orientation.signs 2 0x964343a8)) = box36640_9_gram15_run48 := by decide +kernel

private theorem box36640_9_gram15_run : box36640_9_gram13_right.bind (run row36640Orientation.signs 50 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210938742a6a96487a3a392a452a9423120321042a6a465a265a165216561949654) = box36640_9_gram15_run48 :=
  run_from_eq row36640Orientation.signs 8 42 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210938742a6a96487a3a392a452a9423120321042a6a465a265a165216561949654 box36640_9_gram15_run0_eq (run_from_eq row36640Orientation.signs 8 34 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210938742a6a96487a3a392a452a9423120 box36640_9_gram15_run8_eq (run_from_eq row36640Orientation.signs 8 26 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210 box36640_9_gram15_run16_eq (run_from_eq row36640Orientation.signs 8 18 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a4529342 box36640_9_gram15_run24_eq (run_from_eq row36640Orientation.signs 8 10 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a86397 box36640_9_gram15_run32_eq (run_from_eq row36640Orientation.signs 8 2 0x964343a86397a3879364a452a36143a863979387 box36640_9_gram15_run40_eq (box36640_9_gram15_run48_eq))))))

def box36640_9_gram15 : Tree 11 := .close 50 0x964343a86397a3879364a452a36143a86397938742a68793a4529342a361312043a8639742a69342a361321043a86397a45293423120321043a842a6a392a45231203210938742a6a96487a3a392a452a9423120321042a6a465a265a165216561949654
private theorem box36640_9_gram15_checked : box36640_9_gram15.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram15_run (by decide +kernel)

def box36640_9_gram13 : Tree 11 := .split 8 0x96513120321082a6865491542154a452 5 6 (75978345855915) box36640_9_gram14 box36640_9_gram15
private theorem box36640_9_gram13_checked : box36640_9_gram13.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram13_run box36640_9_gram13_left_eq box36640_9_gram13_right_eq box36640_9_gram14_checked box36640_9_gram15_checked

private def box36640_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram12_right.bind (run row36640Orientation.signs 3 0x82a686549154))).map Grid.toRows)
private def box36640_9_gram16_run0 : Option (Grid 11) := box36640_9_gram16_run0Rows.map Grid.ofRows
private theorem box36640_9_gram16_run0_eq : (box36640_9_gram12_right.bind (run row36640Orientation.signs 3 0x82a686549154)) = box36640_9_gram16_run0 := by decide +kernel

private theorem box36640_9_gram16_run : box36640_9_gram12_right.bind (run row36640Orientation.signs 3 0x82a686549154) = box36640_9_gram16_run0 :=
  box36640_9_gram16_run0_eq

private def box36640_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram16_run0 0 0 5 6 (75978345855915) false).map Grid.toRows)
private def box36640_9_gram16_left : Option (Grid 11) := box36640_9_gram16_leftRows.map Grid.ofRows
private theorem box36640_9_gram16_left_eq : splitChild? row36640Orientation.signs box36640_9_gram16_run0 0 0 5 6 (75978345855915) false = box36640_9_gram16_left := by decide +kernel

private def box36640_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram16_run0 0 0 5 6 (75978345855915) true).map Grid.toRows)
private def box36640_9_gram16_right : Option (Grid 11) := box36640_9_gram16_rightRows.map Grid.ofRows
private theorem box36640_9_gram16_right_eq : splitChild? row36640Orientation.signs box36640_9_gram16_run0 0 0 5 6 (75978345855915) true = box36640_9_gram16_right := by decide +kernel

private def box36640_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram16_left.bind (run row36640Orientation.signs 8 0x31203210a46521656194a4529651312032107465a265426571652165619496549651))).map Grid.toRows)
private def box36640_9_gram17_run0 : Option (Grid 11) := box36640_9_gram17_run0Rows.map Grid.ofRows
private theorem box36640_9_gram17_run0_eq : (box36640_9_gram16_left.bind (run row36640Orientation.signs 8 0x31203210a46521656194a4529651312032107465a265426571652165619496549651)) = box36640_9_gram17_run0 := by decide +kernel

private def box36640_9_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram17_run0.bind (run row36640Orientation.signs 8 0x31203210a46521656194a452965131203210))).map Grid.toRows)
private def box36640_9_gram17_run8 : Option (Grid 11) := box36640_9_gram17_run8Rows.map Grid.ofRows
private theorem box36640_9_gram17_run8_eq : (box36640_9_gram17_run0.bind (run row36640Orientation.signs 8 0x31203210a46521656194a452965131203210)) = box36640_9_gram17_run8 := by decide +kernel

private def box36640_9_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram17_run8.bind (run row36640Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36640_9_gram17_run16 : Option (Grid 11) := box36640_9_gram17_run16Rows.map Grid.ofRows
private theorem box36640_9_gram17_run16_eq : (box36640_9_gram17_run8.bind (run row36640Orientation.signs 1 0x3120)) = box36640_9_gram17_run16 := by decide +kernel

private theorem box36640_9_gram17_run : box36640_9_gram16_left.bind (run row36640Orientation.signs 17 0x31203210a46521656194a4529651312032107465a265426571652165619496549651) = box36640_9_gram17_run16 :=
  run_from_eq row36640Orientation.signs 8 9 0x31203210a46521656194a4529651312032107465a265426571652165619496549651 box36640_9_gram17_run0_eq (run_from_eq row36640Orientation.signs 8 1 0x31203210a46521656194a452965131203210 box36640_9_gram17_run8_eq (box36640_9_gram17_run16_eq))

private def box36640_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram17_run16 0 0 4 5 (88232149729354) false).map Grid.toRows)
private def box36640_9_gram17_left : Option (Grid 11) := box36640_9_gram17_leftRows.map Grid.ofRows
private theorem box36640_9_gram17_left_eq : splitChild? row36640Orientation.signs box36640_9_gram17_run16 0 0 4 5 (88232149729354) false = box36640_9_gram17_left := by decide +kernel

private def box36640_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram17_run16 0 0 4 5 (88232149729354) true).map Grid.toRows)
private def box36640_9_gram17_right : Option (Grid 11) := box36640_9_gram17_rightRows.map Grid.ofRows
private theorem box36640_9_gram17_right_eq : splitChild? row36640Orientation.signs box36640_9_gram17_run16 0 0 4 5 (88232149729354) true = box36640_9_gram17_right := by decide +kernel

private def box36640_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram17_left.bind (run row36640Orientation.signs 8 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062a05260525042a37140519041502142a67196a465a16521657194619496549154))).map Grid.toRows)
private def box36640_9_gram18_run0 : Option (Grid 11) := box36640_9_gram18_run0Rows.map Grid.ofRows
private theorem box36640_9_gram18_run0_eq : (box36640_9_gram17_left.bind (run row36640Orientation.signs 8 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062a05260525042a37140519041502142a67196a465a16521657194619496549154)) = box36640_9_gram18_run0 := by decide +kernel

private def box36640_9_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram18_run0.bind (run row36640Orientation.signs 8 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062a05260525042a37140519041502142a6))).map Grid.toRows)
private def box36640_9_gram18_run8 : Option (Grid 11) := box36640_9_gram18_run8Rows.map Grid.ofRows
private theorem box36640_9_gram18_run8_eq : (box36640_9_gram18_run0.bind (run row36640Orientation.signs 8 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062a05260525042a37140519041502142a6)) = box36640_9_gram18_run8 := by decide +kernel

private def box36640_9_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram18_run8.bind (run row36640Orientation.signs 8 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062))).map Grid.toRows)
private def box36640_9_gram18_run16 : Option (Grid 11) := box36640_9_gram18_run16Rows.map Grid.ofRows
private theorem box36640_9_gram18_run16_eq : (box36640_9_gram18_run8.bind (run row36640Orientation.signs 8 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062)) = box36640_9_gram18_run16 := by decide +kernel

private def box36640_9_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram18_run16.bind (run row36640Orientation.signs 8 0xa48343924382a36182903290312032986397938787939073934290a170a1))).map Grid.toRows)
private def box36640_9_gram18_run24 : Option (Grid 11) := box36640_9_gram18_run24Rows.map Grid.ofRows
private theorem box36640_9_gram18_run24_eq : (box36640_9_gram18_run16.bind (run row36640Orientation.signs 8 0xa48343924382a36182903290312032986397938787939073934290a170a1)) = box36640_9_gram18_run24 := by decide +kernel

private def box36640_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram18_run24.bind (run row36640Orientation.signs 7 0xa48343924382a361829032903120))).map Grid.toRows)
private def box36640_9_gram18_run32 : Option (Grid 11) := box36640_9_gram18_run32Rows.map Grid.ofRows
private theorem box36640_9_gram18_run32_eq : (box36640_9_gram18_run24.bind (run row36640Orientation.signs 7 0xa48343924382a361829032903120)) = box36640_9_gram18_run32 := by decide +kernel

private theorem box36640_9_gram18_run : box36640_9_gram17_left.bind (run row36640Orientation.signs 39 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062a05260525042a37140519041502142a67196a465a16521657194619496549154) = box36640_9_gram18_run32 :=
  run_from_eq row36640Orientation.signs 8 31 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062a05260525042a37140519041502142a67196a465a16521657194619496549154 box36640_9_gram18_run0_eq (run_from_eq row36640Orientation.signs 8 23 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062a05260525042a37140519041502142a6 box36640_9_gram18_run8_eq (run_from_eq row36640Orientation.signs 8 15 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062 box36640_9_gram18_run16_eq (run_from_eq row36640Orientation.signs 8 7 0xa48343924382a36182903290312032986397938787939073934290a170a1 box36640_9_gram18_run24_eq (box36640_9_gram18_run32_eq))))

def box36640_9_gram18 : Tree 11 := .close 39 0xa48343924382a36182903290312032986397938787939073934290a170a1321082a931a943a8a398a9649254a062a05260525042a37140519041502142a67196a465a16521657194619496549154
private theorem box36640_9_gram18_checked : box36640_9_gram18.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram18_run (by decide +kernel)

private def box36640_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram17_right.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196a465a165216571946194a964986496548654925482549154a062605290515021))).map Grid.toRows)
private def box36640_9_gram19_run0 : Option (Grid 11) := box36640_9_gram19_run0Rows.map Grid.ofRows
private theorem box36640_9_gram19_run0_eq : (box36640_9_gram17_right.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196a465a165216571946194a964986496548654925482549154a062605290515021)) = box36640_9_gram19_run0 := by decide +kernel

private def box36640_9_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram19_run0.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196a465a165216571946194a96498649654))).map Grid.toRows)
private def box36640_9_gram19_run8 : Option (Grid 11) := box36640_9_gram19_run8Rows.map Grid.ofRows
private theorem box36640_9_gram19_run8_eq : (box36640_9_gram19_run0.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196a465a165216571946194a96498649654)) = box36640_9_gram19_run8 := by decide +kernel

private def box36640_9_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram19_run8.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196))).map Grid.toRows)
private def box36640_9_gram19_run16 : Option (Grid 11) := box36640_9_gram19_run16Rows.map Grid.ofRows
private theorem box36640_9_gram19_run16_eq : (box36640_9_gram19_run8.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196)) = box36640_9_gram19_run16 := by decide +kernel

private def box36640_9_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram19_run16.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a371936196519021))).map Grid.toRows)
private def box36640_9_gram19_run24 : Option (Grid 11) := box36640_9_gram19_run24Rows.map Grid.ofRows
private theorem box36640_9_gram19_run24_eq : (box36640_9_gram19_run16.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a371936196519021)) = box36640_9_gram19_run24 := by decide +kernel

private def box36640_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram19_run24.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a96498649254))).map Grid.toRows)
private def box36640_9_gram19_run32 : Option (Grid 11) := box36640_9_gram19_run32Rows.map Grid.ofRows
private theorem box36640_9_gram19_run32_eq : (box36640_9_gram19_run24.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a96498649254)) = box36640_9_gram19_run32 := by decide +kernel

private def box36640_9_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram19_run32.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a39832986397))).map Grid.toRows)
private def box36640_9_gram19_run40 : Option (Grid 11) := box36640_9_gram19_run40Rows.map Grid.ofRows
private theorem box36640_9_gram19_run40_eq : (box36640_9_gram19_run32.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a39832986397)) = box36640_9_gram19_run40 := by decide +kernel

private def box36640_9_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram19_run40.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a3619651902182903290))).map Grid.toRows)
private def box36640_9_gram19_run48 : Option (Grid 11) := box36640_9_gram19_run48Rows.map Grid.ofRows
private theorem box36640_9_gram19_run48_eq : (box36640_9_gram19_run40.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392984293426371a3619651902182903290)) = box36640_9_gram19_run48 := by decide +kernel

private def box36640_9_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram19_run48.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392))).map Grid.toRows)
private def box36640_9_gram19_run56 : Option (Grid 11) := box36640_9_gram19_run56Rows.map Grid.ofRows
private theorem box36640_9_gram19_run56_eq : (box36640_9_gram19_run48.bind (run row36640Orientation.signs 8 0x209882a686a49864869382938093a48390734392)) = box36640_9_gram19_run56 := by decide +kernel

private def box36640_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram19_run56.bind (run row36640Orientation.signs 2 0x209882a6))).map Grid.toRows)
private def box36640_9_gram19_run64 : Option (Grid 11) := box36640_9_gram19_run64Rows.map Grid.ofRows
private theorem box36640_9_gram19_run64_eq : (box36640_9_gram19_run56.bind (run row36640Orientation.signs 2 0x209882a6)) = box36640_9_gram19_run64 := by decide +kernel

private theorem box36640_9_gram19_run : box36640_9_gram17_right.bind (run row36640Orientation.signs 66 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196a465a165216571946194a964986496548654925482549154a062605290515021) = box36640_9_gram19_run64 :=
  run_from_eq row36640Orientation.signs 8 58 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196a465a165216571946194a964986496548654925482549154a062605290515021 box36640_9_gram19_run0_eq (run_from_eq row36640Orientation.signs 8 50 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196a465a165216571946194a96498649654 box36640_9_gram19_run8_eq (run_from_eq row36640Orientation.signs 8 42 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196 box36640_9_gram19_run16_eq (run_from_eq row36640Orientation.signs 8 34 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a371936196519021 box36640_9_gram19_run24_eq (run_from_eq row36640Orientation.signs 8 26 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a96498649254 box36640_9_gram19_run32_eq (run_from_eq row36640Orientation.signs 8 18 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a39832986397 box36640_9_gram19_run40_eq (run_from_eq row36640Orientation.signs 8 10 0x209882a686a49864869382938093a48390734392984293426371a3619651902182903290 box36640_9_gram19_run48_eq (run_from_eq row36640Orientation.signs 8 2 0x209882a686a49864869382938093a48390734392 box36640_9_gram19_run56_eq (box36640_9_gram19_run64_eq))))))))

def box36640_9_gram19 : Tree 11 := .close 66 0x209882a686a49864869382938093a48390734392984293426371a361965190218290329071303120321031a943a8a3983298639793877196a16521656194a9649864925487a39073807370a1a3719361965190213120321082a931a9a398639742a67196a465a165216571946194a964986496548654925482549154a062605290515021
private theorem box36640_9_gram19_checked : box36640_9_gram19.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram19_run (by decide +kernel)

def box36640_9_gram17 : Tree 11 := .split 17 0x31203210a46521656194a4529651312032107465a265426571652165619496549651 4 5 (88232149729354) box36640_9_gram18 box36640_9_gram19
private theorem box36640_9_gram17_checked : box36640_9_gram17.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram17_run box36640_9_gram17_left_eq box36640_9_gram17_right_eq box36640_9_gram18_checked box36640_9_gram19_checked

private def box36640_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram16_right.bind (run row36640Orientation.signs 8 0xa3923120321031203210a9757594965131207465a26521656154))).map Grid.toRows)
private def box36640_9_gram20_run0 : Option (Grid 11) := box36640_9_gram20_run0Rows.map Grid.ofRows
private theorem box36640_9_gram20_run0_eq : (box36640_9_gram16_right.bind (run row36640Orientation.signs 8 0xa3923120321031203210a9757594965131207465a26521656154)) = box36640_9_gram20_run0 := by decide +kernel

private def box36640_9_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram20_run0.bind (run row36640Orientation.signs 5 0xa3923120321031203210))).map Grid.toRows)
private def box36640_9_gram20_run8 : Option (Grid 11) := box36640_9_gram20_run8Rows.map Grid.ofRows
private theorem box36640_9_gram20_run8_eq : (box36640_9_gram20_run0.bind (run row36640Orientation.signs 5 0xa3923120321031203210)) = box36640_9_gram20_run8 := by decide +kernel

private theorem box36640_9_gram20_run : box36640_9_gram16_right.bind (run row36640Orientation.signs 13 0xa3923120321031203210a9757594965131207465a26521656154) = box36640_9_gram20_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0xa3923120321031203210a9757594965131207465a26521656154 box36640_9_gram20_run0_eq (box36640_9_gram20_run8_eq)

private def box36640_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram20_run8 0 0 4 5 (88232149729354) false).map Grid.toRows)
private def box36640_9_gram20_left : Option (Grid 11) := box36640_9_gram20_leftRows.map Grid.ofRows
private theorem box36640_9_gram20_left_eq : splitChild? row36640Orientation.signs box36640_9_gram20_run8 0 0 4 5 (88232149729354) false = box36640_9_gram20_left := by decide +kernel

private def box36640_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram20_run8 0 0 4 5 (88232149729354) true).map Grid.toRows)
private def box36640_9_gram20_right : Option (Grid 11) := box36640_9_gram20_rightRows.map Grid.ofRows
private theorem box36640_9_gram20_right_eq : splitChild? row36640Orientation.signs box36640_9_gram20_run8 0 0 4 5 (88232149729354) true = box36640_9_gram20_right := by decide +kernel

private def box36640_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram20_left.bind (run row36640Orientation.signs 8 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371a76140515341502143a842a621a67196a465a16571946194965486549154a452))).map Grid.toRows)
private def box36640_9_gram21_run0 : Option (Grid 11) := box36640_9_gram21_run0Rows.map Grid.ofRows
private theorem box36640_9_gram21_run0_eq : (box36640_9_gram20_left.bind (run row36640Orientation.signs 8 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371a76140515341502143a842a621a67196a465a16571946194965486549154a452)) = box36640_9_gram21_run0 := by decide +kernel

private def box36640_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram21_run0.bind (run row36640Orientation.signs 8 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371a76140515341502143a842a621a67196))).map Grid.toRows)
private def box36640_9_gram21_run8 : Option (Grid 11) := box36640_9_gram21_run8Rows.map Grid.ofRows
private theorem box36640_9_gram21_run8_eq : (box36640_9_gram21_run0.bind (run row36640Orientation.signs 8 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371a76140515341502143a842a621a67196)) = box36640_9_gram21_run8 := by decide +kernel

private def box36640_9_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram21_run8.bind (run row36640Orientation.signs 8 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371))).map Grid.toRows)
private def box36640_9_gram21_run16 : Option (Grid 11) := box36640_9_gram21_run16Rows.map Grid.ofRows
private theorem box36640_9_gram21_run16_eq : (box36640_9_gram21_run8.bind (run row36640Orientation.signs 8 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371)) = box36640_9_gram21_run16 := by decide +kernel

private def box36640_9_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram21_run16.bind (run row36640Orientation.signs 8 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a4))).map Grid.toRows)
private def box36640_9_gram21_run24 : Option (Grid 11) := box36640_9_gram21_run24Rows.map Grid.ofRows
private theorem box36640_9_gram21_run24_eq : (box36640_9_gram21_run16.bind (run row36640Orientation.signs 8 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a4)) = box36640_9_gram21_run24 := by decide +kernel

private def box36640_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram21_run24.bind (run row36640Orientation.signs 8 0x81434392438282903120321032989387319663548793827390734392934270a1a061))).map Grid.toRows)
private def box36640_9_gram21_run32 : Option (Grid 11) := box36640_9_gram21_run32Rows.map Grid.ofRows
private theorem box36640_9_gram21_run32_eq : (box36640_9_gram21_run24.bind (run row36640Orientation.signs 8 0x81434392438282903120321032989387319663548793827390734392934270a1a061)) = box36640_9_gram21_run32 := by decide +kernel

private def box36640_9_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram21_run32.bind (run row36640Orientation.signs 8 0x814343924382829031203210329893873196))).map Grid.toRows)
private def box36640_9_gram21_run40 : Option (Grid 11) := box36640_9_gram21_run40Rows.map Grid.ofRows
private theorem box36640_9_gram21_run40_eq : (box36640_9_gram21_run32.bind (run row36640Orientation.signs 8 0x814343924382829031203210329893873196)) = box36640_9_gram21_run40 := by decide +kernel

private def box36640_9_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram21_run40.bind (run row36640Orientation.signs 1 0x8143))).map Grid.toRows)
private def box36640_9_gram21_run48 : Option (Grid 11) := box36640_9_gram21_run48Rows.map Grid.ofRows
private theorem box36640_9_gram21_run48_eq : (box36640_9_gram21_run40.bind (run row36640Orientation.signs 1 0x8143)) = box36640_9_gram21_run48 := by decide +kernel

private theorem box36640_9_gram21_run : box36640_9_gram20_left.bind (run row36640Orientation.signs 49 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371a76140515341502143a842a621a67196a465a16571946194965486549154a452) = box36640_9_gram21_run48 :=
  run_from_eq row36640Orientation.signs 8 41 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371a76140515341502143a842a621a67196a465a16571946194965486549154a452 box36640_9_gram21_run0_eq (run_from_eq row36640Orientation.signs 8 33 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371a76140515341502143a842a621a67196 box36640_9_gram21_run8_eq (run_from_eq row36640Orientation.signs 8 25 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371 box36640_9_gram21_run16_eq (run_from_eq row36640Orientation.signs 8 17 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a4 box36640_9_gram21_run24_eq (run_from_eq row36640Orientation.signs 8 9 0x81434392438282903120321032989387319663548793827390734392934270a1a061 box36640_9_gram21_run32_eq (run_from_eq row36640Orientation.signs 8 1 0x814343924382829031203210329893873196 box36640_9_gram21_run40_eq (box36640_9_gram21_run48_eq))))))

def box36640_9_gram21 : Tree 11 := .close 49 0x81434392438282903120321032989387319663548793827390734392934270a1a06190515340324043a8938782a681a686a47294925487a3a452a05260525342a371a76140515341502143a842a621a67196a465a16571946194965486549154a452
private theorem box36640_9_gram21_checked : box36640_9_gram21.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram21_run (by decide +kernel)

private def box36640_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram20_right.bind (run row36640Orientation.signs 8 0x6391312032103298639793873196879363a1a371936192513120329882a621a67196719461949654865482549154))).map Grid.toRows)
private def box36640_9_gram22_run0 : Option (Grid 11) := box36640_9_gram22_run0Rows.map Grid.ofRows
private theorem box36640_9_gram22_run0_eq : (box36640_9_gram20_right.bind (run row36640Orientation.signs 8 0x6391312032103298639793873196879363a1a371936192513120329882a621a67196719461949654865482549154)) = box36640_9_gram22_run0 := by decide +kernel

private def box36640_9_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram22_run0.bind (run row36640Orientation.signs 8 0x6391312032103298639793873196879363a1a371936192513120329882a6))).map Grid.toRows)
private def box36640_9_gram22_run8 : Option (Grid 11) := box36640_9_gram22_run8Rows.map Grid.ofRows
private theorem box36640_9_gram22_run8_eq : (box36640_9_gram22_run0.bind (run row36640Orientation.signs 8 0x6391312032103298639793873196879363a1a371936192513120329882a6)) = box36640_9_gram22_run8 := by decide +kernel

private def box36640_9_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram22_run8.bind (run row36640Orientation.signs 7 0x6391312032103298639793873196))).map Grid.toRows)
private def box36640_9_gram22_run16 : Option (Grid 11) := box36640_9_gram22_run16Rows.map Grid.ofRows
private theorem box36640_9_gram22_run16_eq : (box36640_9_gram22_run8.bind (run row36640Orientation.signs 7 0x6391312032103298639793873196)) = box36640_9_gram22_run16 := by decide +kernel

private theorem box36640_9_gram22_run : box36640_9_gram20_right.bind (run row36640Orientation.signs 23 0x6391312032103298639793873196879363a1a371936192513120329882a621a67196719461949654865482549154) = box36640_9_gram22_run16 :=
  run_from_eq row36640Orientation.signs 8 15 0x6391312032103298639793873196879363a1a371936192513120329882a621a67196719461949654865482549154 box36640_9_gram22_run0_eq (run_from_eq row36640Orientation.signs 8 7 0x6391312032103298639793873196879363a1a371936192513120329882a6 box36640_9_gram22_run8_eq (box36640_9_gram22_run16_eq))

def box36640_9_gram22 : Tree 11 := .close 23 0x6391312032103298639793873196879363a1a371936192513120329882a621a67196719461949654865482549154
private theorem box36640_9_gram22_checked : box36640_9_gram22.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram22_run (by decide +kernel)

def box36640_9_gram20 : Tree 11 := .split 13 0xa3923120321031203210a9757594965131207465a26521656154 4 5 (88232149729354) box36640_9_gram21 box36640_9_gram22
private theorem box36640_9_gram20_checked : box36640_9_gram20.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram20_run box36640_9_gram20_left_eq box36640_9_gram20_right_eq box36640_9_gram21_checked box36640_9_gram22_checked

def box36640_9_gram16 : Tree 11 := .split 3 0x82a686549154 5 6 (75978345855915) box36640_9_gram17 box36640_9_gram20
private theorem box36640_9_gram16_checked : box36640_9_gram16.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram16_run box36640_9_gram16_left_eq box36640_9_gram16_right_eq box36640_9_gram17_checked box36640_9_gram20_checked

def box36640_9_gram12 : Tree 11 := .split 0 0x0 4 5 (75978345855915) box36640_9_gram13 box36640_9_gram16
private theorem box36640_9_gram12_checked : box36640_9_gram12.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram12_run box36640_9_gram12_left_eq box36640_9_gram12_right_eq box36640_9_gram13_checked box36640_9_gram16_checked

def box36640_9_gram8 : Tree 11 := .split 2 0x21949154 5 6 (51470738109037) box36640_9_gram9 box36640_9_gram12
private theorem box36640_9_gram8_checked : box36640_9_gram8.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram8_run box36640_9_gram8_left_eq box36640_9_gram8_right_eq box36640_9_gram9_checked box36640_9_gram12_checked

def box36640_9_gram2 : Tree 11 := .split 1 0xa265 4 5 (51470738109037) box36640_9_gram3 box36640_9_gram8
private theorem box36640_9_gram2_checked : box36640_9_gram2.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram2_run box36640_9_gram2_left_eq box36640_9_gram2_right_eq box36640_9_gram3_checked box36640_9_gram8_checked

private theorem box36640_9_gram23_run : box36640_9_gram1_right.bind (run row36640Orientation.signs 0 0x0) = box36640_9_gram1_right :=
  run_from_zero row36640Orientation.signs 0 box36640_9_gram1_right

private def box36640_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram1_right 0 0 5 6 (149501169096549) false).map Grid.toRows)
private def box36640_9_gram23_left : Option (Grid 11) := box36640_9_gram23_leftRows.map Grid.ofRows
private theorem box36640_9_gram23_left_eq : splitChild? row36640Orientation.signs box36640_9_gram1_right 0 0 5 6 (149501169096549) false = box36640_9_gram23_left := by decide +kernel

private def box36640_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram1_right 0 0 5 6 (149501169096549) true).map Grid.toRows)
private def box36640_9_gram23_right : Option (Grid 11) := box36640_9_gram23_rightRows.map Grid.ofRows
private theorem box36640_9_gram23_right_eq : splitChild? row36640Orientation.signs box36640_9_gram1_right 0 0 5 6 (149501169096549) true = box36640_9_gram23_right := by decide +kernel

private def box36640_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram23_left.bind (run row36640Orientation.signs 2 0xa2655061))).map Grid.toRows)
private def box36640_9_gram24_run0 : Option (Grid 11) := box36640_9_gram24_run0Rows.map Grid.ofRows
private theorem box36640_9_gram24_run0_eq : (box36640_9_gram23_left.bind (run row36640Orientation.signs 2 0xa2655061)) = box36640_9_gram24_run0 := by decide +kernel

private theorem box36640_9_gram24_run : box36640_9_gram23_left.bind (run row36640Orientation.signs 2 0xa2655061) = box36640_9_gram24_run0 :=
  box36640_9_gram24_run0_eq

private def box36640_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram24_run0 0 0 4 5 (51470738109037) false).map Grid.toRows)
private def box36640_9_gram24_left : Option (Grid 11) := box36640_9_gram24_leftRows.map Grid.ofRows
private theorem box36640_9_gram24_left_eq : splitChild? row36640Orientation.signs box36640_9_gram24_run0 0 0 4 5 (51470738109037) false = box36640_9_gram24_left := by decide +kernel

private def box36640_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram24_run0 0 0 4 5 (51470738109037) true).map Grid.toRows)
private def box36640_9_gram24_right : Option (Grid 11) := box36640_9_gram24_rightRows.map Grid.ofRows
private theorem box36640_9_gram24_right_eq : splitChild? row36640Orientation.signs box36640_9_gram24_run0 0 0 4 5 (51470738109037) true = box36640_9_gram24_right := by decide +kernel

private def box36640_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram24_left.bind (run row36640Orientation.signs 8 0x9041405150213120a97586949654825421545491756171949254915454919387915487a3a39254913210a975746591542154549191545491312021949154))).map Grid.toRows)
private def box36640_9_gram25_run0 : Option (Grid 11) := box36640_9_gram25_run0Rows.map Grid.ofRows
private theorem box36640_9_gram25_run0_eq : (box36640_9_gram24_left.bind (run row36640Orientation.signs 8 0x9041405150213120a97586949654825421545491756171949254915454919387915487a3a39254913210a975746591542154549191545491312021949154)) = box36640_9_gram25_run0 := by decide +kernel

private def box36640_9_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram25_run0.bind (run row36640Orientation.signs 8 0x9041405150213120a97586949654825421545491756171949254915454919387915487a3a39254913210a9757465))).map Grid.toRows)
private def box36640_9_gram25_run8 : Option (Grid 11) := box36640_9_gram25_run8Rows.map Grid.ofRows
private theorem box36640_9_gram25_run8_eq : (box36640_9_gram25_run0.bind (run row36640Orientation.signs 8 0x9041405150213120a97586949654825421545491756171949254915454919387915487a3a39254913210a9757465)) = box36640_9_gram25_run8 := by decide +kernel

private def box36640_9_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram25_run8.bind (run row36640Orientation.signs 8 0x9041405150213120a9758694965482542154549175617194925491545491))).map Grid.toRows)
private def box36640_9_gram25_run16 : Option (Grid 11) := box36640_9_gram25_run16Rows.map Grid.ofRows
private theorem box36640_9_gram25_run16_eq : (box36640_9_gram25_run8.bind (run row36640Orientation.signs 8 0x9041405150213120a9758694965482542154549175617194925491545491)) = box36640_9_gram25_run16 := by decide +kernel

private def box36640_9_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram25_run16.bind (run row36640Orientation.signs 7 0x9041405150213120a97586949654))).map Grid.toRows)
private def box36640_9_gram25_run24 : Option (Grid 11) := box36640_9_gram25_run24Rows.map Grid.ofRows
private theorem box36640_9_gram25_run24_eq : (box36640_9_gram25_run16.bind (run row36640Orientation.signs 7 0x9041405150213120a97586949654)) = box36640_9_gram25_run24 := by decide +kernel

private theorem box36640_9_gram25_run : box36640_9_gram24_left.bind (run row36640Orientation.signs 31 0x9041405150213120a97586949654825421545491756171949254915454919387915487a3a39254913210a975746591542154549191545491312021949154) = box36640_9_gram25_run24 :=
  run_from_eq row36640Orientation.signs 8 23 0x9041405150213120a97586949654825421545491756171949254915454919387915487a3a39254913210a975746591542154549191545491312021949154 box36640_9_gram25_run0_eq (run_from_eq row36640Orientation.signs 8 15 0x9041405150213120a97586949654825421545491756171949254915454919387915487a3a39254913210a9757465 box36640_9_gram25_run8_eq (run_from_eq row36640Orientation.signs 8 7 0x9041405150213120a9758694965482542154549175617194925491545491 box36640_9_gram25_run16_eq (box36640_9_gram25_run24_eq)))

private def box36640_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram25_run24 0 0 5 6 (124993561349671) false).map Grid.toRows)
private def box36640_9_gram25_left : Option (Grid 11) := box36640_9_gram25_leftRows.map Grid.ofRows
private theorem box36640_9_gram25_left_eq : splitChild? row36640Orientation.signs box36640_9_gram25_run24 0 0 5 6 (124993561349671) false = box36640_9_gram25_left := by decide +kernel

private def box36640_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram25_run24 0 0 5 6 (124993561349671) true).map Grid.toRows)
private def box36640_9_gram25_right : Option (Grid 11) := box36640_9_gram25_rightRows.map Grid.ofRows
private theorem box36640_9_gram25_right_eq : splitChild? row36640Orientation.signs box36640_9_gram25_run24 0 0 5 6 (124993561349671) true = box36640_9_gram25_right := by decide +kernel

private def box36640_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram25_left.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a4526052906150619651405150213120321085a682a6a26542652165615460525061))).map Grid.toRows)
private def box36640_9_gram26_run0 : Option (Grid 11) := box36640_9_gram26_run0Rows.map Grid.ofRows
private theorem box36640_9_gram26_run0_eq : (box36640_9_gram25_left.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a4526052906150619651405150213120321085a682a6a26542652165615460525061)) = box36640_9_gram26_run0 := by decide +kernel

private def box36640_9_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram26_run0.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a45260529061506196514051502131203210))).map Grid.toRows)
private def box36640_9_gram26_run8 : Option (Grid 11) := box36640_9_gram26_run8Rows.map Grid.ofRows
private theorem box36640_9_gram26_run8_eq : (box36640_9_gram26_run0.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a45260529061506196514051502131203210)) = box36640_9_gram26_run8 := by decide +kernel

private def box36640_9_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram26_run8.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a452))).map Grid.toRows)
private def box36640_9_gram26_run16 : Option (Grid 11) := box36640_9_gram26_run16Rows.map Grid.ofRows
private theorem box36640_9_gram26_run16_eq : (box36640_9_gram26_run8.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a452)) = box36640_9_gram26_run16 := by decide +kernel

private def box36640_9_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram26_run16.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a89387))).map Grid.toRows)
private def box36640_9_gram26_run24 : Option (Grid 11) := box36640_9_gram26_run24Rows.map Grid.ofRows
private theorem box36640_9_gram26_run24_eq : (box36640_9_gram26_run16.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a89387)) = box36640_9_gram26_run24 := by decide +kernel

private def box36640_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram26_run24.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a9429842))).map Grid.toRows)
private def box36640_9_gram26_run32 : Option (Grid 11) := box36640_9_gram26_run32Rows.map Grid.ofRows
private theorem box36640_9_gram26_run32_eq : (box36640_9_gram26_run24.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a9429842)) = box36640_9_gram26_run32 := by decide +kernel

private def box36640_9_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram26_run32.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a58654))).map Grid.toRows)
private def box36640_9_gram26_run40 : Option (Grid 11) := box36640_9_gram26_run40Rows.map Grid.ofRows
private theorem box36640_9_gram26_run40_eq : (box36640_9_gram26_run32.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a58654)) = box36640_9_gram26_run40 := by decide +kernel

private def box36640_9_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram26_run40.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a4529842))).map Grid.toRows)
private def box36640_9_gram26_run48 : Option (Grid 11) := box36640_9_gram26_run48Rows.map Grid.ofRows
private theorem box36640_9_gram26_run48_eq : (box36640_9_gram26_run40.bind (run row36640Orientation.signs 8 0xa482a452829082a642a686a5865490838092a4529842)) = box36640_9_gram26_run48 := by decide +kernel

private def box36640_9_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram26_run48.bind (run row36640Orientation.signs 3 0xa482a4528290))).map Grid.toRows)
private def box36640_9_gram26_run56 : Option (Grid 11) := box36640_9_gram26_run56Rows.map Grid.ofRows
private theorem box36640_9_gram26_run56_eq : (box36640_9_gram26_run48.bind (run row36640Orientation.signs 3 0xa482a4528290)) = box36640_9_gram26_run56 := by decide +kernel

private theorem box36640_9_gram26_run : box36640_9_gram25_left.bind (run row36640Orientation.signs 59 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a4526052906150619651405150213120321085a682a6a26542652165615460525061) = box36640_9_gram26_run56 :=
  run_from_eq row36640Orientation.signs 8 51 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a4526052906150619651405150213120321085a682a6a26542652165615460525061 box36640_9_gram26_run0_eq (run_from_eq row36640Orientation.signs 8 43 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a45260529061506196514051502131203210 box36640_9_gram26_run8_eq (run_from_eq row36640Orientation.signs 8 35 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a452 box36640_9_gram26_run16_eq (run_from_eq row36640Orientation.signs 8 27 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a89387 box36640_9_gram26_run24_eq (run_from_eq row36640Orientation.signs 8 19 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a9429842 box36640_9_gram26_run32_eq (run_from_eq row36640Orientation.signs 8 11 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a58654 box36640_9_gram26_run40_eq (run_from_eq row36640Orientation.signs 8 3 0xa482a452829082a642a686a5865490838092a4529842 box36640_9_gram26_run48_eq (box36640_9_gram26_run56_eq)))))))

def box36640_9_gram26 : Tree 11 := .close 59 0xa482a452829082a642a686a5865490838092a45298428542829082a9938785a642a686a586549254879390838092a952a452a942984285429342906190418290321043a8938742a6a465925487a3a3928092a952a4526052906150619651405150213120321085a682a6a26542652165615460525061
private theorem box36640_9_gram26_checked : box36640_9_gram26.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram26_run (by decide +kernel)

private def box36640_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram25_right.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3a3928092a952a4529061905182a67496a975a265716586949654605275615061))).map Grid.toRows)
private def box36640_9_gram27_run0 : Option (Grid 11) := box36640_9_gram27_run0Rows.map Grid.ofRows
private theorem box36640_9_gram27_run0_eq : (box36640_9_gram25_right.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3a3928092a952a4529061905182a67496a975a265716586949654605275615061)) = box36640_9_gram27_run0 := by decide +kernel

private def box36640_9_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram27_run0.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3a3928092a952a4529061905182a67496))).map Grid.toRows)
private def box36640_9_gram27_run8 : Option (Grid 11) := box36640_9_gram27_run8Rows.map Grid.ofRows
private theorem box36640_9_gram27_run8_eq : (box36640_9_gram27_run0.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3a3928092a952a4529061905182a67496)) = box36640_9_gram27_run8 := by decide +kernel

private def box36640_9_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram27_run8.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3))).map Grid.toRows)
private def box36640_9_gram27_run16 : Option (Grid 11) := box36640_9_gram27_run16Rows.map Grid.ofRows
private theorem box36640_9_gram27_run16_eq : (box36640_9_gram27_run8.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3)) = box36640_9_gram27_run16 := by decide +kernel

private def box36640_9_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram27_run16.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a1959083))).map Grid.toRows)
private def box36640_9_gram27_run24 : Option (Grid 11) := box36640_9_gram27_run24Rows.map Grid.ofRows
private theorem box36640_9_gram27_run24_eq : (box36640_9_gram27_run16.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a1959083)) = box36640_9_gram27_run24 := by decide +kernel

private def box36640_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram27_run24.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290))).map Grid.toRows)
private def box36640_9_gram27_run32 : Option (Grid 11) := box36640_9_gram27_run32Rows.map Grid.ofRows
private theorem box36640_9_gram27_run32_eq : (box36640_9_gram27_run24.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290)) = box36640_9_gram27_run32 := by decide +kernel

private def box36640_9_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram27_run32.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982))).map Grid.toRows)
private def box36640_9_gram27_run40 : Option (Grid 11) := box36640_9_gram27_run40Rows.map Grid.ofRows
private theorem box36640_9_gram27_run40_eq : (box36640_9_gram27_run32.bind (run row36640Orientation.signs 8 0x321032a8a38782a6319696a586a5a2548793a982)) = box36640_9_gram27_run40 := by decide +kernel

private def box36640_9_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram27_run40.bind (run row36640Orientation.signs 2 0x321032a8))).map Grid.toRows)
private def box36640_9_gram27_run48 : Option (Grid 11) := box36640_9_gram27_run48Rows.map Grid.ofRows
private theorem box36640_9_gram27_run48_eq : (box36640_9_gram27_run40.bind (run row36640Orientation.signs 2 0x321032a8)) = box36640_9_gram27_run48 := by decide +kernel

private theorem box36640_9_gram27_run : box36640_9_gram25_right.bind (run row36640Orientation.signs 50 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3a3928092a952a4529061905182a67496a975a265716586949654605275615061) = box36640_9_gram27_run48 :=
  run_from_eq row36640Orientation.signs 8 42 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3a3928092a952a4529061905182a67496a975a265716586949654605275615061 box36640_9_gram27_run0_eq (run_from_eq row36640Orientation.signs 8 34 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3a3928092a952a4529061905182a67496 box36640_9_gram27_run8_eq (run_from_eq row36640Orientation.signs 8 26 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3 box36640_9_gram27_run16_eq (run_from_eq row36640Orientation.signs 8 18 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a1959083 box36640_9_gram27_run24_eq (run_from_eq row36640Orientation.signs 8 10 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290 box36640_9_gram27_run32_eq (run_from_eq row36640Orientation.signs 8 2 0x321032a8a38782a6319696a586a5a2548793a982 box36640_9_gram27_run40_eq (box36640_9_gram27_run48_eq))))))

def box36640_9_gram27 : Tree 11 := .close 50 0x321032a8a38782a6319696a586a5a2548793a982a48286528542a3716371a76193418290312043a8a498329885a682a6a19590838692a3928092a98282909387719487a3a3928092a952a4529061905182a67496a975a265716586949654605275615061
private theorem box36640_9_gram27_checked : box36640_9_gram27.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram27_run (by decide +kernel)

def box36640_9_gram25 : Tree 11 := .split 31 0x9041405150213120a97586949654825421545491756171949254915454919387915487a3a39254913210a975746591542154549191545491312021949154 5 6 (124993561349671) box36640_9_gram26 box36640_9_gram27
private theorem box36640_9_gram25_checked : box36640_9_gram25.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram25_run box36640_9_gram25_left_eq box36640_9_gram25_right_eq box36640_9_gram26_checked box36640_9_gram27_checked

private def box36640_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram24_right.bind (run row36640Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box36640_9_gram28_run0 : Option (Grid 11) := box36640_9_gram28_run0Rows.map Grid.ofRows
private theorem box36640_9_gram28_run0_eq : (box36640_9_gram24_right.bind (run row36640Orientation.signs 2 0x21949154)) = box36640_9_gram28_run0 := by decide +kernel

private theorem box36640_9_gram28_run : box36640_9_gram24_right.bind (run row36640Orientation.signs 2 0x21949154) = box36640_9_gram28_run0 :=
  box36640_9_gram28_run0_eq

private def box36640_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram28_run0 0 0 4 5 (75978345855915) false).map Grid.toRows)
private def box36640_9_gram28_left : Option (Grid 11) := box36640_9_gram28_leftRows.map Grid.ofRows
private theorem box36640_9_gram28_left_eq : splitChild? row36640Orientation.signs box36640_9_gram28_run0 0 0 4 5 (75978345855915) false = box36640_9_gram28_left := by decide +kernel

private def box36640_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram28_run0 0 0 4 5 (75978345855915) true).map Grid.toRows)
private def box36640_9_gram28_right : Option (Grid 11) := box36640_9_gram28_rightRows.map Grid.ofRows
private theorem box36640_9_gram28_right_eq : splitChild? row36640Orientation.signs box36640_9_gram28_run0 0 0 4 5 (75978345855915) true = box36640_9_gram28_right := by decide +kernel

private def box36640_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram28_left.bind (run row36640Orientation.signs 6 0x321031203210825491542154))).map Grid.toRows)
private def box36640_9_gram29_run0 : Option (Grid 11) := box36640_9_gram29_run0Rows.map Grid.ofRows
private theorem box36640_9_gram29_run0_eq : (box36640_9_gram28_left.bind (run row36640Orientation.signs 6 0x321031203210825491542154)) = box36640_9_gram29_run0 := by decide +kernel

private theorem box36640_9_gram29_run : box36640_9_gram28_left.bind (run row36640Orientation.signs 6 0x321031203210825491542154) = box36640_9_gram29_run0 :=
  box36640_9_gram29_run0_eq

private def box36640_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram29_run0 0 0 5 6 (124993561349671) false).map Grid.toRows)
private def box36640_9_gram29_left : Option (Grid 11) := box36640_9_gram29_leftRows.map Grid.ofRows
private theorem box36640_9_gram29_left_eq : splitChild? row36640Orientation.signs box36640_9_gram29_run0 0 0 5 6 (124993561349671) false = box36640_9_gram29_left := by decide +kernel

private def box36640_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram29_run0 0 0 5 6 (124993561349671) true).map Grid.toRows)
private def box36640_9_gram29_right : Option (Grid 11) := box36640_9_gram29_rightRows.map Grid.ofRows
private theorem box36640_9_gram29_right_eq : splitChild? row36640Orientation.signs box36640_9_gram29_run0 0 0 5 6 (124993561349671) true = box36640_9_gram29_right := by decide +kernel

private def box36640_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram29_left.bind (run row36640Orientation.signs 8 0xa392a975a952a05231203210a265716521656154))).map Grid.toRows)
private def box36640_9_gram30_run0 : Option (Grid 11) := box36640_9_gram30_run0Rows.map Grid.ofRows
private theorem box36640_9_gram30_run0_eq : (box36640_9_gram29_left.bind (run row36640Orientation.signs 8 0xa392a975a952a05231203210a265716521656154)) = box36640_9_gram30_run0 := by decide +kernel

private def box36640_9_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram30_run0.bind (run row36640Orientation.signs 2 0xa392a975))).map Grid.toRows)
private def box36640_9_gram30_run8 : Option (Grid 11) := box36640_9_gram30_run8Rows.map Grid.ofRows
private theorem box36640_9_gram30_run8_eq : (box36640_9_gram30_run0.bind (run row36640Orientation.signs 2 0xa392a975)) = box36640_9_gram30_run8 := by decide +kernel

private theorem box36640_9_gram30_run : box36640_9_gram29_left.bind (run row36640Orientation.signs 10 0xa392a975a952a05231203210a265716521656154) = box36640_9_gram30_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0xa392a975a952a05231203210a265716521656154 box36640_9_gram30_run0_eq (box36640_9_gram30_run8_eq)

private def box36640_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram30_run8 0 0 4 5 (63724541982476) false).map Grid.toRows)
private def box36640_9_gram30_left : Option (Grid 11) := box36640_9_gram30_leftRows.map Grid.ofRows
private theorem box36640_9_gram30_left_eq : splitChild? row36640Orientation.signs box36640_9_gram30_run8 0 0 4 5 (63724541982476) false = box36640_9_gram30_left := by decide +kernel

private def box36640_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram30_run8 0 0 4 5 (63724541982476) true).map Grid.toRows)
private def box36640_9_gram30_right : Option (Grid 11) := box36640_9_gram30_rightRows.map Grid.ofRows
private theorem box36640_9_gram30_right_eq : splitChild? row36640Orientation.signs box36640_9_gram30_run8 0 0 4 5 (63724541982476) true = box36640_9_gram30_right := by decide +kernel

private def box36640_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram30_left.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061965190515021321043a882a642a681a6a465746586548254915461542154a452))).map Grid.toRows)
private def box36640_9_gram31_run0 : Option (Grid 11) := box36640_9_gram31_run0Rows.map Grid.ofRows
private theorem box36640_9_gram31_run0_eq : (box36640_9_gram30_left.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061965190515021321043a882a642a681a6a465746586548254915461542154a452)) = box36640_9_gram31_run0 := by decide +kernel

private def box36640_9_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram31_run0.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061965190515021321043a882a642a681a6))).map Grid.toRows)
private def box36640_9_gram31_run8 : Option (Grid 11) := box36640_9_gram31_run8Rows.map Grid.ofRows
private theorem box36640_9_gram31_run8_eq : (box36640_9_gram31_run0.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061965190515021321043a882a642a681a6)) = box36640_9_gram31_run8 := by decide +kernel

private def box36640_9_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram31_run8.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061))).map Grid.toRows)
private def box36640_9_gram31_run16 : Option (Grid 11) := box36640_9_gram31_run16Rows.map Grid.ofRows
private theorem box36640_9_gram31_run16_eq : (box36640_9_gram31_run8.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061)) = box36640_9_gram31_run16 := by decide +kernel

private def box36640_9_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram31_run16.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a165719461949654))).map Grid.toRows)
private def box36640_9_gram31_run24 : Option (Grid 11) := box36640_9_gram31_run24Rows.map Grid.ofRows
private theorem box36640_9_gram31_run24_eq : (box36640_9_gram31_run16.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a165719461949654)) = box36640_9_gram31_run24 := by decide +kernel

private def box36640_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram31_run24.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397))).map Grid.toRows)
private def box36640_9_gram31_run32 : Option (Grid 11) := box36640_9_gram31_run32Rows.map Grid.ofRows
private theorem box36640_9_gram31_run32_eq : (box36640_9_gram31_run24.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397)) = box36640_9_gram31_run32 := by decide +kernel

private def box36640_9_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram31_run32.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a0839063))).map Grid.toRows)
private def box36640_9_gram31_run40 : Option (Grid 11) := box36640_9_gram31_run40Rows.map Grid.ofRows
private theorem box36640_9_gram31_run40_eq : (box36640_9_gram31_run32.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a0839063)) = box36640_9_gram31_run40 := by decide +kernel

private def box36640_9_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram31_run40.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a6))).map Grid.toRows)
private def box36640_9_gram31_run48 : Option (Grid 11) := box36640_9_gram31_run48Rows.map Grid.ofRows
private theorem box36640_9_gram31_run48_eq : (box36640_9_gram31_run40.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a6)) = box36640_9_gram31_run48 := by decide +kernel

private def box36640_9_gram31_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram31_run48.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a361506140318230))).map Grid.toRows)
private def box36640_9_gram31_run56 : Option (Grid 11) := box36640_9_gram31_run56Rows.map Grid.ofRows
private theorem box36640_9_gram31_run56_eq : (box36640_9_gram31_run48.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052984270a160a1a761a361506140318230)) = box36640_9_gram31_run56 := by decide +kernel

private def box36640_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram31_run56.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052))).map Grid.toRows)
private def box36640_9_gram31_run64 : Option (Grid 11) := box36640_9_gram31_run64Rows.map Grid.ofRows
private theorem box36640_9_gram31_run64_eq : (box36640_9_gram31_run56.bind (run row36640Orientation.signs 8 0xa054a483a0834083807343928092a06250626052)) = box36640_9_gram31_run64 := by decide +kernel

private def box36640_9_gram31_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram31_run64.bind (run row36640Orientation.signs 2 0xa054a483))).map Grid.toRows)
private def box36640_9_gram31_run72 : Option (Grid 11) := box36640_9_gram31_run72Rows.map Grid.ofRows
private theorem box36640_9_gram31_run72_eq : (box36640_9_gram31_run64.bind (run row36640Orientation.signs 2 0xa054a483)) = box36640_9_gram31_run72 := by decide +kernel

private theorem box36640_9_gram31_run : box36640_9_gram30_left.bind (run row36640Orientation.signs 74 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061965190515021321043a882a642a681a6a465746586548254915461542154a452) = box36640_9_gram31_run72 :=
  run_from_eq row36640Orientation.signs 8 66 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061965190515021321043a882a642a681a6a465746586548254915461542154a452 box36640_9_gram31_run0_eq (run_from_eq row36640Orientation.signs 8 58 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061965190515021321043a882a642a681a6 box36640_9_gram31_run8_eq (run_from_eq row36640Orientation.signs 8 50 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061 box36640_9_gram31_run16_eq (run_from_eq row36640Orientation.signs 8 42 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a165719461949654 box36640_9_gram31_run24_eq (run_from_eq row36640Orientation.signs 8 34 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397 box36640_9_gram31_run32_eq (run_from_eq row36640Orientation.signs 8 26 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a0839063 box36640_9_gram31_run40_eq (run_from_eq row36640Orientation.signs 8 18 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a6 box36640_9_gram31_run48_eq (run_from_eq row36640Orientation.signs 8 10 0xa054a483a0834083807343928092a06250626052984270a160a1a761a361506140318230 box36640_9_gram31_run56_eq (run_from_eq row36640Orientation.signs 8 2 0xa054a483a0834083807343928092a06250626052 box36640_9_gram31_run64_eq (box36640_9_gram31_run72_eq)))))))))

def box36640_9_gram31 : Tree 11 := .close 74 0xa054a483a0834083807343928092a06250626052984270a160a1a761a3615061403182303120321043a832986397a387938782a63296319686a4215487937183a083906360526371a36193615021829031606397a387938742a67196a1657194619496542154879390838092a452605293425061965190515021321043a882a642a681a6a465746586548254915461542154a452
private theorem box36640_9_gram31_checked : box36640_9_gram31.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram31_run (by decide +kernel)

private def box36640_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram30_right.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a342506196519051534150213120321043a882a642a6a465746521658654825491546154a452))).map Grid.toRows)
private def box36640_9_gram32_run0 : Option (Grid 11) := box36640_9_gram32_run0Rows.map Grid.ofRows
private theorem box36640_9_gram32_run0_eq : (box36640_9_gram30_right.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a342506196519051534150213120321043a882a642a6a465746521658654825491546154a452)) = box36640_9_gram32_run0 := by decide +kernel

private def box36640_9_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram32_run0.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a342506196519051534150213120321043a882a642a6))).map Grid.toRows)
private def box36640_9_gram32_run8 : Option (Grid 11) := box36640_9_gram32_run8Rows.map Grid.ofRows
private theorem box36640_9_gram32_run8_eq : (box36640_9_gram32_run0.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a342506196519051534150213120321043a882a642a6)) = box36640_9_gram32_run8 := by decide +kernel

private def box36640_9_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram32_run8.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a34250619651))).map Grid.toRows)
private def box36640_9_gram32_run16 : Option (Grid 11) := box36640_9_gram32_run16Rows.map Grid.ofRows
private theorem box36640_9_gram32_run16_eq : (box36640_9_gram32_run8.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a34250619651)) = box36640_9_gram32_run16 := by decide +kernel

private def box36640_9_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram32_run16.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194))).map Grid.toRows)
private def box36640_9_gram32_run24 : Option (Grid 11) := box36640_9_gram32_run24Rows.map Grid.ofRows
private theorem box36640_9_gram32_run24_eq : (box36640_9_gram32_run16.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194)) = box36640_9_gram32_run24 := by decide +kernel

private def box36640_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram32_run24.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a7619061506150213210))).map Grid.toRows)
private def box36640_9_gram32_run32 : Option (Grid 11) := box36640_9_gram32_run32Rows.map Grid.ofRows
private theorem box36640_9_gram32_run32_eq : (box36640_9_gram32_run24.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a7619061506150213210)) = box36640_9_gram32_run32 := by decide +kernel

private def box36640_9_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram32_run32.bind (run row36640Orientation.signs 8 0x6321213031203210329863979387319687938273637193613290316032106397938731966354879390736052))).map Grid.toRows)
private def box36640_9_gram32_run40 : Option (Grid 11) := box36640_9_gram32_run40Rows.map Grid.ofRows
private theorem box36640_9_gram32_run40_eq : (box36640_9_gram32_run32.bind (run row36640Orientation.signs 8 0x6321213031203210329863979387319687938273637193613290316032106397938731966354879390736052)) = box36640_9_gram32_run40 := by decide +kernel

private def box36640_9_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram32_run40.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160))).map Grid.toRows)
private def box36640_9_gram32_run48 : Option (Grid 11) := box36640_9_gram32_run48Rows.map Grid.ofRows
private theorem box36640_9_gram32_run48_eq : (box36640_9_gram32_run40.bind (run row36640Orientation.signs 8 0x63212130312032103298639793873196879382736371936132903160)) = box36640_9_gram32_run48 := by decide +kernel

private def box36640_9_gram32_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram32_run48.bind (run row36640Orientation.signs 6 0x632121303120321032986397))).map Grid.toRows)
private def box36640_9_gram32_run56 : Option (Grid 11) := box36640_9_gram32_run56Rows.map Grid.ofRows
private theorem box36640_9_gram32_run56_eq : (box36640_9_gram32_run48.bind (run row36640Orientation.signs 6 0x632121303120321032986397)) = box36640_9_gram32_run56 := by decide +kernel

private theorem box36640_9_gram32_run : box36640_9_gram30_right.bind (run row36640Orientation.signs 62 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a342506196519051534150213120321043a882a642a6a465746521658654825491546154a452) = box36640_9_gram32_run56 :=
  run_from_eq row36640Orientation.signs 8 54 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a342506196519051534150213120321043a882a642a6a465746521658654825491546154a452 box36640_9_gram32_run0_eq (run_from_eq row36640Orientation.signs 8 46 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a342506196519051534150213120321043a882a642a6 box36640_9_gram32_run8_eq (run_from_eq row36640Orientation.signs 8 38 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a34250619651 box36640_9_gram32_run16_eq (run_from_eq row36640Orientation.signs 8 30 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194 box36640_9_gram32_run24_eq (run_from_eq row36640Orientation.signs 8 22 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a7619061506150213210 box36640_9_gram32_run32_eq (run_from_eq row36640Orientation.signs 8 14 0x6321213031203210329863979387319687938273637193613290316032106397938731966354879390736052 box36640_9_gram32_run40_eq (run_from_eq row36640Orientation.signs 8 6 0x63212130312032103298639793873196879382736371936132903160 box36640_9_gram32_run48_eq (box36640_9_gram32_run56_eq)))))))

def box36640_9_gram32 : Tree 11 := .close 62 0x63212130312032103298639793873196879382736371936132903160321063979387319663548793907360529342534270a1a761906150615021321043a893877296a1652165729471946194965487a3a08380926052a342506196519051534150213120321043a882a642a6a465746521658654825491546154a452
private theorem box36640_9_gram32_checked : box36640_9_gram32.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram32_run (by decide +kernel)

def box36640_9_gram30 : Tree 11 := .split 10 0xa392a975a952a05231203210a265716521656154 4 5 (63724541982476) box36640_9_gram31 box36640_9_gram32
private theorem box36640_9_gram30_checked : box36640_9_gram30.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram30_run box36640_9_gram30_left_eq box36640_9_gram30_right_eq box36640_9_gram31_checked box36640_9_gram32_checked

private def box36640_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram29_right.bind (run row36640Orientation.signs 8 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387a97571948764908380929061905182a67465a265716596548654a05260525061))).map Grid.toRows)
private def box36640_9_gram33_run0 : Option (Grid 11) := box36640_9_gram33_run0Rows.map Grid.ofRows
private theorem box36640_9_gram33_run0_eq : (box36640_9_gram29_right.bind (run row36640Orientation.signs 8 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387a97571948764908380929061905182a67465a265716596548654a05260525061)) = box36640_9_gram33_run0 := by decide +kernel

private def box36640_9_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram33_run0.bind (run row36640Orientation.signs 8 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387a97571948764908380929061905182a6))).map Grid.toRows)
private def box36640_9_gram33_run8 : Option (Grid 11) := box36640_9_gram33_run8Rows.map Grid.ofRows
private theorem box36640_9_gram33_run8_eq : (box36640_9_gram33_run0.bind (run row36640Orientation.signs 8 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387a97571948764908380929061905182a6)) = box36640_9_gram33_run8 := by decide +kernel

private def box36640_9_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram33_run8.bind (run row36640Orientation.signs 8 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387))).map Grid.toRows)
private def box36640_9_gram33_run16 : Option (Grid 11) := box36640_9_gram33_run16Rows.map Grid.ofRows
private theorem box36640_9_gram33_run16_eq : (box36640_9_gram33_run8.bind (run row36640Orientation.signs 8 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387)) = box36640_9_gram33_run16 := by decide +kernel

private def box36640_9_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram33_run16.bind (run row36640Orientation.signs 8 0x632121a0a12032103196a195a083a092a982a3716371829031203298))).map Grid.toRows)
private def box36640_9_gram33_run24 : Option (Grid 11) := box36640_9_gram33_run24Rows.map Grid.ofRows
private theorem box36640_9_gram33_run24_eq : (box36640_9_gram33_run16.bind (run row36640Orientation.signs 8 0x632121a0a12032103196a195a083a092a982a3716371829031203298)) = box36640_9_gram33_run24 := by decide +kernel

private def box36640_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram33_run24.bind (run row36640Orientation.signs 6 0x632121a0a12032103196a195))).map Grid.toRows)
private def box36640_9_gram33_run32 : Option (Grid 11) := box36640_9_gram33_run32Rows.map Grid.ofRows
private theorem box36640_9_gram33_run32_eq : (box36640_9_gram33_run24.bind (run row36640Orientation.signs 6 0x632121a0a12032103196a195)) = box36640_9_gram33_run32 := by decide +kernel

private theorem box36640_9_gram33_run : box36640_9_gram29_right.bind (run row36640Orientation.signs 38 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387a97571948764908380929061905182a67465a265716596548654a05260525061) = box36640_9_gram33_run32 :=
  run_from_eq row36640Orientation.signs 8 30 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387a97571948764908380929061905182a67465a265716596548654a05260525061 box36640_9_gram33_run0_eq (run_from_eq row36640Orientation.signs 8 22 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387a97571948764908380929061905182a6 box36640_9_gram33_run8_eq (run_from_eq row36640Orientation.signs 8 14 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387 box36640_9_gram33_run16_eq (run_from_eq row36640Orientation.signs 8 6 0x632121a0a12032103196a195a083a092a982a3716371829031203298 box36640_9_gram33_run24_eq (box36640_9_gram33_run32_eq))))

def box36640_9_gram33 : Tree 11 := .close 38 0x632121a0a12032103196a195a083a092a982a371637182903120329890838092829090838092a761a3879387a97571948764908380929061905182a67465a265716596548654a05260525061
private theorem box36640_9_gram33_checked : box36640_9_gram33.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram33_run (by decide +kernel)

def box36640_9_gram29 : Tree 11 := .split 6 0x321031203210825491542154 5 6 (124993561349671) box36640_9_gram30 box36640_9_gram33
private theorem box36640_9_gram29_checked : box36640_9_gram29.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram29_run box36640_9_gram29_left_eq box36640_9_gram29_right_eq box36640_9_gram30_checked box36640_9_gram33_checked

private def box36640_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram28_right.bind (run row36640Orientation.signs 8 0x321090515021312032107465219482549154))).map Grid.toRows)
private def box36640_9_gram34_run0 : Option (Grid 11) := box36640_9_gram34_run0Rows.map Grid.ofRows
private theorem box36640_9_gram34_run0_eq : (box36640_9_gram28_right.bind (run row36640Orientation.signs 8 0x321090515021312032107465219482549154)) = box36640_9_gram34_run0 := by decide +kernel

private def box36640_9_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram34_run0.bind (run row36640Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36640_9_gram34_run8 : Option (Grid 11) := box36640_9_gram34_run8Rows.map Grid.ofRows
private theorem box36640_9_gram34_run8_eq : (box36640_9_gram34_run0.bind (run row36640Orientation.signs 1 0x3210)) = box36640_9_gram34_run8 := by decide +kernel

private theorem box36640_9_gram34_run : box36640_9_gram28_right.bind (run row36640Orientation.signs 9 0x321090515021312032107465219482549154) = box36640_9_gram34_run8 :=
  run_from_eq row36640Orientation.signs 8 1 0x321090515021312032107465219482549154 box36640_9_gram34_run0_eq (box36640_9_gram34_run8_eq)

private def box36640_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram34_run8 0 0 5 6 (124993561349671) false).map Grid.toRows)
private def box36640_9_gram34_left : Option (Grid 11) := box36640_9_gram34_leftRows.map Grid.ofRows
private theorem box36640_9_gram34_left_eq : splitChild? row36640Orientation.signs box36640_9_gram34_run8 0 0 5 6 (124993561349671) false = box36640_9_gram34_left := by decide +kernel

private def box36640_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram34_run8 0 0 5 6 (124993561349671) true).map Grid.toRows)
private def box36640_9_gram34_right : Option (Grid 11) := box36640_9_gram34_rightRows.map Grid.ofRows
private theorem box36640_9_gram34_right_eq : splitChild? row36640Orientation.signs box36640_9_gram34_run8 0 0 5 6 (124993561349671) true = box36640_9_gram34_right := by decide +kernel

private def box36640_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram34_left.bind (run row36640Orientation.signs 2 0xa265a052))).map Grid.toRows)
private def box36640_9_gram35_run0 : Option (Grid 11) := box36640_9_gram35_run0Rows.map Grid.ofRows
private theorem box36640_9_gram35_run0_eq : (box36640_9_gram34_left.bind (run row36640Orientation.signs 2 0xa265a052)) = box36640_9_gram35_run0 := by decide +kernel

private theorem box36640_9_gram35_run : box36640_9_gram34_left.bind (run row36640Orientation.signs 2 0xa265a052) = box36640_9_gram35_run0 :=
  box36640_9_gram35_run0_eq

private def box36640_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram35_run0 0 0 4 5 (88232149729354) false).map Grid.toRows)
private def box36640_9_gram35_left : Option (Grid 11) := box36640_9_gram35_leftRows.map Grid.ofRows
private theorem box36640_9_gram35_left_eq : splitChild? row36640Orientation.signs box36640_9_gram35_run0 0 0 4 5 (88232149729354) false = box36640_9_gram35_left := by decide +kernel

private def box36640_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram35_run0 0 0 4 5 (88232149729354) true).map Grid.toRows)
private def box36640_9_gram35_right : Option (Grid 11) := box36640_9_gram35_rightRows.map Grid.ofRows
private theorem box36640_9_gram35_right_eq : splitChild? row36640Orientation.signs box36640_9_gram35_run0 0 0 4 5 (88232149729354) true = box36640_9_gram35_right := by decide +kernel

private def box36640_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram35_left.bind (run row36640Orientation.signs 8 0x6391637131203298829090838092908380929073938270a132107194a083a39280929382a96190513120321082a6a975759496548654825491542154))).map Grid.toRows)
private def box36640_9_gram36_run0 : Option (Grid 11) := box36640_9_gram36_run0Rows.map Grid.ofRows
private theorem box36640_9_gram36_run0_eq : (box36640_9_gram35_left.bind (run row36640Orientation.signs 8 0x6391637131203298829090838092908380929073938270a132107194a083a39280929382a96190513120321082a6a975759496548654825491542154)) = box36640_9_gram36_run0 := by decide +kernel

private def box36640_9_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram36_run0.bind (run row36640Orientation.signs 8 0x6391637131203298829090838092908380929073938270a132107194a083a39280929382a961905131203210))).map Grid.toRows)
private def box36640_9_gram36_run8 : Option (Grid 11) := box36640_9_gram36_run8Rows.map Grid.ofRows
private theorem box36640_9_gram36_run8_eq : (box36640_9_gram36_run0.bind (run row36640Orientation.signs 8 0x6391637131203298829090838092908380929073938270a132107194a083a39280929382a961905131203210)) = box36640_9_gram36_run8 := by decide +kernel

private def box36640_9_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram36_run8.bind (run row36640Orientation.signs 8 0x6391637131203298829090838092908380929073938270a132107194))).map Grid.toRows)
private def box36640_9_gram36_run16 : Option (Grid 11) := box36640_9_gram36_run16Rows.map Grid.ofRows
private theorem box36640_9_gram36_run16_eq : (box36640_9_gram36_run8.bind (run row36640Orientation.signs 8 0x6391637131203298829090838092908380929073938270a132107194)) = box36640_9_gram36_run16 := by decide +kernel

private def box36640_9_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram36_run16.bind (run row36640Orientation.signs 6 0x639163713120329882909083))).map Grid.toRows)
private def box36640_9_gram36_run24 : Option (Grid 11) := box36640_9_gram36_run24Rows.map Grid.ofRows
private theorem box36640_9_gram36_run24_eq : (box36640_9_gram36_run16.bind (run row36640Orientation.signs 6 0x639163713120329882909083)) = box36640_9_gram36_run24 := by decide +kernel

private theorem box36640_9_gram36_run : box36640_9_gram35_left.bind (run row36640Orientation.signs 30 0x6391637131203298829090838092908380929073938270a132107194a083a39280929382a96190513120321082a6a975759496548654825491542154) = box36640_9_gram36_run24 :=
  run_from_eq row36640Orientation.signs 8 22 0x6391637131203298829090838092908380929073938270a132107194a083a39280929382a96190513120321082a6a975759496548654825491542154 box36640_9_gram36_run0_eq (run_from_eq row36640Orientation.signs 8 14 0x6391637131203298829090838092908380929073938270a132107194a083a39280929382a961905131203210 box36640_9_gram36_run8_eq (run_from_eq row36640Orientation.signs 8 6 0x6391637131203298829090838092908380929073938270a132107194 box36640_9_gram36_run16_eq (box36640_9_gram36_run24_eq)))

def box36640_9_gram36 : Tree 11 := .close 30 0x6391637131203298829090838092908380929073938270a132107194a083a39280929382a96190513120321082a6a975759496548654825491542154
private theorem box36640_9_gram36_checked : box36640_9_gram36.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram36_run (by decide +kernel)

private def box36640_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram35_right.bind (run row36640Orientation.signs 8 0x639163713120329882a671949654865482549154))).map Grid.toRows)
private def box36640_9_gram37_run0 : Option (Grid 11) := box36640_9_gram37_run0Rows.map Grid.ofRows
private theorem box36640_9_gram37_run0_eq : (box36640_9_gram35_right.bind (run row36640Orientation.signs 8 0x639163713120329882a671949654865482549154)) = box36640_9_gram37_run0 := by decide +kernel

private def box36640_9_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram37_run0.bind (run row36640Orientation.signs 2 0x63916371))).map Grid.toRows)
private def box36640_9_gram37_run8 : Option (Grid 11) := box36640_9_gram37_run8Rows.map Grid.ofRows
private theorem box36640_9_gram37_run8_eq : (box36640_9_gram37_run0.bind (run row36640Orientation.signs 2 0x63916371)) = box36640_9_gram37_run8 := by decide +kernel

private theorem box36640_9_gram37_run : box36640_9_gram35_right.bind (run row36640Orientation.signs 10 0x639163713120329882a671949654865482549154) = box36640_9_gram37_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x639163713120329882a671949654865482549154 box36640_9_gram37_run0_eq (box36640_9_gram37_run8_eq)

def box36640_9_gram37 : Tree 11 := .close 10 0x639163713120329882a671949654865482549154
private theorem box36640_9_gram37_checked : box36640_9_gram37.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram37_run (by decide +kernel)

def box36640_9_gram35 : Tree 11 := .split 2 0xa265a052 4 5 (88232149729354) box36640_9_gram36 box36640_9_gram37
private theorem box36640_9_gram35_checked : box36640_9_gram35.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram35_run box36640_9_gram35_left_eq box36640_9_gram35_right_eq box36640_9_gram36_checked box36640_9_gram37_checked

private def box36640_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram34_right.bind (run row36640Orientation.signs 8 0x963063203210319663549083938253629061639882a76397938782a68096a26587649654865460525061))).map Grid.toRows)
private def box36640_9_gram38_run0 : Option (Grid 11) := box36640_9_gram38_run0Rows.map Grid.ofRows
private theorem box36640_9_gram38_run0_eq : (box36640_9_gram34_right.bind (run row36640Orientation.signs 8 0x963063203210319663549083938253629061639882a76397938782a68096a26587649654865460525061)) = box36640_9_gram38_run0 := by decide +kernel

private def box36640_9_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram38_run0.bind (run row36640Orientation.signs 8 0x963063203210319663549083938253629061639882a763979387))).map Grid.toRows)
private def box36640_9_gram38_run8 : Option (Grid 11) := box36640_9_gram38_run8Rows.map Grid.ofRows
private theorem box36640_9_gram38_run8_eq : (box36640_9_gram38_run0.bind (run row36640Orientation.signs 8 0x963063203210319663549083938253629061639882a763979387)) = box36640_9_gram38_run8 := by decide +kernel

private def box36640_9_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram38_run8.bind (run row36640Orientation.signs 5 0x96306320321031966354))).map Grid.toRows)
private def box36640_9_gram38_run16 : Option (Grid 11) := box36640_9_gram38_run16Rows.map Grid.ofRows
private theorem box36640_9_gram38_run16_eq : (box36640_9_gram38_run8.bind (run row36640Orientation.signs 5 0x96306320321031966354)) = box36640_9_gram38_run16 := by decide +kernel

private theorem box36640_9_gram38_run : box36640_9_gram34_right.bind (run row36640Orientation.signs 21 0x963063203210319663549083938253629061639882a76397938782a68096a26587649654865460525061) = box36640_9_gram38_run16 :=
  run_from_eq row36640Orientation.signs 8 13 0x963063203210319663549083938253629061639882a76397938782a68096a26587649654865460525061 box36640_9_gram38_run0_eq (run_from_eq row36640Orientation.signs 8 5 0x963063203210319663549083938253629061639882a763979387 box36640_9_gram38_run8_eq (box36640_9_gram38_run16_eq))

def box36640_9_gram38 : Tree 11 := .close 21 0x963063203210319663549083938253629061639882a76397938782a68096a26587649654865460525061
private theorem box36640_9_gram38_checked : box36640_9_gram38.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram38_run (by decide +kernel)

def box36640_9_gram34 : Tree 11 := .split 9 0x321090515021312032107465219482549154 5 6 (124993561349671) box36640_9_gram35 box36640_9_gram38
private theorem box36640_9_gram34_checked : box36640_9_gram34.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram34_run box36640_9_gram34_left_eq box36640_9_gram34_right_eq box36640_9_gram35_checked box36640_9_gram38_checked

def box36640_9_gram28 : Tree 11 := .split 2 0x21949154 4 5 (75978345855915) box36640_9_gram29 box36640_9_gram34
private theorem box36640_9_gram28_checked : box36640_9_gram28.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram28_run box36640_9_gram28_left_eq box36640_9_gram28_right_eq box36640_9_gram29_checked box36640_9_gram34_checked

def box36640_9_gram24 : Tree 11 := .split 2 0xa2655061 4 5 (51470738109037) box36640_9_gram25 box36640_9_gram28
private theorem box36640_9_gram24_checked : box36640_9_gram24.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram24_run box36640_9_gram24_left_eq box36640_9_gram24_right_eq box36640_9_gram25_checked box36640_9_gram28_checked

private def box36640_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram23_right.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a06190613260639780967194a06260529051321074962194915454625062965260525061))).map Grid.toRows)
private def box36640_9_gram39_run0 : Option (Grid 11) := box36640_9_gram39_run0Rows.map Grid.ofRows
private theorem box36640_9_gram39_run0_eq : (box36640_9_gram23_right.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a06190613260639780967194a06260529051321074962194915454625062965260525061)) = box36640_9_gram39_run0 := by decide +kernel

private def box36640_9_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram39_run0.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a06190613260639780967194a062605290513210))).map Grid.toRows)
private def box36640_9_gram39_run8 : Option (Grid 11) := box36640_9_gram39_run8Rows.map Grid.ofRows
private theorem box36640_9_gram39_run8_eq : (box36640_9_gram39_run0.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a06190613260639780967194a062605290513210)) = box36640_9_gram39_run8 := by decide +kernel

private def box36640_9_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram39_run8.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a0619061))).map Grid.toRows)
private def box36640_9_gram39_run16 : Option (Grid 11) := box36640_9_gram39_run16Rows.map Grid.ofRows
private theorem box36640_9_gram39_run16_eq : (box36640_9_gram39_run8.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a0619061)) = box36640_9_gram39_run16 := by decide +kernel

private def box36640_9_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram39_run16.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a761))).map Grid.toRows)
private def box36640_9_gram39_run24 : Option (Grid 11) := box36640_9_gram39_run24Rows.map Grid.ofRows
private theorem box36640_9_gram39_run24_eq : (box36640_9_gram39_run16.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a761)) = box36640_9_gram39_run24 := by decide +kernel

private def box36640_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram39_run24.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a2652194))).map Grid.toRows)
private def box36640_9_gram39_run32 : Option (Grid 11) := box36640_9_gram39_run32Rows.map Grid.ofRows
private theorem box36640_9_gram39_run32_eq : (box36640_9_gram39_run24.bind (run row36640Orientation.signs 8 0x21a02190213032963196a175a2652194)) = box36640_9_gram39_run32 := by decide +kernel

private theorem box36640_9_gram39_run : box36640_9_gram23_right.bind (run row36640Orientation.signs 40 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a06190613260639780967194a06260529051321074962194915454625062965260525061) = box36640_9_gram39_run32 :=
  run_from_eq row36640Orientation.signs 8 32 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a06190613260639780967194a06260529051321074962194915454625062965260525061 box36640_9_gram39_run0_eq (run_from_eq row36640Orientation.signs 8 24 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a06190613260639780967194a062605290513210 box36640_9_gram39_run8_eq (run_from_eq row36640Orientation.signs 8 16 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a0619061 box36640_9_gram39_run16_eq (run_from_eq row36640Orientation.signs 8 8 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a761 box36640_9_gram39_run24_eq (box36640_9_gram39_run32_eq))))

def box36640_9_gram39 : Tree 11 := .close 40 0x21a02190213032963196a175a2652194a0839163906360526571a3716371a76131208096a175716590837561a06190613260639780967194a06260529051321074962194915454625062965260525061
private theorem box36640_9_gram39_checked : box36640_9_gram39.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram39_run (by decide +kernel)

def box36640_9_gram23 : Tree 11 := .split 0 0x0 5 6 (149501169096549) box36640_9_gram24 box36640_9_gram39
private theorem box36640_9_gram23_checked : box36640_9_gram23.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram23_run box36640_9_gram23_left_eq box36640_9_gram23_right_eq box36640_9_gram24_checked box36640_9_gram39_checked

def box36640_9_gram1 : Tree 11 := .split 0 0x0 5 6 (100485953602793) box36640_9_gram2 box36640_9_gram23
private theorem box36640_9_gram1_checked : box36640_9_gram1.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram1_run box36640_9_gram1_left_eq box36640_9_gram1_right_eq box36640_9_gram2_checked box36640_9_gram23_checked

private theorem box36640_9_gram40_run : box36640_9_gram0_right.bind (run row36640Orientation.signs 0 0x0) = box36640_9_gram0_right :=
  run_from_zero row36640Orientation.signs 0 box36640_9_gram0_right

private def box36640_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram0_right 0 0 5 6 (77430610032610) false).map Grid.toRows)
private def box36640_9_gram40_left : Option (Grid 11) := box36640_9_gram40_leftRows.map Grid.ofRows
private theorem box36640_9_gram40_left_eq : splitChild? row36640Orientation.signs box36640_9_gram0_right 0 0 5 6 (77430610032610) false = box36640_9_gram40_left := by decide +kernel

private def box36640_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram0_right 0 0 5 6 (77430610032610) true).map Grid.toRows)
private def box36640_9_gram40_right : Option (Grid 11) := box36640_9_gram40_rightRows.map Grid.ofRows
private theorem box36640_9_gram40_right_eq : splitChild? row36640Orientation.signs box36640_9_gram0_right 0 0 5 6 (77430610032610) true = box36640_9_gram40_right := by decide +kernel

private def box36640_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram40_left.bind (run row36640Orientation.signs 3 0x321021a6a265))).map Grid.toRows)
private def box36640_9_gram41_run0 : Option (Grid 11) := box36640_9_gram41_run0Rows.map Grid.ofRows
private theorem box36640_9_gram41_run0_eq : (box36640_9_gram40_left.bind (run row36640Orientation.signs 3 0x321021a6a265)) = box36640_9_gram41_run0 := by decide +kernel

private theorem box36640_9_gram41_run : box36640_9_gram40_left.bind (run row36640Orientation.signs 3 0x321021a6a265) = box36640_9_gram41_run0 :=
  box36640_9_gram41_run0_eq

private def box36640_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram41_run0 0 0 4 5 (149501169096549) false).map Grid.toRows)
private def box36640_9_gram41_left : Option (Grid 11) := box36640_9_gram41_leftRows.map Grid.ofRows
private theorem box36640_9_gram41_left_eq : splitChild? row36640Orientation.signs box36640_9_gram41_run0 0 0 4 5 (149501169096549) false = box36640_9_gram41_left := by decide +kernel

private def box36640_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram41_run0 0 0 4 5 (149501169096549) true).map Grid.toRows)
private def box36640_9_gram41_right : Option (Grid 11) := box36640_9_gram41_rightRows.map Grid.ofRows
private theorem box36640_9_gram41_right_eq : splitChild? row36640Orientation.signs box36640_9_gram41_run0 0 0 4 5 (149501169096549) true = box36640_9_gram41_right := by decide +kernel

private theorem box36640_9_gram42_run : box36640_9_gram41_left.bind (run row36640Orientation.signs 0 0x0) = box36640_9_gram41_left :=
  run_from_zero row36640Orientation.signs 0 box36640_9_gram41_left

private def box36640_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram41_left 0 0 5 6 (39943066323946) false).map Grid.toRows)
private def box36640_9_gram42_left : Option (Grid 11) := box36640_9_gram42_leftRows.map Grid.ofRows
private theorem box36640_9_gram42_left_eq : splitChild? row36640Orientation.signs box36640_9_gram41_left 0 0 5 6 (39943066323946) false = box36640_9_gram42_left := by decide +kernel

private def box36640_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram41_left 0 0 5 6 (39943066323946) true).map Grid.toRows)
private def box36640_9_gram42_right : Option (Grid 11) := box36640_9_gram42_rightRows.map Grid.ofRows
private theorem box36640_9_gram42_right_eq : splitChild? row36640Orientation.signs box36640_9_gram41_left 0 0 5 6 (39943066323946) true = box36640_9_gram42_right := by decide +kernel

private def box36640_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram42_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_9_gram43_run0 : Option (Grid 11) := box36640_9_gram43_run0Rows.map Grid.ofRows
private theorem box36640_9_gram43_run0_eq : (box36640_9_gram42_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_9_gram43_run0 := by decide +kernel

private theorem box36640_9_gram43_run : box36640_9_gram42_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_9_gram43_run0 :=
  box36640_9_gram43_run0_eq

def box36640_9_gram43 : Tree 11 := .close 1 0xa265
private theorem box36640_9_gram43_checked : box36640_9_gram43.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram43_run (by decide +kernel)

private def box36640_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram42_right.bind (run row36640Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36640_9_gram44_run0 : Option (Grid 11) := box36640_9_gram44_run0Rows.map Grid.ofRows
private theorem box36640_9_gram44_run0_eq : (box36640_9_gram42_right.bind (run row36640Orientation.signs 1 0x3120)) = box36640_9_gram44_run0 := by decide +kernel

private theorem box36640_9_gram44_run : box36640_9_gram42_right.bind (run row36640Orientation.signs 1 0x3120) = box36640_9_gram44_run0 :=
  box36640_9_gram44_run0_eq

private def box36640_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram44_run0 0 0 4 5 (124993561349671) false).map Grid.toRows)
private def box36640_9_gram44_left : Option (Grid 11) := box36640_9_gram44_leftRows.map Grid.ofRows
private theorem box36640_9_gram44_left_eq : splitChild? row36640Orientation.signs box36640_9_gram44_run0 0 0 4 5 (124993561349671) false = box36640_9_gram44_left := by decide +kernel

private def box36640_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram44_run0 0 0 4 5 (124993561349671) true).map Grid.toRows)
private def box36640_9_gram44_right : Option (Grid 11) := box36640_9_gram44_rightRows.map Grid.ofRows
private theorem box36640_9_gram44_right_eq : splitChild? row36640Orientation.signs box36640_9_gram44_run0 0 0 4 5 (124993561349671) true = box36640_9_gram44_right := by decide +kernel

private def box36640_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram44_left.bind (run row36640Orientation.signs 4 0x7194905191545042))).map Grid.toRows)
private def box36640_9_gram45_run0 : Option (Grid 11) := box36640_9_gram45_run0Rows.map Grid.ofRows
private theorem box36640_9_gram45_run0_eq : (box36640_9_gram44_left.bind (run row36640Orientation.signs 4 0x7194905191545042)) = box36640_9_gram45_run0 := by decide +kernel

private theorem box36640_9_gram45_run : box36640_9_gram44_left.bind (run row36640Orientation.signs 4 0x7194905191545042) = box36640_9_gram45_run0 :=
  box36640_9_gram45_run0_eq

private def box36640_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram45_run0 0 0 5 6 (58686838178278) false).map Grid.toRows)
private def box36640_9_gram45_left : Option (Grid 11) := box36640_9_gram45_leftRows.map Grid.ofRows
private theorem box36640_9_gram45_left_eq : splitChild? row36640Orientation.signs box36640_9_gram45_run0 0 0 5 6 (58686838178278) false = box36640_9_gram45_left := by decide +kernel

private def box36640_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram45_run0 0 0 5 6 (58686838178278) true).map Grid.toRows)
private def box36640_9_gram45_right : Option (Grid 11) := box36640_9_gram45_rightRows.map Grid.ofRows
private theorem box36640_9_gram45_right_eq : splitChild? row36640Orientation.signs box36640_9_gram45_run0 0 0 5 6 (58686838178278) true = box36640_9_gram45_right := by decide +kernel

private def box36640_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram45_left.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a04250429651a451a05140515021a965a4657465a2654265a16571652165619496549651))).map Grid.toRows)
private def box36640_9_gram46_run0 : Option (Grid 11) := box36640_9_gram46_run0Rows.map Grid.ofRows
private theorem box36640_9_gram46_run0_eq : (box36640_9_gram45_left.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a04250429651a451a05140515021a965a4657465a2654265a16571652165619496549651)) = box36640_9_gram46_run0 := by decide +kernel

private def box36640_9_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram46_run0.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a04250429651a451a05140515021a965a4657465))).map Grid.toRows)
private def box36640_9_gram46_run8 : Option (Grid 11) := box36640_9_gram46_run8Rows.map Grid.ofRows
private theorem box36640_9_gram46_run8_eq : (box36640_9_gram46_run0.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a04250429651a451a05140515021a965a4657465)) = box36640_9_gram46_run8 := by decide +kernel

private def box36640_9_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram46_run8.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a0425042))).map Grid.toRows)
private def box36640_9_gram46_run16 : Option (Grid 11) := box36640_9_gram46_run16Rows.map Grid.ofRows
private theorem box36640_9_gram46_run16_eq : (box36640_9_gram46_run8.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a0425042)) = box36640_9_gram46_run16 := by decide +kernel

private def box36640_9_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram46_run16.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a9))).map Grid.toRows)
private def box36640_9_gram46_run24 : Option (Grid 11) := box36640_9_gram46_run24Rows.map Grid.ofRows
private theorem box36640_9_gram46_run24_eq : (box36640_9_gram46_run16.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a9)) = box36640_9_gram46_run24 := by decide +kernel

private def box36640_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram46_run24.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a0425042))).map Grid.toRows)
private def box36640_9_gram46_run32 : Option (Grid 11) := box36640_9_gram46_run32Rows.map Grid.ofRows
private theorem box36640_9_gram46_run32_eq : (box36640_9_gram46_run24.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a0425042)) = box36640_9_gram46_run32 := by decide +kernel

private def box36640_9_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram46_run32.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a0))).map Grid.toRows)
private def box36640_9_gram46_run40 : Option (Grid 11) := box36640_9_gram46_run40Rows.map Grid.ofRows
private theorem box36640_9_gram46_run40_eq : (box36640_9_gram46_run32.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a0)) = box36640_9_gram46_run40 := by decide +kernel

private def box36640_9_gram46_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram46_run40.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a03240))).map Grid.toRows)
private def box36640_9_gram46_run48 : Option (Grid 11) := box36640_9_gram46_run48Rows.map Grid.ofRows
private theorem box36640_9_gram46_run48_eq : (box36640_9_gram46_run40.bind (run row36640Orientation.signs 8 0x9671965171a09120a0986194907380739342a04290a170a1a76171a03240)) = box36640_9_gram46_run48 := by decide +kernel

private def box36640_9_gram46_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram46_run48.bind (run row36640Orientation.signs 7 0x9671965171a09120a09861949073))).map Grid.toRows)
private def box36640_9_gram46_run56 : Option (Grid 11) := box36640_9_gram46_run56Rows.map Grid.ofRows
private theorem box36640_9_gram46_run56_eq : (box36640_9_gram46_run48.bind (run row36640Orientation.signs 7 0x9671965171a09120a09861949073)) = box36640_9_gram46_run56 := by decide +kernel

private theorem box36640_9_gram46_run : box36640_9_gram45_left.bind (run row36640Orientation.signs 63 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a04250429651a451a05140515021a965a4657465a2654265a16571652165619496549651) = box36640_9_gram46_run56 :=
  run_from_eq row36640Orientation.signs 8 55 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a04250429651a451a05140515021a965a4657465a2654265a16571652165619496549651 box36640_9_gram46_run0_eq (run_from_eq row36640Orientation.signs 8 47 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a04250429651a451a05140515021a965a4657465 box36640_9_gram46_run8_eq (run_from_eq row36640Orientation.signs 8 39 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a0425042 box36640_9_gram46_run16_eq (run_from_eq row36640Orientation.signs 8 31 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a9 box36640_9_gram46_run24_eq (run_from_eq row36640Orientation.signs 8 23 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a0425042 box36640_9_gram46_run32_eq (run_from_eq row36640Orientation.signs 8 15 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a0 box36640_9_gram46_run40_eq (run_from_eq row36640Orientation.signs 8 7 0x9671965171a09120a0986194907380739342a04290a170a1a76171a03240 box36640_9_gram46_run48_eq (box36640_9_gram46_run56_eq)))))))

def box36640_9_gram46 : Tree 11 := .close 63 0x9671965171a09120a0986194907380739342a04290a170a1a76171a0324071a943a89176a371a7619651405171a03120321071946194a0626052a042504270a1a9519651405150213120321071a942a67496a465a16521656194a04250429651a451a05140515021a965a4657465a2654265a16571652165619496549651
private theorem box36640_9_gram46_checked : box36640_9_gram46.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram46_run (by decide +kernel)

private def box36640_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram45_right.bind (run row36640Orientation.signs 3 0xa26542659651))).map Grid.toRows)
private def box36640_9_gram47_run0 : Option (Grid 11) := box36640_9_gram47_run0Rows.map Grid.ofRows
private theorem box36640_9_gram47_run0_eq : (box36640_9_gram45_right.bind (run row36640Orientation.signs 3 0xa26542659651)) = box36640_9_gram47_run0 := by decide +kernel

private theorem box36640_9_gram47_run : box36640_9_gram45_right.bind (run row36640Orientation.signs 3 0xa26542659651) = box36640_9_gram47_run0 :=
  box36640_9_gram47_run0_eq

private def box36640_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram47_run0 0 0 4 5 (112739757476232) false).map Grid.toRows)
private def box36640_9_gram47_left : Option (Grid 11) := box36640_9_gram47_leftRows.map Grid.ofRows
private theorem box36640_9_gram47_left_eq : splitChild? row36640Orientation.signs box36640_9_gram47_run0 0 0 4 5 (112739757476232) false = box36640_9_gram47_left := by decide +kernel

private def box36640_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram47_run0 0 0 4 5 (112739757476232) true).map Grid.toRows)
private def box36640_9_gram47_right : Option (Grid 11) := box36640_9_gram47_rightRows.map Grid.ofRows
private theorem box36640_9_gram47_right_eq : splitChild? row36640Orientation.signs box36640_9_gram47_run0 0 0 4 5 (112739757476232) true = box36640_9_gram47_right := by decide +kernel

private def box36640_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram47_left.bind (run row36640Orientation.signs 8 0x6391637171303120321031a9a398329882a67196a9652165619498649654865492549154))).map Grid.toRows)
private def box36640_9_gram48_run0 : Option (Grid 11) := box36640_9_gram48_run0Rows.map Grid.ofRows
private theorem box36640_9_gram48_run0_eq : (box36640_9_gram47_left.bind (run row36640Orientation.signs 8 0x6391637171303120321031a9a398329882a67196a9652165619498649654865492549154)) = box36640_9_gram48_run0 := by decide +kernel

private def box36640_9_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram48_run0.bind (run row36640Orientation.signs 8 0x6391637171303120321031a9a398329882a67196))).map Grid.toRows)
private def box36640_9_gram48_run8 : Option (Grid 11) := box36640_9_gram48_run8Rows.map Grid.ofRows
private theorem box36640_9_gram48_run8_eq : (box36640_9_gram48_run0.bind (run row36640Orientation.signs 8 0x6391637171303120321031a9a398329882a67196)) = box36640_9_gram48_run8 := by decide +kernel

private def box36640_9_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram48_run8.bind (run row36640Orientation.signs 2 0x63916371))).map Grid.toRows)
private def box36640_9_gram48_run16 : Option (Grid 11) := box36640_9_gram48_run16Rows.map Grid.ofRows
private theorem box36640_9_gram48_run16_eq : (box36640_9_gram48_run8.bind (run row36640Orientation.signs 2 0x63916371)) = box36640_9_gram48_run16 := by decide +kernel

private theorem box36640_9_gram48_run : box36640_9_gram47_left.bind (run row36640Orientation.signs 18 0x6391637171303120321031a9a398329882a67196a9652165619498649654865492549154) = box36640_9_gram48_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0x6391637171303120321031a9a398329882a67196a9652165619498649654865492549154 box36640_9_gram48_run0_eq (run_from_eq row36640Orientation.signs 8 2 0x6391637171303120321031a9a398329882a67196 box36640_9_gram48_run8_eq (box36640_9_gram48_run16_eq))

def box36640_9_gram48 : Tree 11 := .close 18 0x6391637171303120321031a9a398329882a67196a9652165619498649654865492549154
private theorem box36640_9_gram48_checked : box36640_9_gram48.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram48_run (by decide +kernel)

private def box36640_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram47_right.bind (run row36640Orientation.signs 8 0x63916371713031203298639782a671967194619498649654865492549154))).map Grid.toRows)
private def box36640_9_gram49_run0 : Option (Grid 11) := box36640_9_gram49_run0Rows.map Grid.ofRows
private theorem box36640_9_gram49_run0_eq : (box36640_9_gram47_right.bind (run row36640Orientation.signs 8 0x63916371713031203298639782a671967194619498649654865492549154)) = box36640_9_gram49_run0 := by decide +kernel

private def box36640_9_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram49_run0.bind (run row36640Orientation.signs 7 0x63916371713031203298639782a6))).map Grid.toRows)
private def box36640_9_gram49_run8 : Option (Grid 11) := box36640_9_gram49_run8Rows.map Grid.ofRows
private theorem box36640_9_gram49_run8_eq : (box36640_9_gram49_run0.bind (run row36640Orientation.signs 7 0x63916371713031203298639782a6)) = box36640_9_gram49_run8 := by decide +kernel

private theorem box36640_9_gram49_run : box36640_9_gram47_right.bind (run row36640Orientation.signs 15 0x63916371713031203298639782a671967194619498649654865492549154) = box36640_9_gram49_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x63916371713031203298639782a671967194619498649654865492549154 box36640_9_gram49_run0_eq (box36640_9_gram49_run8_eq)

def box36640_9_gram49 : Tree 11 := .close 15 0x63916371713031203298639782a671967194619498649654865492549154
private theorem box36640_9_gram49_checked : box36640_9_gram49.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram49_run (by decide +kernel)

def box36640_9_gram47 : Tree 11 := .split 3 0xa26542659651 4 5 (112739757476232) box36640_9_gram48 box36640_9_gram49
private theorem box36640_9_gram47_checked : box36640_9_gram47.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram47_run box36640_9_gram47_left_eq box36640_9_gram47_right_eq box36640_9_gram48_checked box36640_9_gram49_checked

def box36640_9_gram45 : Tree 11 := .split 4 0x7194905191545042 5 6 (58686838178278) box36640_9_gram46 box36640_9_gram47
private theorem box36640_9_gram45_checked : box36640_9_gram45.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram45_run box36640_9_gram45_left_eq box36640_9_gram45_right_eq box36640_9_gram46_checked box36640_9_gram47_checked

private def box36640_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram44_right.bind (run row36640Orientation.signs 8 0xa98570a4719498428542a0429051405182a681a67465865482549154a0525042a451))).map Grid.toRows)
private def box36640_9_gram50_run0 : Option (Grid 11) := box36640_9_gram50_run0Rows.map Grid.ofRows
private theorem box36640_9_gram50_run0_eq : (box36640_9_gram44_right.bind (run row36640Orientation.signs 8 0xa98570a4719498428542a0429051405182a681a67465865482549154a0525042a451)) = box36640_9_gram50_run0 := by decide +kernel

private def box36640_9_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram50_run0.bind (run row36640Orientation.signs 8 0xa98570a4719498428542a0429051405182a6))).map Grid.toRows)
private def box36640_9_gram50_run8 : Option (Grid 11) := box36640_9_gram50_run8Rows.map Grid.ofRows
private theorem box36640_9_gram50_run8_eq : (box36640_9_gram50_run0.bind (run row36640Orientation.signs 8 0xa98570a4719498428542a0429051405182a6)) = box36640_9_gram50_run8 := by decide +kernel

private def box36640_9_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram50_run8.bind (run row36640Orientation.signs 1 0xa985))).map Grid.toRows)
private def box36640_9_gram50_run16 : Option (Grid 11) := box36640_9_gram50_run16Rows.map Grid.ofRows
private theorem box36640_9_gram50_run16_eq : (box36640_9_gram50_run8.bind (run row36640Orientation.signs 1 0xa985)) = box36640_9_gram50_run16 := by decide +kernel

private theorem box36640_9_gram50_run : box36640_9_gram44_right.bind (run row36640Orientation.signs 17 0xa98570a4719498428542a0429051405182a681a67465865482549154a0525042a451) = box36640_9_gram50_run16 :=
  run_from_eq row36640Orientation.signs 8 9 0xa98570a4719498428542a0429051405182a681a67465865482549154a0525042a451 box36640_9_gram50_run0_eq (run_from_eq row36640Orientation.signs 8 1 0xa98570a4719498428542a0429051405182a6 box36640_9_gram50_run8_eq (box36640_9_gram50_run16_eq))

private def box36640_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram50_run16 0 0 5 6 (58686838178278) false).map Grid.toRows)
private def box36640_9_gram50_left : Option (Grid 11) := box36640_9_gram50_leftRows.map Grid.ofRows
private theorem box36640_9_gram50_left_eq : splitChild? row36640Orientation.signs box36640_9_gram50_run16 0 0 5 6 (58686838178278) false = box36640_9_gram50_left := by decide +kernel

private def box36640_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram50_run16 0 0 5 6 (58686838178278) true).map Grid.toRows)
private def box36640_9_gram50_right : Option (Grid 11) := box36640_9_gram50_rightRows.map Grid.ofRows
private theorem box36640_9_gram50_right_eq : splitChild? row36640Orientation.signs box36640_9_gram50_run16 0 0 5 6 (58686838178278) true = box36640_9_gram50_right := by decide +kernel

private def box36640_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram50_left.bind (run row36640Orientation.signs 8 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a371534171a03120431032107183a0626052a04270a1502131203210a465a26571652165))).map Grid.toRows)
private def box36640_9_gram51_run0 : Option (Grid 11) := box36640_9_gram51_run0Rows.map Grid.ofRows
private theorem box36640_9_gram51_run0_eq : (box36640_9_gram50_left.bind (run row36640Orientation.signs 8 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a371534171a03120431032107183a0626052a04270a1502131203210a465a26571652165)) = box36640_9_gram51_run0 := by decide +kernel

private def box36640_9_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram51_run0.bind (run row36640Orientation.signs 8 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a371534171a03120431032107183a0626052a042))).map Grid.toRows)
private def box36640_9_gram51_run8 : Option (Grid 11) := box36640_9_gram51_run8Rows.map Grid.ofRows
private theorem box36640_9_gram51_run8_eq : (box36640_9_gram51_run0.bind (run row36640Orientation.signs 8 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a371534171a03120431032107183a0626052a042)) = box36640_9_gram51_run8 := by decide +kernel

private def box36640_9_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram51_run8.bind (run row36640Orientation.signs 8 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a3715341))).map Grid.toRows)
private def box36640_9_gram51_run16 : Option (Grid 11) := box36640_9_gram51_run16Rows.map Grid.ofRows
private theorem box36640_9_gram51_run16_eq : (box36640_9_gram51_run8.bind (run row36640Orientation.signs 8 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a3715341)) = box36640_9_gram51_run16 := by decide +kernel

private def box36640_9_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram51_run16.bind (run row36640Orientation.signs 8 0x91529120921090739382324093874365534131203210436553413120321043655341))).map Grid.toRows)
private def box36640_9_gram51_run24 : Option (Grid 11) := box36640_9_gram51_run24Rows.map Grid.ofRows
private theorem box36640_9_gram51_run24_eq : (box36640_9_gram51_run16.bind (run row36640Orientation.signs 8 0x91529120921090739382324093874365534131203210436553413120321043655341)) = box36640_9_gram51_run24 := by decide +kernel

private def box36640_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram51_run24.bind (run row36640Orientation.signs 8 0x915291209210907393823240938743655341))).map Grid.toRows)
private def box36640_9_gram51_run32 : Option (Grid 11) := box36640_9_gram51_run32Rows.map Grid.ofRows
private theorem box36640_9_gram51_run32_eq : (box36640_9_gram51_run24.bind (run row36640Orientation.signs 8 0x915291209210907393823240938743655341)) = box36640_9_gram51_run32 := by decide +kernel

private def box36640_9_gram51_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram51_run32.bind (run row36640Orientation.signs 1 0x9152))).map Grid.toRows)
private def box36640_9_gram51_run40 : Option (Grid 11) := box36640_9_gram51_run40Rows.map Grid.ofRows
private theorem box36640_9_gram51_run40_eq : (box36640_9_gram51_run32.bind (run row36640Orientation.signs 1 0x9152)) = box36640_9_gram51_run40 := by decide +kernel

private theorem box36640_9_gram51_run : box36640_9_gram50_left.bind (run row36640Orientation.signs 41 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a371534171a03120431032107183a0626052a04270a1502131203210a465a26571652165) = box36640_9_gram51_run40 :=
  run_from_eq row36640Orientation.signs 8 33 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a371534171a03120431032107183a0626052a04270a1502131203210a465a26571652165 box36640_9_gram51_run0_eq (run_from_eq row36640Orientation.signs 8 25 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a371534171a03120431032107183a0626052a042 box36640_9_gram51_run8_eq (run_from_eq row36640Orientation.signs 8 17 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a3715341 box36640_9_gram51_run16_eq (run_from_eq row36640Orientation.signs 8 9 0x91529120921090739382324093874365534131203210436553413120321043655341 box36640_9_gram51_run24_eq (run_from_eq row36640Orientation.signs 8 1 0x915291209210907393823240938743655341 box36640_9_gram51_run32_eq (box36640_9_gram51_run40_eq)))))

def box36640_9_gram51 : Tree 11 := .close 41 0x9152912092109073938232409387436553413120321043655341312032104365534131203210436587a390a170a1a371534171a03120431032107183a0626052a04270a1502131203210a465a26571652165
private theorem box36640_9_gram51_checked : box36640_9_gram51.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram50_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram51_run (by decide +kernel)

private def box36640_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram50_right.bind (run row36640Orientation.signs 8 0x8063639131203210329882a6a2652165965486549651))).map Grid.toRows)
private def box36640_9_gram52_run0 : Option (Grid 11) := box36640_9_gram52_run0Rows.map Grid.ofRows
private theorem box36640_9_gram52_run0_eq : (box36640_9_gram50_right.bind (run row36640Orientation.signs 8 0x8063639131203210329882a6a2652165965486549651)) = box36640_9_gram52_run0 := by decide +kernel

private def box36640_9_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram52_run0.bind (run row36640Orientation.signs 3 0x806363913120))).map Grid.toRows)
private def box36640_9_gram52_run8 : Option (Grid 11) := box36640_9_gram52_run8Rows.map Grid.ofRows
private theorem box36640_9_gram52_run8_eq : (box36640_9_gram52_run0.bind (run row36640Orientation.signs 3 0x806363913120)) = box36640_9_gram52_run8 := by decide +kernel

private theorem box36640_9_gram52_run : box36640_9_gram50_right.bind (run row36640Orientation.signs 11 0x8063639131203210329882a6a2652165965486549651) = box36640_9_gram52_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x8063639131203210329882a6a2652165965486549651 box36640_9_gram52_run0_eq (box36640_9_gram52_run8_eq)

def box36640_9_gram52 : Tree 11 := .close 11 0x8063639131203210329882a6a2652165965486549651
private theorem box36640_9_gram52_checked : box36640_9_gram52.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram52_run (by decide +kernel)

def box36640_9_gram50 : Tree 11 := .split 17 0xa98570a4719498428542a0429051405182a681a67465865482549154a0525042a451 5 6 (58686838178278) box36640_9_gram51 box36640_9_gram52
private theorem box36640_9_gram50_checked : box36640_9_gram50.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram50_run box36640_9_gram50_left_eq box36640_9_gram50_right_eq box36640_9_gram51_checked box36640_9_gram52_checked

def box36640_9_gram44 : Tree 11 := .split 1 0x3120 4 5 (124993561349671) box36640_9_gram45 box36640_9_gram50
private theorem box36640_9_gram44_checked : box36640_9_gram44.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram44_run box36640_9_gram44_left_eq box36640_9_gram44_right_eq box36640_9_gram45_checked box36640_9_gram50_checked

def box36640_9_gram42 : Tree 11 := .split 0 0x0 5 6 (39943066323946) box36640_9_gram43 box36640_9_gram44
private theorem box36640_9_gram42_checked : box36640_9_gram42.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram42_run box36640_9_gram42_left_eq box36640_9_gram42_right_eq box36640_9_gram43_checked box36640_9_gram44_checked

private def box36640_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram41_right.bind (run row36640Orientation.signs 8 0x4130432031203298938792858764984285424051504174a682a686a482545042a45140515041))).map Grid.toRows)
private def box36640_9_gram53_run0 : Option (Grid 11) := box36640_9_gram53_run0Rows.map Grid.ofRows
private theorem box36640_9_gram53_run0_eq : (box36640_9_gram41_right.bind (run row36640Orientation.signs 8 0x4130432031203298938792858764984285424051504174a682a686a482545042a45140515041)) = box36640_9_gram53_run0 := by decide +kernel

private def box36640_9_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram53_run0.bind (run row36640Orientation.signs 8 0x41304320312032989387928587649842854240515041))).map Grid.toRows)
private def box36640_9_gram53_run8 : Option (Grid 11) := box36640_9_gram53_run8Rows.map Grid.ofRows
private theorem box36640_9_gram53_run8_eq : (box36640_9_gram53_run0.bind (run row36640Orientation.signs 8 0x41304320312032989387928587649842854240515041)) = box36640_9_gram53_run8 := by decide +kernel

private def box36640_9_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram53_run8.bind (run row36640Orientation.signs 3 0x413043203120))).map Grid.toRows)
private def box36640_9_gram53_run16 : Option (Grid 11) := box36640_9_gram53_run16Rows.map Grid.ofRows
private theorem box36640_9_gram53_run16_eq : (box36640_9_gram53_run8.bind (run row36640Orientation.signs 3 0x413043203120)) = box36640_9_gram53_run16 := by decide +kernel

private theorem box36640_9_gram53_run : box36640_9_gram41_right.bind (run row36640Orientation.signs 19 0x4130432031203298938792858764984285424051504174a682a686a482545042a45140515041) = box36640_9_gram53_run16 :=
  run_from_eq row36640Orientation.signs 8 11 0x4130432031203298938792858764984285424051504174a682a686a482545042a45140515041 box36640_9_gram53_run0_eq (run_from_eq row36640Orientation.signs 8 3 0x41304320312032989387928587649842854240515041 box36640_9_gram53_run8_eq (box36640_9_gram53_run16_eq))

def box36640_9_gram53 : Tree 11 := .close 19 0x4130432031203298938792858764984285424051504174a682a686a482545042a45140515041
private theorem box36640_9_gram53_checked : box36640_9_gram53.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram53_run (by decide +kernel)

def box36640_9_gram41 : Tree 11 := .split 3 0x321021a6a265 4 5 (149501169096549) box36640_9_gram42 box36640_9_gram53
private theorem box36640_9_gram41_checked : box36640_9_gram41.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram41_run box36640_9_gram41_left_eq box36640_9_gram41_right_eq box36640_9_gram42_checked box36640_9_gram53_checked

private theorem box36640_9_gram54_run : box36640_9_gram40_right.bind (run row36640Orientation.signs 0 0x0) = box36640_9_gram40_right :=
  run_from_zero row36640Orientation.signs 0 box36640_9_gram40_right

private def box36640_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram40_right 0 0 5 6 (114918153741274) false).map Grid.toRows)
private def box36640_9_gram54_left : Option (Grid 11) := box36640_9_gram54_leftRows.map Grid.ofRows
private theorem box36640_9_gram54_left_eq : splitChild? row36640Orientation.signs box36640_9_gram40_right 0 0 5 6 (114918153741274) false = box36640_9_gram54_left := by decide +kernel

private def box36640_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram40_right 0 0 5 6 (114918153741274) true).map Grid.toRows)
private def box36640_9_gram54_right : Option (Grid 11) := box36640_9_gram54_rightRows.map Grid.ofRows
private theorem box36640_9_gram54_right_eq : splitChild? row36640Orientation.signs box36640_9_gram40_right 0 0 5 6 (114918153741274) true = box36640_9_gram54_right := by decide +kernel

private def box36640_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram54_left.bind (run row36640Orientation.signs 6 0x3210216521a67465a2657165))).map Grid.toRows)
private def box36640_9_gram55_run0 : Option (Grid 11) := box36640_9_gram55_run0Rows.map Grid.ofRows
private theorem box36640_9_gram55_run0_eq : (box36640_9_gram54_left.bind (run row36640Orientation.signs 6 0x3210216521a67465a2657165)) = box36640_9_gram55_run0 := by decide +kernel

private theorem box36640_9_gram55_run : box36640_9_gram54_left.bind (run row36640Orientation.signs 6 0x3210216521a67465a2657165) = box36640_9_gram55_run0 :=
  box36640_9_gram55_run0_eq

private def box36640_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram55_run0 0 0 4 5 (135704356132873) false).map Grid.toRows)
private def box36640_9_gram55_left : Option (Grid 11) := box36640_9_gram55_leftRows.map Grid.ofRows
private theorem box36640_9_gram55_left_eq : splitChild? row36640Orientation.signs box36640_9_gram55_run0 0 0 4 5 (135704356132873) false = box36640_9_gram55_left := by decide +kernel

private def box36640_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_9_gram55_run0 0 0 4 5 (135704356132873) true).map Grid.toRows)
private def box36640_9_gram55_right : Option (Grid 11) := box36640_9_gram55_rightRows.map Grid.ofRows
private theorem box36640_9_gram55_right_eq : splitChild? row36640Orientation.signs box36640_9_gram55_run0 0 0 4 5 (135704356132873) true = box36640_9_gram55_right := by decide +kernel

private def box36640_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram55_left.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382438253629632637131203210329893873196879343926371936172947183854296a163a1a37131203298938782a681a6a9757594719487649654865482549154))).map Grid.toRows)
private def box36640_9_gram56_run0 : Option (Grid 11) := box36640_9_gram56_run0Rows.map Grid.ofRows
private theorem box36640_9_gram56_run0_eq : (box36640_9_gram55_left.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382438253629632637131203210329893873196879343926371936172947183854296a163a1a37131203298938782a681a6a9757594719487649654865482549154)) = box36640_9_gram56_run0 := by decide +kernel

private def box36640_9_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram56_run0.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382438253629632637131203210329893873196879343926371936172947183854296a163a1a37131203298938782a681a6))).map Grid.toRows)
private def box36640_9_gram56_run8 : Option (Grid 11) := box36640_9_gram56_run8Rows.map Grid.ofRows
private theorem box36640_9_gram56_run8_eq : (box36640_9_gram56_run0.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382438253629632637131203210329893873196879343926371936172947183854296a163a1a37131203298938782a681a6)) = box36640_9_gram56_run8 := by decide +kernel

private def box36640_9_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram56_run8.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a57495746598648654635487938293758385738273439293824382536296326371312032103298938731968793439263719361729471838542))).map Grid.toRows)
private def box36640_9_gram56_run16 : Option (Grid 11) := box36640_9_gram56_run16Rows.map Grid.ofRows
private theorem box36640_9_gram56_run16_eq : (box36640_9_gram56_run8.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a57495746598648654635487938293758385738273439293824382536296326371312032103298938731968793439263719361729471838542)) = box36640_9_gram56_run16 := by decide +kernel

private def box36640_9_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram56_run16.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a574957465986486546354879382937583857382734392938243825362963263713120321032989387))).map Grid.toRows)
private def box36640_9_gram56_run24 : Option (Grid 11) := box36640_9_gram56_run24Rows.map Grid.ofRows
private theorem box36640_9_gram56_run24_eq : (box36640_9_gram56_run16.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a574957465986486546354879382937583857382734392938243825362963263713120321032989387)) = box36640_9_gram56_run24 := by decide +kernel

private def box36640_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram56_run24.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382))).map Grid.toRows)
private def box36640_9_gram56_run32 : Option (Grid 11) := box36640_9_gram56_run32Rows.map Grid.ofRows
private theorem box36640_9_gram56_run32_eq : (box36640_9_gram56_run24.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382)) = box36640_9_gram56_run32 := by decide +kernel

private def box36640_9_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram56_run32.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a57495746598648654))).map Grid.toRows)
private def box36640_9_gram56_run40 : Option (Grid 11) := box36640_9_gram56_run40Rows.map Grid.ofRows
private theorem box36640_9_gram56_run40_eq : (box36640_9_gram56_run32.bind (run row36640Orientation.signs 8 0x43212130312032103298938782a63196427686a57495746598648654)) = box36640_9_gram56_run40 := by decide +kernel

private def box36640_9_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram56_run40.bind (run row36640Orientation.signs 6 0x432121303120321032989387))).map Grid.toRows)
private def box36640_9_gram56_run48 : Option (Grid 11) := box36640_9_gram56_run48Rows.map Grid.ofRows
private theorem box36640_9_gram56_run48_eq : (box36640_9_gram56_run40.bind (run row36640Orientation.signs 6 0x432121303120321032989387)) = box36640_9_gram56_run48 := by decide +kernel

private theorem box36640_9_gram56_run : box36640_9_gram55_left.bind (run row36640Orientation.signs 54 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382438253629632637131203210329893873196879343926371936172947183854296a163a1a37131203298938782a681a6a9757594719487649654865482549154) = box36640_9_gram56_run48 :=
  run_from_eq row36640Orientation.signs 8 46 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382438253629632637131203210329893873196879343926371936172947183854296a163a1a37131203298938782a681a6a9757594719487649654865482549154 box36640_9_gram56_run0_eq (run_from_eq row36640Orientation.signs 8 38 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382438253629632637131203210329893873196879343926371936172947183854296a163a1a37131203298938782a681a6 box36640_9_gram56_run8_eq (run_from_eq row36640Orientation.signs 8 30 0x43212130312032103298938782a63196427686a57495746598648654635487938293758385738273439293824382536296326371312032103298938731968793439263719361729471838542 box36640_9_gram56_run16_eq (run_from_eq row36640Orientation.signs 8 22 0x43212130312032103298938782a63196427686a574957465986486546354879382937583857382734392938243825362963263713120321032989387 box36640_9_gram56_run24_eq (run_from_eq row36640Orientation.signs 8 14 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382 box36640_9_gram56_run32_eq (run_from_eq row36640Orientation.signs 8 6 0x43212130312032103298938782a63196427686a57495746598648654 box36640_9_gram56_run40_eq (box36640_9_gram56_run48_eq))))))

def box36640_9_gram56 : Tree 11 := .close 54 0x43212130312032103298938782a63196427686a5749574659864865463548793829375838573827343929382438253629632637131203210329893873196879343926371936172947183854296a163a1a37131203298938782a681a6a9757594719487649654865482549154
private theorem box36640_9_gram56_checked : box36640_9_gram56.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box36640_9_gram56_run (by decide +kernel)

private def box36640_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram55_right.bind (run row36640Orientation.signs 3 0x847674658654))).map Grid.toRows)
private def box36640_9_gram57_run0 : Option (Grid 11) := box36640_9_gram57_run0Rows.map Grid.ofRows
private theorem box36640_9_gram57_run0_eq : (box36640_9_gram55_right.bind (run row36640Orientation.signs 3 0x847674658654)) = box36640_9_gram57_run0 := by decide +kernel

private theorem box36640_9_gram57_run : box36640_9_gram55_right.bind (run row36640Orientation.signs 3 0x847674658654) = box36640_9_gram57_run0 :=
  box36640_9_gram57_run0_eq

def box36640_9_gram57 : Tree 11 := .close 3 0x847674658654
private theorem box36640_9_gram57_checked : box36640_9_gram57.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram57_run (by decide +kernel)

def box36640_9_gram55 : Tree 11 := .split 6 0x3210216521a67465a2657165 4 5 (135704356132873) box36640_9_gram56 box36640_9_gram57
private theorem box36640_9_gram55_checked : box36640_9_gram55.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box36640_9_gram55_run box36640_9_gram55_left_eq box36640_9_gram55_right_eq box36640_9_gram56_checked box36640_9_gram57_checked

private def box36640_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_9_gram54_right.bind (run row36640Orientation.signs 3 0x847674658654))).map Grid.toRows)
private def box36640_9_gram58_run0 : Option (Grid 11) := box36640_9_gram58_run0Rows.map Grid.ofRows
private theorem box36640_9_gram58_run0_eq : (box36640_9_gram54_right.bind (run row36640Orientation.signs 3 0x847674658654)) = box36640_9_gram58_run0 := by decide +kernel

private theorem box36640_9_gram58_run : box36640_9_gram54_right.bind (run row36640Orientation.signs 3 0x847674658654) = box36640_9_gram58_run0 :=
  box36640_9_gram58_run0_eq

def box36640_9_gram58 : Tree 11 := .close 3 0x847674658654
private theorem box36640_9_gram58_checked : box36640_9_gram58.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box36640_9_gram58_run (by decide +kernel)

def box36640_9_gram54 : Tree 11 := .split 0 0x0 5 6 (114918153741274) box36640_9_gram55 box36640_9_gram58
private theorem box36640_9_gram54_checked : box36640_9_gram54.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram54_run box36640_9_gram54_left_eq box36640_9_gram54_right_eq box36640_9_gram55_checked box36640_9_gram58_checked

def box36640_9_gram40 : Tree 11 := .split 0 0x0 5 6 (77430610032610) box36640_9_gram41 box36640_9_gram54
private theorem box36640_9_gram40_checked : box36640_9_gram40.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box36640_9_gram40_run box36640_9_gram40_left_eq box36640_9_gram40_right_eq box36640_9_gram41_checked box36640_9_gram54_checked

def box36640_9_gram0 : Tree 11 := .split 4 0x9387879393879042 4 5 (100485953602793) box36640_9_gram1 box36640_9_gram40
private theorem box36640_9_gram0_checked : box36640_9_gram0.checkToFrom row36640Orientation.signs (fun _ => false) box36640_9_start = true :=
  Tree.checkToFrom_split_eq box36640_9_gram0_run box36640_9_gram0_left_eq box36640_9_gram0_right_eq box36640_9_gram1_checked box36640_9_gram40_checked

def box36640_9 : CoherenceTree 11 := .box box36640_9_gram0

theorem box36640_9_checked : box36640_9.withAngles row36640Pattern row36640Orientation.signs row36640Cuts
    (fun _ _ => false) (198086519524310, 198516384590305) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36640Pattern) (s := row36640Orientation.signs) (cuts := row36640Cuts)
    (finish := (fun _ _ => false)) (b := (198086519524310, 198516384590305)) (t := box36640_9_gram0)
    box36640_9_start_eq box36640_9_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
