module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.Bounds

/-! # Gram checks for row 12268 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram25_right.bind (run row12268Orientation.signs 1 0x87a6))).map Grid.toRows)
private def box12268_15_gram39_run0 : Option (Grid 12) := box12268_15_gram39_run0Rows.map Grid.ofRows
private theorem box12268_15_gram39_run0_eq : (box12268_15_gram25_right.bind (run row12268Orientation.signs 1 0x87a6)) = box12268_15_gram39_run0 := by decide +kernel

private theorem box12268_15_gram39_run : box12268_15_gram25_right.bind (run row12268Orientation.signs 1 0x87a6) = box12268_15_gram39_run0 :=
  box12268_15_gram39_run0_eq

private def box12268_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram39_run0 0 0 6 11 (-93262376314769) false).map Grid.toRows)
private def box12268_15_gram39_left : Option (Grid 12) := box12268_15_gram39_leftRows.map Grid.ofRows
private theorem box12268_15_gram39_left_eq : splitChild? row12268Orientation.signs box12268_15_gram39_run0 0 0 6 11 (-93262376314769) false = box12268_15_gram39_left := by decide +kernel

private def box12268_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram39_run0 0 0 6 11 (-93262376314769) true).map Grid.toRows)
private def box12268_15_gram39_right : Option (Grid 12) := box12268_15_gram39_rightRows.map Grid.ofRows
private theorem box12268_15_gram39_right_eq : splitChild? row12268Orientation.signs box12268_15_gram39_run0 0 0 6 11 (-93262376314769) true = box12268_15_gram39_right := by decide +kernel

private theorem box12268_15_gram40_run : box12268_15_gram39_left.bind (run row12268Orientation.signs 0 0x0) = box12268_15_gram39_left :=
  run_from_zero row12268Orientation.signs 0 box12268_15_gram39_left

private def box12268_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram39_left 0 0 6 8 (-40559843157724) false).map Grid.toRows)
private def box12268_15_gram40_left : Option (Grid 12) := box12268_15_gram40_leftRows.map Grid.ofRows
private theorem box12268_15_gram40_left_eq : splitChild? row12268Orientation.signs box12268_15_gram39_left 0 0 6 8 (-40559843157724) false = box12268_15_gram40_left := by decide +kernel

private def box12268_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram39_left 0 0 6 8 (-40559843157724) true).map Grid.toRows)
private def box12268_15_gram40_right : Option (Grid 12) := box12268_15_gram40_rightRows.map Grid.ofRows
private theorem box12268_15_gram40_right_eq : splitChild? row12268Orientation.signs box12268_15_gram39_left 0 0 6 8 (-40559843157724) true = box12268_15_gram40_right := by decide +kernel

private def box12268_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram40_left.bind (run row12268Orientation.signs 3 0x63b782b6b386))).map Grid.toRows)
private def box12268_15_gram41_run0 : Option (Grid 12) := box12268_15_gram41_run0Rows.map Grid.ofRows
private theorem box12268_15_gram41_run0_eq : (box12268_15_gram40_left.bind (run row12268Orientation.signs 3 0x63b782b6b386)) = box12268_15_gram41_run0 := by decide +kernel

private theorem box12268_15_gram41_run : box12268_15_gram40_left.bind (run row12268Orientation.signs 3 0x63b782b6b386) = box12268_15_gram41_run0 :=
  box12268_15_gram41_run0_eq

private def box12268_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram41_run0 0 0 6 11 (-103826710374963) false).map Grid.toRows)
private def box12268_15_gram41_left : Option (Grid 12) := box12268_15_gram41_leftRows.map Grid.ofRows
private theorem box12268_15_gram41_left_eq : splitChild? row12268Orientation.signs box12268_15_gram41_run0 0 0 6 11 (-103826710374963) false = box12268_15_gram41_left := by decide +kernel

private def box12268_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram41_run0 0 0 6 11 (-103826710374963) true).map Grid.toRows)
private def box12268_15_gram41_right : Option (Grid 12) := box12268_15_gram41_rightRows.map Grid.ofRows
private theorem box12268_15_gram41_right_eq : splitChild? row12268Orientation.signs box12268_15_gram41_run0 0 0 6 11 (-103826710374963) true = box12268_15_gram41_right := by decide +kernel

private def box12268_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram41_left.bind (run row12268Orientation.signs 32 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b743a64296b386a386a2869286328682b5b28550737063a042a132a041403121304310321053b8a3b763b743a64296b386a28692863286a132403121304310a3b763b743a6b386a386328682b5b285403175b832a8a3b763b787a684a643a6b386a28682b5b285826564ba64b965b8a3b763b7a8b6a7b687b692b682b672b6b386))).map Grid.toRows)
private def box12268_15_gram42_run0 : Option (Grid 12) := box12268_15_gram42_run0Rows.map Grid.ofRows
private theorem box12268_15_gram42_run0_eq : (box12268_15_gram41_left.bind (run row12268Orientation.signs 32 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b743a64296b386a386a2869286328682b5b28550737063a042a132a041403121304310321053b8a3b763b743a64296b386a28692863286a132403121304310a3b763b743a6b386a386328682b5b285403175b832a8a3b763b787a684a643a6b386a28682b5b285826564ba64b965b8a3b763b7a8b6a7b687b692b682b672b6b386)) = box12268_15_gram42_run0 := by decide +kernel

private def box12268_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram42_run0.bind (run row12268Orientation.signs 32 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b743a64296b386a386a2869286328682b5b28550737063a042a132a041403121304310321053b8a3b763b743a64296b386a28692863286a132403121304310a3b7))).map Grid.toRows)
private def box12268_15_gram42_run32 : Option (Grid 12) := box12268_15_gram42_run32Rows.map Grid.ofRows
private theorem box12268_15_gram42_run32_eq : (box12268_15_gram42_run0.bind (run row12268Orientation.signs 32 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b743a64296b386a386a2869286328682b5b28550737063a042a132a041403121304310321053b8a3b763b743a64296b386a28692863286a132403121304310a3b7)) = box12268_15_gram42_run32 := by decide +kernel

private def box12268_15_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram42_run32.bind (run row12268Orientation.signs 32 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b7))).map Grid.toRows)
private def box12268_15_gram42_run64 : Option (Grid 12) := box12268_15_gram42_run64Rows.map Grid.ofRows
private theorem box12268_15_gram42_run64_eq : (box12268_15_gram42_run32.bind (run row12268Orientation.signs 32 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b7)) = box12268_15_gram42_run64 := by decide +kernel

private def box12268_15_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram42_run64.bind (run row12268Orientation.signs 6 0x4083807343a280a270a240a2))).map Grid.toRows)
private def box12268_15_gram42_run96 : Option (Grid 12) := box12268_15_gram42_run96Rows.map Grid.ofRows
private theorem box12268_15_gram42_run96_eq : (box12268_15_gram42_run64.bind (run row12268Orientation.signs 6 0x4083807343a280a270a240a2)) = box12268_15_gram42_run96 := by decide +kernel

private theorem box12268_15_gram42_run : box12268_15_gram41_left.bind (run row12268Orientation.signs 102 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b743a64296b386a386a2869286328682b5b28550737063a042a132a041403121304310321053b8a3b763b743a64296b386a28692863286a132403121304310a3b763b743a6b386a386328682b5b285403175b832a8a3b763b787a684a643a6b386a28682b5b285826564ba64b965b8a3b763b7a8b6a7b687b692b682b672b6b386) = box12268_15_gram42_run96 :=
  run_from_eq row12268Orientation.signs 32 70 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b743a64296b386a386a2869286328682b5b28550737063a042a132a041403121304310321053b8a3b763b743a64296b386a28692863286a132403121304310a3b763b743a6b386a386328682b5b285403175b832a8a3b763b787a684a643a6b386a28682b5b285826564ba64b965b8a3b763b7a8b6a7b687b692b682b672b6b386 box12268_15_gram42_run0_eq (run_from_eq row12268Orientation.signs 32 38 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b743a64296b386a386a2869286328682b5b28550737063a042a132a041403121304310321053b8a3b763b743a64296b386a28692863286a132403121304310a3b7 box12268_15_gram42_run32_eq (run_from_eq row12268Orientation.signs 32 6 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b7 box12268_15_gram42_run64_eq (box12268_15_gram42_run96_eq)))

def box12268_15_gram42 : Tree 12 := .close 102 0x4083807343a280a270a240a2a342a042403184a042a032a0a340431042b9a0868073b4a243a26052a042403142a032a0431072a870a8a086b28550736052a042a0414031431070a860a8a3b743a64296b386a386a2869286328682b5b28550737063a042a132a041403121304310321053b8a3b763b743a64296b386a28692863286a132403121304310a3b763b743a6b386a386328682b5b285403175b832a8a3b763b787a684a643a6b386a28682b5b285826564ba64b965b8a3b763b7a8b6a7b687b692b682b672b6b386
private theorem box12268_15_gram42_checked : box12268_15_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram42_run (by decide +kernel)

private def box12268_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram41_right.bind (run row12268Orientation.signs 32 0x5162615251322130321061bab197a1975197219797a6a98691a4a19491b2b1a251a2a132213072a832a8a3b7b197a9b69586b386b286a2869286826575b865b8a9b763b7a8b6a7b697b687b672b6b986b386))).map Grid.toRows)
private def box12268_15_gram43_run0 : Option (Grid 12) := box12268_15_gram43_run0Rows.map Grid.ofRows
private theorem box12268_15_gram43_run0_eq : (box12268_15_gram41_right.bind (run row12268Orientation.signs 32 0x5162615251322130321061bab197a1975197219797a6a98691a4a19491b2b1a251a2a132213072a832a8a3b7b197a9b69586b386b286a2869286826575b865b8a9b763b7a8b6a7b697b687b672b6b986b386)) = box12268_15_gram43_run0 := by decide +kernel

private def box12268_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram43_run0.bind (run row12268Orientation.signs 9 0x5162615251322130321061bab197a1975197))).map Grid.toRows)
private def box12268_15_gram43_run32 : Option (Grid 12) := box12268_15_gram43_run32Rows.map Grid.ofRows
private theorem box12268_15_gram43_run32_eq : (box12268_15_gram43_run0.bind (run row12268Orientation.signs 9 0x5162615251322130321061bab197a1975197)) = box12268_15_gram43_run32 := by decide +kernel

private theorem box12268_15_gram43_run : box12268_15_gram41_right.bind (run row12268Orientation.signs 41 0x5162615251322130321061bab197a1975197219797a6a98691a4a19491b2b1a251a2a132213072a832a8a3b7b197a9b69586b386b286a2869286826575b865b8a9b763b7a8b6a7b697b687b672b6b986b386) = box12268_15_gram43_run32 :=
  run_from_eq row12268Orientation.signs 32 9 0x5162615251322130321061bab197a1975197219797a6a98691a4a19491b2b1a251a2a132213072a832a8a3b7b197a9b69586b386b286a2869286826575b865b8a9b763b7a8b6a7b697b687b672b6b986b386 box12268_15_gram43_run0_eq (box12268_15_gram43_run32_eq)

def box12268_15_gram43 : Tree 12 := .close 41 0x5162615251322130321061bab197a1975197219797a6a98691a4a19491b2b1a251a2a132213072a832a8a3b7b197a9b69586b386b286a2869286826575b865b8a9b763b7a8b6a7b697b687b672b6b986b386
private theorem box12268_15_gram43_checked : box12268_15_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box12268_15_gram43_run (by decide +kernel)

def box12268_15_gram41 : Tree 12 := .split 3 0x63b782b6b386 6 11 (-103826710374963) box12268_15_gram42 box12268_15_gram43
private theorem box12268_15_gram41_checked : box12268_15_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box12268_15_gram41_run box12268_15_gram41_left_eq box12268_15_gram41_right_eq box12268_15_gram42_checked box12268_15_gram43_checked

private theorem box12268_15_gram44_run : box12268_15_gram40_right.bind (run row12268Orientation.signs 0 0x0) = box12268_15_gram40_right :=
  run_from_zero row12268Orientation.signs 0 box12268_15_gram40_right

private def box12268_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram40_right 0 0 6 11 (-103826710374963) false).map Grid.toRows)
private def box12268_15_gram44_left : Option (Grid 12) := box12268_15_gram44_leftRows.map Grid.ofRows
private theorem box12268_15_gram44_left_eq : splitChild? row12268Orientation.signs box12268_15_gram40_right 0 0 6 11 (-103826710374963) false = box12268_15_gram44_left := by decide +kernel

private def box12268_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram40_right 0 0 6 11 (-103826710374963) true).map Grid.toRows)
private def box12268_15_gram44_right : Option (Grid 12) := box12268_15_gram44_rightRows.map Grid.ofRows
private theorem box12268_15_gram44_right_eq : splitChild? row12268Orientation.signs box12268_15_gram40_right 0 0 6 11 (-103826710374963) true = box12268_15_gram44_right := by decide +kernel

private def box12268_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram44_left.bind (run row12268Orientation.signs 32 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b863b7549743a6b386a386a3b763b7b386a082403121304310321063b743a6b386a3863286a0866032a0414031213043103210a3b763b743a6b386b1a491a451a2a13240312130a3b763b743a6b386a386328654ba75b8a3b763b797a687a674a6a986a5869586b386a286826564ba64b965b863b7a8b6a7b687b682b672b6b386))).map Grid.toRows)
private def box12268_15_gram45_run0 : Option (Grid 12) := box12268_15_gram45_run0Rows.map Grid.ofRows
private theorem box12268_15_gram45_run0_eq : (box12268_15_gram44_left.bind (run row12268Orientation.signs 32 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b863b7549743a6b386a386a3b763b7b386a082403121304310321063b743a6b386a3863286a0866032a0414031213043103210a3b763b743a6b386b1a491a451a2a13240312130a3b763b743a6b386a386328654ba75b8a3b763b797a687a674a6a986a5869586b386a286826564ba64b965b863b7a8b6a7b687b682b672b6b386)) = box12268_15_gram45_run0 := by decide +kernel

private def box12268_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram45_run0.bind (run row12268Orientation.signs 32 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b863b7549743a6b386a386a3b763b7b386a082403121304310321063b743a6b386a3863286a0866032a0414031213043103210a3b763b743a6b386b1a491a451a2))).map Grid.toRows)
private def box12268_15_gram45_run32 : Option (Grid 12) := box12268_15_gram45_run32Rows.map Grid.ofRows
private theorem box12268_15_gram45_run32_eq : (box12268_15_gram45_run0.bind (run row12268Orientation.signs 32 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b863b7549743a6b386a386a3b763b7b386a082403121304310321063b743a6b386a3863286a0866032a0414031213043103210a3b763b743a6b386b1a491a451a2)) = box12268_15_gram45_run32 := by decide +kernel

private def box12268_15_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram45_run32.bind (run row12268Orientation.signs 32 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b8))).map Grid.toRows)
private def box12268_15_gram45_run64 : Option (Grid 12) := box12268_15_gram45_run64Rows.map Grid.ofRows
private theorem box12268_15_gram45_run64_eq : (box12268_15_gram45_run32.bind (run row12268Orientation.signs 32 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b8)) = box12268_15_gram45_run64 := by decide +kernel

private def box12268_15_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram45_run64.bind (run row12268Orientation.signs 11 0x63b75497b386328643757453403121304310321053b8))).map Grid.toRows)
private def box12268_15_gram45_run96 : Option (Grid 12) := box12268_15_gram45_run96Rows.map Grid.ofRows
private theorem box12268_15_gram45_run96_eq : (box12268_15_gram45_run64.bind (run row12268Orientation.signs 11 0x63b75497b386328643757453403121304310321053b8)) = box12268_15_gram45_run96 := by decide +kernel

private theorem box12268_15_gram45_run : box12268_15_gram44_left.bind (run row12268Orientation.signs 107 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b863b7549743a6b386a386a3b763b7b386a082403121304310321063b743a6b386a3863286a0866032a0414031213043103210a3b763b743a6b386b1a491a451a2a13240312130a3b763b743a6b386a386328654ba75b8a3b763b797a687a674a6a986a5869586b386a286826564ba64b965b863b7a8b6a7b687b682b672b6b386) = box12268_15_gram45_run96 :=
  run_from_eq row12268Orientation.signs 32 75 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b863b7549743a6b386a386a3b763b7b386a082403121304310321063b743a6b386a3863286a0866032a0414031213043103210a3b763b743a6b386b1a491a451a2a13240312130a3b763b743a6b386a386328654ba75b8a3b763b797a687a674a6a986a5869586b386a286826564ba64b965b863b7a8b6a7b687b682b672b6b386 box12268_15_gram45_run0_eq (run_from_eq row12268Orientation.signs 32 43 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b863b7549743a6b386a386a3b763b7b386a082403121304310321063b743a6b386a3863286a0866032a0414031213043103210a3b763b743a6b386b1a491a451a2 box12268_15_gram45_run32_eq (run_from_eq row12268Orientation.signs 32 11 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b8 box12268_15_gram45_run64_eq (box12268_15_gram45_run96_eq)))

private def box12268_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram45_run96 0 0 6 8 (-35218107555663) false).map Grid.toRows)
private def box12268_15_gram45_left : Option (Grid 12) := box12268_15_gram45_leftRows.map Grid.ofRows
private theorem box12268_15_gram45_left_eq : splitChild? row12268Orientation.signs box12268_15_gram45_run96 0 0 6 8 (-35218107555663) false = box12268_15_gram45_left := by decide +kernel

private def box12268_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram45_run96 0 0 6 8 (-35218107555663) true).map Grid.toRows)
private def box12268_15_gram45_right : Option (Grid 12) := box12268_15_gram45_rightRows.map Grid.ofRows
private theorem box12268_15_gram45_right_eq : splitChild? row12268Orientation.signs box12268_15_gram45_run96 0 0 6 8 (-35218107555663) true = box12268_15_gram45_right := by decide +kernel

private def box12268_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram45_left.bind (run row12268Orientation.signs 32 0x21969286826561a4a194917474536453a1b291b243a2b1a2b1926152a142a13251329271972142a021304310321075b865b853b872a8a3b763b754a75497b1975197a8b687b682b697a687a64296a986a5869586b386a386b286a28692863286a0868265917474534031213043103210))).map Grid.toRows)
private def box12268_15_gram46_run0 : Option (Grid 12) := box12268_15_gram46_run0Rows.map Grid.ofRows
private theorem box12268_15_gram46_run0_eq : (box12268_15_gram45_left.bind (run row12268Orientation.signs 32 0x21969286826561a4a194917474536453a1b291b243a2b1a2b1926152a142a13251329271972142a021304310321075b865b853b872a8a3b763b754a75497b1975197a8b687b682b697a687a64296a986a5869586b386a386b286a28692863286a0868265917474534031213043103210)) = box12268_15_gram46_run0 := by decide +kernel

private def box12268_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram46_run0.bind (run row12268Orientation.signs 24 0x21969286826561a4a194917474536453a1b291b243a2b1a2b1926152a142a13251329271972142a021304310321075b8))).map Grid.toRows)
private def box12268_15_gram46_run32 : Option (Grid 12) := box12268_15_gram46_run32Rows.map Grid.ofRows
private theorem box12268_15_gram46_run32_eq : (box12268_15_gram46_run0.bind (run row12268Orientation.signs 24 0x21969286826561a4a194917474536453a1b291b243a2b1a2b1926152a142a13251329271972142a021304310321075b8)) = box12268_15_gram46_run32 := by decide +kernel

private theorem box12268_15_gram46_run : box12268_15_gram45_left.bind (run row12268Orientation.signs 56 0x21969286826561a4a194917474536453a1b291b243a2b1a2b1926152a142a13251329271972142a021304310321075b865b853b872a8a3b763b754a75497b1975197a8b687b682b697a687a64296a986a5869586b386a386b286a28692863286a0868265917474534031213043103210) = box12268_15_gram46_run32 :=
  run_from_eq row12268Orientation.signs 32 24 0x21969286826561a4a194917474536453a1b291b243a2b1a2b1926152a142a13251329271972142a021304310321075b865b853b872a8a3b763b754a75497b1975197a8b687b682b697a687a64296a986a5869586b386a386b286a28692863286a0868265917474534031213043103210 box12268_15_gram46_run0_eq (box12268_15_gram46_run32_eq)

def box12268_15_gram46 : Tree 12 := .close 56 0x21969286826561a4a194917474536453a1b291b243a2b1a2b1926152a142a13251329271972142a021304310321075b865b853b872a8a3b763b754a75497b1975197a8b687b682b697a687a64296a986a5869586b386a386b286a28692863286a0868265917474534031213043103210
private theorem box12268_15_gram46_checked : box12268_15_gram46.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram46_run (by decide +kernel)

private def box12268_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram45_right.bind (run row12268Orientation.signs 22 0x312021b932a8b19797a6b286a2869286826591a4a39465b893b8a197a9b6a8b697a6b986a986b38693869174))).map Grid.toRows)
private def box12268_15_gram47_run0 : Option (Grid 12) := box12268_15_gram47_run0Rows.map Grid.ofRows
private theorem box12268_15_gram47_run0_eq : (box12268_15_gram45_right.bind (run row12268Orientation.signs 22 0x312021b932a8b19797a6b286a2869286826591a4a39465b893b8a197a9b6a8b697a6b986a986b38693869174)) = box12268_15_gram47_run0 := by decide +kernel

private theorem box12268_15_gram47_run : box12268_15_gram45_right.bind (run row12268Orientation.signs 22 0x312021b932a8b19797a6b286a2869286826591a4a39465b893b8a197a9b6a8b697a6b986a986b38693869174) = box12268_15_gram47_run0 :=
  box12268_15_gram47_run0_eq

def box12268_15_gram47 : Tree 12 := .close 22 0x312021b932a8b19797a6b286a2869286826591a4a39465b893b8a197a9b6a8b697a6b986a986b38693869174
private theorem box12268_15_gram47_checked : box12268_15_gram47.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box12268_15_gram47_run (by decide +kernel)

def box12268_15_gram45 : Tree 12 := .split 107 0x63b75497b386328643757453403121304310321053b863b75497b38643757453403121304310321053b863b75497b38632864375745340312130431063b754977453403143105497b3863286745340314310321053b863b7549743a6b386a386a3b763b7b386a082403121304310321063b743a6b386a3863286a0866032a0414031213043103210a3b763b743a6b386b1a491a451a2a13240312130a3b763b743a6b386a386328654ba75b8a3b763b797a687a674a6a986a5869586b386a286826564ba64b965b863b7a8b6a7b687b682b672b6b386 6 8 (-35218107555663) box12268_15_gram46 box12268_15_gram47
private theorem box12268_15_gram45_checked : box12268_15_gram45.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box12268_15_gram45_run box12268_15_gram45_left_eq box12268_15_gram45_right_eq box12268_15_gram46_checked box12268_15_gram47_checked

private def box12268_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram44_right.bind (run row12268Orientation.signs 22 0x51a2a13221303210a3b7b386213032a8a3b763b7a986a586b386a286826564b965b863b7a8b6a7b6b986b386))).map Grid.toRows)
private def box12268_15_gram48_run0 : Option (Grid 12) := box12268_15_gram48_run0Rows.map Grid.ofRows
private theorem box12268_15_gram48_run0_eq : (box12268_15_gram44_right.bind (run row12268Orientation.signs 22 0x51a2a13221303210a3b7b386213032a8a3b763b7a986a586b386a286826564b965b863b7a8b6a7b6b986b386)) = box12268_15_gram48_run0 := by decide +kernel

private theorem box12268_15_gram48_run : box12268_15_gram44_right.bind (run row12268Orientation.signs 22 0x51a2a13221303210a3b7b386213032a8a3b763b7a986a586b386a286826564b965b863b7a8b6a7b6b986b386) = box12268_15_gram48_run0 :=
  box12268_15_gram48_run0_eq

private def box12268_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram48_run0 0 0 6 8 (-35218107555663) false).map Grid.toRows)
private def box12268_15_gram48_left : Option (Grid 12) := box12268_15_gram48_leftRows.map Grid.ofRows
private theorem box12268_15_gram48_left_eq : splitChild? row12268Orientation.signs box12268_15_gram48_run0 0 0 6 8 (-35218107555663) false = box12268_15_gram48_left := by decide +kernel

private def box12268_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram48_run0 0 0 6 8 (-35218107555663) true).map Grid.toRows)
private def box12268_15_gram48_right : Option (Grid 12) := box12268_15_gram48_rightRows.map Grid.ofRows
private theorem box12268_15_gram48_right_eq : splitChild? row12268Orientation.signs box12268_15_gram48_run0 0 0 6 8 (-35218107555663) true = box12268_15_gram48_right := by decide +kernel

private def box12268_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram48_left.bind (run row12268Orientation.signs 16 0xa2412130321042a932a8a9b6a8b64296b986a986a386a2869286a13221303210))).map Grid.toRows)
private def box12268_15_gram49_run0 : Option (Grid 12) := box12268_15_gram49_run0Rows.map Grid.ofRows
private theorem box12268_15_gram49_run0_eq : (box12268_15_gram48_left.bind (run row12268Orientation.signs 16 0xa2412130321042a932a8a9b6a8b64296b986a986a386a2869286a13221303210)) = box12268_15_gram49_run0 := by decide +kernel

private theorem box12268_15_gram49_run : box12268_15_gram48_left.bind (run row12268Orientation.signs 16 0xa2412130321042a932a8a9b6a8b64296b986a986a386a2869286a13221303210) = box12268_15_gram49_run0 :=
  box12268_15_gram49_run0_eq

def box12268_15_gram49 : Tree 12 := .close 16 0xa2412130321042a932a8a9b6a8b64296b986a986a386a2869286a13221303210
private theorem box12268_15_gram49_checked : box12268_15_gram49.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram49_run (by decide +kernel)

private def box12268_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram48_right.bind (run row12268Orientation.signs 29 0xa17661a4a19491b2b1a26152a142a1325132213064a965b832a8b1975197a9b6a8b697b64296b986a9869586b286a2869286826591a4a1323210))).map Grid.toRows)
private def box12268_15_gram50_run0 : Option (Grid 12) := box12268_15_gram50_run0Rows.map Grid.ofRows
private theorem box12268_15_gram50_run0_eq : (box12268_15_gram48_right.bind (run row12268Orientation.signs 29 0xa17661a4a19491b2b1a26152a142a1325132213064a965b832a8b1975197a9b6a8b697b64296b986a9869586b286a2869286826591a4a1323210)) = box12268_15_gram50_run0 := by decide +kernel

private theorem box12268_15_gram50_run : box12268_15_gram48_right.bind (run row12268Orientation.signs 29 0xa17661a4a19491b2b1a26152a142a1325132213064a965b832a8b1975197a9b6a8b697b64296b986a9869586b286a2869286826591a4a1323210) = box12268_15_gram50_run0 :=
  box12268_15_gram50_run0_eq

def box12268_15_gram50 : Tree 12 := .close 29 0xa17661a4a19491b2b1a26152a142a1325132213064a965b832a8b1975197a9b6a8b697b64296b986a9869586b286a2869286826591a4a1323210
private theorem box12268_15_gram50_checked : box12268_15_gram50.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box12268_15_gram50_run (by decide +kernel)

def box12268_15_gram48 : Tree 12 := .split 22 0x51a2a13221303210a3b7b386213032a8a3b763b7a986a586b386a286826564b965b863b7a8b6a7b6b986b386 6 8 (-35218107555663) box12268_15_gram49 box12268_15_gram50
private theorem box12268_15_gram48_checked : box12268_15_gram48.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram48_run box12268_15_gram48_left_eq box12268_15_gram48_right_eq box12268_15_gram49_checked box12268_15_gram50_checked

def box12268_15_gram44 : Tree 12 := .split 0 0x0 6 11 (-103826710374963) box12268_15_gram45 box12268_15_gram48
private theorem box12268_15_gram44_checked : box12268_15_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram44_run box12268_15_gram44_left_eq box12268_15_gram44_right_eq box12268_15_gram45_checked box12268_15_gram48_checked

def box12268_15_gram40 : Tree 12 := .split 0 0x0 6 8 (-40559843157724) box12268_15_gram41 box12268_15_gram44
private theorem box12268_15_gram40_checked : box12268_15_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box12268_15_gram40_run box12268_15_gram40_left_eq box12268_15_gram40_right_eq box12268_15_gram41_checked box12268_15_gram44_checked

private def box12268_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_15_gram51_run0 : Option (Grid 12) := box12268_15_gram51_run0Rows.map Grid.ofRows
private theorem box12268_15_gram51_run0_eq : (box12268_15_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_15_gram51_run0 := by decide +kernel

private theorem box12268_15_gram51_run : box12268_15_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_15_gram51_run0 :=
  box12268_15_gram51_run0_eq

private def box12268_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram51_run0 0 0 6 8 (-40559843157724) false).map Grid.toRows)
private def box12268_15_gram51_left : Option (Grid 12) := box12268_15_gram51_leftRows.map Grid.ofRows
private theorem box12268_15_gram51_left_eq : splitChild? row12268Orientation.signs box12268_15_gram51_run0 0 0 6 8 (-40559843157724) false = box12268_15_gram51_left := by decide +kernel

private def box12268_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram51_run0 0 0 6 8 (-40559843157724) true).map Grid.toRows)
private def box12268_15_gram51_right : Option (Grid 12) := box12268_15_gram51_rightRows.map Grid.ofRows
private theorem box12268_15_gram51_right_eq : splitChild? row12268Orientation.signs box12268_15_gram51_run0 0 0 6 8 (-40559843157724) true = box12268_15_gram51_right := by decide +kernel

private def box12268_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram51_left.bind (run row12268Orientation.signs 13 0x321021303210213032a8a2869286826565b8a3b7a8b6a986b386))).map Grid.toRows)
private def box12268_15_gram52_run0 : Option (Grid 12) := box12268_15_gram52_run0Rows.map Grid.ofRows
private theorem box12268_15_gram52_run0_eq : (box12268_15_gram51_left.bind (run row12268Orientation.signs 13 0x321021303210213032a8a2869286826565b8a3b7a8b6a986b386)) = box12268_15_gram52_run0 := by decide +kernel

private theorem box12268_15_gram52_run : box12268_15_gram51_left.bind (run row12268Orientation.signs 13 0x321021303210213032a8a2869286826565b8a3b7a8b6a986b386) = box12268_15_gram52_run0 :=
  box12268_15_gram52_run0_eq

private def box12268_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram52_run0 0 0 6 11 (-82698042254575) false).map Grid.toRows)
private def box12268_15_gram52_left : Option (Grid 12) := box12268_15_gram52_leftRows.map Grid.ofRows
private theorem box12268_15_gram52_left_eq : splitChild? row12268Orientation.signs box12268_15_gram52_run0 0 0 6 11 (-82698042254575) false = box12268_15_gram52_left := by decide +kernel

private def box12268_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram52_run0 0 0 6 11 (-82698042254575) true).map Grid.toRows)
private def box12268_15_gram52_right : Option (Grid 12) := box12268_15_gram52_rightRows.map Grid.ofRows
private theorem box12268_15_gram52_right_eq : splitChild? row12268Orientation.signs box12268_15_gram52_run0 0 0 6 11 (-82698042254575) true = box12268_15_gram52_right := by decide +kernel

private def box12268_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram52_left.bind (run row12268Orientation.signs 29 0xa19491a2a1322130321032a8a3b7a9b6b386a28692868265a1949172213065b872a832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b386))).map Grid.toRows)
private def box12268_15_gram53_run0 : Option (Grid 12) := box12268_15_gram53_run0Rows.map Grid.ofRows
private theorem box12268_15_gram53_run0_eq : (box12268_15_gram52_left.bind (run row12268Orientation.signs 29 0xa19491a2a1322130321032a8a3b7a9b6b386a28692868265a1949172213065b872a832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b386)) = box12268_15_gram53_run0 := by decide +kernel

private theorem box12268_15_gram53_run : box12268_15_gram52_left.bind (run row12268Orientation.signs 29 0xa19491a2a1322130321032a8a3b7a9b6b386a28692868265a1949172213065b872a832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b386) = box12268_15_gram53_run0 :=
  box12268_15_gram53_run0_eq

def box12268_15_gram53 : Tree 12 := .close 29 0xa19491a2a1322130321032a8a3b7a9b6b386a28692868265a1949172213065b872a832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b386
private theorem box12268_15_gram53_checked : box12268_15_gram53.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram53_run (by decide +kernel)

private def box12268_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram52_right.bind (run row12268Orientation.signs 24 0xa19491b2b1a2b132a1322130321032a8a3b7a9b6b386b2868265213065b832a8a9b7a3b763b7b387a8b6a7b687b6b986))).map Grid.toRows)
private def box12268_15_gram54_run0 : Option (Grid 12) := box12268_15_gram54_run0Rows.map Grid.ofRows
private theorem box12268_15_gram54_run0_eq : (box12268_15_gram52_right.bind (run row12268Orientation.signs 24 0xa19491b2b1a2b132a1322130321032a8a3b7a9b6b386b2868265213065b832a8a9b7a3b763b7b387a8b6a7b687b6b986)) = box12268_15_gram54_run0 := by decide +kernel

private theorem box12268_15_gram54_run : box12268_15_gram52_right.bind (run row12268Orientation.signs 24 0xa19491b2b1a2b132a1322130321032a8a3b7a9b6b386b2868265213065b832a8a9b7a3b763b7b387a8b6a7b687b6b986) = box12268_15_gram54_run0 :=
  box12268_15_gram54_run0_eq

def box12268_15_gram54 : Tree 12 := .close 24 0xa19491b2b1a2b132a1322130321032a8a3b7a9b6b386b2868265213065b832a8a9b7a3b763b7b387a8b6a7b687b6b986
private theorem box12268_15_gram54_checked : box12268_15_gram54.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box12268_15_gram54_run (by decide +kernel)

def box12268_15_gram52 : Tree 12 := .split 13 0x321021303210213032a8a2869286826565b8a3b7a8b6a986b386 6 11 (-82698042254575) box12268_15_gram53 box12268_15_gram54
private theorem box12268_15_gram52_checked : box12268_15_gram52.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box12268_15_gram52_run box12268_15_gram52_left_eq box12268_15_gram52_right_eq box12268_15_gram53_checked box12268_15_gram54_checked

private def box12268_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram51_right.bind (run row12268Orientation.signs 7 0x213032a8a286826565b8a3b7a8b6))).map Grid.toRows)
private def box12268_15_gram55_run0 : Option (Grid 12) := box12268_15_gram55_run0Rows.map Grid.ofRows
private theorem box12268_15_gram55_run0_eq : (box12268_15_gram51_right.bind (run row12268Orientation.signs 7 0x213032a8a286826565b8a3b7a8b6)) = box12268_15_gram55_run0 := by decide +kernel

private theorem box12268_15_gram55_run : box12268_15_gram51_right.bind (run row12268Orientation.signs 7 0x213032a8a286826565b8a3b7a8b6) = box12268_15_gram55_run0 :=
  box12268_15_gram55_run0_eq

private def box12268_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram55_run0 0 0 6 11 (-82698042254575) false).map Grid.toRows)
private def box12268_15_gram55_left : Option (Grid 12) := box12268_15_gram55_leftRows.map Grid.ofRows
private theorem box12268_15_gram55_left_eq : splitChild? row12268Orientation.signs box12268_15_gram55_run0 0 0 6 11 (-82698042254575) false = box12268_15_gram55_left := by decide +kernel

private def box12268_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram55_run0 0 0 6 11 (-82698042254575) true).map Grid.toRows)
private def box12268_15_gram55_right : Option (Grid 12) := box12268_15_gram55_rightRows.map Grid.ofRows
private theorem box12268_15_gram55_right_eq : splitChild? row12268Orientation.signs box12268_15_gram55_run0 0 0 6 11 (-82698042254575) true = box12268_15_gram55_right := by decide +kernel

private def box12268_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram55_left.bind (run row12268Orientation.signs 32 0x21a7219691a461a4a1947183618391b2b1a281a261a2a142a1322130321072a832a8a3b763b7a9b64296b386b286a28692868265213064b965b832a8a9b7a3b763b7b197b387a8b6a7b697b687b672b6b9863210))).map Grid.toRows)
private def box12268_15_gram56_run0 : Option (Grid 12) := box12268_15_gram56_run0Rows.map Grid.ofRows
private theorem box12268_15_gram56_run0_eq : (box12268_15_gram55_left.bind (run row12268Orientation.signs 32 0x21a7219691a461a4a1947183618391b2b1a281a261a2a142a1322130321072a832a8a3b763b7a9b64296b386b286a28692868265213064b965b832a8a9b7a3b763b7b197b387a8b6a7b697b687b672b6b9863210)) = box12268_15_gram56_run0 := by decide +kernel

private def box12268_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram56_run0.bind (run row12268Orientation.signs 10 0x21a7219691a461a4a1947183618391b2b1a281a2))).map Grid.toRows)
private def box12268_15_gram56_run32 : Option (Grid 12) := box12268_15_gram56_run32Rows.map Grid.ofRows
private theorem box12268_15_gram56_run32_eq : (box12268_15_gram56_run0.bind (run row12268Orientation.signs 10 0x21a7219691a461a4a1947183618391b2b1a281a2)) = box12268_15_gram56_run32 := by decide +kernel

private theorem box12268_15_gram56_run : box12268_15_gram55_left.bind (run row12268Orientation.signs 42 0x21a7219691a461a4a1947183618391b2b1a281a261a2a142a1322130321072a832a8a3b763b7a9b64296b386b286a28692868265213064b965b832a8a9b7a3b763b7b197b387a8b6a7b697b687b672b6b9863210) = box12268_15_gram56_run32 :=
  run_from_eq row12268Orientation.signs 32 10 0x21a7219691a461a4a1947183618391b2b1a281a261a2a142a1322130321072a832a8a3b763b7a9b64296b386b286a28692868265213064b965b832a8a9b7a3b763b7b197b387a8b6a7b697b687b672b6b9863210 box12268_15_gram56_run0_eq (box12268_15_gram56_run32_eq)

def box12268_15_gram56 : Tree 12 := .close 42 0x21a7219691a461a4a1947183618391b2b1a281a261a2a142a1322130321072a832a8a3b763b7a9b64296b386b286a28692868265213064b965b832a8a9b7a3b763b7b197b387a8b6a7b697b687b672b6b9863210
private theorem box12268_15_gram56_checked : box12268_15_gram56.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram56_run (by decide +kernel)

private def box12268_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram55_right.bind (run row12268Orientation.signs 28 0xa19491b2b1a2a142b132a1322130321032a8a3b7a9b64296b386b28692868265213064b965b832a8a9b7a3b763b7b387a8b6a7b687b6b986))).map Grid.toRows)
private def box12268_15_gram57_run0 : Option (Grid 12) := box12268_15_gram57_run0Rows.map Grid.ofRows
private theorem box12268_15_gram57_run0_eq : (box12268_15_gram55_right.bind (run row12268Orientation.signs 28 0xa19491b2b1a2a142b132a1322130321032a8a3b7a9b64296b386b28692868265213064b965b832a8a9b7a3b763b7b387a8b6a7b687b6b986)) = box12268_15_gram57_run0 := by decide +kernel

private theorem box12268_15_gram57_run : box12268_15_gram55_right.bind (run row12268Orientation.signs 28 0xa19491b2b1a2a142b132a1322130321032a8a3b7a9b64296b386b28692868265213064b965b832a8a9b7a3b763b7b387a8b6a7b687b6b986) = box12268_15_gram57_run0 :=
  box12268_15_gram57_run0_eq

def box12268_15_gram57 : Tree 12 := .close 28 0xa19491b2b1a2a142b132a1322130321032a8a3b7a9b64296b386b28692868265213064b965b832a8a9b7a3b763b7b387a8b6a7b687b6b986
private theorem box12268_15_gram57_checked : box12268_15_gram57.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box12268_15_gram57_run (by decide +kernel)

def box12268_15_gram55 : Tree 12 := .split 7 0x213032a8a286826565b8a3b7a8b6 6 11 (-82698042254575) box12268_15_gram56 box12268_15_gram57
private theorem box12268_15_gram55_checked : box12268_15_gram55.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram55_run box12268_15_gram55_left_eq box12268_15_gram55_right_eq box12268_15_gram56_checked box12268_15_gram57_checked

def box12268_15_gram51 : Tree 12 := .split 1 0xa7b6 6 8 (-40559843157724) box12268_15_gram52 box12268_15_gram55
private theorem box12268_15_gram51_checked : box12268_15_gram51.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram51_run box12268_15_gram51_left_eq box12268_15_gram51_right_eq box12268_15_gram52_checked box12268_15_gram55_checked

def box12268_15_gram39 : Tree 12 := .split 1 0x87a6 6 11 (-93262376314769) box12268_15_gram40 box12268_15_gram51
theorem box12268_15_gram39_checked : box12268_15_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram39_run box12268_15_gram39_left_eq box12268_15_gram39_right_eq box12268_15_gram40_checked box12268_15_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
