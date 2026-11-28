module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1350_left.bind (run row27686Orientation.signs 9 0x91838473817387a198308173807387a18173))).map Grid.toRows)
private def box27686_26_gram1351_run0 : Option (Grid 12) := box27686_26_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1351_run0_eq : (box27686_26_gram1350_left.bind (run row27686Orientation.signs 9 0x91838473817387a198308173807387a18173)) = box27686_26_gram1351_run0 := by decide +kernel

private theorem box27686_26_gram1351_run : box27686_26_gram1350_left.bind (run row27686Orientation.signs 9 0x91838473817387a198308173807387a18173) = box27686_26_gram1351_run0 :=
  box27686_26_gram1351_run0_eq

private def box27686_26_gram1351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1351_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1351_left : Option (Grid 12) := box27686_26_gram1351_leftRows.map Grid.ofRows
private theorem box27686_26_gram1351_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1351_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1351_left := by decide +kernel

private def box27686_26_gram1351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1351_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1351_right : Option (Grid 12) := box27686_26_gram1351_rightRows.map Grid.ofRows
private theorem box27686_26_gram1351_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1351_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1351_right := by decide +kernel

private def box27686_26_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1351_left.bind (run row27686Orientation.signs 20 0x8174817387a18490819340819871903184909174978391838173807387a184a19871a47197417031))).map Grid.toRows)
private def box27686_26_gram1352_run0 : Option (Grid 12) := box27686_26_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1352_run0_eq : (box27686_26_gram1351_left.bind (run row27686Orientation.signs 20 0x8174817387a18490819340819871903184909174978391838173807387a184a19871a47197417031)) = box27686_26_gram1352_run0 := by decide +kernel

private theorem box27686_26_gram1352_run : box27686_26_gram1351_left.bind (run row27686Orientation.signs 20 0x8174817387a18490819340819871903184909174978391838173807387a184a19871a47197417031) = box27686_26_gram1352_run0 :=
  box27686_26_gram1352_run0_eq

def box27686_26_gram1352 : Tree 12 := .close 20 0x8174817387a18490819340819871903184909174978391838173807387a184a19871a47197417031
private theorem box27686_26_gram1352_checked : box27686_26_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1351_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1352_run (by decide +kernel)

private def box27686_26_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1351_right.bind (run row27686Orientation.signs 9 0x76536372637132706175765375a1a4717031))).map Grid.toRows)
private def box27686_26_gram1353_run0 : Option (Grid 12) := box27686_26_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1353_run0_eq : (box27686_26_gram1351_right.bind (run row27686Orientation.signs 9 0x76536372637132706175765375a1a4717031)) = box27686_26_gram1353_run0 := by decide +kernel

private theorem box27686_26_gram1353_run : box27686_26_gram1351_right.bind (run row27686Orientation.signs 9 0x76536372637132706175765375a1a4717031) = box27686_26_gram1353_run0 :=
  box27686_26_gram1353_run0_eq

private def box27686_26_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1353_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram1353_left : Option (Grid 12) := box27686_26_gram1353_leftRows.map Grid.ofRows
private theorem box27686_26_gram1353_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1353_run0 0 0 3 7 (96753532718449) false = box27686_26_gram1353_left := by decide +kernel

private def box27686_26_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1353_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram1353_right : Option (Grid 12) := box27686_26_gram1353_rightRows.map Grid.ofRows
private theorem box27686_26_gram1353_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1353_run0 0 0 3 7 (96753532718449) true = box27686_26_gram1353_right := by decide +kernel

private def box27686_26_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1353_left.bind (run row27686Orientation.signs 22 0x63706087763287a184906370408121738073763284a13270b0a8b193b78391838173a0736072a37153717031))).map Grid.toRows)
private def box27686_26_gram1354_run0 : Option (Grid 12) := box27686_26_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1354_run0_eq : (box27686_26_gram1353_left.bind (run row27686Orientation.signs 22 0x63706087763287a184906370408121738073763284a13270b0a8b193b78391838173a0736072a37153717031)) = box27686_26_gram1354_run0 := by decide +kernel

private theorem box27686_26_gram1354_run : box27686_26_gram1353_left.bind (run row27686Orientation.signs 22 0x63706087763287a184906370408121738073763284a13270b0a8b193b78391838173a0736072a37153717031) = box27686_26_gram1354_run0 :=
  box27686_26_gram1354_run0_eq

private def box27686_26_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1354_run0 0 0 1 10 (55978069567918) false).map Grid.toRows)
private def box27686_26_gram1354_left : Option (Grid 12) := box27686_26_gram1354_leftRows.map Grid.ofRows
private theorem box27686_26_gram1354_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1354_run0 0 0 1 10 (55978069567918) false = box27686_26_gram1354_left := by decide +kernel

private def box27686_26_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1354_run0 0 0 1 10 (55978069567918) true).map Grid.toRows)
private def box27686_26_gram1354_right : Option (Grid 12) := box27686_26_gram1354_rightRows.map Grid.ofRows
private theorem box27686_26_gram1354_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1354_run0 0 0 1 10 (55978069567918) true = box27686_26_gram1354_right := by decide +kernel

private def box27686_26_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1354_left.bind (run row27686Orientation.signs 32 0x40b9b062b2a0ba80b48060b8b0988073b062b2976087ba85b78597839253763287a185a184a1b781a08140819541983192a08490b180637063a8b098b586a685a97497839183527381738073a653763287a185a153719831903163708640608764a5a6756375a983918385738173a0738073a6537653b06287a175a184a154a1a081a471a371a271))).map Grid.toRows)
private def box27686_26_gram1355_run0 : Option (Grid 12) := box27686_26_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1355_run0_eq : (box27686_26_gram1354_left.bind (run row27686Orientation.signs 32 0x40b9b062b2a0ba80b48060b8b0988073b062b2976087ba85b78597839253763287a185a184a1b781a08140819541983192a08490b180637063a8b098b586a685a97497839183527381738073a653763287a185a153719831903163708640608764a5a6756375a983918385738173a0738073a6537653b06287a175a184a154a1a081a471a371a271)) = box27686_26_gram1355_run0 := by decide +kernel

private def box27686_26_gram1355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1355_run0.bind (run row27686Orientation.signs 32 0x40b9b062b2a0ba80b48060b8b0988073b062b2976087ba85b78597839253763287a185a184a1b781a08140819541983192a08490b180637063a8b098b586a685a974978391835273))).map Grid.toRows)
private def box27686_26_gram1355_run32 : Option (Grid 12) := box27686_26_gram1355_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1355_run32_eq : (box27686_26_gram1355_run0.bind (run row27686Orientation.signs 32 0x40b9b062b2a0ba80b48060b8b0988073b062b2976087ba85b78597839253763287a185a184a1b781a08140819541983192a08490b180637063a8b098b586a685a974978391835273)) = box27686_26_gram1355_run32 := by decide +kernel

private def box27686_26_gram1355_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1355_run32.bind (run row27686Orientation.signs 4 0x40b9b062b2a0ba80))).map Grid.toRows)
private def box27686_26_gram1355_run64 : Option (Grid 12) := box27686_26_gram1355_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1355_run64_eq : (box27686_26_gram1355_run32.bind (run row27686Orientation.signs 4 0x40b9b062b2a0ba80)) = box27686_26_gram1355_run64 := by decide +kernel

private theorem box27686_26_gram1355_run : box27686_26_gram1354_left.bind (run row27686Orientation.signs 68 0x40b9b062b2a0ba80b48060b8b0988073b062b2976087ba85b78597839253763287a185a184a1b781a08140819541983192a08490b180637063a8b098b586a685a97497839183527381738073a653763287a185a153719831903163708640608764a5a6756375a983918385738173a0738073a6537653b06287a175a184a154a1a081a471a371a271) = box27686_26_gram1355_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x40b9b062b2a0ba80b48060b8b0988073b062b2976087ba85b78597839253763287a185a184a1b781a08140819541983192a08490b180637063a8b098b586a685a97497839183527381738073a653763287a185a153719831903163708640608764a5a6756375a983918385738173a0738073a6537653b06287a175a184a154a1a081a471a371a271 box27686_26_gram1355_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x40b9b062b2a0ba80b48060b8b0988073b062b2976087ba85b78597839253763287a185a184a1b781a08140819541983192a08490b180637063a8b098b586a685a974978391835273 box27686_26_gram1355_run32_eq (box27686_26_gram1355_run64_eq))

def box27686_26_gram1355 : Tree 12 := .close 68 0x40b9b062b2a0ba80b48060b8b0988073b062b2976087ba85b78597839253763287a185a184a1b781a08140819541983192a08490b180637063a8b098b586a685a97497839183527381738073a653763287a185a153719831903163708640608764a5a6756375a983918385738173a0738073a6537653b06287a175a184a154a1a081a471a371a271
private theorem box27686_26_gram1355_checked : box27686_26_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1354_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1355_run (by decide +kernel)

private def box27686_26_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1354_right.bind (run row27686Orientation.signs 32 0x918398b0b062b0986087b285b29782b6b586b785867385738273763287a163a8b297b586b785a6859783867385738173a6539253763287a185a1b7819541983192a0637063a8b586a685b175a9749183867385738173a653763287a185a1b781637063a8b1976087a685b175978391838573527381738073a653763287a185a1b781a08163715371983163708640608764a5a675b1756175a98385738173a0738073a65387a175a184a154a1a471a371a271))).map Grid.toRows)
private def box27686_26_gram1356_run0 : Option (Grid 12) := box27686_26_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1356_run0_eq : (box27686_26_gram1354_right.bind (run row27686Orientation.signs 32 0x918398b0b062b0986087b285b29782b6b586b785867385738273763287a163a8b297b586b785a6859783867385738173a6539253763287a185a1b7819541983192a0637063a8b586a685b175a9749183867385738173a653763287a185a1b781637063a8b1976087a685b175978391838573527381738073a653763287a185a1b781a08163715371983163708640608764a5a675b1756175a98385738173a0738073a65387a175a184a154a1a471a371a271)) = box27686_26_gram1356_run0 := by decide +kernel

private def box27686_26_gram1356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1356_run0.bind (run row27686Orientation.signs 32 0x918398b0b062b0986087b285b29782b6b586b785867385738273763287a163a8b297b586b785a6859783867385738173a6539253763287a185a1b7819541983192a0637063a8b586a685b175a9749183867385738173a653763287a185a1b781637063a8b1976087a685b175978391838573))).map Grid.toRows)
private def box27686_26_gram1356_run32 : Option (Grid 12) := box27686_26_gram1356_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1356_run32_eq : (box27686_26_gram1356_run0.bind (run row27686Orientation.signs 32 0x918398b0b062b0986087b285b29782b6b586b785867385738273763287a163a8b297b586b785a6859783867385738173a6539253763287a185a1b7819541983192a0637063a8b586a685b175a9749183867385738173a653763287a185a1b781637063a8b1976087a685b175978391838573)) = box27686_26_gram1356_run32 := by decide +kernel

private def box27686_26_gram1356_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1356_run32.bind (run row27686Orientation.signs 25 0x918398b0b062b0986087b285b29782b6b586b785867385738273763287a163a8b297b586b785a6859783867385738173a653))).map Grid.toRows)
private def box27686_26_gram1356_run64 : Option (Grid 12) := box27686_26_gram1356_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1356_run64_eq : (box27686_26_gram1356_run32.bind (run row27686Orientation.signs 25 0x918398b0b062b0986087b285b29782b6b586b785867385738273763287a163a8b297b586b785a6859783867385738173a653)) = box27686_26_gram1356_run64 := by decide +kernel

private theorem box27686_26_gram1356_run : box27686_26_gram1354_right.bind (run row27686Orientation.signs 89 0x918398b0b062b0986087b285b29782b6b586b785867385738273763287a163a8b297b586b785a6859783867385738173a6539253763287a185a1b7819541983192a0637063a8b586a685b175a9749183867385738173a653763287a185a1b781637063a8b1976087a685b175978391838573527381738073a653763287a185a1b781a08163715371983163708640608764a5a675b1756175a98385738173a0738073a65387a175a184a154a1a471a371a271) = box27686_26_gram1356_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x918398b0b062b0986087b285b29782b6b586b785867385738273763287a163a8b297b586b785a6859783867385738173a6539253763287a185a1b7819541983192a0637063a8b586a685b175a9749183867385738173a653763287a185a1b781637063a8b1976087a685b175978391838573527381738073a653763287a185a1b781a08163715371983163708640608764a5a675b1756175a98385738173a0738073a65387a175a184a154a1a471a371a271 box27686_26_gram1356_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x918398b0b062b0986087b285b29782b6b586b785867385738273763287a163a8b297b586b785a6859783867385738173a6539253763287a185a1b7819541983192a0637063a8b586a685b175a9749183867385738173a653763287a185a1b781637063a8b1976087a685b175978391838573 box27686_26_gram1356_run32_eq (box27686_26_gram1356_run64_eq))

def box27686_26_gram1356 : Tree 12 := .close 89 0x918398b0b062b0986087b285b29782b6b586b785867385738273763287a163a8b297b586b785a6859783867385738173a6539253763287a185a1b7819541983192a0637063a8b586a685b175a9749183867385738173a653763287a185a1b781637063a8b1976087a685b175978391838573527381738073a653763287a185a1b781a08163715371983163708640608764a5a675b1756175a98385738173a0738073a65387a175a184a154a1a471a371a271
private theorem box27686_26_gram1356_checked : box27686_26_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1354_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1356_run (by decide +kernel)

def box27686_26_gram1354 : Tree 12 := .split 22 0x63706087763287a184906370408121738073763284a13270b0a8b193b78391838173a0736072a37153717031 1 10 (55978069567918) box27686_26_gram1355 box27686_26_gram1356
private theorem box27686_26_gram1354_checked : box27686_26_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1353_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1354_run box27686_26_gram1354_left_eq box27686_26_gram1354_right_eq box27686_26_gram1355_checked box27686_26_gram1356_checked

private def box27686_26_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1353_right.bind (run row27686Orientation.signs 32 0xb2977632b781b1806370b1976087b0627632b7816370b297b19760877632b78192a0b1806370b098b1976087a9749783763287a1b78198319031b1806370b0989183817321738073b062763287a1a081a27198313270b0a8b193a983b78381732173a07380736072a3716371537170313270))).map Grid.toRows)
private def box27686_26_gram1357_run0 : Option (Grid 12) := box27686_26_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1357_run0_eq : (box27686_26_gram1353_right.bind (run row27686Orientation.signs 32 0xb2977632b781b1806370b1976087b0627632b7816370b297b19760877632b78192a0b1806370b098b1976087a9749783763287a1b78198319031b1806370b0989183817321738073b062763287a1a081a27198313270b0a8b193a983b78381732173a07380736072a3716371537170313270)) = box27686_26_gram1357_run0 := by decide +kernel

private def box27686_26_gram1357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1357_run0.bind (run row27686Orientation.signs 25 0xb2977632b781b1806370b1976087b0627632b7816370b297b19760877632b78192a0b1806370b098b1976087a97497837632))).map Grid.toRows)
private def box27686_26_gram1357_run32 : Option (Grid 12) := box27686_26_gram1357_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1357_run32_eq : (box27686_26_gram1357_run0.bind (run row27686Orientation.signs 25 0xb2977632b781b1806370b1976087b0627632b7816370b297b19760877632b78192a0b1806370b098b1976087a97497837632)) = box27686_26_gram1357_run32 := by decide +kernel

private theorem box27686_26_gram1357_run : box27686_26_gram1353_right.bind (run row27686Orientation.signs 57 0xb2977632b781b1806370b1976087b0627632b7816370b297b19760877632b78192a0b1806370b098b1976087a9749783763287a1b78198319031b1806370b0989183817321738073b062763287a1a081a27198313270b0a8b193a983b78381732173a07380736072a3716371537170313270) = box27686_26_gram1357_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb2977632b781b1806370b1976087b0627632b7816370b297b19760877632b78192a0b1806370b098b1976087a9749783763287a1b78198319031b1806370b0989183817321738073b062763287a1a081a27198313270b0a8b193a983b78381732173a07380736072a3716371537170313270 box27686_26_gram1357_run0_eq (box27686_26_gram1357_run32_eq)

private def box27686_26_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1357_run32 0 0 1 10 (55978069567918) false).map Grid.toRows)
private def box27686_26_gram1357_left : Option (Grid 12) := box27686_26_gram1357_leftRows.map Grid.ofRows
private theorem box27686_26_gram1357_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1357_run32 0 0 1 10 (55978069567918) false = box27686_26_gram1357_left := by decide +kernel

private def box27686_26_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1357_run32 0 0 1 10 (55978069567918) true).map Grid.toRows)
private def box27686_26_gram1357_right : Option (Grid 12) := box27686_26_gram1357_rightRows.map Grid.ofRows
private theorem box27686_26_gram1357_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1357_run32 0 0 1 10 (55978069567918) true = box27686_26_gram1357_right := by decide +kernel

private def box27686_26_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1357_left.bind (run row27686Orientation.signs 26 0x90b8b062b281218060b8b09882b6b285b06285a1b2819831b197608782b6b5869183867385738273527381738073765387a175a1))).map Grid.toRows)
private def box27686_26_gram1358_run0 : Option (Grid 12) := box27686_26_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1358_run0_eq : (box27686_26_gram1357_left.bind (run row27686Orientation.signs 26 0x90b8b062b281218060b8b09882b6b285b06285a1b2819831b197608782b6b5869183867385738273527381738073765387a175a1)) = box27686_26_gram1358_run0 := by decide +kernel

private theorem box27686_26_gram1358_run : box27686_26_gram1357_left.bind (run row27686Orientation.signs 26 0x90b8b062b281218060b8b09882b6b285b06285a1b2819831b197608782b6b5869183867385738273527381738073765387a175a1) = box27686_26_gram1358_run0 :=
  box27686_26_gram1358_run0_eq

def box27686_26_gram1358 : Tree 12 := .close 26 0x90b8b062b281218060b8b09882b6b285b06285a1b2819831b197608782b6b5869183867385738273527381738073765387a175a1
private theorem box27686_26_gram1358_checked : box27686_26_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1357_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1358_run (by decide +kernel)

private def box27686_26_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1357_right.bind (run row27686Orientation.signs 23 0x918398b0b062b281b180218060b8b09882b68073b062b2819831b297b197608782b69783918386738273817387a1))).map Grid.toRows)
private def box27686_26_gram1359_run0 : Option (Grid 12) := box27686_26_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1359_run0_eq : (box27686_26_gram1357_right.bind (run row27686Orientation.signs 23 0x918398b0b062b281b180218060b8b09882b68073b062b2819831b297b197608782b69783918386738273817387a1)) = box27686_26_gram1359_run0 := by decide +kernel

private theorem box27686_26_gram1359_run : box27686_26_gram1357_right.bind (run row27686Orientation.signs 23 0x918398b0b062b281b180218060b8b09882b68073b062b2819831b297b197608782b69783918386738273817387a1) = box27686_26_gram1359_run0 :=
  box27686_26_gram1359_run0_eq

def box27686_26_gram1359 : Tree 12 := .close 23 0x918398b0b062b281b180218060b8b09882b68073b062b2819831b297b197608782b69783918386738273817387a1
private theorem box27686_26_gram1359_checked : box27686_26_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1357_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1359_run (by decide +kernel)

def box27686_26_gram1357 : Tree 12 := .split 57 0xb2977632b781b1806370b1976087b0627632b7816370b297b19760877632b78192a0b1806370b098b1976087a9749783763287a1b78198319031b1806370b0989183817321738073b062763287a1a081a27198313270b0a8b193a983b78381732173a07380736072a3716371537170313270 1 10 (55978069567918) box27686_26_gram1358 box27686_26_gram1359
private theorem box27686_26_gram1357_checked : box27686_26_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1353_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1357_run box27686_26_gram1357_left_eq box27686_26_gram1357_right_eq box27686_26_gram1358_checked box27686_26_gram1359_checked

def box27686_26_gram1353 : Tree 12 := .split 9 0x76536372637132706175765375a1a4717031 3 7 (96753532718449) box27686_26_gram1354 box27686_26_gram1357
private theorem box27686_26_gram1353_checked : box27686_26_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1351_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1353_run box27686_26_gram1353_left_eq box27686_26_gram1353_right_eq box27686_26_gram1354_checked box27686_26_gram1357_checked

def box27686_26_gram1351 : Tree 12 := .split 9 0x91838473817387a198308173807387a18173 1 7 (-38946335238856) box27686_26_gram1352 box27686_26_gram1353
theorem box27686_26_gram1351_checked : box27686_26_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1350_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1351_run box27686_26_gram1351_left_eq box27686_26_gram1351_right_eq box27686_26_gram1352_checked box27686_26_gram1353_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
