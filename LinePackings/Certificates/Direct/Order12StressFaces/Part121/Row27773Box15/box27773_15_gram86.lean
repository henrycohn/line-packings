module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.Bounds

/-! # Gram checks for row 27773 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram68_right.bind (run row27773Orientation.signs 2 0x63203210))).map Grid.toRows)
private def box27773_15_gram86_run0 : Option (Grid 12) := box27773_15_gram86_run0Rows.map Grid.ofRows
private theorem box27773_15_gram86_run0_eq : (box27773_15_gram68_right.bind (run row27773Orientation.signs 2 0x63203210)) = box27773_15_gram86_run0 := by decide +kernel

private theorem box27773_15_gram86_run : box27773_15_gram68_right.bind (run row27773Orientation.signs 2 0x63203210) = box27773_15_gram86_run0 :=
  box27773_15_gram86_run0_eq

private def box27773_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram86_run0 0 0 0 5 (143719492372233) false).map Grid.toRows)
private def box27773_15_gram86_left : Option (Grid 12) := box27773_15_gram86_leftRows.map Grid.ofRows
private theorem box27773_15_gram86_left_eq : splitChild? row27773Orientation.signs box27773_15_gram86_run0 0 0 0 5 (143719492372233) false = box27773_15_gram86_left := by decide +kernel

private def box27773_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram86_run0 0 0 0 5 (143719492372233) true).map Grid.toRows)
private def box27773_15_gram86_right : Option (Grid 12) := box27773_15_gram86_rightRows.map Grid.ofRows
private theorem box27773_15_gram86_right_eq : splitChild? row27773Orientation.signs box27773_15_gram86_run0 0 0 0 5 (143719492372233) true = box27773_15_gram86_right := by decide +kernel

private def box27773_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram86_left.bind (run row27773Orientation.signs 4 0xa295923191505210))).map Grid.toRows)
private def box27773_15_gram87_run0 : Option (Grid 12) := box27773_15_gram87_run0Rows.map Grid.ofRows
private theorem box27773_15_gram87_run0_eq : (box27773_15_gram86_left.bind (run row27773Orientation.signs 4 0xa295923191505210)) = box27773_15_gram87_run0 := by decide +kernel

private theorem box27773_15_gram87_run : box27773_15_gram86_left.bind (run row27773Orientation.signs 4 0xa295923191505210) = box27773_15_gram87_run0 :=
  box27773_15_gram87_run0_eq

private def box27773_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram87_run0 0 0 1 2 (77413779066878) false).map Grid.toRows)
private def box27773_15_gram87_left : Option (Grid 12) := box27773_15_gram87_leftRows.map Grid.ofRows
private theorem box27773_15_gram87_left_eq : splitChild? row27773Orientation.signs box27773_15_gram87_run0 0 0 1 2 (77413779066878) false = box27773_15_gram87_left := by decide +kernel

private def box27773_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram87_run0 0 0 1 2 (77413779066878) true).map Grid.toRows)
private def box27773_15_gram87_right : Option (Grid 12) := box27773_15_gram87_rightRows.map Grid.ofRows
private theorem box27773_15_gram87_right_eq : splitChild? row27773Orientation.signs box27773_15_gram87_run0 0 0 1 2 (77413779066878) true = box27773_15_gram87_right := by decide +kernel

private def box27773_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram87_left.bind (run row27773Orientation.signs 2 0xa2818271))).map Grid.toRows)
private def box27773_15_gram88_run0 : Option (Grid 12) := box27773_15_gram88_run0Rows.map Grid.ofRows
private theorem box27773_15_gram88_run0_eq : (box27773_15_gram87_left.bind (run row27773Orientation.signs 2 0xa2818271)) = box27773_15_gram88_run0 := by decide +kernel

private theorem box27773_15_gram88_run : box27773_15_gram87_left.bind (run row27773Orientation.signs 2 0xa2818271) = box27773_15_gram88_run0 :=
  box27773_15_gram88_run0_eq

private def box27773_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram88_run0 0 0 0 5 (132722931492699) false).map Grid.toRows)
private def box27773_15_gram88_left : Option (Grid 12) := box27773_15_gram88_leftRows.map Grid.ofRows
private theorem box27773_15_gram88_left_eq : splitChild? row27773Orientation.signs box27773_15_gram88_run0 0 0 0 5 (132722931492699) false = box27773_15_gram88_left := by decide +kernel

private def box27773_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram88_run0 0 0 0 5 (132722931492699) true).map Grid.toRows)
private def box27773_15_gram88_right : Option (Grid 12) := box27773_15_gram88_rightRows.map Grid.ofRows
private theorem box27773_15_gram88_right_eq : splitChild? row27773Orientation.signs box27773_15_gram88_run0 0 0 0 5 (132722931492699) true = box27773_15_gram88_right := by decide +kernel

private def box27773_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram88_left.bind (run row27773Orientation.signs 13 0x9053439095409053954090539540a26590536152405153105210))).map Grid.toRows)
private def box27773_15_gram89_run0 : Option (Grid 12) := box27773_15_gram89_run0Rows.map Grid.ofRows
private theorem box27773_15_gram89_run0_eq : (box27773_15_gram88_left.bind (run row27773Orientation.signs 13 0x9053439095409053954090539540a26590536152405153105210)) = box27773_15_gram89_run0 := by decide +kernel

private theorem box27773_15_gram89_run : box27773_15_gram88_left.bind (run row27773Orientation.signs 13 0x9053439095409053954090539540a26590536152405153105210) = box27773_15_gram89_run0 :=
  box27773_15_gram89_run0_eq

private def box27773_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram89_run0 0 0 1 2 (69490877881332) false).map Grid.toRows)
private def box27773_15_gram89_left : Option (Grid 12) := box27773_15_gram89_leftRows.map Grid.ofRows
private theorem box27773_15_gram89_left_eq : splitChild? row27773Orientation.signs box27773_15_gram89_run0 0 0 1 2 (69490877881332) false = box27773_15_gram89_left := by decide +kernel

private def box27773_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram89_run0 0 0 1 2 (69490877881332) true).map Grid.toRows)
private def box27773_15_gram89_right : Option (Grid 12) := box27773_15_gram89_rightRows.map Grid.ofRows
private theorem box27773_15_gram89_right_eq : splitChild? row27773Orientation.signs box27773_15_gram89_run0 0 0 1 2 (69490877881332) true = box27773_15_gram89_right := by decide +kernel

private def box27773_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram89_left.bind (run row27773Orientation.signs 32 0x73a87154a283a15275328271a721a32173a87154a283a15275328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a871547532a2818271a721a321732173a871547532a2818271a72173a871547532a32173a8a2818271a721a3217154753282a1a2818271a265a621732152103210))).map Grid.toRows)
private def box27773_15_gram90_run0 : Option (Grid 12) := box27773_15_gram90_run0Rows.map Grid.ofRows
private theorem box27773_15_gram90_run0_eq : (box27773_15_gram89_left.bind (run row27773Orientation.signs 32 0x73a87154a283a15275328271a721a32173a87154a283a15275328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a871547532a2818271a721a321732173a871547532a2818271a72173a871547532a32173a8a2818271a721a3217154753282a1a2818271a265a621732152103210)) = box27773_15_gram90_run0 := by decide +kernel

private def box27773_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram90_run0.bind (run row27773Orientation.signs 32 0x73a87154a283a15275328271a721a32173a87154a283a15275328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a8))).map Grid.toRows)
private def box27773_15_gram90_run32 : Option (Grid 12) := box27773_15_gram90_run32Rows.map Grid.ofRows
private theorem box27773_15_gram90_run32_eq : (box27773_15_gram90_run0.bind (run row27773Orientation.signs 32 0x73a87154a283a15275328271a721a32173a87154a283a15275328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a8)) = box27773_15_gram90_run32 := by decide +kernel

private def box27773_15_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram90_run32.bind (run row27773Orientation.signs 18 0x73a87154a283a15275328271a721a32173a87154a283a15275328271a721a321732173a8))).map Grid.toRows)
private def box27773_15_gram90_run64 : Option (Grid 12) := box27773_15_gram90_run64Rows.map Grid.ofRows
private theorem box27773_15_gram90_run64_eq : (box27773_15_gram90_run32.bind (run row27773Orientation.signs 18 0x73a87154a283a15275328271a721a32173a87154a283a15275328271a721a321732173a8)) = box27773_15_gram90_run64 := by decide +kernel

private theorem box27773_15_gram90_run : box27773_15_gram89_left.bind (run row27773Orientation.signs 82 0x73a87154a283a15275328271a721a32173a87154a283a15275328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a871547532a2818271a721a321732173a871547532a2818271a72173a871547532a32173a8a2818271a721a3217154753282a1a2818271a265a621732152103210) = box27773_15_gram90_run64 :=
  run_from_eq row27773Orientation.signs 32 50 0x73a87154a283a15275328271a721a32173a87154a283a15275328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a871547532a2818271a721a321732173a871547532a2818271a72173a871547532a32173a8a2818271a721a3217154753282a1a2818271a265a621732152103210 box27773_15_gram90_run0_eq (run_from_eq row27773Orientation.signs 32 18 0x73a87154a283a15275328271a721a32173a87154a283a15275328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a8 box27773_15_gram90_run32_eq (box27773_15_gram90_run64_eq))

private def box27773_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram90_run64 0 0 0 5 (127224651052932) false).map Grid.toRows)
private def box27773_15_gram90_left : Option (Grid 12) := box27773_15_gram90_leftRows.map Grid.ofRows
private theorem box27773_15_gram90_left_eq : splitChild? row27773Orientation.signs box27773_15_gram90_run64 0 0 0 5 (127224651052932) false = box27773_15_gram90_left := by decide +kernel

private def box27773_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram90_run64 0 0 0 5 (127224651052932) true).map Grid.toRows)
private def box27773_15_gram90_right : Option (Grid 12) := box27773_15_gram90_rightRows.map Grid.ofRows
private theorem box27773_15_gram90_right_eq : splitChild? row27773Orientation.signs box27773_15_gram90_run64 0 0 0 5 (127224651052932) true = box27773_15_gram90_right := by decide +kernel

private def box27773_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram90_left.bind (run row27773Orientation.signs 12 0xa253a382a35282a1a2818271a2657154a152753253105210))).map Grid.toRows)
private def box27773_15_gram91_run0 : Option (Grid 12) := box27773_15_gram91_run0Rows.map Grid.ofRows
private theorem box27773_15_gram91_run0_eq : (box27773_15_gram90_left.bind (run row27773Orientation.signs 12 0xa253a382a35282a1a2818271a2657154a152753253105210)) = box27773_15_gram91_run0 := by decide +kernel

private theorem box27773_15_gram91_run : box27773_15_gram90_left.bind (run row27773Orientation.signs 12 0xa253a382a35282a1a2818271a2657154a152753253105210) = box27773_15_gram91_run0 :=
  box27773_15_gram91_run0_eq

def box27773_15_gram91 : Tree 12 := .close 12 0xa253a382a35282a1a2818271a2657154a152753253105210
private theorem box27773_15_gram91_checked : box27773_15_gram91.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box27773_15_gram91_run (by decide +kernel)

private def box27773_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram90_right.bind (run row27773Orientation.signs 32 0x21a8a1757154a753a2537543a382a352753282a1a781a2818271a72173214390435073a8a175a265715490537543a3527532a7814051a721a62173214350954053105210))).map Grid.toRows)
private def box27773_15_gram92_run0 : Option (Grid 12) := box27773_15_gram92_run0Rows.map Grid.ofRows
private theorem box27773_15_gram92_run0_eq : (box27773_15_gram90_right.bind (run row27773Orientation.signs 32 0x21a8a1757154a753a2537543a382a352753282a1a781a2818271a72173214390435073a8a175a265715490537543a3527532a7814051a721a62173214350954053105210)) = box27773_15_gram92_run0 := by decide +kernel

private def box27773_15_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram92_run0.bind (run row27773Orientation.signs 2 0x21a8a175))).map Grid.toRows)
private def box27773_15_gram92_run32 : Option (Grid 12) := box27773_15_gram92_run32Rows.map Grid.ofRows
private theorem box27773_15_gram92_run32_eq : (box27773_15_gram92_run0.bind (run row27773Orientation.signs 2 0x21a8a175)) = box27773_15_gram92_run32 := by decide +kernel

private theorem box27773_15_gram92_run : box27773_15_gram90_right.bind (run row27773Orientation.signs 34 0x21a8a1757154a753a2537543a382a352753282a1a781a2818271a72173214390435073a8a175a265715490537543a3527532a7814051a721a62173214350954053105210) = box27773_15_gram92_run32 :=
  run_from_eq row27773Orientation.signs 32 2 0x21a8a1757154a753a2537543a382a352753282a1a781a2818271a72173214390435073a8a175a265715490537543a3527532a7814051a721a62173214350954053105210 box27773_15_gram92_run0_eq (box27773_15_gram92_run32_eq)

def box27773_15_gram92 : Tree 12 := .close 34 0x21a8a1757154a753a2537543a382a352753282a1a781a2818271a72173214390435073a8a175a265715490537543a3527532a7814051a721a62173214350954053105210
private theorem box27773_15_gram92_checked : box27773_15_gram92.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box27773_15_gram92_run (by decide +kernel)

def box27773_15_gram90 : Tree 12 := .split 82 0x73a87154a283a15275328271a721a32173a87154a283a15275328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a87154a28375328271a721a321732173a871547532a2818271a721a321732173a871547532a2818271a72173a871547532a32173a8a2818271a721a3217154753282a1a2818271a265a621732152103210 0 5 (127224651052932) box27773_15_gram91 box27773_15_gram92
private theorem box27773_15_gram90_checked : box27773_15_gram90.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box27773_15_gram90_run box27773_15_gram90_left_eq box27773_15_gram90_right_eq box27773_15_gram91_checked box27773_15_gram92_checked

private def box27773_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram89_right.bind (run row27773Orientation.signs 32 0xb4636453b36263525321b49063b952b6b26596b4b064b593b243b342b490b265b065b593b043b362b021b49063b9b065b064b593b193b243b342b490b065b064b593b162b342b490b296b064b06263214321b4a09650a45064509640a065b264b064a08392536152605280324251a621a32152103210))).map Grid.toRows)
private def box27773_15_gram93_run0 : Option (Grid 12) := box27773_15_gram93_run0Rows.map Grid.ofRows
private theorem box27773_15_gram93_run0_eq : (box27773_15_gram89_right.bind (run row27773Orientation.signs 32 0xb4636453b36263525321b49063b952b6b26596b4b064b593b243b342b490b265b065b593b043b362b021b49063b9b065b064b593b193b243b342b490b065b064b593b162b342b490b296b064b06263214321b4a09650a45064509640a065b264b064a08392536152605280324251a621a32152103210)) = box27773_15_gram93_run0 := by decide +kernel

private def box27773_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram93_run0.bind (run row27773Orientation.signs 27 0xb4636453b36263525321b49063b952b6b26596b4b064b593b243b342b490b265b065b593b043b362b021b49063b9b065b064b593b193))).map Grid.toRows)
private def box27773_15_gram93_run32 : Option (Grid 12) := box27773_15_gram93_run32Rows.map Grid.ofRows
private theorem box27773_15_gram93_run32_eq : (box27773_15_gram93_run0.bind (run row27773Orientation.signs 27 0xb4636453b36263525321b49063b952b6b26596b4b064b593b243b342b490b265b065b593b043b362b021b49063b9b065b064b593b193)) = box27773_15_gram93_run32 := by decide +kernel

private theorem box27773_15_gram93_run : box27773_15_gram89_right.bind (run row27773Orientation.signs 59 0xb4636453b36263525321b49063b952b6b26596b4b064b593b243b342b490b265b065b593b043b362b021b49063b9b065b064b593b193b243b342b490b065b064b593b162b342b490b296b064b06263214321b4a09650a45064509640a065b264b064a08392536152605280324251a621a32152103210) = box27773_15_gram93_run32 :=
  run_from_eq row27773Orientation.signs 32 27 0xb4636453b36263525321b49063b952b6b26596b4b064b593b243b342b490b265b065b593b043b362b021b49063b9b065b064b593b193b243b342b490b065b064b593b162b342b490b296b064b06263214321b4a09650a45064509640a065b264b064a08392536152605280324251a621a32152103210 box27773_15_gram93_run0_eq (box27773_15_gram93_run32_eq)

def box27773_15_gram93 : Tree 12 := .close 59 0xb4636453b36263525321b49063b952b6b26596b4b064b593b243b342b490b265b065b593b043b362b021b49063b9b065b064b593b193b243b342b490b065b064b593b162b342b490b296b064b06263214321b4a09650a45064509640a065b264b064a08392536152605280324251a621a32152103210
private theorem box27773_15_gram93_checked : box27773_15_gram93.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box27773_15_gram93_run (by decide +kernel)

def box27773_15_gram89 : Tree 12 := .split 13 0x9053439095409053954090539540a26590536152405153105210 1 2 (69490877881332) box27773_15_gram90 box27773_15_gram93
private theorem box27773_15_gram89_checked : box27773_15_gram89.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box27773_15_gram89_run box27773_15_gram89_left_eq box27773_15_gram89_right_eq box27773_15_gram90_checked box27773_15_gram93_checked

private def box27773_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram88_right.bind (run row27773Orientation.signs 14 0x905343909540a495a2659053a6219540905361524051954053105210))).map Grid.toRows)
private def box27773_15_gram94_run0 : Option (Grid 12) := box27773_15_gram94_run0Rows.map Grid.ofRows
private theorem box27773_15_gram94_run0_eq : (box27773_15_gram88_right.bind (run row27773Orientation.signs 14 0x905343909540a495a2659053a6219540905361524051954053105210)) = box27773_15_gram94_run0 := by decide +kernel

private theorem box27773_15_gram94_run : box27773_15_gram88_right.bind (run row27773Orientation.signs 14 0x905343909540a495a2659053a6219540905361524051954053105210) = box27773_15_gram94_run0 :=
  box27773_15_gram94_run0_eq

private def box27773_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram94_run0 0 0 1 2 (69490877881332) false).map Grid.toRows)
private def box27773_15_gram94_left : Option (Grid 12) := box27773_15_gram94_leftRows.map Grid.ofRows
private theorem box27773_15_gram94_left_eq : splitChild? row27773Orientation.signs box27773_15_gram94_run0 0 0 1 2 (69490877881332) false = box27773_15_gram94_left := by decide +kernel

private def box27773_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram94_run0 0 0 1 2 (69490877881332) true).map Grid.toRows)
private def box27773_15_gram94_right : Option (Grid 12) := box27773_15_gram94_rightRows.map Grid.ofRows
private theorem box27773_15_gram94_right_eq : splitChild? row27773Orientation.signs box27773_15_gram94_run0 0 0 1 2 (69490877881332) true = box27773_15_gram94_right := by decide +kernel

private def box27773_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram94_left.bind (run row27773Orientation.signs 32 0xb4636453b36263525321b49063b952b6b26596b4b064b5936053b243b043b562b490b34063b9b265b065b593b243b043b342b490b065b064b593b243b342b490b296b064b0624321b4a09650a4509640a065b264b064a08392536352605280324251a621a32152103210))).map Grid.toRows)
private def box27773_15_gram95_run0 : Option (Grid 12) := box27773_15_gram95_run0Rows.map Grid.ofRows
private theorem box27773_15_gram95_run0_eq : (box27773_15_gram94_left.bind (run row27773Orientation.signs 32 0xb4636453b36263525321b49063b952b6b26596b4b064b5936053b243b043b562b490b34063b9b265b065b593b243b043b342b490b065b064b593b243b342b490b296b064b0624321b4a09650a4509640a065b264b064a08392536352605280324251a621a32152103210)) = box27773_15_gram95_run0 := by decide +kernel

private def box27773_15_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram95_run0.bind (run row27773Orientation.signs 21 0xb4636453b36263525321b49063b952b6b26596b4b064b5936053b243b043b562b490b34063b9b265b065))).map Grid.toRows)
private def box27773_15_gram95_run32 : Option (Grid 12) := box27773_15_gram95_run32Rows.map Grid.ofRows
private theorem box27773_15_gram95_run32_eq : (box27773_15_gram95_run0.bind (run row27773Orientation.signs 21 0xb4636453b36263525321b49063b952b6b26596b4b064b5936053b243b043b562b490b34063b9b265b065)) = box27773_15_gram95_run32 := by decide +kernel

private theorem box27773_15_gram95_run : box27773_15_gram94_left.bind (run row27773Orientation.signs 53 0xb4636453b36263525321b49063b952b6b26596b4b064b5936053b243b043b562b490b34063b9b265b065b593b243b043b342b490b065b064b593b243b342b490b296b064b0624321b4a09650a4509640a065b264b064a08392536352605280324251a621a32152103210) = box27773_15_gram95_run32 :=
  run_from_eq row27773Orientation.signs 32 21 0xb4636453b36263525321b49063b952b6b26596b4b064b5936053b243b043b562b490b34063b9b265b065b593b243b043b342b490b065b064b593b243b342b490b296b064b0624321b4a09650a4509640a065b264b064a08392536352605280324251a621a32152103210 box27773_15_gram95_run0_eq (box27773_15_gram95_run32_eq)

def box27773_15_gram95 : Tree 12 := .close 53 0xb4636453b36263525321b49063b952b6b26596b4b064b5936053b243b043b562b490b34063b9b265b065b593b243b043b342b490b065b064b593b243b342b490b296b064b0624321b4a09650a4509640a065b264b064a08392536352605280324251a621a32152103210
private theorem box27773_15_gram95_checked : box27773_15_gram95.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box27773_15_gram95_run (by decide +kernel)

private def box27773_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram94_right.bind (run row27773Orientation.signs 32 0x52b6b593b243b342b490b265b065b064b593b243b342b490b29664a5b064b062a621a42143216021b4a09650a4509640a265a065b264b064a08392536152605280324251a621a32152103210))).map Grid.toRows)
private def box27773_15_gram96_run0 : Option (Grid 12) := box27773_15_gram96_run0Rows.map Grid.ofRows
private theorem box27773_15_gram96_run0_eq : (box27773_15_gram94_right.bind (run row27773Orientation.signs 32 0x52b6b593b243b342b490b265b065b064b593b243b342b490b29664a5b064b062a621a42143216021b4a09650a4509640a265a065b264b064a08392536152605280324251a621a32152103210)) = box27773_15_gram96_run0 := by decide +kernel

private def box27773_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram96_run0.bind (run row27773Orientation.signs 6 0x52b6b593b243b342b490b265))).map Grid.toRows)
private def box27773_15_gram96_run32 : Option (Grid 12) := box27773_15_gram96_run32Rows.map Grid.ofRows
private theorem box27773_15_gram96_run32_eq : (box27773_15_gram96_run0.bind (run row27773Orientation.signs 6 0x52b6b593b243b342b490b265)) = box27773_15_gram96_run32 := by decide +kernel

private theorem box27773_15_gram96_run : box27773_15_gram94_right.bind (run row27773Orientation.signs 38 0x52b6b593b243b342b490b265b065b064b593b243b342b490b29664a5b064b062a621a42143216021b4a09650a4509640a265a065b264b064a08392536152605280324251a621a32152103210) = box27773_15_gram96_run32 :=
  run_from_eq row27773Orientation.signs 32 6 0x52b6b593b243b342b490b265b065b064b593b243b342b490b29664a5b064b062a621a42143216021b4a09650a4509640a265a065b264b064a08392536152605280324251a621a32152103210 box27773_15_gram96_run0_eq (box27773_15_gram96_run32_eq)

def box27773_15_gram96 : Tree 12 := .close 38 0x52b6b593b243b342b490b265b065b064b593b243b342b490b29664a5b064b062a621a42143216021b4a09650a4509640a265a065b264b064a08392536152605280324251a621a32152103210
private theorem box27773_15_gram96_checked : box27773_15_gram96.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box27773_15_gram96_run (by decide +kernel)

def box27773_15_gram94 : Tree 12 := .split 14 0x905343909540a495a2659053a6219540905361524051954053105210 1 2 (69490877881332) box27773_15_gram95 box27773_15_gram96
private theorem box27773_15_gram94_checked : box27773_15_gram94.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box27773_15_gram94_run box27773_15_gram94_left_eq box27773_15_gram94_right_eq box27773_15_gram95_checked box27773_15_gram96_checked

def box27773_15_gram88 : Tree 12 := .split 2 0xa2818271 0 5 (132722931492699) box27773_15_gram89 box27773_15_gram94
private theorem box27773_15_gram88_checked : box27773_15_gram88.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box27773_15_gram88_run box27773_15_gram88_left_eq box27773_15_gram88_right_eq box27773_15_gram89_checked box27773_15_gram94_checked

private def box27773_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram87_right.bind (run row27773Orientation.signs 8 0xa2656152a28182718231732152103210))).map Grid.toRows)
private def box27773_15_gram97_run0 : Option (Grid 12) := box27773_15_gram97_run0Rows.map Grid.ofRows
private theorem box27773_15_gram97_run0_eq : (box27773_15_gram87_right.bind (run row27773Orientation.signs 8 0xa2656152a28182718231732152103210)) = box27773_15_gram97_run0 := by decide +kernel

private theorem box27773_15_gram97_run : box27773_15_gram87_right.bind (run row27773Orientation.signs 8 0xa2656152a28182718231732152103210) = box27773_15_gram97_run0 :=
  box27773_15_gram97_run0_eq

private def box27773_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram97_run0 0 0 0 5 (132722931492699) false).map Grid.toRows)
private def box27773_15_gram97_left : Option (Grid 12) := box27773_15_gram97_leftRows.map Grid.ofRows
private theorem box27773_15_gram97_left_eq : splitChild? row27773Orientation.signs box27773_15_gram97_run0 0 0 0 5 (132722931492699) false = box27773_15_gram97_left := by decide +kernel

private def box27773_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram97_run0 0 0 0 5 (132722931492699) true).map Grid.toRows)
private def box27773_15_gram97_right : Option (Grid 12) := box27773_15_gram97_rightRows.map Grid.ofRows
private theorem box27773_15_gram97_right_eq : splitChild? row27773Orientation.signs box27773_15_gram97_run0 0 0 0 5 (132722931492699) true = box27773_15_gram97_right := by decide +kernel

private def box27773_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram97_left.bind (run row27773Orientation.signs 12 0x95409053954090539540a265905361524051a62153105210))).map Grid.toRows)
private def box27773_15_gram98_run0 : Option (Grid 12) := box27773_15_gram98_run0Rows.map Grid.ofRows
private theorem box27773_15_gram98_run0_eq : (box27773_15_gram97_left.bind (run row27773Orientation.signs 12 0x95409053954090539540a265905361524051a62153105210)) = box27773_15_gram98_run0 := by decide +kernel

private theorem box27773_15_gram98_run : box27773_15_gram97_left.bind (run row27773Orientation.signs 12 0x95409053954090539540a265905361524051a62153105210) = box27773_15_gram98_run0 :=
  box27773_15_gram98_run0_eq

private def box27773_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram98_run0 0 0 1 2 (85336680252424) false).map Grid.toRows)
private def box27773_15_gram98_left : Option (Grid 12) := box27773_15_gram98_leftRows.map Grid.ofRows
private theorem box27773_15_gram98_left_eq : splitChild? row27773Orientation.signs box27773_15_gram98_run0 0 0 1 2 (85336680252424) false = box27773_15_gram98_left := by decide +kernel

private def box27773_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram98_run0 0 0 1 2 (85336680252424) true).map Grid.toRows)
private def box27773_15_gram98_right : Option (Grid 12) := box27773_15_gram98_rightRows.map Grid.ofRows
private theorem box27773_15_gram98_right_eq : splitChild? row27773Orientation.signs box27773_15_gram98_run0 0 0 1 2 (85336680252424) true = box27773_15_gram98_right := by decide +kernel

private def box27773_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram98_left.bind (run row27773Orientation.signs 32 0xb46364536352b342425153214321b490425063b952b6b265b06596b4b5936053b243b043b342b032b49063b964a5b065b593b243b342b032b490b296b062b342b0324321b4a0a4909650a4509640a065b264a0839253635260526042b03280324251a621a32152103210))).map Grid.toRows)
private def box27773_15_gram99_run0 : Option (Grid 12) := box27773_15_gram99_run0Rows.map Grid.ofRows
private theorem box27773_15_gram99_run0_eq : (box27773_15_gram98_left.bind (run row27773Orientation.signs 32 0xb46364536352b342425153214321b490425063b952b6b265b06596b4b5936053b243b043b342b032b49063b964a5b065b593b243b342b032b490b296b062b342b0324321b4a0a4909650a4509640a065b264a0839253635260526042b03280324251a621a32152103210)) = box27773_15_gram99_run0 := by decide +kernel

private def box27773_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram99_run0.bind (run row27773Orientation.signs 21 0xb46364536352b342425153214321b490425063b952b6b265b06596b4b5936053b243b043b342b032b490))).map Grid.toRows)
private def box27773_15_gram99_run32 : Option (Grid 12) := box27773_15_gram99_run32Rows.map Grid.ofRows
private theorem box27773_15_gram99_run32_eq : (box27773_15_gram99_run0.bind (run row27773Orientation.signs 21 0xb46364536352b342425153214321b490425063b952b6b265b06596b4b5936053b243b043b342b032b490)) = box27773_15_gram99_run32 := by decide +kernel

private theorem box27773_15_gram99_run : box27773_15_gram98_left.bind (run row27773Orientation.signs 53 0xb46364536352b342425153214321b490425063b952b6b265b06596b4b5936053b243b043b342b032b49063b964a5b065b593b243b342b032b490b296b062b342b0324321b4a0a4909650a4509640a065b264a0839253635260526042b03280324251a621a32152103210) = box27773_15_gram99_run32 :=
  run_from_eq row27773Orientation.signs 32 21 0xb46364536352b342425153214321b490425063b952b6b265b06596b4b5936053b243b043b342b032b49063b964a5b065b593b243b342b032b490b296b062b342b0324321b4a0a4909650a4509640a065b264a0839253635260526042b03280324251a621a32152103210 box27773_15_gram99_run0_eq (box27773_15_gram99_run32_eq)

def box27773_15_gram99 : Tree 12 := .close 53 0xb46364536352b342425153214321b490425063b952b6b265b06596b4b5936053b243b043b342b032b49063b964a5b065b593b243b342b032b490b296b062b342b0324321b4a0a4909650a4509640a065b264a0839253635260526042b03280324251a621a32152103210
private theorem box27773_15_gram99_checked : box27773_15_gram99.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box27773_15_gram99_run (by decide +kernel)

private def box27773_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram98_right.bind (run row27773Orientation.signs 32 0x32a8a3b6a675b365a265b5935263a382b3427632b49063b9b5a6b296b376b7a57594b5939753b243b342a732b0a1a781a281a6217621a32163214321b4a09650a4509640a265a065a0839253b1626352615260526042753281327132b0328032a281827142518231a621a321732152103210))).map Grid.toRows)
private def box27773_15_gram100_run0 : Option (Grid 12) := box27773_15_gram100_run0Rows.map Grid.ofRows
private theorem box27773_15_gram100_run0_eq : (box27773_15_gram98_right.bind (run row27773Orientation.signs 32 0x32a8a3b6a675b365a265b5935263a382b3427632b49063b9b5a6b296b376b7a57594b5939753b243b342a732b0a1a781a281a6217621a32163214321b4a09650a4509640a265a065a0839253b1626352615260526042753281327132b0328032a281827142518231a621a321732152103210)) = box27773_15_gram100_run0 := by decide +kernel

private def box27773_15_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram100_run0.bind (run row27773Orientation.signs 25 0x32a8a3b6a675b365a265b5935263a382b3427632b49063b9b5a6b296b376b7a57594b5939753b243b342a732b0a1a781a281))).map Grid.toRows)
private def box27773_15_gram100_run32 : Option (Grid 12) := box27773_15_gram100_run32Rows.map Grid.ofRows
private theorem box27773_15_gram100_run32_eq : (box27773_15_gram100_run0.bind (run row27773Orientation.signs 25 0x32a8a3b6a675b365a265b5935263a382b3427632b49063b9b5a6b296b376b7a57594b5939753b243b342a732b0a1a781a281)) = box27773_15_gram100_run32 := by decide +kernel

private theorem box27773_15_gram100_run : box27773_15_gram98_right.bind (run row27773Orientation.signs 57 0x32a8a3b6a675b365a265b5935263a382b3427632b49063b9b5a6b296b376b7a57594b5939753b243b342a732b0a1a781a281a6217621a32163214321b4a09650a4509640a265a065a0839253b1626352615260526042753281327132b0328032a281827142518231a621a321732152103210) = box27773_15_gram100_run32 :=
  run_from_eq row27773Orientation.signs 32 25 0x32a8a3b6a675b365a265b5935263a382b3427632b49063b9b5a6b296b376b7a57594b5939753b243b342a732b0a1a781a281a6217621a32163214321b4a09650a4509640a265a065a0839253b1626352615260526042753281327132b0328032a281827142518231a621a321732152103210 box27773_15_gram100_run0_eq (box27773_15_gram100_run32_eq)

def box27773_15_gram100 : Tree 12 := .close 57 0x32a8a3b6a675b365a265b5935263a382b3427632b49063b9b5a6b296b376b7a57594b5939753b243b342a732b0a1a781a281a6217621a32163214321b4a09650a4509640a265a065a0839253b1626352615260526042753281327132b0328032a281827142518231a621a321732152103210
private theorem box27773_15_gram100_checked : box27773_15_gram100.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box27773_15_gram100_run (by decide +kernel)

def box27773_15_gram98 : Tree 12 := .split 12 0x95409053954090539540a265905361524051a62153105210 1 2 (85336680252424) box27773_15_gram99 box27773_15_gram100
private theorem box27773_15_gram98_checked : box27773_15_gram98.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box27773_15_gram98_run box27773_15_gram98_left_eq box27773_15_gram98_right_eq box27773_15_gram99_checked box27773_15_gram100_checked

private def box27773_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram97_right.bind (run row27773Orientation.signs 32 0x96409540a0549053b072439096509540b7a5a495759471947094b593975390539540a0659053a732a621a421a3219540a265b79497549053615260526042753242514051a621954053105210))).map Grid.toRows)
private def box27773_15_gram101_run0 : Option (Grid 12) := box27773_15_gram101_run0Rows.map Grid.ofRows
private theorem box27773_15_gram101_run0_eq : (box27773_15_gram97_right.bind (run row27773Orientation.signs 32 0x96409540a0549053b072439096509540b7a5a495759471947094b593975390539540a0659053a732a621a421a3219540a265b79497549053615260526042753242514051a621954053105210)) = box27773_15_gram101_run0 := by decide +kernel

private def box27773_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram101_run0.bind (run row27773Orientation.signs 6 0x96409540a0549053b0724390))).map Grid.toRows)
private def box27773_15_gram101_run32 : Option (Grid 12) := box27773_15_gram101_run32Rows.map Grid.ofRows
private theorem box27773_15_gram101_run32_eq : (box27773_15_gram101_run0.bind (run row27773Orientation.signs 6 0x96409540a0549053b0724390)) = box27773_15_gram101_run32 := by decide +kernel

private theorem box27773_15_gram101_run : box27773_15_gram97_right.bind (run row27773Orientation.signs 38 0x96409540a0549053b072439096509540b7a5a495759471947094b593975390539540a0659053a732a621a421a3219540a265b79497549053615260526042753242514051a621954053105210) = box27773_15_gram101_run32 :=
  run_from_eq row27773Orientation.signs 32 6 0x96409540a0549053b072439096509540b7a5a495759471947094b593975390539540a0659053a732a621a421a3219540a265b79497549053615260526042753242514051a621954053105210 box27773_15_gram101_run0_eq (box27773_15_gram101_run32_eq)

private def box27773_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram101_run32 0 0 1 2 (85336680252424) false).map Grid.toRows)
private def box27773_15_gram101_left : Option (Grid 12) := box27773_15_gram101_leftRows.map Grid.ofRows
private theorem box27773_15_gram101_left_eq : splitChild? row27773Orientation.signs box27773_15_gram101_run32 0 0 1 2 (85336680252424) false = box27773_15_gram101_left := by decide +kernel

private def box27773_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram101_run32 0 0 1 2 (85336680252424) true).map Grid.toRows)
private def box27773_15_gram101_right : Option (Grid 12) := box27773_15_gram101_rightRows.map Grid.ofRows
private theorem box27773_15_gram101_right_eq : splitChild? row27773Orientation.signs box27773_15_gram101_run32 0 0 1 2 (85336680252424) true = box27773_15_gram101_right := by decide +kernel

private def box27773_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram101_left.bind (run row27773Orientation.signs 32 0x50b6b576b7a5a765b0657594b593b09397536053b043b562b362b0427632b49063b9b296b376b7a5b0657594b5939753b243a7327632a32163214321b4a0964063b9b376b7a564a5a265a065b79475949754b593a08397539253635261526052b3427532b03280324251a721a6217621a421a3217321632143216021b4a052103210))).map Grid.toRows)
private def box27773_15_gram102_run0 : Option (Grid 12) := box27773_15_gram102_run0Rows.map Grid.ofRows
private theorem box27773_15_gram102_run0_eq : (box27773_15_gram101_left.bind (run row27773Orientation.signs 32 0x50b6b576b7a5a765b0657594b593b09397536053b043b562b362b0427632b49063b9b296b376b7a5b0657594b5939753b243a7327632a32163214321b4a0964063b9b376b7a564a5a265a065b79475949754b593a08397539253635261526052b3427532b03280324251a721a6217621a421a3217321632143216021b4a052103210)) = box27773_15_gram102_run0 := by decide +kernel

private def box27773_15_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram102_run0.bind (run row27773Orientation.signs 32 0x50b6b576b7a5a765b0657594b593b09397536053b043b562b362b0427632b49063b9b296b376b7a5b0657594b5939753b243a7327632a32163214321b4a0964063b9))).map Grid.toRows)
private def box27773_15_gram102_run32 : Option (Grid 12) := box27773_15_gram102_run32Rows.map Grid.ofRows
private theorem box27773_15_gram102_run32_eq : (box27773_15_gram102_run0.bind (run row27773Orientation.signs 32 0x50b6b576b7a5a765b0657594b593b09397536053b043b562b362b0427632b49063b9b296b376b7a5b0657594b5939753b243a7327632a32163214321b4a0964063b9)) = box27773_15_gram102_run32 := by decide +kernel

private def box27773_15_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram102_run32.bind (run row27773Orientation.signs 1 0x50b6))).map Grid.toRows)
private def box27773_15_gram102_run64 : Option (Grid 12) := box27773_15_gram102_run64Rows.map Grid.ofRows
private theorem box27773_15_gram102_run64_eq : (box27773_15_gram102_run32.bind (run row27773Orientation.signs 1 0x50b6)) = box27773_15_gram102_run64 := by decide +kernel

private theorem box27773_15_gram102_run : box27773_15_gram101_left.bind (run row27773Orientation.signs 65 0x50b6b576b7a5a765b0657594b593b09397536053b043b562b362b0427632b49063b9b296b376b7a5b0657594b5939753b243a7327632a32163214321b4a0964063b9b376b7a564a5a265a065b79475949754b593a08397539253635261526052b3427532b03280324251a721a6217621a421a3217321632143216021b4a052103210) = box27773_15_gram102_run64 :=
  run_from_eq row27773Orientation.signs 32 33 0x50b6b576b7a5a765b0657594b593b09397536053b043b562b362b0427632b49063b9b296b376b7a5b0657594b5939753b243a7327632a32163214321b4a0964063b9b376b7a564a5a265a065b79475949754b593a08397539253635261526052b3427532b03280324251a721a6217621a421a3217321632143216021b4a052103210 box27773_15_gram102_run0_eq (run_from_eq row27773Orientation.signs 32 1 0x50b6b576b7a5a765b0657594b593b09397536053b043b562b362b0427632b49063b9b296b376b7a5b0657594b5939753b243a7327632a32163214321b4a0964063b9 box27773_15_gram102_run32_eq (box27773_15_gram102_run64_eq))

def box27773_15_gram102 : Tree 12 := .close 65 0x50b6b576b7a5a765b0657594b593b09397536053b043b562b362b0427632b49063b9b296b376b7a5b0657594b5939753b243a7327632a32163214321b4a0964063b9b376b7a564a5a265a065b79475949754b593a08397539253635261526052b3427532b03280324251a721a6217621a421a3217321632143216021b4a052103210
private theorem box27773_15_gram102_checked : box27773_15_gram102.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram101_left = true :=
  Tree.checkToFrom_close_eq box27773_15_gram102_run (by decide +kernel)

private def box27773_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram101_right.bind (run row27773Orientation.signs 23 0x52b6b593b293b243b3424321b4a0a098a9759875a47597549253a73285327532b03280324251a321732152103210))).map Grid.toRows)
private def box27773_15_gram103_run0 : Option (Grid 12) := box27773_15_gram103_run0Rows.map Grid.ofRows
private theorem box27773_15_gram103_run0_eq : (box27773_15_gram101_right.bind (run row27773Orientation.signs 23 0x52b6b593b293b243b3424321b4a0a098a9759875a47597549253a73285327532b03280324251a321732152103210)) = box27773_15_gram103_run0 := by decide +kernel

private theorem box27773_15_gram103_run : box27773_15_gram101_right.bind (run row27773Orientation.signs 23 0x52b6b593b293b243b3424321b4a0a098a9759875a47597549253a73285327532b03280324251a321732152103210) = box27773_15_gram103_run0 :=
  box27773_15_gram103_run0_eq

def box27773_15_gram103 : Tree 12 := .close 23 0x52b6b593b293b243b3424321b4a0a098a9759875a47597549253a73285327532b03280324251a321732152103210
private theorem box27773_15_gram103_checked : box27773_15_gram103.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram101_right = true :=
  Tree.checkToFrom_close_eq box27773_15_gram103_run (by decide +kernel)

def box27773_15_gram101 : Tree 12 := .split 38 0x96409540a0549053b072439096509540b7a5a495759471947094b593975390539540a0659053a732a621a421a3219540a265b79497549053615260526042753242514051a621954053105210 1 2 (85336680252424) box27773_15_gram102 box27773_15_gram103
private theorem box27773_15_gram101_checked : box27773_15_gram101.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box27773_15_gram101_run box27773_15_gram101_left_eq box27773_15_gram101_right_eq box27773_15_gram102_checked box27773_15_gram103_checked

def box27773_15_gram97 : Tree 12 := .split 8 0xa2656152a28182718231732152103210 0 5 (132722931492699) box27773_15_gram98 box27773_15_gram101
private theorem box27773_15_gram97_checked : box27773_15_gram97.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box27773_15_gram97_run box27773_15_gram97_left_eq box27773_15_gram97_right_eq box27773_15_gram98_checked box27773_15_gram101_checked

def box27773_15_gram87 : Tree 12 := .split 4 0xa295923191505210 1 2 (77413779066878) box27773_15_gram88 box27773_15_gram97
private theorem box27773_15_gram87_checked : box27773_15_gram87.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box27773_15_gram87_run box27773_15_gram87_left_eq box27773_15_gram87_right_eq box27773_15_gram88_checked box27773_15_gram97_checked

private def box27773_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram86_right.bind (run row27773Orientation.signs 32 0x9410409550944093905391439051534143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094904340314390431090434031439090434390431090534051435095405310))).map Grid.toRows)
private def box27773_15_gram104_run0 : Option (Grid 12) := box27773_15_gram104_run0Rows.map Grid.ofRows
private theorem box27773_15_gram104_run0_eq : (box27773_15_gram86_right.bind (run row27773Orientation.signs 32 0x9410409550944093905391439051534143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094904340314390431090434031439090434390431090534051435095405310)) = box27773_15_gram104_run0 := by decide +kernel

private def box27773_15_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram104_run0.bind (run row27773Orientation.signs 20 0x94104095509440939053914390515341439095405310431050949053534140314390954053104310))).map Grid.toRows)
private def box27773_15_gram104_run32 : Option (Grid 12) := box27773_15_gram104_run32Rows.map Grid.ofRows
private theorem box27773_15_gram104_run32_eq : (box27773_15_gram104_run0.bind (run row27773Orientation.signs 20 0x94104095509440939053914390515341439095405310431050949053534140314390954053104310)) = box27773_15_gram104_run32 := by decide +kernel

private theorem box27773_15_gram104_run : box27773_15_gram86_right.bind (run row27773Orientation.signs 52 0x9410409550944093905391439051534143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094904340314390431090434031439090434390431090534051435095405310) = box27773_15_gram104_run32 :=
  run_from_eq row27773Orientation.signs 32 20 0x9410409550944093905391439051534143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094904340314390431090434031439090434390431090534051435095405310 box27773_15_gram104_run0_eq (box27773_15_gram104_run32_eq)

def box27773_15_gram104 : Tree 12 := .close 52 0x9410409550944093905391439051534143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094904340314390431090434031439090434390431090534051435095405310
private theorem box27773_15_gram104_checked : box27773_15_gram104.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram86_right = true :=
  Tree.checkToFrom_close_eq box27773_15_gram104_run (by decide +kernel)

def box27773_15_gram86 : Tree 12 := .split 2 0x63203210 0 5 (143719492372233) box27773_15_gram87 box27773_15_gram104
theorem box27773_15_gram86_checked : box27773_15_gram86.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box27773_15_gram86_run box27773_15_gram86_left_eq box27773_15_gram86_right_eq box27773_15_gram87_checked box27773_15_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
