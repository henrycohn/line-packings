module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

/-! # Gram checks for row 26365 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_15_gram78_run : box26365_15_gram77_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram77_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram77_left

private def box26365_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram77_left 0 0 2 4 (-113552515855432) false).map Grid.toRows)
private def box26365_15_gram78_left : Option (Grid 12) := box26365_15_gram78_leftRows.map Grid.ofRows
private theorem box26365_15_gram78_left_eq : splitChild? row26365Orientation.signs box26365_15_gram77_left 0 0 2 4 (-113552515855432) false = box26365_15_gram78_left := by decide +kernel

private def box26365_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram77_left 0 0 2 4 (-113552515855432) true).map Grid.toRows)
private def box26365_15_gram78_right : Option (Grid 12) := box26365_15_gram78_rightRows.map Grid.ofRows
private theorem box26365_15_gram78_right_eq : splitChild? row26365Orientation.signs box26365_15_gram77_left 0 0 2 4 (-113552515855432) true = box26365_15_gram78_right := by decide +kernel

private def box26365_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram78_left.bind (run row26365Orientation.signs 7 0x70427492a9629642843232402140))).map Grid.toRows)
private def box26365_15_gram79_run0 : Option (Grid 12) := box26365_15_gram79_run0Rows.map Grid.ofRows
private theorem box26365_15_gram79_run0_eq : (box26365_15_gram78_left.bind (run row26365Orientation.signs 7 0x70427492a9629642843232402140)) = box26365_15_gram79_run0 := by decide +kernel

private theorem box26365_15_gram79_run : box26365_15_gram78_left.bind (run row26365Orientation.signs 7 0x70427492a9629642843232402140) = box26365_15_gram79_run0 :=
  box26365_15_gram79_run0_eq

private def box26365_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram79_run0 0 0 2 9 (-159123783547486) false).map Grid.toRows)
private def box26365_15_gram79_left : Option (Grid 12) := box26365_15_gram79_leftRows.map Grid.ofRows
private theorem box26365_15_gram79_left_eq : splitChild? row26365Orientation.signs box26365_15_gram79_run0 0 0 2 9 (-159123783547486) false = box26365_15_gram79_left := by decide +kernel

private def box26365_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram79_run0 0 0 2 9 (-159123783547486) true).map Grid.toRows)
private def box26365_15_gram79_right : Option (Grid 12) := box26365_15_gram79_rightRows.map Grid.ofRows
private theorem box26365_15_gram79_right_eq : splitChild? row26365Orientation.signs box26365_15_gram79_run0 0 0 2 9 (-159123783547486) true = box26365_15_gram79_right := by decide +kernel

private def box26365_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram79_left.bind (run row26365Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26365_15_gram80_run0 : Option (Grid 12) := box26365_15_gram80_run0Rows.map Grid.ofRows
private theorem box26365_15_gram80_run0_eq : (box26365_15_gram79_left.bind (run row26365Orientation.signs 1 0x9072)) = box26365_15_gram80_run0 := by decide +kernel

private theorem box26365_15_gram80_run : box26365_15_gram79_left.bind (run row26365Orientation.signs 1 0x9072) = box26365_15_gram80_run0 :=
  box26365_15_gram80_run0_eq

private def box26365_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram80_run0 0 0 2 4 (-117208994901896) false).map Grid.toRows)
private def box26365_15_gram80_left : Option (Grid 12) := box26365_15_gram80_leftRows.map Grid.ofRows
private theorem box26365_15_gram80_left_eq : splitChild? row26365Orientation.signs box26365_15_gram80_run0 0 0 2 4 (-117208994901896) false = box26365_15_gram80_left := by decide +kernel

private def box26365_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram80_run0 0 0 2 4 (-117208994901896) true).map Grid.toRows)
private def box26365_15_gram80_right : Option (Grid 12) := box26365_15_gram80_rightRows.map Grid.ofRows
private theorem box26365_15_gram80_right_eq : splitChild? row26365Orientation.signs box26365_15_gram80_run0 0 0 2 4 (-117208994901896) true = box26365_15_gram80_right := by decide +kernel

private def box26365_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram80_left.bind (run row26365Orientation.signs 22 0xa2615321a18661945293a8215321a1656593529371427042914074926392a742964290428432913232402140))).map Grid.toRows)
private def box26365_15_gram81_run0 : Option (Grid 12) := box26365_15_gram81_run0Rows.map Grid.ofRows
private theorem box26365_15_gram81_run0_eq : (box26365_15_gram80_left.bind (run row26365Orientation.signs 22 0xa2615321a18661945293a8215321a1656593529371427042914074926392a742964290428432913232402140)) = box26365_15_gram81_run0 := by decide +kernel

private theorem box26365_15_gram81_run : box26365_15_gram80_left.bind (run row26365Orientation.signs 22 0xa2615321a18661945293a8215321a1656593529371427042914074926392a742964290428432913232402140) = box26365_15_gram81_run0 :=
  box26365_15_gram81_run0_eq

private def box26365_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram81_run0 0 0 2 9 (-161933509886483) false).map Grid.toRows)
private def box26365_15_gram81_left : Option (Grid 12) := box26365_15_gram81_leftRows.map Grid.ofRows
private theorem box26365_15_gram81_left_eq : splitChild? row26365Orientation.signs box26365_15_gram81_run0 0 0 2 9 (-161933509886483) false = box26365_15_gram81_left := by decide +kernel

private def box26365_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram81_run0 0 0 2 9 (-161933509886483) true).map Grid.toRows)
private def box26365_15_gram81_right : Option (Grid 12) := box26365_15_gram81_rightRows.map Grid.ofRows
private theorem box26365_15_gram81_right_eq : splitChild? row26365Orientation.signs box26365_15_gram81_run0 0 0 2 9 (-161933509886483) true = box26365_15_gram81_right := by decide +kernel

private def box26365_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram81_left.bind (run row26365Orientation.signs 32 0xb681b67171b8b176b1a5a165b582b182b5328532b13265a1b681b32185ba82b7b387b287b1a6a186b1a5a16561747142b53265a18761a821714082b7a297b28771946194876473645293b69276927492639291629642))).map Grid.toRows)
private def box26365_15_gram82_run0 : Option (Grid 12) := box26365_15_gram82_run0Rows.map Grid.ofRows
private theorem box26365_15_gram82_run0_eq : (box26365_15_gram81_left.bind (run row26365Orientation.signs 32 0xb681b67171b8b176b1a5a165b582b182b5328532b13265a1b681b32185ba82b7b387b287b1a6a186b1a5a16561747142b53265a18761a821714082b7a297b28771946194876473645293b69276927492639291629642)) = box26365_15_gram82_run0 := by decide +kernel

private def box26365_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram82_run0.bind (run row26365Orientation.signs 11 0xb681b67171b8b176b1a5a165b582b182b5328532b132))).map Grid.toRows)
private def box26365_15_gram82_run32 : Option (Grid 12) := box26365_15_gram82_run32Rows.map Grid.ofRows
private theorem box26365_15_gram82_run32_eq : (box26365_15_gram82_run0.bind (run row26365Orientation.signs 11 0xb681b67171b8b176b1a5a165b582b182b5328532b132)) = box26365_15_gram82_run32 := by decide +kernel

private theorem box26365_15_gram82_run : box26365_15_gram81_left.bind (run row26365Orientation.signs 43 0xb681b67171b8b176b1a5a165b582b182b5328532b13265a1b681b32185ba82b7b387b287b1a6a186b1a5a16561747142b53265a18761a821714082b7a297b28771946194876473645293b69276927492639291629642) = box26365_15_gram82_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0xb681b67171b8b176b1a5a165b582b182b5328532b13265a1b681b32185ba82b7b387b287b1a6a186b1a5a16561747142b53265a18761a821714082b7a297b28771946194876473645293b69276927492639291629642 box26365_15_gram82_run0_eq (box26365_15_gram82_run32_eq)

def box26365_15_gram82 : Tree 12 := .close 43 0xb681b67171b8b176b1a5a165b582b182b5328532b13265a1b681b32185ba82b7b387b287b1a6a186b1a5a16561747142b53265a18761a821714082b7a297b28771946194876473645293b69276927492639291629642
private theorem box26365_15_gram82_checked : box26365_15_gram82.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram82_run (by decide +kernel)

private def box26365_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram81_right.bind (run row26365Orientation.signs 32 0xb472b462b681b281b671b27171b8b1a6b1a5a165b483b582b532853265a1b681b321532185ba82b7b387b287b1a6a186b1a5a165617473645293b6927142b53265a18761a8215321714082b7a297b287a186a165719461948764936452937692749263929162964265a1))).map Grid.toRows)
private def box26365_15_gram83_run0 : Option (Grid 12) := box26365_15_gram83_run0Rows.map Grid.ofRows
private theorem box26365_15_gram83_run0_eq : (box26365_15_gram81_right.bind (run row26365Orientation.signs 32 0xb472b462b681b281b671b27171b8b1a6b1a5a165b483b582b532853265a1b681b321532185ba82b7b387b287b1a6a186b1a5a165617473645293b6927142b53265a18761a8215321714082b7a297b287a186a165719461948764936452937692749263929162964265a1)) = box26365_15_gram83_run0 := by decide +kernel

private def box26365_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram83_run0.bind (run row26365Orientation.signs 21 0xb472b462b681b281b671b27171b8b1a6b1a5a165b483b582b532853265a1b681b321532185ba82b7b387))).map Grid.toRows)
private def box26365_15_gram83_run32 : Option (Grid 12) := box26365_15_gram83_run32Rows.map Grid.ofRows
private theorem box26365_15_gram83_run32_eq : (box26365_15_gram83_run0.bind (run row26365Orientation.signs 21 0xb472b462b681b281b671b27171b8b1a6b1a5a165b483b582b532853265a1b681b321532185ba82b7b387)) = box26365_15_gram83_run32 := by decide +kernel

private theorem box26365_15_gram83_run : box26365_15_gram81_right.bind (run row26365Orientation.signs 53 0xb472b462b681b281b671b27171b8b1a6b1a5a165b483b582b532853265a1b681b321532185ba82b7b387b287b1a6a186b1a5a165617473645293b6927142b53265a18761a8215321714082b7a297b287a186a165719461948764936452937692749263929162964265a1) = box26365_15_gram83_run32 :=
  run_from_eq row26365Orientation.signs 32 21 0xb472b462b681b281b671b27171b8b1a6b1a5a165b483b582b532853265a1b681b321532185ba82b7b387b287b1a6a186b1a5a165617473645293b6927142b53265a18761a8215321714082b7a297b287a186a165719461948764936452937692749263929162964265a1 box26365_15_gram83_run0_eq (box26365_15_gram83_run32_eq)

def box26365_15_gram83 : Tree 12 := .close 53 0xb472b462b681b281b671b27171b8b1a6b1a5a165b483b582b532853265a1b681b321532185ba82b7b387b287b1a6a186b1a5a165617473645293b6927142b53265a18761a8215321714082b7a297b287a186a165719461948764936452937692749263929162964265a1
private theorem box26365_15_gram83_checked : box26365_15_gram83.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram83_run (by decide +kernel)

def box26365_15_gram81 : Tree 12 := .split 22 0xa2615321a18661945293a8215321a1656593529371427042914074926392a742964290428432913232402140 2 9 (-161933509886483) box26365_15_gram82 box26365_15_gram83
private theorem box26365_15_gram81_checked : box26365_15_gram81.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram81_run box26365_15_gram81_left_eq box26365_15_gram81_right_eq box26365_15_gram82_checked box26365_15_gram83_checked

private def box26365_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram80_right.bind (run row26365Orientation.signs 2 0x90426042))).map Grid.toRows)
private def box26365_15_gram84_run0 : Option (Grid 12) := box26365_15_gram84_run0Rows.map Grid.ofRows
private theorem box26365_15_gram84_run0_eq : (box26365_15_gram80_right.bind (run row26365Orientation.signs 2 0x90426042)) = box26365_15_gram84_run0 := by decide +kernel

private theorem box26365_15_gram84_run : box26365_15_gram80_right.bind (run row26365Orientation.signs 2 0x90426042) = box26365_15_gram84_run0 :=
  box26365_15_gram84_run0_eq

private def box26365_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram84_run0 0 0 2 9 (-161933509886483) false).map Grid.toRows)
private def box26365_15_gram84_left : Option (Grid 12) := box26365_15_gram84_leftRows.map Grid.ofRows
private theorem box26365_15_gram84_left_eq : splitChild? row26365Orientation.signs box26365_15_gram84_run0 0 0 2 9 (-161933509886483) false = box26365_15_gram84_left := by decide +kernel

private def box26365_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram84_run0 0 0 2 9 (-161933509886483) true).map Grid.toRows)
private def box26365_15_gram84_right : Option (Grid 12) := box26365_15_gram84_rightRows.map Grid.ofRows
private theorem box26365_15_gram84_right_eq : splitChild? row26365Orientation.signs box26365_15_gram84_run0 0 0 2 9 (-161933509886483) true = box26365_15_gram84_right := by decide +kernel

private def box26365_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram84_left.bind (run row26365Orientation.signs 24 0x61a5659353212160934063406140a186619460949042a82191409130a297a1656394a764529376927492907291629642))).map Grid.toRows)
private def box26365_15_gram85_run0 : Option (Grid 12) := box26365_15_gram85_run0Rows.map Grid.ofRows
private theorem box26365_15_gram85_run0_eq : (box26365_15_gram84_left.bind (run row26365Orientation.signs 24 0x61a5659353212160934063406140a186619460949042a82191409130a297a1656394a764529376927492907291629642)) = box26365_15_gram85_run0 := by decide +kernel

private theorem box26365_15_gram85_run : box26365_15_gram84_left.bind (run row26365Orientation.signs 24 0x61a5659353212160934063406140a186619460949042a82191409130a297a1656394a764529376927492907291629642) = box26365_15_gram85_run0 :=
  box26365_15_gram85_run0_eq

def box26365_15_gram85 : Tree 12 := .close 24 0x61a5659353212160934063406140a186619460949042a82191409130a297a1656394a764529376927492907291629642
private theorem box26365_15_gram85_checked : box26365_15_gram85.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram85_run (by decide +kernel)

private def box26365_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram84_right.bind (run row26365Orientation.signs 32 0x832132402140321021b882b781b7b29771b6b1a5a165b681b9618761b56171b6b186b1a565a1b681b671b521b1a6b681b1a5a165b53265a15321b1a6a1655293b38282b7b28765a18761a1866174a82153217140a16571947142704291409130a297876465935293b69276927492639290729642))).map Grid.toRows)
private def box26365_15_gram86_run0 : Option (Grid 12) := box26365_15_gram86_run0Rows.map Grid.ofRows
private theorem box26365_15_gram86_run0_eq : (box26365_15_gram84_right.bind (run row26365Orientation.signs 32 0x832132402140321021b882b781b7b29771b6b1a5a165b681b9618761b56171b6b186b1a565a1b681b671b521b1a6b681b1a5a165b53265a15321b1a6a1655293b38282b7b28765a18761a1866174a82153217140a16571947142704291409130a297876465935293b69276927492639290729642)) = box26365_15_gram86_run0 := by decide +kernel

private def box26365_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram86_run0.bind (run row26365Orientation.signs 26 0x832132402140321021b882b781b7b29771b6b1a5a165b681b9618761b56171b6b186b1a565a1b681b671b521b1a6b681b1a5a165))).map Grid.toRows)
private def box26365_15_gram86_run32 : Option (Grid 12) := box26365_15_gram86_run32Rows.map Grid.ofRows
private theorem box26365_15_gram86_run32_eq : (box26365_15_gram86_run0.bind (run row26365Orientation.signs 26 0x832132402140321021b882b781b7b29771b6b1a5a165b681b9618761b56171b6b186b1a565a1b681b671b521b1a6b681b1a5a165)) = box26365_15_gram86_run32 := by decide +kernel

private theorem box26365_15_gram86_run : box26365_15_gram84_right.bind (run row26365Orientation.signs 58 0x832132402140321021b882b781b7b29771b6b1a5a165b681b9618761b56171b6b186b1a565a1b681b671b521b1a6b681b1a5a165b53265a15321b1a6a1655293b38282b7b28765a18761a1866174a82153217140a16571947142704291409130a297876465935293b69276927492639290729642) = box26365_15_gram86_run32 :=
  run_from_eq row26365Orientation.signs 32 26 0x832132402140321021b882b781b7b29771b6b1a5a165b681b9618761b56171b6b186b1a565a1b681b671b521b1a6b681b1a5a165b53265a15321b1a6a1655293b38282b7b28765a18761a1866174a82153217140a16571947142704291409130a297876465935293b69276927492639290729642 box26365_15_gram86_run0_eq (box26365_15_gram86_run32_eq)

def box26365_15_gram86 : Tree 12 := .close 58 0x832132402140321021b882b781b7b29771b6b1a5a165b681b9618761b56171b6b186b1a565a1b681b671b521b1a6b681b1a5a165b53265a15321b1a6a1655293b38282b7b28765a18761a1866174a82153217140a16571947142704291409130a297876465935293b69276927492639290729642
private theorem box26365_15_gram86_checked : box26365_15_gram86.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram86_run (by decide +kernel)

def box26365_15_gram84 : Tree 12 := .split 2 0x90426042 2 9 (-161933509886483) box26365_15_gram85 box26365_15_gram86
private theorem box26365_15_gram84_checked : box26365_15_gram84.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram84_run box26365_15_gram84_left_eq box26365_15_gram84_right_eq box26365_15_gram85_checked box26365_15_gram86_checked

def box26365_15_gram80 : Tree 12 := .split 1 0x9072 2 4 (-117208994901896) box26365_15_gram81 box26365_15_gram84
private theorem box26365_15_gram80_checked : box26365_15_gram80.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram79_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram80_run box26365_15_gram80_left_eq box26365_15_gram80_right_eq box26365_15_gram81_checked box26365_15_gram84_checked

private def box26365_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram79_right.bind (run row26365Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26365_15_gram87_run0 : Option (Grid 12) := box26365_15_gram87_run0Rows.map Grid.ofRows
private theorem box26365_15_gram87_run0_eq : (box26365_15_gram79_right.bind (run row26365Orientation.signs 1 0x9072)) = box26365_15_gram87_run0 := by decide +kernel

private theorem box26365_15_gram87_run : box26365_15_gram79_right.bind (run row26365Orientation.signs 1 0x9072) = box26365_15_gram87_run0 :=
  box26365_15_gram87_run0_eq

private def box26365_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram87_run0 0 0 2 4 (-117208994901896) false).map Grid.toRows)
private def box26365_15_gram87_left : Option (Grid 12) := box26365_15_gram87_leftRows.map Grid.ofRows
private theorem box26365_15_gram87_left_eq : splitChild? row26365Orientation.signs box26365_15_gram87_run0 0 0 2 4 (-117208994901896) false = box26365_15_gram87_left := by decide +kernel

private def box26365_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram87_run0 0 0 2 4 (-117208994901896) true).map Grid.toRows)
private def box26365_15_gram87_right : Option (Grid 12) := box26365_15_gram87_rightRows.map Grid.ofRows
private theorem box26365_15_gram87_right_eq : splitChild? row26365Orientation.signs box26365_15_gram87_run0 0 0 2 4 (-117208994901896) true = box26365_15_gram87_right := by decide +kernel

private def box26365_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram87_left.bind (run row26365Orientation.signs 16 0x53215293a821704253219140a297a16552937492714290428432913232402140))).map Grid.toRows)
private def box26365_15_gram88_run0 : Option (Grid 12) := box26365_15_gram88_run0Rows.map Grid.ofRows
private theorem box26365_15_gram88_run0_eq : (box26365_15_gram87_left.bind (run row26365Orientation.signs 16 0x53215293a821704253219140a297a16552937492714290428432913232402140)) = box26365_15_gram88_run0 := by decide +kernel

private theorem box26365_15_gram88_run : box26365_15_gram87_left.bind (run row26365Orientation.signs 16 0x53215293a821704253219140a297a16552937492714290428432913232402140) = box26365_15_gram88_run0 :=
  box26365_15_gram88_run0_eq

private def box26365_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram88_run0 0 0 2 9 (-156314057208489) false).map Grid.toRows)
private def box26365_15_gram88_left : Option (Grid 12) := box26365_15_gram88_leftRows.map Grid.ofRows
private theorem box26365_15_gram88_left_eq : splitChild? row26365Orientation.signs box26365_15_gram88_run0 0 0 2 9 (-156314057208489) false = box26365_15_gram88_left := by decide +kernel

private def box26365_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram88_run0 0 0 2 9 (-156314057208489) true).map Grid.toRows)
private def box26365_15_gram88_right : Option (Grid 12) := box26365_15_gram88_rightRows.map Grid.ofRows
private theorem box26365_15_gram88_right_eq : splitChild? row26365Orientation.signs box26365_15_gram88_run0 0 0 2 9 (-156314057208489) true = box26365_15_gram88_right := by decide +kernel

private def box26365_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram88_left.bind (run row26365Orientation.signs 32 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861a82185ba82b7b287b1a6b1a5a165b53265a1b6818761a821b3215321714082b7a297b287b1a6a186b1a5a16561745293a74271427042b53265a18761a26153217140b287a186a165719461948764936465935293b69276927492639291629642))).map Grid.toRows)
private def box26365_15_gram89_run0 : Option (Grid 12) := box26365_15_gram89_run0Rows.map Grid.ofRows
private theorem box26365_15_gram89_run0_eq : (box26365_15_gram88_left.bind (run row26365Orientation.signs 32 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861a82185ba82b7b287b1a6b1a5a165b53265a1b6818761a821b3215321714082b7a297b287b1a6a186b1a5a16561745293a74271427042b53265a18761a26153217140b287a186a165719461948764936465935293b69276927492639291629642)) = box26365_15_gram89_run0 := by decide +kernel

private def box26365_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram89_run0.bind (run row26365Orientation.signs 28 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861a82185ba82b7b287b1a6b1a5a165b53265a1b6818761a821b3215321714082b7))).map Grid.toRows)
private def box26365_15_gram89_run32 : Option (Grid 12) := box26365_15_gram89_run32Rows.map Grid.ofRows
private theorem box26365_15_gram89_run32_eq : (box26365_15_gram89_run0.bind (run row26365Orientation.signs 28 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861a82185ba82b7b287b1a6b1a5a165b53265a1b6818761a821b3215321714082b7)) = box26365_15_gram89_run32 := by decide +kernel

private theorem box26365_15_gram89_run : box26365_15_gram88_left.bind (run row26365Orientation.signs 60 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861a82185ba82b7b287b1a6b1a5a165b53265a1b6818761a821b3215321714082b7a297b287b1a6a186b1a5a16561745293a74271427042b53265a18761a26153217140b287a186a165719461948764936465935293b69276927492639291629642) = box26365_15_gram89_run32 :=
  run_from_eq row26365Orientation.signs 32 28 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861a82185ba82b7b287b1a6b1a5a165b53265a1b6818761a821b3215321714082b7a297b287b1a6a186b1a5a16561745293a74271427042b53265a18761a26153217140b287a186a165719461948764936465935293b69276927492639291629642 box26365_15_gram89_run0_eq (box26365_15_gram89_run32_eq)

def box26365_15_gram89 : Tree 12 := .close 60 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861a82185ba82b7b287b1a6b1a5a165b53265a1b6818761a821b3215321714082b7a297b287b1a6a186b1a5a16561745293a74271427042b53265a18761a26153217140b287a186a165719461948764936465935293b69276927492639291629642
private theorem box26365_15_gram89_checked : box26365_15_gram89.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram89_run (by decide +kernel)

private def box26365_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram88_right.bind (run row26365Orientation.signs 32 0xb281b2717140214071b882b781b77196b186b1a591a5a165619421947092b582a9629042b5328532b13265a1b681b67187619041b321532185ba82b7a297b387b287b1a67196b1a591a5a165a962b53265a18761a251a821a297b287a186a1656174736465935293a95371428761a251a3215321714082b7a386a186639471946194876493645293b6927692749263929642))).map Grid.toRows)
private def box26365_15_gram90_run0 : Option (Grid 12) := box26365_15_gram90_run0Rows.map Grid.ofRows
private theorem box26365_15_gram90_run0_eq : (box26365_15_gram88_right.bind (run row26365Orientation.signs 32 0xb281b2717140214071b882b781b77196b186b1a591a5a165619421947092b582a9629042b5328532b13265a1b681b67187619041b321532185ba82b7a297b387b287b1a67196b1a591a5a165a962b53265a18761a251a821a297b287a186a1656174736465935293a95371428761a251a3215321714082b7a386a186639471946194876493645293b6927692749263929642)) = box26365_15_gram90_run0 := by decide +kernel

private def box26365_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram90_run0.bind (run row26365Orientation.signs 32 0xb281b2717140214071b882b781b77196b186b1a591a5a165619421947092b582a9629042b5328532b13265a1b681b67187619041b321532185ba82b7a297b387b287b1a67196b1a591a5a165a962b53265a1))).map Grid.toRows)
private def box26365_15_gram90_run32 : Option (Grid 12) := box26365_15_gram90_run32Rows.map Grid.ofRows
private theorem box26365_15_gram90_run32_eq : (box26365_15_gram90_run0.bind (run row26365Orientation.signs 32 0xb281b2717140214071b882b781b77196b186b1a591a5a165619421947092b582a9629042b5328532b13265a1b681b67187619041b321532185ba82b7a297b387b287b1a67196b1a591a5a165a962b53265a1)) = box26365_15_gram90_run32 := by decide +kernel

private def box26365_15_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram90_run32.bind (run row26365Orientation.signs 9 0xb281b2717140214071b882b781b77196b186))).map Grid.toRows)
private def box26365_15_gram90_run64 : Option (Grid 12) := box26365_15_gram90_run64Rows.map Grid.ofRows
private theorem box26365_15_gram90_run64_eq : (box26365_15_gram90_run32.bind (run row26365Orientation.signs 9 0xb281b2717140214071b882b781b77196b186)) = box26365_15_gram90_run64 := by decide +kernel

private theorem box26365_15_gram90_run : box26365_15_gram88_right.bind (run row26365Orientation.signs 73 0xb281b2717140214071b882b781b77196b186b1a591a5a165619421947092b582a9629042b5328532b13265a1b681b67187619041b321532185ba82b7a297b387b287b1a67196b1a591a5a165a962b53265a18761a251a821a297b287a186a1656174736465935293a95371428761a251a3215321714082b7a386a186639471946194876493645293b6927692749263929642) = box26365_15_gram90_run64 :=
  run_from_eq row26365Orientation.signs 32 41 0xb281b2717140214071b882b781b77196b186b1a591a5a165619421947092b582a9629042b5328532b13265a1b681b67187619041b321532185ba82b7a297b387b287b1a67196b1a591a5a165a962b53265a18761a251a821a297b287a186a1656174736465935293a95371428761a251a3215321714082b7a386a186639471946194876493645293b6927692749263929642 box26365_15_gram90_run0_eq (run_from_eq row26365Orientation.signs 32 9 0xb281b2717140214071b882b781b77196b186b1a591a5a165619421947092b582a9629042b5328532b13265a1b681b67187619041b321532185ba82b7a297b387b287b1a67196b1a591a5a165a962b53265a1 box26365_15_gram90_run32_eq (box26365_15_gram90_run64_eq))

def box26365_15_gram90 : Tree 12 := .close 73 0xb281b2717140214071b882b781b77196b186b1a591a5a165619421947092b582a9629042b5328532b13265a1b681b67187619041b321532185ba82b7a297b387b287b1a67196b1a591a5a165a962b53265a18761a251a821a297b287a186a1656174736465935293a95371428761a251a3215321714082b7a386a186639471946194876493645293b6927692749263929642
private theorem box26365_15_gram90_checked : box26365_15_gram90.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram90_run (by decide +kernel)

def box26365_15_gram88 : Tree 12 := .split 16 0x53215293a821704253219140a297a16552937492714290428432913232402140 2 9 (-156314057208489) box26365_15_gram89 box26365_15_gram90
private theorem box26365_15_gram88_checked : box26365_15_gram88.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram88_run box26365_15_gram88_left_eq box26365_15_gram88_right_eq box26365_15_gram89_checked box26365_15_gram90_checked

private def box26365_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram87_right.bind (run row26365Orientation.signs 1 0x9042))).map Grid.toRows)
private def box26365_15_gram91_run0 : Option (Grid 12) := box26365_15_gram91_run0Rows.map Grid.ofRows
private theorem box26365_15_gram91_run0_eq : (box26365_15_gram87_right.bind (run row26365Orientation.signs 1 0x9042)) = box26365_15_gram91_run0 := by decide +kernel

private theorem box26365_15_gram91_run : box26365_15_gram87_right.bind (run row26365Orientation.signs 1 0x9042) = box26365_15_gram91_run0 :=
  box26365_15_gram91_run0_eq

private def box26365_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram91_run0 0 0 2 9 (-156314057208489) false).map Grid.toRows)
private def box26365_15_gram91_left : Option (Grid 12) := box26365_15_gram91_leftRows.map Grid.ofRows
private theorem box26365_15_gram91_left_eq : splitChild? row26365Orientation.signs box26365_15_gram91_run0 0 0 2 9 (-156314057208489) false = box26365_15_gram91_left := by decide +kernel

private def box26365_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram91_run0 0 0 2 9 (-156314057208489) true).map Grid.toRows)
private def box26365_15_gram91_right : Option (Grid 12) := box26365_15_gram91_rightRows.map Grid.ofRows
private theorem box26365_15_gram91_right_eq : splitChild? row26365Orientation.signs box26365_15_gram91_run0 0 0 2 9 (-156314057208489) true = box26365_15_gram91_right := by decide +kernel

private def box26365_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram91_left.bind (run row26365Orientation.signs 30 0x52935321a1655293b38282b7b28765a18761a261a1866174a82153217140a165719452937142704291409130a2978764659376927492639296429042))).map Grid.toRows)
private def box26365_15_gram92_run0 : Option (Grid 12) := box26365_15_gram92_run0Rows.map Grid.ofRows
private theorem box26365_15_gram92_run0_eq : (box26365_15_gram91_left.bind (run row26365Orientation.signs 30 0x52935321a1655293b38282b7b28765a18761a261a1866174a82153217140a165719452937142704291409130a2978764659376927492639296429042)) = box26365_15_gram92_run0 := by decide +kernel

private theorem box26365_15_gram92_run : box26365_15_gram91_left.bind (run row26365Orientation.signs 30 0x52935321a1655293b38282b7b28765a18761a261a1866174a82153217140a165719452937142704291409130a2978764659376927492639296429042) = box26365_15_gram92_run0 :=
  box26365_15_gram92_run0_eq

private def box26365_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram92_run0 0 0 2 4 (-115380755378664) false).map Grid.toRows)
private def box26365_15_gram92_left : Option (Grid 12) := box26365_15_gram92_leftRows.map Grid.ofRows
private theorem box26365_15_gram92_left_eq : splitChild? row26365Orientation.signs box26365_15_gram92_run0 0 0 2 4 (-115380755378664) false = box26365_15_gram92_left := by decide +kernel

private def box26365_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram92_run0 0 0 2 4 (-115380755378664) true).map Grid.toRows)
private def box26365_15_gram92_right : Option (Grid 12) := box26365_15_gram92_rightRows.map Grid.ofRows
private theorem box26365_15_gram92_right_eq : splitChild? row26365Orientation.signs box26365_15_gram92_run0 0 0 2 4 (-115380755378664) true = box26365_15_gram92_right := by decide +kernel

private def box26365_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram92_left.bind (run row26365Orientation.signs 32 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861532185ba82b7b287b1a6a186b1a5a1656174876452937642b53265a1b6818761b32153217140b287b1a6a186b1a5a1656174876493645293b692769274926392b382964271427042b532843265a1a821532132402140))).map Grid.toRows)
private def box26365_15_gram93_run0 : Option (Grid 12) := box26365_15_gram93_run0Rows.map Grid.ofRows
private theorem box26365_15_gram93_run0_eq : (box26365_15_gram92_left.bind (run row26365Orientation.signs 32 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861532185ba82b7b287b1a6a186b1a5a1656174876452937642b53265a1b6818761b32153217140b287b1a6a186b1a5a1656174876493645293b692769274926392b382964271427042b532843265a1a821532132402140)) = box26365_15_gram93_run0 := by decide +kernel

private def box26365_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram93_run0.bind (run row26365Orientation.signs 23 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861532185ba82b7b287b1a6a186b1a5a165617487645293))).map Grid.toRows)
private def box26365_15_gram93_run32 : Option (Grid 12) := box26365_15_gram93_run32Rows.map Grid.ofRows
private theorem box26365_15_gram93_run32_eq : (box26365_15_gram93_run0.bind (run row26365Orientation.signs 23 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861532185ba82b7b287b1a6a186b1a5a165617487645293)) = box26365_15_gram93_run32 := by decide +kernel

private theorem box26365_15_gram93_run : box26365_15_gram92_left.bind (run row26365Orientation.signs 55 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861532185ba82b7b287b1a6a186b1a5a1656174876452937642b53265a1b6818761b32153217140b287b1a6a186b1a5a1656174876493645293b692769274926392b382964271427042b532843265a1a821532132402140) = box26365_15_gram93_run32 :=
  run_from_eq row26365Orientation.signs 32 23 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861532185ba82b7b287b1a6a186b1a5a1656174876452937642b53265a1b6818761b32153217140b287b1a6a186b1a5a1656174876493645293b692769274926392b382964271427042b532843265a1a821532132402140 box26365_15_gram93_run0_eq (box26365_15_gram93_run32_eq)

def box26365_15_gram93 : Tree 12 := .close 55 0x658185ba81b771b6b586b1a5b582853265a1b681b671a861532185ba82b7b287b1a6a186b1a5a1656174876452937642b53265a1b6818761b32153217140b287b1a6a186b1a5a1656174876493645293b692769274926392b382964271427042b532843265a1a821532132402140
private theorem box26365_15_gram93_checked : box26365_15_gram93.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram92_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram93_run (by decide +kernel)

private def box26365_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram92_right.bind (run row26365Orientation.signs 12 0xa165659365a1532121609340634061406094964290426042))).map Grid.toRows)
private def box26365_15_gram94_run0 : Option (Grid 12) := box26365_15_gram94_run0Rows.map Grid.ofRows
private theorem box26365_15_gram94_run0_eq : (box26365_15_gram92_right.bind (run row26365Orientation.signs 12 0xa165659365a1532121609340634061406094964290426042)) = box26365_15_gram94_run0 := by decide +kernel

private theorem box26365_15_gram94_run : box26365_15_gram92_right.bind (run row26365Orientation.signs 12 0xa165659365a1532121609340634061406094964290426042) = box26365_15_gram94_run0 :=
  box26365_15_gram94_run0_eq

def box26365_15_gram94 : Tree 12 := .close 12 0xa165659365a1532121609340634061406094964290426042
private theorem box26365_15_gram94_checked : box26365_15_gram94.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram92_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram94_run (by decide +kernel)

def box26365_15_gram92 : Tree 12 := .split 30 0x52935321a1655293b38282b7b28765a18761a261a1866174a82153217140a165719452937142704291409130a2978764659376927492639296429042 2 4 (-115380755378664) box26365_15_gram93 box26365_15_gram94
private theorem box26365_15_gram92_checked : box26365_15_gram92.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram92_run box26365_15_gram92_left_eq box26365_15_gram92_right_eq box26365_15_gram93_checked box26365_15_gram94_checked

private def box26365_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram91_right.bind (run row26365Orientation.signs 27 0x52938761a386a18661749364a82153217140a297a1657194659352936392714270425321914091309364529376927492639290729642))).map Grid.toRows)
private def box26365_15_gram95_run0 : Option (Grid 12) := box26365_15_gram95_run0Rows.map Grid.ofRows
private theorem box26365_15_gram95_run0_eq : (box26365_15_gram91_right.bind (run row26365Orientation.signs 27 0x52938761a386a18661749364a82153217140a297a1657194659352936392714270425321914091309364529376927492639290729642)) = box26365_15_gram95_run0 := by decide +kernel

private theorem box26365_15_gram95_run : box26365_15_gram91_right.bind (run row26365Orientation.signs 27 0x52938761a386a18661749364a82153217140a297a1657194659352936392714270425321914091309364529376927492639290729642) = box26365_15_gram95_run0 :=
  box26365_15_gram95_run0_eq

private def box26365_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram95_run0 0 0 2 4 (-115380755378664) false).map Grid.toRows)
private def box26365_15_gram95_left : Option (Grid 12) := box26365_15_gram95_leftRows.map Grid.ofRows
private theorem box26365_15_gram95_left_eq : splitChild? row26365Orientation.signs box26365_15_gram95_run0 0 0 2 4 (-115380755378664) false = box26365_15_gram95_left := by decide +kernel

private def box26365_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram95_run0 0 0 2 4 (-115380755378664) true).map Grid.toRows)
private def box26365_15_gram95_right : Option (Grid 12) := box26365_15_gram95_rightRows.map Grid.ofRows
private theorem box26365_15_gram95_right_eq : splitChild? row26365Orientation.signs box26365_15_gram95_run0 0 0 2 4 (-115380755378664) true = box26365_15_gram95_right := by decide +kernel

private def box26365_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram95_left.bind (run row26365Orientation.signs 32 0xb472b462b681b281b471b27171b882b7b186b1a5a1656174b582b182b532b13265a1b681b67187618521714085ba82b7b387b287b1a6a186b1a5a165617487645293764271427042b53265a18761a82153217140a297b387b287a186a16561748764936473645293a953b692769274926392b382a962964271427042843265a1a261a321532132402140))).map Grid.toRows)
private def box26365_15_gram96_run0 : Option (Grid 12) := box26365_15_gram96_run0Rows.map Grid.ofRows
private theorem box26365_15_gram96_run0_eq : (box26365_15_gram95_left.bind (run row26365Orientation.signs 32 0xb472b462b681b281b471b27171b882b7b186b1a5a1656174b582b182b532b13265a1b681b67187618521714085ba82b7b387b287b1a6a186b1a5a165617487645293764271427042b53265a18761a82153217140a297b387b287a186a16561748764936473645293a953b692769274926392b382a962964271427042843265a1a261a321532132402140)) = box26365_15_gram96_run0 := by decide +kernel

private def box26365_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram96_run0.bind (run row26365Orientation.signs 32 0xb472b462b681b281b471b27171b882b7b186b1a5a1656174b582b182b532b13265a1b681b67187618521714085ba82b7b387b287b1a6a186b1a5a165617487645293764271427042b532))).map Grid.toRows)
private def box26365_15_gram96_run32 : Option (Grid 12) := box26365_15_gram96_run32Rows.map Grid.ofRows
private theorem box26365_15_gram96_run32_eq : (box26365_15_gram96_run0.bind (run row26365Orientation.signs 32 0xb472b462b681b281b471b27171b882b7b186b1a5a1656174b582b182b532b13265a1b681b67187618521714085ba82b7b387b287b1a6a186b1a5a165617487645293764271427042b532)) = box26365_15_gram96_run32 := by decide +kernel

private def box26365_15_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram96_run32.bind (run row26365Orientation.signs 5 0xb472b462b681b281b471))).map Grid.toRows)
private def box26365_15_gram96_run64 : Option (Grid 12) := box26365_15_gram96_run64Rows.map Grid.ofRows
private theorem box26365_15_gram96_run64_eq : (box26365_15_gram96_run32.bind (run row26365Orientation.signs 5 0xb472b462b681b281b471)) = box26365_15_gram96_run64 := by decide +kernel

private theorem box26365_15_gram96_run : box26365_15_gram95_left.bind (run row26365Orientation.signs 69 0xb472b462b681b281b471b27171b882b7b186b1a5a1656174b582b182b532b13265a1b681b67187618521714085ba82b7b387b287b1a6a186b1a5a165617487645293764271427042b53265a18761a82153217140a297b387b287a186a16561748764936473645293a953b692769274926392b382a962964271427042843265a1a261a321532132402140) = box26365_15_gram96_run64 :=
  run_from_eq row26365Orientation.signs 32 37 0xb472b462b681b281b471b27171b882b7b186b1a5a1656174b582b182b532b13265a1b681b67187618521714085ba82b7b387b287b1a6a186b1a5a165617487645293764271427042b53265a18761a82153217140a297b387b287a186a16561748764936473645293a953b692769274926392b382a962964271427042843265a1a261a321532132402140 box26365_15_gram96_run0_eq (run_from_eq row26365Orientation.signs 32 5 0xb472b462b681b281b471b27171b882b7b186b1a5a1656174b582b182b532b13265a1b681b67187618521714085ba82b7b387b287b1a6a186b1a5a165617487645293764271427042b532 box26365_15_gram96_run32_eq (box26365_15_gram96_run64_eq))

def box26365_15_gram96 : Tree 12 := .close 69 0xb472b462b681b281b471b27171b882b7b186b1a5a1656174b582b182b532b13265a1b681b67187618521714085ba82b7b387b287b1a6a186b1a5a165617487645293764271427042b53265a18761a82153217140a297b387b287a186a16561748764936473645293a953b692769274926392b382a962964271427042843265a1a261a321532132402140
private theorem box26365_15_gram96_checked : box26365_15_gram96.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram96_run (by decide +kernel)

private def box26365_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram95_right.bind (run row26365Orientation.signs 17 0xa16561746593714265a153212160934063406140a186639460946174749296429042))).map Grid.toRows)
private def box26365_15_gram97_run0 : Option (Grid 12) := box26365_15_gram97_run0Rows.map Grid.ofRows
private theorem box26365_15_gram97_run0_eq : (box26365_15_gram95_right.bind (run row26365Orientation.signs 17 0xa16561746593714265a153212160934063406140a186639460946174749296429042)) = box26365_15_gram97_run0 := by decide +kernel

private theorem box26365_15_gram97_run : box26365_15_gram95_right.bind (run row26365Orientation.signs 17 0xa16561746593714265a153212160934063406140a186639460946174749296429042) = box26365_15_gram97_run0 :=
  box26365_15_gram97_run0_eq

def box26365_15_gram97 : Tree 12 := .close 17 0xa16561746593714265a153212160934063406140a186639460946174749296429042
private theorem box26365_15_gram97_checked : box26365_15_gram97.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram97_run (by decide +kernel)

def box26365_15_gram95 : Tree 12 := .split 27 0x52938761a386a18661749364a82153217140a297a1657194659352936392714270425321914091309364529376927492639290729642 2 4 (-115380755378664) box26365_15_gram96 box26365_15_gram97
private theorem box26365_15_gram95_checked : box26365_15_gram95.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram95_run box26365_15_gram95_left_eq box26365_15_gram95_right_eq box26365_15_gram96_checked box26365_15_gram97_checked

def box26365_15_gram91 : Tree 12 := .split 1 0x9042 2 9 (-156314057208489) box26365_15_gram92 box26365_15_gram95
private theorem box26365_15_gram91_checked : box26365_15_gram91.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram91_run box26365_15_gram91_left_eq box26365_15_gram91_right_eq box26365_15_gram92_checked box26365_15_gram95_checked

def box26365_15_gram87 : Tree 12 := .split 1 0x9072 2 4 (-117208994901896) box26365_15_gram88 box26365_15_gram91
private theorem box26365_15_gram87_checked : box26365_15_gram87.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram79_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram87_run box26365_15_gram87_left_eq box26365_15_gram87_right_eq box26365_15_gram88_checked box26365_15_gram91_checked

def box26365_15_gram79 : Tree 12 := .split 7 0x70427492a9629642843232402140 2 9 (-159123783547486) box26365_15_gram80 box26365_15_gram87
private theorem box26365_15_gram79_checked : box26365_15_gram79.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram79_run box26365_15_gram79_left_eq box26365_15_gram79_right_eq box26365_15_gram80_checked box26365_15_gram87_checked

private def box26365_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram78_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_15_gram98_run0 : Option (Grid 12) := box26365_15_gram98_run0Rows.map Grid.ofRows
private theorem box26365_15_gram98_run0_eq : (box26365_15_gram78_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_15_gram98_run0 := by decide +kernel

private theorem box26365_15_gram98_run : box26365_15_gram78_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_15_gram98_run0 :=
  box26365_15_gram98_run0_eq

private def box26365_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram98_run0 0 0 2 9 (-159123783547486) false).map Grid.toRows)
private def box26365_15_gram98_left : Option (Grid 12) := box26365_15_gram98_leftRows.map Grid.ofRows
private theorem box26365_15_gram98_left_eq : splitChild? row26365Orientation.signs box26365_15_gram98_run0 0 0 2 9 (-159123783547486) false = box26365_15_gram98_left := by decide +kernel

private def box26365_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram98_run0 0 0 2 9 (-159123783547486) true).map Grid.toRows)
private def box26365_15_gram98_right : Option (Grid 12) := box26365_15_gram98_rightRows.map Grid.ofRows
private theorem box26365_15_gram98_right_eq : splitChild? row26365Orientation.signs box26365_15_gram98_run0 0 0 2 9 (-159123783547486) true = box26365_15_gram98_right := by decide +kernel

private def box26365_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram98_left.bind (run row26365Orientation.signs 32 0x81b77196b1a591a5a195b182a9627142b53252a18761a2618261a951a2515321324071402140b287b1a6a186a16561942194876465935293a84271423290846093406340914091307120a29763946094b69276927492709296429042))).map Grid.toRows)
private def box26365_15_gram99_run0 : Option (Grid 12) := box26365_15_gram99_run0Rows.map Grid.ofRows
private theorem box26365_15_gram99_run0_eq : (box26365_15_gram98_left.bind (run row26365Orientation.signs 32 0x81b77196b1a591a5a195b182a9627142b53252a18761a2618261a951a2515321324071402140b287b1a6a186a16561942194876465935293a84271423290846093406340914091307120a29763946094b69276927492709296429042)) = box26365_15_gram99_run0 := by decide +kernel

private def box26365_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram99_run0.bind (run row26365Orientation.signs 14 0x81b77196b1a591a5a195b182a9627142b53252a18761a2618261a951))).map Grid.toRows)
private def box26365_15_gram99_run32 : Option (Grid 12) := box26365_15_gram99_run32Rows.map Grid.ofRows
private theorem box26365_15_gram99_run32_eq : (box26365_15_gram99_run0.bind (run row26365Orientation.signs 14 0x81b77196b1a591a5a195b182a9627142b53252a18761a2618261a951)) = box26365_15_gram99_run32 := by decide +kernel

private theorem box26365_15_gram99_run : box26365_15_gram98_left.bind (run row26365Orientation.signs 46 0x81b77196b1a591a5a195b182a9627142b53252a18761a2618261a951a2515321324071402140b287b1a6a186a16561942194876465935293a84271423290846093406340914091307120a29763946094b69276927492709296429042) = box26365_15_gram99_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0x81b77196b1a591a5a195b182a9627142b53252a18761a2618261a951a2515321324071402140b287b1a6a186a16561942194876465935293a84271423290846093406340914091307120a29763946094b69276927492709296429042 box26365_15_gram99_run0_eq (box26365_15_gram99_run32_eq)

def box26365_15_gram99 : Tree 12 := .close 46 0x81b77196b1a591a5a195b182a9627142b53252a18761a2618261a951a2515321324071402140b287b1a6a186a16561942194876465935293a84271423290846093406340914091307120a29763946094b69276927492709296429042
private theorem box26365_15_gram99_checked : box26365_15_gram99.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram99_run (by decide +kernel)

private def box26365_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram98_right.bind (run row26365Orientation.signs 22 0xa195a962a261a951a2512140a186a16561942194659352939340634091409042a8219130a297a16590729642))).map Grid.toRows)
private def box26365_15_gram100_run0 : Option (Grid 12) := box26365_15_gram100_run0Rows.map Grid.ofRows
private theorem box26365_15_gram100_run0_eq : (box26365_15_gram98_right.bind (run row26365Orientation.signs 22 0xa195a962a261a951a2512140a186a16561942194659352939340634091409042a8219130a297a16590729642)) = box26365_15_gram100_run0 := by decide +kernel

private theorem box26365_15_gram100_run : box26365_15_gram98_right.bind (run row26365Orientation.signs 22 0xa195a962a261a951a2512140a186a16561942194659352939340634091409042a8219130a297a16590729642) = box26365_15_gram100_run0 :=
  box26365_15_gram100_run0_eq

def box26365_15_gram100 : Tree 12 := .close 22 0xa195a962a261a951a2512140a186a16561942194659352939340634091409042a8219130a297a16590729642
private theorem box26365_15_gram100_checked : box26365_15_gram100.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram100_run (by decide +kernel)

def box26365_15_gram98 : Tree 12 := .split 3 0x907270427492 2 9 (-159123783547486) box26365_15_gram99 box26365_15_gram100
private theorem box26365_15_gram98_checked : box26365_15_gram98.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram78_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram98_run box26365_15_gram98_left_eq box26365_15_gram98_right_eq box26365_15_gram99_checked box26365_15_gram100_checked

def box26365_15_gram78 : Tree 12 := .split 0 0x0 2 4 (-113552515855432) box26365_15_gram79 box26365_15_gram98
theorem box26365_15_gram78_checked : box26365_15_gram78.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram77_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram78_run box26365_15_gram78_left_eq box26365_15_gram78_right_eq box26365_15_gram79_checked box26365_15_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
