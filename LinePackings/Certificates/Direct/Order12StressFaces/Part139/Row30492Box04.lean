module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30492 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30492_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30492Pattern row30492Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30492_4_start : Option (Grid 12) := box30492_4_startRows.map Grid.ofRows
private theorem box30492_4_start_eq : (some (angleStart row30492Pattern row30492Cuts (205635062673177, 206004498580110))) = box30492_4_start := by decide +kernel

private def box30492_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_start.bind (run row30492Orientation.signs 4 0xb297b1a5a1545481))).map Grid.toRows)
private def box30492_4_gram0_run0 : Option (Grid 12) := box30492_4_gram0_run0Rows.map Grid.ofRows
private theorem box30492_4_gram0_run0_eq : (box30492_4_start.bind (run row30492Orientation.signs 4 0xb297b1a5a1545481)) = box30492_4_gram0_run0 := by decide +kernel

private theorem box30492_4_gram0_run : box30492_4_start.bind (run row30492Orientation.signs 4 0xb297b1a5a1545481) = box30492_4_gram0_run0 :=
  box30492_4_gram0_run0_eq

private def box30492_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_4_gram0_run0 0 0 6 8 (-125253412774623) false).map Grid.toRows)
private def box30492_4_gram0_left : Option (Grid 12) := box30492_4_gram0_leftRows.map Grid.ofRows
private theorem box30492_4_gram0_left_eq : splitChild? row30492Orientation.signs box30492_4_gram0_run0 0 0 6 8 (-125253412774623) false = box30492_4_gram0_left := by decide +kernel

private def box30492_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_4_gram0_run0 0 0 6 8 (-125253412774623) true).map Grid.toRows)
private def box30492_4_gram0_right : Option (Grid 12) := box30492_4_gram0_rightRows.map Grid.ofRows
private theorem box30492_4_gram0_right_eq : splitChild? row30492Orientation.signs box30492_4_gram0_run0 0 0 6 8 (-125253412774623) true = box30492_4_gram0_right := by decide +kernel

private theorem box30492_4_gram1_run : box30492_4_gram0_left.bind (run row30492Orientation.signs 0 0x0) = box30492_4_gram0_left :=
  run_from_zero row30492Orientation.signs 0 box30492_4_gram0_left

private def box30492_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_4_gram0_left 0 0 6 8 (-165628955677367) false).map Grid.toRows)
private def box30492_4_gram1_left : Option (Grid 12) := box30492_4_gram1_leftRows.map Grid.ofRows
private theorem box30492_4_gram1_left_eq : splitChild? row30492Orientation.signs box30492_4_gram0_left 0 0 6 8 (-165628955677367) false = box30492_4_gram1_left := by decide +kernel

private def box30492_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_4_gram0_left 0 0 6 8 (-165628955677367) true).map Grid.toRows)
private def box30492_4_gram1_right : Option (Grid 12) := box30492_4_gram1_rightRows.map Grid.ofRows
private theorem box30492_4_gram1_right_eq : splitChild? row30492Orientation.signs box30492_4_gram0_left 0 0 6 8 (-165628955677367) true = box30492_4_gram1_right := by decide +kernel

private def box30492_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram1_left.bind (run row30492Orientation.signs 25 0x329832b792b6b38686b5b685b2858265b98386b2b372b562329832b7b29792b6b386b685b285b562b5a8b286a8658265b682))).map Grid.toRows)
private def box30492_4_gram2_run0 : Option (Grid 12) := box30492_4_gram2_run0Rows.map Grid.ofRows
private theorem box30492_4_gram2_run0_eq : (box30492_4_gram1_left.bind (run row30492Orientation.signs 25 0x329832b792b6b38686b5b685b2858265b98386b2b372b562329832b7b29792b6b386b685b285b562b5a8b286a8658265b682)) = box30492_4_gram2_run0 := by decide +kernel

private theorem box30492_4_gram2_run : box30492_4_gram1_left.bind (run row30492Orientation.signs 25 0x329832b792b6b38686b5b685b2858265b98386b2b372b562329832b7b29792b6b386b685b285b562b5a8b286a8658265b682) = box30492_4_gram2_run0 :=
  box30492_4_gram2_run0_eq

def box30492_4_gram2 : Tree 12 := .close 25 0x329832b792b6b38686b5b685b2858265b98386b2b372b562329832b7b29792b6b386b685b285b562b5a8b286a8658265b682
private theorem box30492_4_gram2_checked : box30492_4_gram2.checkToFrom row30492Orientation.signs (fun _ => false) box30492_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30492_4_gram2_run (by decide +kernel)

private def box30492_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram1_right.bind (run row30492Orientation.signs 32 0xa37591a4a15454a8a9b7a563a163a0635063a7536153a8603160a375a563a063a75361536052a3613160a375a5635063a75361536052a3613160a375a5635063a75361536052a361a1545063a0826052a041316054a8a2b6a896a16350636153b98260523160a9b7b297a3755063a753b982b68240826052a36142803160a3b7b2975063a75376536153b98231607130b3985398a3b7b297a386b1636153a7b2b982b6829582b382508240824251316021306398539832989586a28642858265))).map Grid.toRows)
private def box30492_4_gram3_run0 : Option (Grid 12) := box30492_4_gram3_run0Rows.map Grid.ofRows
private theorem box30492_4_gram3_run0_eq : (box30492_4_gram1_right.bind (run row30492Orientation.signs 32 0xa37591a4a15454a8a9b7a563a163a0635063a7536153a8603160a375a563a063a75361536052a3613160a375a5635063a75361536052a3613160a375a5635063a75361536052a361a1545063a0826052a041316054a8a2b6a896a16350636153b98260523160a9b7b297a3755063a753b982b68240826052a36142803160a3b7b2975063a75376536153b98231607130b3985398a3b7b297a386b1636153a7b2b982b6829582b382508240824251316021306398539832989586a28642858265)) = box30492_4_gram3_run0 := by decide +kernel

private def box30492_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram3_run0.bind (run row30492Orientation.signs 32 0xa37591a4a15454a8a9b7a563a163a0635063a7536153a8603160a375a563a063a75361536052a3613160a375a5635063a75361536052a3613160a375a5635063a75361536052a361a1545063a0826052a041316054a8a2b6a896a16350636153b98260523160a9b7b297a3755063a753b982b68240826052a36142803160a3b7))).map Grid.toRows)
private def box30492_4_gram3_run32 : Option (Grid 12) := box30492_4_gram3_run32Rows.map Grid.ofRows
private theorem box30492_4_gram3_run32_eq : (box30492_4_gram3_run0.bind (run row30492Orientation.signs 32 0xa37591a4a15454a8a9b7a563a163a0635063a7536153a8603160a375a563a063a75361536052a3613160a375a5635063a75361536052a3613160a375a5635063a75361536052a361a1545063a0826052a041316054a8a2b6a896a16350636153b98260523160a9b7b297a3755063a753b982b68240826052a36142803160a3b7)) = box30492_4_gram3_run32 := by decide +kernel

private def box30492_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram3_run32.bind (run row30492Orientation.signs 32 0xa37591a4a15454a8a9b7a563a163a0635063a7536153a8603160a375a563a063a75361536052a3613160a375a5635063a75361536052a3613160a375a5635063))).map Grid.toRows)
private def box30492_4_gram3_run64 : Option (Grid 12) := box30492_4_gram3_run64Rows.map Grid.ofRows
private theorem box30492_4_gram3_run64_eq : (box30492_4_gram3_run32.bind (run row30492Orientation.signs 32 0xa37591a4a15454a8a9b7a563a163a0635063a7536153a8603160a375a563a063a75361536052a3613160a375a5635063a75361536052a3613160a375a5635063)) = box30492_4_gram3_run64 := by decide +kernel

private theorem box30492_4_gram3_run : box30492_4_gram1_right.bind (run row30492Orientation.signs 96 0xa37591a4a15454a8a9b7a563a163a0635063a7536153a8603160a375a563a063a75361536052a3613160a375a5635063a75361536052a3613160a375a5635063a75361536052a361a1545063a0826052a041316054a8a2b6a896a16350636153b98260523160a9b7b297a3755063a753b982b68240826052a36142803160a3b7b2975063a75376536153b98231607130b3985398a3b7b297a386b1636153a7b2b982b6829582b382508240824251316021306398539832989586a28642858265) = box30492_4_gram3_run64 :=
  run_from_eq row30492Orientation.signs 32 64 0xa37591a4a15454a8a9b7a563a163a0635063a7536153a8603160a375a563a063a75361536052a3613160a375a5635063a75361536052a3613160a375a5635063a75361536052a361a1545063a0826052a041316054a8a2b6a896a16350636153b98260523160a9b7b297a3755063a753b982b68240826052a36142803160a3b7b2975063a75376536153b98231607130b3985398a3b7b297a386b1636153a7b2b982b6829582b382508240824251316021306398539832989586a28642858265 box30492_4_gram3_run0_eq (run_from_eq row30492Orientation.signs 32 32 0xa37591a4a15454a8a9b7a563a163a0635063a7536153a8603160a375a563a063a75361536052a3613160a375a5635063a75361536052a3613160a375a5635063a75361536052a361a1545063a0826052a041316054a8a2b6a896a16350636153b98260523160a9b7b297a3755063a753b982b68240826052a36142803160a3b7 box30492_4_gram3_run32_eq (box30492_4_gram3_run64_eq))

private def box30492_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_4_gram3_run64 0 0 6 8 (-145441184225995) false).map Grid.toRows)
private def box30492_4_gram3_left : Option (Grid 12) := box30492_4_gram3_leftRows.map Grid.ofRows
private theorem box30492_4_gram3_left_eq : splitChild? row30492Orientation.signs box30492_4_gram3_run64 0 0 6 8 (-145441184225995) false = box30492_4_gram3_left := by decide +kernel

private def box30492_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_4_gram3_run64 0 0 6 8 (-145441184225995) true).map Grid.toRows)
private def box30492_4_gram3_right : Option (Grid 12) := box30492_4_gram3_rightRows.map Grid.ofRows
private theorem box30492_4_gram3_right_eq : splitChild? row30492Orientation.signs box30492_4_gram3_run64 0 0 6 8 (-145441184225995) true = box30492_4_gram3_right := by decide +kernel

private def box30492_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram3_left.bind (run row30492Orientation.signs 32 0x735275327531312071b921b95398329892b732b7b29792b6b395b28591a4a9839783a163a95361538792b592b982b6829582a3613160b5a863985398b297958692866185a375876582658193a563a753715376b2b6826052a361a860))).map Grid.toRows)
private def box30492_4_gram4_run0 : Option (Grid 12) := box30492_4_gram4_run0Rows.map Grid.ofRows
private theorem box30492_4_gram4_run0_eq : (box30492_4_gram3_left.bind (run row30492Orientation.signs 32 0x735275327531312071b921b95398329892b732b7b29792b6b395b28591a4a9839783a163a95361538792b592b982b6829582a3613160b5a863985398b297958692866185a375876582658193a563a753715376b2b6826052a361a860)) = box30492_4_gram4_run0 := by decide +kernel

private def box30492_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram4_run0.bind (run row30492Orientation.signs 14 0x735275327531312071b921b95398329892b732b7b29792b6b395b285))).map Grid.toRows)
private def box30492_4_gram4_run32 : Option (Grid 12) := box30492_4_gram4_run32Rows.map Grid.ofRows
private theorem box30492_4_gram4_run32_eq : (box30492_4_gram4_run0.bind (run row30492Orientation.signs 14 0x735275327531312071b921b95398329892b732b7b29792b6b395b285)) = box30492_4_gram4_run32 := by decide +kernel

private theorem box30492_4_gram4_run : box30492_4_gram3_left.bind (run row30492Orientation.signs 46 0x735275327531312071b921b95398329892b732b7b29792b6b395b28591a4a9839783a163a95361538792b592b982b6829582a3613160b5a863985398b297958692866185a375876582658193a563a753715376b2b6826052a361a860) = box30492_4_gram4_run32 :=
  run_from_eq row30492Orientation.signs 32 14 0x735275327531312071b921b95398329892b732b7b29792b6b395b28591a4a9839783a163a95361538792b592b982b6829582a3613160b5a863985398b297958692866185a375876582658193a563a753715376b2b6826052a361a860 box30492_4_gram4_run0_eq (box30492_4_gram4_run32_eq)

def box30492_4_gram4 : Tree 12 := .close 46 0x735275327531312071b921b95398329892b732b7b29792b6b395b28591a4a9839783a163a95361538792b592b982b6829582a3613160b5a863985398b297958692866185a375876582658193a563a753715376b2b6826052a361a860
private theorem box30492_4_gram4_checked : box30492_4_gram4.checkToFrom row30492Orientation.signs (fun _ => false) box30492_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box30492_4_gram4_run (by decide +kernel)

private def box30492_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram3_right.bind (run row30492Orientation.signs 32 0x7631762171302130312071b921b9b29731a6a375326591a4a1549783a563a163a753875361538792b982548275627032a36176314280316071b9639853983298b29795869286428561858265816371536082))).map Grid.toRows)
private def box30492_4_gram5_run0 : Option (Grid 12) := box30492_4_gram5_run0Rows.map Grid.ofRows
private theorem box30492_4_gram5_run0_eq : (box30492_4_gram3_right.bind (run row30492Orientation.signs 32 0x7631762171302130312071b921b9b29731a6a375326591a4a1549783a563a163a753875361538792b982548275627032a36176314280316071b9639853983298b29795869286428561858265816371536082)) = box30492_4_gram5_run0 := by decide +kernel

private def box30492_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram5_run0.bind (run row30492Orientation.signs 9 0x7631762171302130312071b921b9b29731a6))).map Grid.toRows)
private def box30492_4_gram5_run32 : Option (Grid 12) := box30492_4_gram5_run32Rows.map Grid.ofRows
private theorem box30492_4_gram5_run32_eq : (box30492_4_gram5_run0.bind (run row30492Orientation.signs 9 0x7631762171302130312071b921b9b29731a6)) = box30492_4_gram5_run32 := by decide +kernel

private theorem box30492_4_gram5_run : box30492_4_gram3_right.bind (run row30492Orientation.signs 41 0x7631762171302130312071b921b9b29731a6a375326591a4a1549783a563a163a753875361538792b982548275627032a36176314280316071b9639853983298b29795869286428561858265816371536082) = box30492_4_gram5_run32 :=
  run_from_eq row30492Orientation.signs 32 9 0x7631762171302130312071b921b9b29731a6a375326591a4a1549783a563a163a753875361538792b982548275627032a36176314280316071b9639853983298b29795869286428561858265816371536082 box30492_4_gram5_run0_eq (box30492_4_gram5_run32_eq)

def box30492_4_gram5 : Tree 12 := .close 41 0x7631762171302130312071b921b9b29731a6a375326591a4a1549783a563a163a753875361538792b982548275627032a36176314280316071b9639853983298b29795869286428561858265816371536082
private theorem box30492_4_gram5_checked : box30492_4_gram5.checkToFrom row30492Orientation.signs (fun _ => false) box30492_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box30492_4_gram5_run (by decide +kernel)

def box30492_4_gram3 : Tree 12 := .split 96 0xa37591a4a15454a8a9b7a563a163a0635063a7536153a8603160a375a563a063a75361536052a3613160a375a5635063a75361536052a3613160a375a5635063a75361536052a361a1545063a0826052a041316054a8a2b6a896a16350636153b98260523160a9b7b297a3755063a753b982b68240826052a36142803160a3b7b2975063a75376536153b98231607130b3985398a3b7b297a386b1636153a7b2b982b6829582b382508240824251316021306398539832989586a28642858265 6 8 (-145441184225995) box30492_4_gram4 box30492_4_gram5
private theorem box30492_4_gram3_checked : box30492_4_gram3.checkToFrom row30492Orientation.signs (fun _ => false) box30492_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30492_4_gram3_run box30492_4_gram3_left_eq box30492_4_gram3_right_eq box30492_4_gram4_checked box30492_4_gram5_checked

def box30492_4_gram1 : Tree 12 := .split 0 0x0 6 8 (-165628955677367) box30492_4_gram2 box30492_4_gram3
private theorem box30492_4_gram1_checked : box30492_4_gram1.checkToFrom row30492Orientation.signs (fun _ => false) box30492_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30492_4_gram1_run box30492_4_gram1_left_eq box30492_4_gram1_right_eq box30492_4_gram2_checked box30492_4_gram3_checked

private def box30492_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram0_right.bind (run row30492Orientation.signs 3 0x408664856480))).map Grid.toRows)
private def box30492_4_gram6_run0 : Option (Grid 12) := box30492_4_gram6_run0Rows.map Grid.ofRows
private theorem box30492_4_gram6_run0_eq : (box30492_4_gram0_right.bind (run row30492Orientation.signs 3 0x408664856480)) = box30492_4_gram6_run0 := by decide +kernel

private theorem box30492_4_gram6_run : box30492_4_gram0_right.bind (run row30492Orientation.signs 3 0x408664856480) = box30492_4_gram6_run0 :=
  box30492_4_gram6_run0_eq

private def box30492_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_4_gram6_run0 0 0 6 8 (-87820449201852) false).map Grid.toRows)
private def box30492_4_gram6_left : Option (Grid 12) := box30492_4_gram6_leftRows.map Grid.ofRows
private theorem box30492_4_gram6_left_eq : splitChild? row30492Orientation.signs box30492_4_gram6_run0 0 0 6 8 (-87820449201852) false = box30492_4_gram6_left := by decide +kernel

private def box30492_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_4_gram6_run0 0 0 6 8 (-87820449201852) true).map Grid.toRows)
private def box30492_4_gram6_right : Option (Grid 12) := box30492_4_gram6_rightRows.map Grid.ofRows
private theorem box30492_4_gram6_right_eq : splitChild? row30492Orientation.signs box30492_4_gram6_run0 0 0 6 8 (-87820449201852) true = box30492_4_gram6_right := by decide +kernel

private def box30492_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram6_left.bind (run row30492Orientation.signs 32 0x84bab48284514280a860a084a85481638063615360528451a041504131605496816350636153648260824082845142808160316080636082639853989586428682654280))).map Grid.toRows)
private def box30492_4_gram7_run0 : Option (Grid 12) := box30492_4_gram7_run0Rows.map Grid.ofRows
private theorem box30492_4_gram7_run0_eq : (box30492_4_gram6_left.bind (run row30492Orientation.signs 32 0x84bab48284514280a860a084a85481638063615360528451a041504131605496816350636153648260824082845142808160316080636082639853989586428682654280)) = box30492_4_gram7_run0 := by decide +kernel

private def box30492_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram7_run0.bind (run row30492Orientation.signs 2 0x84bab482))).map Grid.toRows)
private def box30492_4_gram7_run32 : Option (Grid 12) := box30492_4_gram7_run32Rows.map Grid.ofRows
private theorem box30492_4_gram7_run32_eq : (box30492_4_gram7_run0.bind (run row30492Orientation.signs 2 0x84bab482)) = box30492_4_gram7_run32 := by decide +kernel

private theorem box30492_4_gram7_run : box30492_4_gram6_left.bind (run row30492Orientation.signs 34 0x84bab48284514280a860a084a85481638063615360528451a041504131605496816350636153648260824082845142808160316080636082639853989586428682654280) = box30492_4_gram7_run32 :=
  run_from_eq row30492Orientation.signs 32 2 0x84bab48284514280a860a084a85481638063615360528451a041504131605496816350636153648260824082845142808160316080636082639853989586428682654280 box30492_4_gram7_run0_eq (box30492_4_gram7_run32_eq)

def box30492_4_gram7 : Tree 12 := .close 34 0x84bab48284514280a860a084a85481638063615360528451a041504131605496816350636153648260824082845142808160316080636082639853989586428682654280
private theorem box30492_4_gram7_checked : box30492_4_gram7.checkToFrom row30492Orientation.signs (fun _ => false) box30492_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box30492_4_gram7_run (by decide +kernel)

private def box30492_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_4_gram6_right.bind (run row30492Orientation.signs 9 0x842042864086648582658063869164808160))).map Grid.toRows)
private def box30492_4_gram8_run0 : Option (Grid 12) := box30492_4_gram8_run0Rows.map Grid.ofRows
private theorem box30492_4_gram8_run0_eq : (box30492_4_gram6_right.bind (run row30492Orientation.signs 9 0x842042864086648582658063869164808160)) = box30492_4_gram8_run0 := by decide +kernel

private theorem box30492_4_gram8_run : box30492_4_gram6_right.bind (run row30492Orientation.signs 9 0x842042864086648582658063869164808160) = box30492_4_gram8_run0 :=
  box30492_4_gram8_run0_eq

def box30492_4_gram8 : Tree 12 := .close 9 0x842042864086648582658063869164808160
private theorem box30492_4_gram8_checked : box30492_4_gram8.checkToFrom row30492Orientation.signs (fun _ => false) box30492_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box30492_4_gram8_run (by decide +kernel)

def box30492_4_gram6 : Tree 12 := .split 3 0x408664856480 6 8 (-87820449201852) box30492_4_gram7 box30492_4_gram8
private theorem box30492_4_gram6_checked : box30492_4_gram6.checkToFrom row30492Orientation.signs (fun _ => false) box30492_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30492_4_gram6_run box30492_4_gram6_left_eq box30492_4_gram6_right_eq box30492_4_gram7_checked box30492_4_gram8_checked

def box30492_4_gram0 : Tree 12 := .split 4 0xb297b1a5a1545481 6 8 (-125253412774623) box30492_4_gram1 box30492_4_gram6
private theorem box30492_4_gram0_checked : box30492_4_gram0.checkToFrom row30492Orientation.signs (fun _ => false) box30492_4_start = true :=
  Tree.checkToFrom_split_eq box30492_4_gram0_run box30492_4_gram0_left_eq box30492_4_gram0_right_eq box30492_4_gram1_checked box30492_4_gram6_checked

def box30492_4 : CoherenceTree 12 := .box box30492_4_gram0

theorem box30492_4_checked : box30492_4.withAngles row30492Pattern row30492Orientation.signs row30492Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30492Pattern) (s := row30492Orientation.signs) (cuts := row30492Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30492_4_gram0)
    box30492_4_start_eq box30492_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
