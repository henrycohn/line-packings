module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30492 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30492_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30492Pattern row30492Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30492_5_start : Option (Grid 12) := box30492_5_startRows.map Grid.ofRows
private theorem box30492_5_start_eq : (some (angleStart row30492Pattern row30492Cuts (206004498580110, 206373934487043))) = box30492_5_start := by decide +kernel

private def box30492_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_start.bind (run row30492Orientation.signs 11 0xa154815454a8b184a854b072b5a854a8b297a8545481))).map Grid.toRows)
private def box30492_5_gram0_run0 : Option (Grid 12) := box30492_5_gram0_run0Rows.map Grid.ofRows
private theorem box30492_5_gram0_run0_eq : (box30492_5_start.bind (run row30492Orientation.signs 11 0xa154815454a8b184a854b072b5a854a8b297a8545481)) = box30492_5_gram0_run0 := by decide +kernel

private theorem box30492_5_gram0_run : box30492_5_start.bind (run row30492Orientation.signs 11 0xa154815454a8b184a854b072b5a854a8b297a8545481) = box30492_5_gram0_run0 :=
  box30492_5_gram0_run0_eq

private def box30492_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_5_gram0_run0 0 0 6 8 (-125815610414991) false).map Grid.toRows)
private def box30492_5_gram0_left : Option (Grid 12) := box30492_5_gram0_leftRows.map Grid.ofRows
private theorem box30492_5_gram0_left_eq : splitChild? row30492Orientation.signs box30492_5_gram0_run0 0 0 6 8 (-125815610414991) false = box30492_5_gram0_left := by decide +kernel

private def box30492_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_5_gram0_run0 0 0 6 8 (-125815610414991) true).map Grid.toRows)
private def box30492_5_gram0_right : Option (Grid 12) := box30492_5_gram0_rightRows.map Grid.ofRows
private theorem box30492_5_gram0_right_eq : splitChild? row30492Orientation.signs box30492_5_gram0_run0 0 0 6 8 (-125815610414991) true = box30492_5_gram0_right := by decide +kernel

private theorem box30492_5_gram1_run : box30492_5_gram0_left.bind (run row30492Orientation.signs 0 0x0) = box30492_5_gram0_left :=
  run_from_zero row30492Orientation.signs 0 box30492_5_gram0_left

private def box30492_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_5_gram0_left 0 0 6 8 (-166094772451017) false).map Grid.toRows)
private def box30492_5_gram1_left : Option (Grid 12) := box30492_5_gram1_leftRows.map Grid.ofRows
private theorem box30492_5_gram1_left_eq : splitChild? row30492Orientation.signs box30492_5_gram0_left 0 0 6 8 (-166094772451017) false = box30492_5_gram1_left := by decide +kernel

private def box30492_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_5_gram0_left 0 0 6 8 (-166094772451017) true).map Grid.toRows)
private def box30492_5_gram1_right : Option (Grid 12) := box30492_5_gram1_rightRows.map Grid.ofRows
private theorem box30492_5_gram1_right_eq : splitChild? row30492Orientation.signs box30492_5_gram0_left 0 0 6 8 (-166094772451017) true = box30492_5_gram1_right := by decide +kernel

private def box30492_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram1_left.bind (run row30492Orientation.signs 28 0x32b7b386b2858265b372b56286b03298b29792b6b685b073b372b5627032b5a8329832b7b29792b6b386b286b086b685a8658265b562b680))).map Grid.toRows)
private def box30492_5_gram2_run0 : Option (Grid 12) := box30492_5_gram2_run0Rows.map Grid.ofRows
private theorem box30492_5_gram2_run0_eq : (box30492_5_gram1_left.bind (run row30492Orientation.signs 28 0x32b7b386b2858265b372b56286b03298b29792b6b685b073b372b5627032b5a8329832b7b29792b6b386b286b086b685a8658265b562b680)) = box30492_5_gram2_run0 := by decide +kernel

private theorem box30492_5_gram2_run : box30492_5_gram1_left.bind (run row30492Orientation.signs 28 0x32b7b386b2858265b372b56286b03298b29792b6b685b073b372b5627032b5a8329832b7b29792b6b386b286b086b685a8658265b562b680) = box30492_5_gram2_run0 :=
  box30492_5_gram2_run0_eq

def box30492_5_gram2 : Tree 12 := .close 28 0x32b7b386b2858265b372b56286b03298b29792b6b685b073b372b5627032b5a8329832b7b29792b6b386b286b086b685a8658265b562b680
private theorem box30492_5_gram2_checked : box30492_5_gram2.checkToFrom row30492Orientation.signs (fun _ => false) box30492_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30492_5_gram2_run (by decide +kernel)

private def box30492_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram1_right.bind (run row30492Orientation.signs 32 0xa9b7a753a361a3755063a7536153a361316061536052316050636153605250637653b9827130a3b8b3985398b297b982958250824251403131602130639832989586a3868265))).map Grid.toRows)
private def box30492_5_gram3_run0 : Option (Grid 12) := box30492_5_gram3_run0Rows.map Grid.ofRows
private theorem box30492_5_gram3_run0_eq : (box30492_5_gram1_right.bind (run row30492Orientation.signs 32 0xa9b7a753a361a3755063a7536153a361316061536052316050636153605250637653b9827130a3b8b3985398b297b982958250824251403131602130639832989586a3868265)) = box30492_5_gram3_run0 := by decide +kernel

private def box30492_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram3_run0.bind (run row30492Orientation.signs 3 0xa9b7a753a361))).map Grid.toRows)
private def box30492_5_gram3_run32 : Option (Grid 12) := box30492_5_gram3_run32Rows.map Grid.ofRows
private theorem box30492_5_gram3_run32_eq : (box30492_5_gram3_run0.bind (run row30492Orientation.signs 3 0xa9b7a753a361)) = box30492_5_gram3_run32 := by decide +kernel

private theorem box30492_5_gram3_run : box30492_5_gram1_right.bind (run row30492Orientation.signs 35 0xa9b7a753a361a3755063a7536153a361316061536052316050636153605250637653b9827130a3b8b3985398b297b982958250824251403131602130639832989586a3868265) = box30492_5_gram3_run32 :=
  run_from_eq row30492Orientation.signs 32 3 0xa9b7a753a361a3755063a7536153a361316061536052316050636153605250637653b9827130a3b8b3985398b297b982958250824251403131602130639832989586a3868265 box30492_5_gram3_run0_eq (box30492_5_gram3_run32_eq)

private def box30492_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_5_gram3_run32 0 0 6 8 (-145955191433004) false).map Grid.toRows)
private def box30492_5_gram3_left : Option (Grid 12) := box30492_5_gram3_leftRows.map Grid.ofRows
private theorem box30492_5_gram3_left_eq : splitChild? row30492Orientation.signs box30492_5_gram3_run32 0 0 6 8 (-145955191433004) false = box30492_5_gram3_left := by decide +kernel

private def box30492_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_5_gram3_run32 0 0 6 8 (-145955191433004) true).map Grid.toRows)
private def box30492_5_gram3_right : Option (Grid 12) := box30492_5_gram3_rightRows.map Grid.ofRows
private theorem box30492_5_gram3_right_eq : splitChild? row30492Orientation.signs box30492_5_gram3_run32 0 0 6 8 (-145955191433004) true = box30492_5_gram3_right := by decide +kernel

private def box30492_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram3_left.bind (run row30492Orientation.signs 32 0xb0a6a09490b3b063a063a953b65395b263b290b260b2b982b682b5824082b372b652a961a361b0614051a041312042b921b9b5a8b4a85398329832b7b297b19792b6a896b395b285a37591a480939783a563a1635063a953a753715361538792b5927592b982b6829582b08290826082408242803160b5a863985398b297a8969586a386928642856185a37587658265816376b2b6826052))).map Grid.toRows)
private def box30492_5_gram4_run0 : Option (Grid 12) := box30492_5_gram4_run0Rows.map Grid.ofRows
private theorem box30492_5_gram4_run0_eq : (box30492_5_gram3_left.bind (run row30492Orientation.signs 32 0xb0a6a09490b3b063a063a953b65395b263b290b260b2b982b682b5824082b372b652a961a361b0614051a041312042b921b9b5a8b4a85398329832b7b297b19792b6a896b395b285a37591a480939783a563a1635063a953a753715361538792b5927592b982b6829582b08290826082408242803160b5a863985398b297a8969586a386928642856185a37587658265816376b2b6826052)) = box30492_5_gram4_run0 := by decide +kernel

private def box30492_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram4_run0.bind (run row30492Orientation.signs 32 0xb0a6a09490b3b063a063a953b65395b263b290b260b2b982b682b5824082b372b652a961a361b0614051a041312042b921b9b5a8b4a85398329832b7b297b19792b6a896b395b285a37591a480939783a563a1635063a953))).map Grid.toRows)
private def box30492_5_gram4_run32 : Option (Grid 12) := box30492_5_gram4_run32Rows.map Grid.ofRows
private theorem box30492_5_gram4_run32_eq : (box30492_5_gram4_run0.bind (run row30492Orientation.signs 32 0xb0a6a09490b3b063a063a953b65395b263b290b260b2b982b682b5824082b372b652a961a361b0614051a041312042b921b9b5a8b4a85398329832b7b297b19792b6a896b395b285a37591a480939783a563a1635063a953)) = box30492_5_gram4_run32 := by decide +kernel

private def box30492_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram4_run32.bind (run row30492Orientation.signs 12 0xb0a6a09490b3b063a063a953b65395b263b290b260b2b982))).map Grid.toRows)
private def box30492_5_gram4_run64 : Option (Grid 12) := box30492_5_gram4_run64Rows.map Grid.ofRows
private theorem box30492_5_gram4_run64_eq : (box30492_5_gram4_run32.bind (run row30492Orientation.signs 12 0xb0a6a09490b3b063a063a953b65395b263b290b260b2b982)) = box30492_5_gram4_run64 := by decide +kernel

private theorem box30492_5_gram4_run : box30492_5_gram3_left.bind (run row30492Orientation.signs 76 0xb0a6a09490b3b063a063a953b65395b263b290b260b2b982b682b5824082b372b652a961a361b0614051a041312042b921b9b5a8b4a85398329832b7b297b19792b6a896b395b285a37591a480939783a563a1635063a953a753715361538792b5927592b982b6829582b08290826082408242803160b5a863985398b297a8969586a386928642856185a37587658265816376b2b6826052) = box30492_5_gram4_run64 :=
  run_from_eq row30492Orientation.signs 32 44 0xb0a6a09490b3b063a063a953b65395b263b290b260b2b982b682b5824082b372b652a961a361b0614051a041312042b921b9b5a8b4a85398329832b7b297b19792b6a896b395b285a37591a480939783a563a1635063a953a753715361538792b5927592b982b6829582b08290826082408242803160b5a863985398b297a8969586a386928642856185a37587658265816376b2b6826052 box30492_5_gram4_run0_eq (run_from_eq row30492Orientation.signs 32 12 0xb0a6a09490b3b063a063a953b65395b263b290b260b2b982b682b5824082b372b652a961a361b0614051a041312042b921b9b5a8b4a85398329832b7b297b19792b6a896b395b285a37591a480939783a563a1635063a953 box30492_5_gram4_run32_eq (box30492_5_gram4_run64_eq))

def box30492_5_gram4 : Tree 12 := .close 76 0xb0a6a09490b3b063a063a953b65395b263b290b260b2b982b682b5824082b372b652a961a361b0614051a041312042b921b9b5a8b4a85398329832b7b297b19792b6a896b395b285a37591a480939783a563a1635063a953a753715361538792b5927592b982b6829582b08290826082408242803160b5a863985398b297a8969586a386928642856185a37587658265816376b2b6826052
private theorem box30492_5_gram4_checked : box30492_5_gram4.checkToFrom row30492Orientation.signs (fun _ => false) box30492_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box30492_5_gram4_run (by decide +kernel)

private def box30492_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram3_right.bind (run row30492Orientation.signs 32 0x31a6a375a15475a3a563a7536153756254a1a3617631a531316071b9a375b1a491a4a154a563a163a75371536153b982b48254826082a3614280316063985398b29795869286428561858265816380636082))).map Grid.toRows)
private def box30492_5_gram5_run0 : Option (Grid 12) := box30492_5_gram5_run0Rows.map Grid.ofRows
private theorem box30492_5_gram5_run0_eq : (box30492_5_gram3_right.bind (run row30492Orientation.signs 32 0x31a6a375a15475a3a563a7536153756254a1a3617631a531316071b9a375b1a491a4a154a563a163a75371536153b982b48254826082a3614280316063985398b29795869286428561858265816380636082)) = box30492_5_gram5_run0 := by decide +kernel

private def box30492_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram5_run0.bind (run row30492Orientation.signs 9 0x31a6a375a15475a3a563a7536153756254a1))).map Grid.toRows)
private def box30492_5_gram5_run32 : Option (Grid 12) := box30492_5_gram5_run32Rows.map Grid.ofRows
private theorem box30492_5_gram5_run32_eq : (box30492_5_gram5_run0.bind (run row30492Orientation.signs 9 0x31a6a375a15475a3a563a7536153756254a1)) = box30492_5_gram5_run32 := by decide +kernel

private theorem box30492_5_gram5_run : box30492_5_gram3_right.bind (run row30492Orientation.signs 41 0x31a6a375a15475a3a563a7536153756254a1a3617631a531316071b9a375b1a491a4a154a563a163a75371536153b982b48254826082a3614280316063985398b29795869286428561858265816380636082) = box30492_5_gram5_run32 :=
  run_from_eq row30492Orientation.signs 32 9 0x31a6a375a15475a3a563a7536153756254a1a3617631a531316071b9a375b1a491a4a154a563a163a75371536153b982b48254826082a3614280316063985398b29795869286428561858265816380636082 box30492_5_gram5_run0_eq (box30492_5_gram5_run32_eq)

def box30492_5_gram5 : Tree 12 := .close 41 0x31a6a375a15475a3a563a7536153756254a1a3617631a531316071b9a375b1a491a4a154a563a163a75371536153b982b48254826082a3614280316063985398b29795869286428561858265816380636082
private theorem box30492_5_gram5_checked : box30492_5_gram5.checkToFrom row30492Orientation.signs (fun _ => false) box30492_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box30492_5_gram5_run (by decide +kernel)

def box30492_5_gram3 : Tree 12 := .split 35 0xa9b7a753a361a3755063a7536153a361316061536052316050636153605250637653b9827130a3b8b3985398b297b982958250824251403131602130639832989586a3868265 6 8 (-145955191433004) box30492_5_gram4 box30492_5_gram5
private theorem box30492_5_gram3_checked : box30492_5_gram3.checkToFrom row30492Orientation.signs (fun _ => false) box30492_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30492_5_gram3_run box30492_5_gram3_left_eq box30492_5_gram3_right_eq box30492_5_gram4_checked box30492_5_gram5_checked

def box30492_5_gram1 : Tree 12 := .split 0 0x0 6 8 (-166094772451017) box30492_5_gram2 box30492_5_gram3
private theorem box30492_5_gram1_checked : box30492_5_gram1.checkToFrom row30492Orientation.signs (fun _ => false) box30492_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30492_5_gram1_run box30492_5_gram1_left_eq box30492_5_gram1_right_eq box30492_5_gram2_checked box30492_5_gram3_checked

private def box30492_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram0_right.bind (run row30492Orientation.signs 3 0x408664856480))).map Grid.toRows)
private def box30492_5_gram6_run0 : Option (Grid 12) := box30492_5_gram6_run0Rows.map Grid.ofRows
private theorem box30492_5_gram6_run0_eq : (box30492_5_gram0_right.bind (run row30492Orientation.signs 3 0x408664856480)) = box30492_5_gram6_run0 := by decide +kernel

private theorem box30492_5_gram6_run : box30492_5_gram0_right.bind (run row30492Orientation.signs 3 0x408664856480) = box30492_5_gram6_run0 :=
  box30492_5_gram6_run0_eq

private def box30492_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_5_gram6_run0 0 0 6 8 (-88562031424712) false).map Grid.toRows)
private def box30492_5_gram6_left : Option (Grid 12) := box30492_5_gram6_leftRows.map Grid.ofRows
private theorem box30492_5_gram6_left_eq : splitChild? row30492Orientation.signs box30492_5_gram6_run0 0 0 6 8 (-88562031424712) false = box30492_5_gram6_left := by decide +kernel

private def box30492_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30492Orientation.signs box30492_5_gram6_run0 0 0 6 8 (-88562031424712) true).map Grid.toRows)
private def box30492_5_gram6_right : Option (Grid 12) := box30492_5_gram6_rightRows.map Grid.ofRows
private theorem box30492_5_gram6_right_eq : splitChild? row30492Orientation.signs box30492_5_gram6_run0 0 0 6 8 (-88562031424712) true = box30492_5_gram6_right := by decide +kernel

private def box30492_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram6_left.bind (run row30492Orientation.signs 32 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854a154815481635063a753715361537492b982b4826482408275626052a39184515041763195314280316074b971b9a3b8b4a8b3985398b297b19754969185a96481638063506371536153b982b4826482608240828451a041953142803160b184a1848163806360824082713031206398539832989586a3864286218682654280))).map Grid.toRows)
private def box30492_5_gram7_run0 : Option (Grid 12) := box30492_5_gram7_run0Rows.map Grid.ofRows
private theorem box30492_5_gram7_run0_eq : (box30492_5_gram6_left.bind (run row30492Orientation.signs 32 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854a154815481635063a753715361537492b982b4826482408275626052a39184515041763195314280316074b971b9a3b8b4a8b3985398b297b19754969185a96481638063506371536153b982b4826482608240828451a041953142803160b184a1848163806360824082713031206398539832989586a3864286218682654280)) = box30492_5_gram7_run0 := by decide +kernel

private def box30492_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram7_run0.bind (run row30492Orientation.signs 32 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854a154815481635063a753715361537492b982b4826482408275626052a39184515041763195314280316074b971b9a3b8b4a8b3985398b297b19754969185a964))).map Grid.toRows)
private def box30492_5_gram7_run32 : Option (Grid 12) := box30492_5_gram7_run32Rows.map Grid.ofRows
private theorem box30492_5_gram7_run32_eq : (box30492_5_gram7_run0.bind (run row30492Orientation.signs 32 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854a154815481635063a753715361537492b982b4826482408275626052a39184515041763195314280316074b971b9a3b8b4a8b3985398b297b19754969185a964)) = box30492_5_gram7_run32 := by decide +kernel

private def box30492_5_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram7_run32.bind (run row30492Orientation.signs 32 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854))).map Grid.toRows)
private def box30492_5_gram7_run64 : Option (Grid 12) := box30492_5_gram7_run64Rows.map Grid.ofRows
private theorem box30492_5_gram7_run64_eq : (box30492_5_gram7_run32.bind (run row30492Orientation.signs 32 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854)) = box30492_5_gram7_run64 := by decide +kernel

private def box30492_5_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram7_run64.bind (run row30492Orientation.signs 29 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185))).map Grid.toRows)
private def box30492_5_gram7_run96 : Option (Grid 12) := box30492_5_gram7_run96Rows.map Grid.ofRows
private theorem box30492_5_gram7_run96_eq : (box30492_5_gram7_run64.bind (run row30492Orientation.signs 29 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185)) = box30492_5_gram7_run96 := by decide +kernel

private theorem box30492_5_gram7_run : box30492_5_gram6_left.bind (run row30492Orientation.signs 125 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854a154815481635063a753715361537492b982b4826482408275626052a39184515041763195314280316074b971b9a3b8b4a8b3985398b297b19754969185a96481638063506371536153b982b4826482608240828451a041953142803160b184a1848163806360824082713031206398539832989586a3864286218682654280) = box30492_5_gram7_run96 :=
  run_from_eq row30492Orientation.signs 32 93 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854a154815481635063a753715361537492b982b4826482408275626052a39184515041763195314280316074b971b9a3b8b4a8b3985398b297b19754969185a96481638063506371536153b982b4826482608240828451a041953142803160b184a1848163806360824082713031206398539832989586a3864286218682654280 box30492_5_gram7_run0_eq (run_from_eq row30492Orientation.signs 32 61 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854a154815481635063a753715361537492b982b4826482408275626052a39184515041763195314280316074b971b9a3b8b4a8b3985398b297b19754969185a964 box30492_5_gram7_run32_eq (run_from_eq row30492Orientation.signs 32 29 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854 box30492_5_gram7_run64_eq (box30492_5_gram7_run96_eq)))

def box30492_5_gram7 : Tree 12 := .close 125 0xa1b8a8b7b19771a59174a1548154a78397837183a5637492b98287425481a3618451a8318731a5314280a860316074ba71b9b4a85398b2976185a375a854a15481549783a563a16381638063a75371536153b482756260528742a361a06184515041763195314280316074ba5398549691856185a375a084a854a154815481635063a753715361537492b982b4826482408275626052a39184515041763195314280316074b971b9a3b8b4a8b3985398b297b19754969185a96481638063506371536153b982b4826482608240828451a041953142803160b184a1848163806360824082713031206398539832989586a3864286218682654280
private theorem box30492_5_gram7_checked : box30492_5_gram7.checkToFrom row30492Orientation.signs (fun _ => false) box30492_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box30492_5_gram7_run (by decide +kernel)

private def box30492_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30492_5_gram6_right.bind (run row30492Orientation.signs 9 0x842042864086648582658063869164808160))).map Grid.toRows)
private def box30492_5_gram8_run0 : Option (Grid 12) := box30492_5_gram8_run0Rows.map Grid.ofRows
private theorem box30492_5_gram8_run0_eq : (box30492_5_gram6_right.bind (run row30492Orientation.signs 9 0x842042864086648582658063869164808160)) = box30492_5_gram8_run0 := by decide +kernel

private theorem box30492_5_gram8_run : box30492_5_gram6_right.bind (run row30492Orientation.signs 9 0x842042864086648582658063869164808160) = box30492_5_gram8_run0 :=
  box30492_5_gram8_run0_eq

def box30492_5_gram8 : Tree 12 := .close 9 0x842042864086648582658063869164808160
private theorem box30492_5_gram8_checked : box30492_5_gram8.checkToFrom row30492Orientation.signs (fun _ => false) box30492_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box30492_5_gram8_run (by decide +kernel)

def box30492_5_gram6 : Tree 12 := .split 3 0x408664856480 6 8 (-88562031424712) box30492_5_gram7 box30492_5_gram8
private theorem box30492_5_gram6_checked : box30492_5_gram6.checkToFrom row30492Orientation.signs (fun _ => false) box30492_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30492_5_gram6_run box30492_5_gram6_left_eq box30492_5_gram6_right_eq box30492_5_gram7_checked box30492_5_gram8_checked

def box30492_5_gram0 : Tree 12 := .split 11 0xa154815454a8b184a854b072b5a854a8b297a8545481 6 8 (-125815610414991) box30492_5_gram1 box30492_5_gram6
private theorem box30492_5_gram0_checked : box30492_5_gram0.checkToFrom row30492Orientation.signs (fun _ => false) box30492_5_start = true :=
  Tree.checkToFrom_split_eq box30492_5_gram0_run box30492_5_gram0_left_eq box30492_5_gram0_right_eq box30492_5_gram1_checked box30492_5_gram6_checked

def box30492_5 : CoherenceTree 12 := .box box30492_5_gram0

theorem box30492_5_checked : box30492_5.withAngles row30492Pattern row30492Orientation.signs row30492Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30492Pattern) (s := row30492Orientation.signs) (cuts := row30492Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30492_5_gram0)
    box30492_5_start_eq box30492_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
