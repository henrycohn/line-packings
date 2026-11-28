module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram597_run : box27686_12_gram583_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram583_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram583_right

private def box27686_12_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram583_right 0 0 1 7 (-43329746641928) false).map Grid.toRows)
private def box27686_12_gram597_left : Option (Grid 12) := box27686_12_gram597_leftRows.map Grid.ofRows
private theorem box27686_12_gram597_left_eq : splitChild? row27686Orientation.signs box27686_12_gram583_right 0 0 1 7 (-43329746641928) false = box27686_12_gram597_left := by decide +kernel

private def box27686_12_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram583_right 0 0 1 7 (-43329746641928) true).map Grid.toRows)
private def box27686_12_gram597_right : Option (Grid 12) := box27686_12_gram597_rightRows.map Grid.ofRows
private theorem box27686_12_gram597_right_eq : splitChild? row27686Orientation.signs box27686_12_gram583_right 0 0 1 7 (-43329746641928) true = box27686_12_gram597_right := by decide +kernel

private def box27686_12_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram597_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_12_gram598_run0 : Option (Grid 12) := box27686_12_gram598_run0Rows.map Grid.ofRows
private theorem box27686_12_gram598_run0_eq : (box27686_12_gram597_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_12_gram598_run0 := by decide +kernel

private theorem box27686_12_gram598_run : box27686_12_gram597_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_12_gram598_run0 :=
  box27686_12_gram598_run0_eq

private def box27686_12_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram598_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram598_left : Option (Grid 12) := box27686_12_gram598_leftRows.map Grid.ofRows
private theorem box27686_12_gram598_left_eq : splitChild? row27686Orientation.signs box27686_12_gram598_run0 0 0 1 10 (89861023753827) false = box27686_12_gram598_left := by decide +kernel

private def box27686_12_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram598_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram598_right : Option (Grid 12) := box27686_12_gram598_rightRows.map Grid.ofRows
private theorem box27686_12_gram598_right_eq : splitChild? row27686Orientation.signs box27686_12_gram598_run0 0 0 1 10 (89861023753827) true = box27686_12_gram598_right := by decide +kernel

private def box27686_12_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram598_left.bind (run row27686Orientation.signs 32 0x8174849387a143914371a187718491748174917387a1978198718471874197318490984071849174817497839173807387a18091847190314031849098109174819397839173807387a184a14391809190314031981091748193978384739173807387a18091437198109174819397839173807387a14391809191809810917497839810917497838173807387a1984084a78173807387a1a471))).map Grid.toRows)
private def box27686_12_gram599_run0 : Option (Grid 12) := box27686_12_gram599_run0Rows.map Grid.ofRows
private theorem box27686_12_gram599_run0_eq : (box27686_12_gram598_left.bind (run row27686Orientation.signs 32 0x8174849387a143914371a187718491748174917387a1978198718471874197318490984071849174817497839173807387a18091847190314031849098109174819397839173807387a184a14391809190314031981091748193978384739173807387a18091437198109174819397839173807387a14391809191809810917497839810917497838173807387a1984084a78173807387a1a471)) = box27686_12_gram599_run0 := by decide +kernel

private def box27686_12_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram599_run0.bind (run row27686Orientation.signs 32 0x8174849387a143914371a187718491748174917387a1978198718471874197318490984071849174817497839173807387a18091847190314031849098109174819397839173807387a184a14391809190314031981091748193))).map Grid.toRows)
private def box27686_12_gram599_run32 : Option (Grid 12) := box27686_12_gram599_run32Rows.map Grid.ofRows
private theorem box27686_12_gram599_run32_eq : (box27686_12_gram599_run0.bind (run row27686Orientation.signs 32 0x8174849387a143914371a187718491748174917387a1978198718471874197318490984071849174817497839173807387a18091847190314031849098109174819397839173807387a184a14391809190314031981091748193)) = box27686_12_gram599_run32 := by decide +kernel

private def box27686_12_gram599_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram599_run32.bind (run row27686Orientation.signs 13 0x8174849387a143914371a187718491748174917387a197819871))).map Grid.toRows)
private def box27686_12_gram599_run64 : Option (Grid 12) := box27686_12_gram599_run64Rows.map Grid.ofRows
private theorem box27686_12_gram599_run64_eq : (box27686_12_gram599_run32.bind (run row27686Orientation.signs 13 0x8174849387a143914371a187718491748174917387a197819871)) = box27686_12_gram599_run64 := by decide +kernel

private theorem box27686_12_gram599_run : box27686_12_gram598_left.bind (run row27686Orientation.signs 77 0x8174849387a143914371a187718491748174917387a1978198718471874197318490984071849174817497839173807387a18091847190314031849098109174819397839173807387a184a14391809190314031981091748193978384739173807387a18091437198109174819397839173807387a14391809191809810917497839810917497838173807387a1984084a78173807387a1a471) = box27686_12_gram599_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x8174849387a143914371a187718491748174917387a1978198718471874197318490984071849174817497839173807387a18091847190314031849098109174819397839173807387a184a14391809190314031981091748193978384739173807387a18091437198109174819397839173807387a14391809191809810917497839810917497838173807387a1984084a78173807387a1a471 box27686_12_gram599_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x8174849387a143914371a187718491748174917387a1978198718471874197318490984071849174817497839173807387a18091847190314031849098109174819397839173807387a184a14391809190314031981091748193 box27686_12_gram599_run32_eq (box27686_12_gram599_run64_eq))

def box27686_12_gram599 : Tree 12 := .close 77 0x8174849387a143914371a187718491748174917387a1978198718471874197318490984071849174817497839173807387a18091847190314031849098109174819397839173807387a184a14391809190314031981091748193978384739173807387a18091437198109174819397839173807387a14391809191809810917497839810917497838173807387a1984084a78173807387a1a471
private theorem box27686_12_gram599_checked : box27686_12_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram598_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram599_run (by decide +kernel)

private def box27686_12_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram598_right.bind (run row27686Orientation.signs 6 0x87a143a787a375a1a471a371))).map Grid.toRows)
private def box27686_12_gram600_run0 : Option (Grid 12) := box27686_12_gram600_run0Rows.map Grid.ofRows
private theorem box27686_12_gram600_run0_eq : (box27686_12_gram598_right.bind (run row27686Orientation.signs 6 0x87a143a787a375a1a471a371)) = box27686_12_gram600_run0 := by decide +kernel

private theorem box27686_12_gram600_run : box27686_12_gram598_right.bind (run row27686Orientation.signs 6 0x87a143a787a375a1a471a371) = box27686_12_gram600_run0 :=
  box27686_12_gram600_run0_eq

private def box27686_12_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram600_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram600_left : Option (Grid 12) := box27686_12_gram600_leftRows.map Grid.ofRows
private theorem box27686_12_gram600_left_eq : splitChild? row27686Orientation.signs box27686_12_gram600_run0 0 0 3 7 (50268882868830) false = box27686_12_gram600_left := by decide +kernel

private def box27686_12_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram600_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram600_right : Option (Grid 12) := box27686_12_gram600_rightRows.map Grid.ofRows
private theorem box27686_12_gram600_right_eq : splitChild? row27686Orientation.signs box27686_12_gram600_run0 0 0 3 7 (50268882868830) true = box27686_12_gram600_right := by decide +kernel

private def box27686_12_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram600_left.bind (run row27686Orientation.signs 28 0x8173217387a12130321091749783817387a18173217387a19840213084938473817387a1984084738173807387a140318173437170313270))).map Grid.toRows)
private def box27686_12_gram601_run0 : Option (Grid 12) := box27686_12_gram601_run0Rows.map Grid.ofRows
private theorem box27686_12_gram601_run0_eq : (box27686_12_gram600_left.bind (run row27686Orientation.signs 28 0x8173217387a12130321091749783817387a18173217387a19840213084938473817387a1984084738173807387a140318173437170313270)) = box27686_12_gram601_run0 := by decide +kernel

private theorem box27686_12_gram601_run : box27686_12_gram600_left.bind (run row27686Orientation.signs 28 0x8173217387a12130321091749783817387a18173217387a19840213084938473817387a1984084738173807387a140318173437170313270) = box27686_12_gram601_run0 :=
  box27686_12_gram601_run0_eq

private def box27686_12_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram601_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram601_left : Option (Grid 12) := box27686_12_gram601_leftRows.map Grid.ofRows
private theorem box27686_12_gram601_left_eq : splitChild? row27686Orientation.signs box27686_12_gram601_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram601_left := by decide +kernel

private def box27686_12_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram601_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram601_right : Option (Grid 12) := box27686_12_gram601_rightRows.map Grid.ofRows
private theorem box27686_12_gram601_right_eq : splitChild? row27686Orientation.signs box27686_12_gram601_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram601_right := by decide +kernel

private def box27686_12_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram601_left.bind (run row27686Orientation.signs 32 0xa980a910a098a087a97491749783a0839873807387a18091a4818741973190318490984091748193978398739173807387a18091847197319031403191748493978384739173817387a19871a471a371437197317031))).map Grid.toRows)
private def box27686_12_gram602_run0 : Option (Grid 12) := box27686_12_gram602_run0Rows.map Grid.ofRows
private theorem box27686_12_gram602_run0_eq : (box27686_12_gram601_left.bind (run row27686Orientation.signs 32 0xa980a910a098a087a97491749783a0839873807387a18091a4818741973190318490984091748193978398739173807387a18091847197319031403191748493978384739173817387a19871a471a371437197317031)) = box27686_12_gram602_run0 := by decide +kernel

private def box27686_12_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram602_run0.bind (run row27686Orientation.signs 11 0xa980a910a098a087a97491749783a0839873807387a1))).map Grid.toRows)
private def box27686_12_gram602_run32 : Option (Grid 12) := box27686_12_gram602_run32Rows.map Grid.ofRows
private theorem box27686_12_gram602_run32_eq : (box27686_12_gram602_run0.bind (run row27686Orientation.signs 11 0xa980a910a098a087a97491749783a0839873807387a1)) = box27686_12_gram602_run32 := by decide +kernel

private theorem box27686_12_gram602_run : box27686_12_gram601_left.bind (run row27686Orientation.signs 43 0xa980a910a098a087a97491749783a0839873807387a18091a4818741973190318490984091748193978398739173807387a18091847197319031403191748493978384739173817387a19871a471a371437197317031) = box27686_12_gram602_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa980a910a098a087a97491749783a0839873807387a18091a4818741973190318490984091748193978398739173807387a18091847197319031403191748493978384739173817387a19871a471a371437197317031 box27686_12_gram602_run0_eq (box27686_12_gram602_run32_eq)

def box27686_12_gram602 : Tree 12 := .close 43 0xa980a910a098a087a97491749783a0839873807387a18091a4818741973190318490984091748193978398739173807387a18091847197319031403191748493978384739173817387a19871a471a371437197317031
private theorem box27686_12_gram602_checked : box27686_12_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram601_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram602_run (by decide +kernel)

private def box27686_12_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram601_right.bind (run row27686Orientation.signs 32 0xa965a97496a3a67395737563a6536352763295719731321063b996b8b398a974917497835273635287a18621984091402130321061a5957482735273817321738073a653635287a1847153718741973140312130632032108493a9838473527381732173607287a175a1a471a371537143717031213098103210))).map Grid.toRows)
private def box27686_12_gram603_run0 : Option (Grid 12) := box27686_12_gram603_run0Rows.map Grid.ofRows
private theorem box27686_12_gram603_run0_eq : (box27686_12_gram601_right.bind (run row27686Orientation.signs 32 0xa965a97496a3a67395737563a6536352763295719731321063b996b8b398a974917497835273635287a18621984091402130321061a5957482735273817321738073a653635287a1847153718741973140312130632032108493a9838473527381732173607287a175a1a471a371537143717031213098103210)) = box27686_12_gram603_run0 := by decide +kernel

private def box27686_12_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram603_run0.bind (run row27686Orientation.signs 29 0xa965a97496a3a67395737563a6536352763295719731321063b996b8b398a974917497835273635287a18621984091402130321061a595748273))).map Grid.toRows)
private def box27686_12_gram603_run32 : Option (Grid 12) := box27686_12_gram603_run32Rows.map Grid.ofRows
private theorem box27686_12_gram603_run32_eq : (box27686_12_gram603_run0.bind (run row27686Orientation.signs 29 0xa965a97496a3a67395737563a6536352763295719731321063b996b8b398a974917497835273635287a18621984091402130321061a595748273)) = box27686_12_gram603_run32 := by decide +kernel

private theorem box27686_12_gram603_run : box27686_12_gram601_right.bind (run row27686Orientation.signs 61 0xa965a97496a3a67395737563a6536352763295719731321063b996b8b398a974917497835273635287a18621984091402130321061a5957482735273817321738073a653635287a1847153718741973140312130632032108493a9838473527381732173607287a175a1a471a371537143717031213098103210) = box27686_12_gram603_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa965a97496a3a67395737563a6536352763295719731321063b996b8b398a974917497835273635287a18621984091402130321061a5957482735273817321738073a653635287a1847153718741973140312130632032108493a9838473527381732173607287a175a1a471a371537143717031213098103210 box27686_12_gram603_run0_eq (box27686_12_gram603_run32_eq)

def box27686_12_gram603 : Tree 12 := .close 61 0xa965a97496a3a67395737563a6536352763295719731321063b996b8b398a974917497835273635287a18621984091402130321061a5957482735273817321738073a653635287a1847153718741973140312130632032108493a9838473527381732173607287a175a1a471a371537143717031213098103210
private theorem box27686_12_gram603_checked : box27686_12_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram601_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram603_run (by decide +kernel)

def box27686_12_gram601 : Tree 12 := .split 28 0x8173217387a12130321091749783817387a18173217387a19840213084938473817387a1984084738173807387a140318173437170313270 1 7 (-54962565919903) box27686_12_gram602 box27686_12_gram603
private theorem box27686_12_gram601_checked : box27686_12_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram600_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram601_run box27686_12_gram601_left_eq box27686_12_gram601_right_eq box27686_12_gram602_checked box27686_12_gram603_checked

private def box27686_12_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram600_right.bind (run row27686Orientation.signs 7 0x9840849340319840847380734371))).map Grid.toRows)
private def box27686_12_gram604_run0 : Option (Grid 12) := box27686_12_gram604_run0Rows.map Grid.ofRows
private theorem box27686_12_gram604_run0_eq : (box27686_12_gram600_right.bind (run row27686Orientation.signs 7 0x9840849340319840847380734371)) = box27686_12_gram604_run0 := by decide +kernel

private theorem box27686_12_gram604_run : box27686_12_gram600_right.bind (run row27686Orientation.signs 7 0x9840849340319840847380734371) = box27686_12_gram604_run0 :=
  box27686_12_gram604_run0_eq

private def box27686_12_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram604_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram604_left : Option (Grid 12) := box27686_12_gram604_leftRows.map Grid.ofRows
private theorem box27686_12_gram604_left_eq : splitChild? row27686Orientation.signs box27686_12_gram604_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram604_left := by decide +kernel

private def box27686_12_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram604_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram604_right : Option (Grid 12) := box27686_12_gram604_rightRows.map Grid.ofRows
private theorem box27686_12_gram604_right_eq : splitChild? row27686Orientation.signs box27686_12_gram604_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram604_right := by decide +kernel

private def box27686_12_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram604_left.bind (run row27686Orientation.signs 32 0x8431849098104310409884a781a7a48771849174817497839873807387a184a18091874197319031917484938193978391739843847187414031917484939783847387a1a47143717031))).map Grid.toRows)
private def box27686_12_gram605_run0 : Option (Grid 12) := box27686_12_gram605_run0Rows.map Grid.ofRows
private theorem box27686_12_gram605_run0_eq : (box27686_12_gram604_left.bind (run row27686Orientation.signs 32 0x8431849098104310409884a781a7a48771849174817497839873807387a184a18091874197319031917484938193978391739843847187414031917484939783847387a1a47143717031)) = box27686_12_gram605_run0 := by decide +kernel

private def box27686_12_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram605_run0.bind (run row27686Orientation.signs 5 0x84318490981043104098))).map Grid.toRows)
private def box27686_12_gram605_run32 : Option (Grid 12) := box27686_12_gram605_run32Rows.map Grid.ofRows
private theorem box27686_12_gram605_run32_eq : (box27686_12_gram605_run0.bind (run row27686Orientation.signs 5 0x84318490981043104098)) = box27686_12_gram605_run32 := by decide +kernel

private theorem box27686_12_gram605_run : box27686_12_gram604_left.bind (run row27686Orientation.signs 37 0x8431849098104310409884a781a7a48771849174817497839873807387a184a18091874197319031917484938193978391739843847187414031917484939783847387a1a47143717031) = box27686_12_gram605_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x8431849098104310409884a781a7a48771849174817497839873807387a184a18091874197319031917484938193978391739843847187414031917484939783847387a1a47143717031 box27686_12_gram605_run0_eq (box27686_12_gram605_run32_eq)

def box27686_12_gram605 : Tree 12 := .close 37 0x8431849098104310409884a781a7a48771849174817497839873807387a184a18091874197319031917484938193978391739843847187414031917484939783847387a1a47143717031
private theorem box27686_12_gram605_checked : box27686_12_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram604_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram605_run (by decide +kernel)

private def box27686_12_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram604_right.bind (run row27686Orientation.signs 32 0xb265b2735273b7635263765363527632b781b571874184909840321063b996b8b398b1988091b781903186219840b198b19761a5b1849174b193819397838273917321738073a653635287a1b7818471874197319031b398b794b1849174b193819397835273637287a187419840321091748193978321737653984363728471874184a0914032108493217380737653637287a153714031327098108173a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram606_run0 : Option (Grid 12) := box27686_12_gram606_run0Rows.map Grid.ofRows
private theorem box27686_12_gram606_run0_eq : (box27686_12_gram604_right.bind (run row27686Orientation.signs 32 0xb265b2735273b7635263765363527632b781b571874184909840321063b996b8b398b1988091b781903186219840b198b19761a5b1849174b193819397838273917321738073a653635287a1b7818471874197319031b398b794b1849174b193819397835273637287a187419840321091748193978321737653984363728471874184a0914032108493217380737653637287a153714031327098108173a0738073914387a175a1a471a37143717031)) = box27686_12_gram606_run0 := by decide +kernel

private def box27686_12_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram606_run0.bind (run row27686Orientation.signs 32 0xb265b2735273b7635263765363527632b781b571874184909840321063b996b8b398b1988091b781903186219840b198b19761a5b1849174b193819397838273917321738073a653635287a1b7818471874197319031b398b794b1849174b193819397835273637287a1874198403210))).map Grid.toRows)
private def box27686_12_gram606_run32 : Option (Grid 12) := box27686_12_gram606_run32Rows.map Grid.ofRows
private theorem box27686_12_gram606_run32_eq : (box27686_12_gram606_run0.bind (run row27686Orientation.signs 32 0xb265b2735273b7635263765363527632b781b571874184909840321063b996b8b398b1988091b781903186219840b198b19761a5b1849174b193819397838273917321738073a653635287a1b7818471874197319031b398b794b1849174b193819397835273637287a1874198403210)) = box27686_12_gram606_run32 := by decide +kernel

private def box27686_12_gram606_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram606_run32.bind (run row27686Orientation.signs 24 0xb265b2735273b7635263765363527632b781b571874184909840321063b996b8b398b1988091b781903186219840b198))).map Grid.toRows)
private def box27686_12_gram606_run64 : Option (Grid 12) := box27686_12_gram606_run64Rows.map Grid.ofRows
private theorem box27686_12_gram606_run64_eq : (box27686_12_gram606_run32.bind (run row27686Orientation.signs 24 0xb265b2735273b7635263765363527632b781b571874184909840321063b996b8b398b1988091b781903186219840b198)) = box27686_12_gram606_run64 := by decide +kernel

private theorem box27686_12_gram606_run : box27686_12_gram604_right.bind (run row27686Orientation.signs 88 0xb265b2735273b7635263765363527632b781b571874184909840321063b996b8b398b1988091b781903186219840b198b19761a5b1849174b193819397838273917321738073a653635287a1b7818471874197319031b398b794b1849174b193819397835273637287a187419840321091748193978321737653984363728471874184a0914032108493217380737653637287a153714031327098108173a0738073914387a175a1a471a37143717031) = box27686_12_gram606_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0xb265b2735273b7635263765363527632b781b571874184909840321063b996b8b398b1988091b781903186219840b198b19761a5b1849174b193819397838273917321738073a653635287a1b7818471874197319031b398b794b1849174b193819397835273637287a187419840321091748193978321737653984363728471874184a0914032108493217380737653637287a153714031327098108173a0738073914387a175a1a471a37143717031 box27686_12_gram606_run0_eq (run_from_eq row27686Orientation.signs 32 24 0xb265b2735273b7635263765363527632b781b571874184909840321063b996b8b398b1988091b781903186219840b198b19761a5b1849174b193819397838273917321738073a653635287a1b7818471874197319031b398b794b1849174b193819397835273637287a1874198403210 box27686_12_gram606_run32_eq (box27686_12_gram606_run64_eq))

def box27686_12_gram606 : Tree 12 := .close 88 0xb265b2735273b7635263765363527632b781b571874184909840321063b996b8b398b1988091b781903186219840b198b19761a5b1849174b193819397838273917321738073a653635287a1b7818471874197319031b398b794b1849174b193819397835273637287a187419840321091748193978321737653984363728471874184a0914032108493217380737653637287a153714031327098108173a0738073914387a175a1a471a37143717031
private theorem box27686_12_gram606_checked : box27686_12_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram604_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram606_run (by decide +kernel)

def box27686_12_gram604 : Tree 12 := .split 7 0x9840849340319840847380734371 1 7 (-54962565919903) box27686_12_gram605 box27686_12_gram606
private theorem box27686_12_gram604_checked : box27686_12_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram600_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram604_run box27686_12_gram604_left_eq box27686_12_gram604_right_eq box27686_12_gram605_checked box27686_12_gram606_checked

def box27686_12_gram600 : Tree 12 := .split 6 0x87a143a787a375a1a471a371 3 7 (50268882868830) box27686_12_gram601 box27686_12_gram604
private theorem box27686_12_gram600_checked : box27686_12_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram598_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram600_run box27686_12_gram600_left_eq box27686_12_gram600_right_eq box27686_12_gram601_checked box27686_12_gram604_checked

def box27686_12_gram598 : Tree 12 := .split 2 0x84717031 1 10 (89861023753827) box27686_12_gram599 box27686_12_gram600
private theorem box27686_12_gram598_checked : box27686_12_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram597_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram598_run box27686_12_gram598_left_eq box27686_12_gram598_right_eq box27686_12_gram599_checked box27686_12_gram600_checked

private def box27686_12_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram597_right.bind (run row27686Orientation.signs 16 0x6372321021303210217321303210217321303210217321303210217354714371))).map Grid.toRows)
private def box27686_12_gram607_run0 : Option (Grid 12) := box27686_12_gram607_run0Rows.map Grid.ofRows
private theorem box27686_12_gram607_run0_eq : (box27686_12_gram597_right.bind (run row27686Orientation.signs 16 0x6372321021303210217321303210217321303210217321303210217354714371)) = box27686_12_gram607_run0 := by decide +kernel

private theorem box27686_12_gram607_run : box27686_12_gram597_right.bind (run row27686Orientation.signs 16 0x6372321021303210217321303210217321303210217321303210217354714371) = box27686_12_gram607_run0 :=
  box27686_12_gram607_run0_eq

private def box27686_12_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram607_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram607_left : Option (Grid 12) := box27686_12_gram607_leftRows.map Grid.ofRows
private theorem box27686_12_gram607_left_eq : splitChild? row27686Orientation.signs box27686_12_gram607_run0 0 0 1 10 (89861023753827) false = box27686_12_gram607_left := by decide +kernel

private def box27686_12_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram607_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram607_right : Option (Grid 12) := box27686_12_gram607_rightRows.map Grid.ofRows
private theorem box27686_12_gram607_right_eq : splitChild? row27686Orientation.signs box27686_12_gram607_run0 0 0 1 10 (89861023753827) true = box27686_12_gram607_right := by decide +kernel

private def box27686_12_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram607_left.bind (run row27686Orientation.signs 6 0x765387a15371817387a175a1))).map Grid.toRows)
private def box27686_12_gram608_run0 : Option (Grid 12) := box27686_12_gram608_run0Rows.map Grid.ofRows
private theorem box27686_12_gram608_run0_eq : (box27686_12_gram607_left.bind (run row27686Orientation.signs 6 0x765387a15371817387a175a1)) = box27686_12_gram608_run0 := by decide +kernel

private theorem box27686_12_gram608_run : box27686_12_gram607_left.bind (run row27686Orientation.signs 6 0x765387a15371817387a175a1) = box27686_12_gram608_run0 :=
  box27686_12_gram608_run0_eq

private def box27686_12_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram608_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram608_left : Option (Grid 12) := box27686_12_gram608_leftRows.map Grid.ofRows
private theorem box27686_12_gram608_left_eq : splitChild? row27686Orientation.signs box27686_12_gram608_run0 0 0 3 7 (50268882868830) false = box27686_12_gram608_left := by decide +kernel

private def box27686_12_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram608_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram608_right : Option (Grid 12) := box27686_12_gram608_rightRows.map Grid.ofRows
private theorem box27686_12_gram608_right_eq : splitChild? row27686Orientation.signs box27686_12_gram608_run0 0 0 3 7 (50268882868830) true = box27686_12_gram608_right := by decide +kernel

private def box27686_12_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram608_left.bind (run row27686Orientation.signs 32 0x716561736382763286718261762163216387618761758273763287a1321063a8a68585738173635287a18571a62186212130321061a5a2738273527381732173a653635287a121303210527381732173a3715371))).map Grid.toRows)
private def box27686_12_gram609_run0 : Option (Grid 12) := box27686_12_gram609_run0Rows.map Grid.ofRows
private theorem box27686_12_gram609_run0_eq : (box27686_12_gram608_left.bind (run row27686Orientation.signs 32 0x716561736382763286718261762163216387618761758273763287a1321063a8a68585738173635287a18571a62186212130321061a5a2738273527381732173a653635287a121303210527381732173a3715371)) = box27686_12_gram609_run0 := by decide +kernel

private def box27686_12_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram609_run0.bind (run row27686Orientation.signs 10 0x7165617363827632867182617621632163876187))).map Grid.toRows)
private def box27686_12_gram609_run32 : Option (Grid 12) := box27686_12_gram609_run32Rows.map Grid.ofRows
private theorem box27686_12_gram609_run32_eq : (box27686_12_gram609_run0.bind (run row27686Orientation.signs 10 0x7165617363827632867182617621632163876187)) = box27686_12_gram609_run32 := by decide +kernel

private theorem box27686_12_gram609_run : box27686_12_gram608_left.bind (run row27686Orientation.signs 42 0x716561736382763286718261762163216387618761758273763287a1321063a8a68585738173635287a18571a62186212130321061a5a2738273527381732173a653635287a121303210527381732173a3715371) = box27686_12_gram609_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x716561736382763286718261762163216387618761758273763287a1321063a8a68585738173635287a18571a62186212130321061a5a2738273527381732173a653635287a121303210527381732173a3715371 box27686_12_gram609_run0_eq (box27686_12_gram609_run32_eq)

def box27686_12_gram609 : Tree 12 := .close 42 0x716561736382763286718261762163216387618761758273763287a1321063a8a68585738173635287a18571a62186212130321061a5a2738273527381732173a653635287a121303210527381732173a3715371
private theorem box27686_12_gram609_checked : box27686_12_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram608_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram609_run (by decide +kernel)

private def box27686_12_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram608_right.bind (run row27686Orientation.signs 14 0x98303210527381738073703287a12130632032108173217360727031))).map Grid.toRows)
private def box27686_12_gram610_run0 : Option (Grid 12) := box27686_12_gram610_run0Rows.map Grid.ofRows
private theorem box27686_12_gram610_run0_eq : (box27686_12_gram608_right.bind (run row27686Orientation.signs 14 0x98303210527381738073703287a12130632032108173217360727031)) = box27686_12_gram610_run0 := by decide +kernel

private theorem box27686_12_gram610_run : box27686_12_gram608_right.bind (run row27686Orientation.signs 14 0x98303210527381738073703287a12130632032108173217360727031) = box27686_12_gram610_run0 :=
  box27686_12_gram610_run0_eq

private def box27686_12_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram610_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram610_left : Option (Grid 12) := box27686_12_gram610_leftRows.map Grid.ofRows
private theorem box27686_12_gram610_left_eq : splitChild? row27686Orientation.signs box27686_12_gram610_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram610_left := by decide +kernel

private def box27686_12_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram610_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram610_right : Option (Grid 12) := box27686_12_gram610_rightRows.map Grid.ofRows
private theorem box27686_12_gram610_right_eq : splitChild? row27686Orientation.signs box27686_12_gram610_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram610_right := by decide +kernel

private def box27686_12_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram610_left.bind (run row27686Orientation.signs 32 0x409898b696a5a97486739573635276329871957184719541973190314031a621918061a996b863a861a5a685a974987491748493a9839783857352738073a6537653635287a184a198718571537143719731862184a743a786a561a5917497838573a273827352738173a653635287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_12_gram611_run0 : Option (Grid 12) := box27686_12_gram611_run0Rows.map Grid.ofRows
private theorem box27686_12_gram611_run0_eq : (box27686_12_gram610_left.bind (run row27686Orientation.signs 32 0x409898b696a5a97486739573635276329871957184719541973190314031a621918061a996b863a861a5a685a974987491748493a9839783857352738073a6537653635287a184a198718571537143719731862184a743a786a561a5917497838573a273827352738173a653635287a175a1a471a37153717031)) = box27686_12_gram611_run0 := by decide +kernel

private def box27686_12_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram611_run0.bind (run row27686Orientation.signs 29 0x409898b696a5a97486739573635276329871957184719541973190314031a621918061a996b863a861a5a685a974987491748493a98397838573))).map Grid.toRows)
private def box27686_12_gram611_run32 : Option (Grid 12) := box27686_12_gram611_run32Rows.map Grid.ofRows
private theorem box27686_12_gram611_run32_eq : (box27686_12_gram611_run0.bind (run row27686Orientation.signs 29 0x409898b696a5a97486739573635276329871957184719541973190314031a621918061a996b863a861a5a685a974987491748493a98397838573)) = box27686_12_gram611_run32 := by decide +kernel

private theorem box27686_12_gram611_run : box27686_12_gram610_left.bind (run row27686Orientation.signs 61 0x409898b696a5a97486739573635276329871957184719541973190314031a621918061a996b863a861a5a685a974987491748493a9839783857352738073a6537653635287a184a198718571537143719731862184a743a786a561a5917497838573a273827352738173a653635287a175a1a471a37153717031) = box27686_12_gram611_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x409898b696a5a97486739573635276329871957184719541973190314031a621918061a996b863a861a5a685a974987491748493a9839783857352738073a6537653635287a184a198718571537143719731862184a743a786a561a5917497838573a273827352738173a653635287a175a1a471a37153717031 box27686_12_gram611_run0_eq (box27686_12_gram611_run32_eq)

def box27686_12_gram611 : Tree 12 := .close 61 0x409898b696a5a97486739573635276329871957184719541973190314031a621918061a996b863a861a5a685a974987491748493a9839783857352738073a6537653635287a184a198718571537143719731862184a743a786a561a5917497838573a273827352738173a653635287a175a1a471a37153717031
private theorem box27686_12_gram611_checked : box27686_12_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram610_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram611_run (by decide +kernel)

private def box27686_12_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram610_right.bind (run row27686Orientation.signs 32 0x218661758265867361826352763287a1321063a8a6858573827352738173a653635287a1537186212130321061a58273527381732173a653635287a175a1a371))).map Grid.toRows)
private def box27686_12_gram612_run0 : Option (Grid 12) := box27686_12_gram612_run0Rows.map Grid.ofRows
private theorem box27686_12_gram612_run0_eq : (box27686_12_gram610_right.bind (run row27686Orientation.signs 32 0x218661758265867361826352763287a1321063a8a6858573827352738173a653635287a1537186212130321061a58273527381732173a653635287a175a1a371)) = box27686_12_gram612_run0 := by decide +kernel

private theorem box27686_12_gram612_run : box27686_12_gram610_right.bind (run row27686Orientation.signs 32 0x218661758265867361826352763287a1321063a8a6858573827352738173a653635287a1537186212130321061a58273527381732173a653635287a175a1a371) = box27686_12_gram612_run0 :=
  box27686_12_gram612_run0_eq

def box27686_12_gram612 : Tree 12 := .close 32 0x218661758265867361826352763287a1321063a8a6858573827352738173a653635287a1537186212130321061a58273527381732173a653635287a175a1a371
private theorem box27686_12_gram612_checked : box27686_12_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram610_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram612_run (by decide +kernel)

def box27686_12_gram610 : Tree 12 := .split 14 0x98303210527381738073703287a12130632032108173217360727031 1 7 (-31696927363953) box27686_12_gram611 box27686_12_gram612
private theorem box27686_12_gram610_checked : box27686_12_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram608_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram610_run box27686_12_gram610_left_eq box27686_12_gram610_right_eq box27686_12_gram611_checked box27686_12_gram612_checked

def box27686_12_gram608 : Tree 12 := .split 6 0x765387a15371817387a175a1 3 7 (50268882868830) box27686_12_gram609 box27686_12_gram610
private theorem box27686_12_gram608_checked : box27686_12_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram607_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram608_run box27686_12_gram608_left_eq box27686_12_gram608_right_eq box27686_12_gram609_checked box27686_12_gram610_checked

private def box27686_12_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram607_right.bind (run row27686Orientation.signs 12 0x8173635287a15273817387a15371817387a175a154a1a471))).map Grid.toRows)
private def box27686_12_gram613_run0 : Option (Grid 12) := box27686_12_gram613_run0Rows.map Grid.ofRows
private theorem box27686_12_gram613_run0_eq : (box27686_12_gram607_right.bind (run row27686Orientation.signs 12 0x8173635287a15273817387a15371817387a175a154a1a471)) = box27686_12_gram613_run0 := by decide +kernel

private theorem box27686_12_gram613_run : box27686_12_gram607_right.bind (run row27686Orientation.signs 12 0x8173635287a15273817387a15371817387a175a154a1a471) = box27686_12_gram613_run0 :=
  box27686_12_gram613_run0_eq

private def box27686_12_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram613_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram613_left : Option (Grid 12) := box27686_12_gram613_leftRows.map Grid.ofRows
private theorem box27686_12_gram613_left_eq : splitChild? row27686Orientation.signs box27686_12_gram613_run0 0 0 3 7 (50268882868830) false = box27686_12_gram613_left := by decide +kernel

private def box27686_12_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram613_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram613_right : Option (Grid 12) := box27686_12_gram613_rightRows.map Grid.ofRows
private theorem box27686_12_gram613_right_eq : splitChild? row27686Orientation.signs box27686_12_gram613_run0 0 0 3 7 (50268882868830) true = box27686_12_gram613_right := by decide +kernel

private def box27686_12_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram613_left.bind (run row27686Orientation.signs 32 0x64316490964096b863b843a7b3a6ba8661a5a3826372607264a1a6817681647182614031a62186217621984063a884a743a764a561a5a273827381738073a3828732703287a182614031a621321061a5a2738173873287a18261a62186212130321061a5a2738273817387a1a6212130321061a5a2738173217387a18471a6212130321043a761a5a27381732173a653635287a1a37153717031))).map Grid.toRows)
private def box27686_12_gram614_run0 : Option (Grid 12) := box27686_12_gram614_run0Rows.map Grid.ofRows
private theorem box27686_12_gram614_run0_eq : (box27686_12_gram613_left.bind (run row27686Orientation.signs 32 0x64316490964096b863b843a7b3a6ba8661a5a3826372607264a1a6817681647182614031a62186217621984063a884a743a764a561a5a273827381738073a3828732703287a182614031a621321061a5a2738173873287a18261a62186212130321061a5a2738273817387a1a6212130321061a5a2738173217387a18471a6212130321043a761a5a27381732173a653635287a1a37153717031)) = box27686_12_gram614_run0 := by decide +kernel

private def box27686_12_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram614_run0.bind (run row27686Orientation.signs 32 0x64316490964096b863b843a7b3a6ba8661a5a3826372607264a1a6817681647182614031a62186217621984063a884a743a764a561a5a273827381738073a3828732703287a182614031a621321061a5a2738173873287a18261))).map Grid.toRows)
private def box27686_12_gram614_run32 : Option (Grid 12) := box27686_12_gram614_run32Rows.map Grid.ofRows
private theorem box27686_12_gram614_run32_eq : (box27686_12_gram614_run0.bind (run row27686Orientation.signs 32 0x64316490964096b863b843a7b3a6ba8661a5a3826372607264a1a6817681647182614031a62186217621984063a884a743a764a561a5a273827381738073a3828732703287a182614031a621321061a5a2738173873287a18261)) = box27686_12_gram614_run32 := by decide +kernel

private def box27686_12_gram614_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram614_run32.bind (run row27686Orientation.signs 13 0x64316490964096b863b843a7b3a6ba8661a5a3826372607264a1))).map Grid.toRows)
private def box27686_12_gram614_run64 : Option (Grid 12) := box27686_12_gram614_run64Rows.map Grid.ofRows
private theorem box27686_12_gram614_run64_eq : (box27686_12_gram614_run32.bind (run row27686Orientation.signs 13 0x64316490964096b863b843a7b3a6ba8661a5a3826372607264a1)) = box27686_12_gram614_run64 := by decide +kernel

private theorem box27686_12_gram614_run : box27686_12_gram613_left.bind (run row27686Orientation.signs 77 0x64316490964096b863b843a7b3a6ba8661a5a3826372607264a1a6817681647182614031a62186217621984063a884a743a764a561a5a273827381738073a3828732703287a182614031a621321061a5a2738173873287a18261a62186212130321061a5a2738273817387a1a6212130321061a5a2738173217387a18471a6212130321043a761a5a27381732173a653635287a1a37153717031) = box27686_12_gram614_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x64316490964096b863b843a7b3a6ba8661a5a3826372607264a1a6817681647182614031a62186217621984063a884a743a764a561a5a273827381738073a3828732703287a182614031a621321061a5a2738173873287a18261a62186212130321061a5a2738273817387a1a6212130321061a5a2738173217387a18471a6212130321043a761a5a27381732173a653635287a1a37153717031 box27686_12_gram614_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x64316490964096b863b843a7b3a6ba8661a5a3826372607264a1a6817681647182614031a62186217621984063a884a743a764a561a5a273827381738073a3828732703287a182614031a621321061a5a2738173873287a18261 box27686_12_gram614_run32_eq (box27686_12_gram614_run64_eq))

def box27686_12_gram614 : Tree 12 := .close 77 0x64316490964096b863b843a7b3a6ba8661a5a3826372607264a1a6817681647182614031a62186217621984063a884a743a764a561a5a273827381738073a3828732703287a182614031a621321061a5a2738173873287a18261a62186212130321061a5a2738273817387a1a6212130321061a5a2738173217387a18471a6212130321043a761a5a27381732173a653635287a1a37153717031
private theorem box27686_12_gram614_checked : box27686_12_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram613_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram614_run (by decide +kernel)

private def box27686_12_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram613_right.bind (run row27686Orientation.signs 18 0x61a5817387a1a62161a5a621213061a5a62161a5a62161a5a27381732173a6537653a371))).map Grid.toRows)
private def box27686_12_gram615_run0 : Option (Grid 12) := box27686_12_gram615_run0Rows.map Grid.ofRows
private theorem box27686_12_gram615_run0_eq : (box27686_12_gram613_right.bind (run row27686Orientation.signs 18 0x61a5817387a1a62161a5a621213061a5a62161a5a62161a5a27381732173a6537653a371)) = box27686_12_gram615_run0 := by decide +kernel

private theorem box27686_12_gram615_run : box27686_12_gram613_right.bind (run row27686Orientation.signs 18 0x61a5817387a1a62161a5a621213061a5a62161a5a62161a5a27381732173a6537653a371) = box27686_12_gram615_run0 :=
  box27686_12_gram615_run0_eq

private def box27686_12_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram615_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram615_left : Option (Grid 12) := box27686_12_gram615_leftRows.map Grid.ofRows
private theorem box27686_12_gram615_left_eq : splitChild? row27686Orientation.signs box27686_12_gram615_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram615_left := by decide +kernel

private def box27686_12_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram615_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram615_right : Option (Grid 12) := box27686_12_gram615_rightRows.map Grid.ofRows
private theorem box27686_12_gram615_right_eq : splitChild? row27686Orientation.signs box27686_12_gram615_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram615_right := by decide +kernel

private def box27686_12_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram615_left.bind (run row27686Orientation.signs 25 0x98b6967186719731984096b8914387a184a18671437140318490984084a743a761758173807387a175a1a471437170317621))).map Grid.toRows)
private def box27686_12_gram616_run0 : Option (Grid 12) := box27686_12_gram616_run0Rows.map Grid.ofRows
private theorem box27686_12_gram616_run0_eq : (box27686_12_gram615_left.bind (run row27686Orientation.signs 25 0x98b6967186719731984096b8914387a184a18671437140318490984084a743a761758173807387a175a1a471437170317621)) = box27686_12_gram616_run0 := by decide +kernel

private theorem box27686_12_gram616_run : box27686_12_gram615_left.bind (run row27686Orientation.signs 25 0x98b6967186719731984096b8914387a184a18671437140318490984084a743a761758173807387a175a1a471437170317621) = box27686_12_gram616_run0 :=
  box27686_12_gram616_run0_eq

def box27686_12_gram616 : Tree 12 := .close 25 0x98b6967186719731984096b8914387a184a18671437140318490984084a743a761758173807387a175a1a471437170317621
private theorem box27686_12_gram616_checked : box27686_12_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram615_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram616_run (by decide +kernel)

private def box27686_12_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram615_right.bind (run row27686Orientation.signs 32 0x63212130321063b8b3a6ba86218661a563758273a38287a1a681a6718671826176212130321063a8a68561758573a27382738173217387a175a1a6718671a37153717621))).map Grid.toRows)
private def box27686_12_gram617_run0 : Option (Grid 12) := box27686_12_gram617_run0Rows.map Grid.ofRows
private theorem box27686_12_gram617_run0_eq : (box27686_12_gram615_right.bind (run row27686Orientation.signs 32 0x63212130321063b8b3a6ba86218661a563758273a38287a1a681a6718671826176212130321063a8a68561758573a27382738173217387a175a1a6718671a37153717621)) = box27686_12_gram617_run0 := by decide +kernel

private def box27686_12_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram617_run0.bind (run row27686Orientation.signs 2 0x63212130))).map Grid.toRows)
private def box27686_12_gram617_run32 : Option (Grid 12) := box27686_12_gram617_run32Rows.map Grid.ofRows
private theorem box27686_12_gram617_run32_eq : (box27686_12_gram617_run0.bind (run row27686Orientation.signs 2 0x63212130)) = box27686_12_gram617_run32 := by decide +kernel

private theorem box27686_12_gram617_run : box27686_12_gram615_right.bind (run row27686Orientation.signs 34 0x63212130321063b8b3a6ba86218661a563758273a38287a1a681a6718671826176212130321063a8a68561758573a27382738173217387a175a1a6718671a37153717621) = box27686_12_gram617_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63212130321063b8b3a6ba86218661a563758273a38287a1a681a6718671826176212130321063a8a68561758573a27382738173217387a175a1a6718671a37153717621 box27686_12_gram617_run0_eq (box27686_12_gram617_run32_eq)

def box27686_12_gram617 : Tree 12 := .close 34 0x63212130321063b8b3a6ba86218661a563758273a38287a1a681a6718671826176212130321063a8a68561758573a27382738173217387a175a1a6718671a37153717621
private theorem box27686_12_gram617_checked : box27686_12_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram615_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram617_run (by decide +kernel)

def box27686_12_gram615 : Tree 12 := .split 18 0x61a5817387a1a62161a5a621213061a5a62161a5a62161a5a27381732173a6537653a371 1 7 (-31696927363953) box27686_12_gram616 box27686_12_gram617
private theorem box27686_12_gram615_checked : box27686_12_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram613_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram615_run box27686_12_gram615_left_eq box27686_12_gram615_right_eq box27686_12_gram616_checked box27686_12_gram617_checked

def box27686_12_gram613 : Tree 12 := .split 12 0x8173635287a15273817387a15371817387a175a154a1a471 3 7 (50268882868830) box27686_12_gram614 box27686_12_gram615
private theorem box27686_12_gram613_checked : box27686_12_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram607_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram613_run box27686_12_gram613_left_eq box27686_12_gram613_right_eq box27686_12_gram614_checked box27686_12_gram615_checked

def box27686_12_gram607 : Tree 12 := .split 16 0x6372321021303210217321303210217321303210217321303210217354714371 1 10 (89861023753827) box27686_12_gram608 box27686_12_gram613
private theorem box27686_12_gram607_checked : box27686_12_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram597_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram607_run box27686_12_gram607_left_eq box27686_12_gram607_right_eq box27686_12_gram608_checked box27686_12_gram613_checked

def box27686_12_gram597 : Tree 12 := .split 0 0x0 1 7 (-43329746641928) box27686_12_gram598 box27686_12_gram607
theorem box27686_12_gram597_checked : box27686_12_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram583_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram597_run box27686_12_gram597_left_eq box27686_12_gram597_right_eq box27686_12_gram598_checked box27686_12_gram607_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
