module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram1_left.bind (run row18909Orientation.signs 2 0x63979531))).map Grid.toRows)
private def box18909_10_gram2_run0 : Option (Grid 12) := box18909_10_gram2_run0Rows.map Grid.ofRows
private theorem box18909_10_gram2_run0_eq : (box18909_10_gram1_left.bind (run row18909Orientation.signs 2 0x63979531)) = box18909_10_gram2_run0 := by decide +kernel

private theorem box18909_10_gram2_run : box18909_10_gram1_left.bind (run row18909Orientation.signs 2 0x63979531) = box18909_10_gram2_run0 :=
  box18909_10_gram2_run0_eq

private def box18909_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram2_run0 0 0 1 9 (69343420626186) false).map Grid.toRows)
private def box18909_10_gram2_left : Option (Grid 12) := box18909_10_gram2_leftRows.map Grid.ofRows
private theorem box18909_10_gram2_left_eq : splitChild? row18909Orientation.signs box18909_10_gram2_run0 0 0 1 9 (69343420626186) false = box18909_10_gram2_left := by decide +kernel

private def box18909_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram2_run0 0 0 1 9 (69343420626186) true).map Grid.toRows)
private def box18909_10_gram2_right : Option (Grid 12) := box18909_10_gram2_rightRows.map Grid.ofRows
private theorem box18909_10_gram2_right_eq : splitChild? row18909Orientation.signs box18909_10_gram2_run0 0 0 1 9 (69343420626186) true = box18909_10_gram2_right := by decide +kernel

private theorem box18909_10_gram3_run : box18909_10_gram2_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram2_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram2_left

private def box18909_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram2_left 0 0 5 9 (21667688265662) false).map Grid.toRows)
private def box18909_10_gram3_left : Option (Grid 12) := box18909_10_gram3_leftRows.map Grid.ofRows
private theorem box18909_10_gram3_left_eq : splitChild? row18909Orientation.signs box18909_10_gram2_left 0 0 5 9 (21667688265662) false = box18909_10_gram3_left := by decide +kernel

private def box18909_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram2_left 0 0 5 9 (21667688265662) true).map Grid.toRows)
private def box18909_10_gram3_right : Option (Grid 12) := box18909_10_gram3_rightRows.map Grid.ofRows
private theorem box18909_10_gram3_right_eq : splitChild? row18909Orientation.signs box18909_10_gram2_left 0 0 5 9 (21667688265662) true = box18909_10_gram3_right := by decide +kernel

private def box18909_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram3_left.bind (run row18909Orientation.signs 32 0x9851852098b682b6b29686959865b2658594b56265323210b59898b6b98686959865859498539253653285415031213032105496b29686956495859481939853645392539153215365325431213032106395215365326390213032102153605253914391935190518541903150312130321091532153549153919351))).map Grid.toRows)
private def box18909_10_gram4_run0 : Option (Grid 12) := box18909_10_gram4_run0Rows.map Grid.ofRows
private theorem box18909_10_gram4_run0_eq : (box18909_10_gram3_left.bind (run row18909Orientation.signs 32 0x9851852098b682b6b29686959865b2658594b56265323210b59898b6b98686959865859498539253653285415031213032105496b29686956495859481939853645392539153215365325431213032106395215365326390213032102153605253914391935190518541903150312130321091532153549153919351)) = box18909_10_gram4_run0 := by decide +kernel

private def box18909_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram4_run0.bind (run row18909Orientation.signs 30 0x9851852098b682b6b29686959865b2658594b56265323210b59898b6b98686959865859498539253653285415031213032105496b296869564958594))).map Grid.toRows)
private def box18909_10_gram4_run32 : Option (Grid 12) := box18909_10_gram4_run32Rows.map Grid.ofRows
private theorem box18909_10_gram4_run32_eq : (box18909_10_gram4_run0.bind (run row18909Orientation.signs 30 0x9851852098b682b6b29686959865b2658594b56265323210b59898b6b98686959865859498539253653285415031213032105496b296869564958594)) = box18909_10_gram4_run32 := by decide +kernel

private theorem box18909_10_gram4_run : box18909_10_gram3_left.bind (run row18909Orientation.signs 62 0x9851852098b682b6b29686959865b2658594b56265323210b59898b6b98686959865859498539253653285415031213032105496b29686956495859481939853645392539153215365325431213032106395215365326390213032102153605253914391935190518541903150312130321091532153549153919351) = box18909_10_gram4_run32 :=
  run_from_eq row18909Orientation.signs 32 30 0x9851852098b682b6b29686959865b2658594b56265323210b59898b6b98686959865859498539253653285415031213032105496b29686956495859481939853645392539153215365325431213032106395215365326390213032102153605253914391935190518541903150312130321091532153549153919351 box18909_10_gram4_run0_eq (box18909_10_gram4_run32_eq)

def box18909_10_gram4 : Tree 12 := .close 62 0x9851852098b682b6b29686959865b2658594b56265323210b59898b6b98686959865859498539253653285415031213032105496b29686956495859481939853645392539153215365325431213032106395215365326390213032102153605253914391935190518541903150312130321091532153549153919351
private theorem box18909_10_gram4_checked : box18909_10_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram4_run (by decide +kernel)

private theorem box18909_10_gram5_run : box18909_10_gram3_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram3_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram3_right

private def box18909_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram3_right 0 0 3 9 (-138756981819409) false).map Grid.toRows)
private def box18909_10_gram5_left : Option (Grid 12) := box18909_10_gram5_leftRows.map Grid.ofRows
private theorem box18909_10_gram5_left_eq : splitChild? row18909Orientation.signs box18909_10_gram3_right 0 0 3 9 (-138756981819409) false = box18909_10_gram5_left := by decide +kernel

private def box18909_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram3_right 0 0 3 9 (-138756981819409) true).map Grid.toRows)
private def box18909_10_gram5_right : Option (Grid 12) := box18909_10_gram5_rightRows.map Grid.ofRows
private theorem box18909_10_gram5_right_eq : splitChild? row18909Orientation.signs box18909_10_gram3_right 0 0 3 9 (-138756981819409) true = box18909_10_gram5_right := by decide +kernel

private def box18909_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram5_left.bind (run row18909Orientation.signs 5 0x93515031539193519531))).map Grid.toRows)
private def box18909_10_gram6_run0 : Option (Grid 12) := box18909_10_gram6_run0Rows.map Grid.ofRows
private theorem box18909_10_gram6_run0_eq : (box18909_10_gram5_left.bind (run row18909Orientation.signs 5 0x93515031539193519531)) = box18909_10_gram6_run0 := by decide +kernel

private theorem box18909_10_gram6_run : box18909_10_gram5_left.bind (run row18909Orientation.signs 5 0x93515031539193519531) = box18909_10_gram6_run0 :=
  box18909_10_gram6_run0_eq

private def box18909_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram6_run0 0 0 1 9 (46874569745218) false).map Grid.toRows)
private def box18909_10_gram6_left : Option (Grid 12) := box18909_10_gram6_leftRows.map Grid.ofRows
private theorem box18909_10_gram6_left_eq : splitChild? row18909Orientation.signs box18909_10_gram6_run0 0 0 1 9 (46874569745218) false = box18909_10_gram6_left := by decide +kernel

private def box18909_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram6_run0 0 0 1 9 (46874569745218) true).map Grid.toRows)
private def box18909_10_gram6_right : Option (Grid 12) := box18909_10_gram6_rightRows.map Grid.ofRows
private theorem box18909_10_gram6_right_eq : splitChild? row18909Orientation.signs box18909_10_gram6_run0 0 0 1 9 (46874569745218) true = box18909_10_gram6_right := by decide +kernel

private def box18909_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram6_left.bind (run row18909Orientation.signs 32 0x508285915031852082b6869598538253653285915391b291b9613210b198b986869563956195b184985392536152653285919351639021303210b498619421538143605253914391905198319031))).map Grid.toRows)
private def box18909_10_gram7_run0 : Option (Grid 12) := box18909_10_gram7_run0Rows.map Grid.ofRows
private theorem box18909_10_gram7_run0_eq : (box18909_10_gram6_left.bind (run row18909Orientation.signs 32 0x508285915031852082b6869598538253653285915391b291b9613210b198b986869563956195b184985392536152653285919351639021303210b498619421538143605253914391905198319031)) = box18909_10_gram7_run0 := by decide +kernel

private def box18909_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram7_run0.bind (run row18909Orientation.signs 7 0x508285915031852082b686959853))).map Grid.toRows)
private def box18909_10_gram7_run32 : Option (Grid 12) := box18909_10_gram7_run32Rows.map Grid.ofRows
private theorem box18909_10_gram7_run32_eq : (box18909_10_gram7_run0.bind (run row18909Orientation.signs 7 0x508285915031852082b686959853)) = box18909_10_gram7_run32 := by decide +kernel

private theorem box18909_10_gram7_run : box18909_10_gram6_left.bind (run row18909Orientation.signs 39 0x508285915031852082b6869598538253653285915391b291b9613210b198b986869563956195b184985392536152653285919351639021303210b498619421538143605253914391905198319031) = box18909_10_gram7_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x508285915031852082b6869598538253653285915391b291b9613210b198b986869563956195b184985392536152653285919351639021303210b498619421538143605253914391905198319031 box18909_10_gram7_run0_eq (box18909_10_gram7_run32_eq)

def box18909_10_gram7 : Tree 12 := .close 39 0x508285915031852082b6869598538253653285915391b291b9613210b198b986869563956195b184985392536152653285919351639021303210b498619421538143605253914391905198319031
private theorem box18909_10_gram7_checked : box18909_10_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram7_run (by decide +kernel)

private def box18909_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram6_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_10_gram8_run0 : Option (Grid 12) := box18909_10_gram8_run0Rows.map Grid.ofRows
private theorem box18909_10_gram8_run0_eq : (box18909_10_gram6_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_10_gram8_run0 := by decide +kernel

private theorem box18909_10_gram8_run : box18909_10_gram6_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_10_gram8_run0 :=
  box18909_10_gram8_run0_eq

def box18909_10_gram8 : Tree 12 := .close 1 0x9531
private theorem box18909_10_gram8_checked : box18909_10_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram8_run (by decide +kernel)

def box18909_10_gram6 : Tree 12 := .split 5 0x93515031539193519531 1 9 (46874569745218) box18909_10_gram7 box18909_10_gram8
private theorem box18909_10_gram6_checked : box18909_10_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram6_run box18909_10_gram6_left_eq box18909_10_gram6_right_eq box18909_10_gram7_checked box18909_10_gram8_checked

private theorem box18909_10_gram9_run : box18909_10_gram5_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram5_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram5_right

private def box18909_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram5_right 0 0 1 9 (46874569745218) false).map Grid.toRows)
private def box18909_10_gram9_left : Option (Grid 12) := box18909_10_gram9_leftRows.map Grid.ofRows
private theorem box18909_10_gram9_left_eq : splitChild? row18909Orientation.signs box18909_10_gram5_right 0 0 1 9 (46874569745218) false = box18909_10_gram9_left := by decide +kernel

private def box18909_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram5_right 0 0 1 9 (46874569745218) true).map Grid.toRows)
private def box18909_10_gram9_right : Option (Grid 12) := box18909_10_gram9_rightRows.map Grid.ofRows
private theorem box18909_10_gram9_right_eq : splitChild? row18909Orientation.signs box18909_10_gram5_right 0 0 1 9 (46874569745218) true = box18909_10_gram9_right := by decide +kernel

private def box18909_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram9_left.bind (run row18909Orientation.signs 9 0x769381436395615265326390619443919051))).map Grid.toRows)
private def box18909_10_gram10_run0 : Option (Grid 12) := box18909_10_gram10_run0Rows.map Grid.ofRows
private theorem box18909_10_gram10_run0_eq : (box18909_10_gram9_left.bind (run row18909Orientation.signs 9 0x769381436395615265326390619443919051)) = box18909_10_gram10_run0 := by decide +kernel

private theorem box18909_10_gram10_run : box18909_10_gram9_left.bind (run row18909Orientation.signs 9 0x769381436395615265326390619443919051) = box18909_10_gram10_run0 :=
  box18909_10_gram10_run0_eq

private def box18909_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram10_run0 0 0 5 9 (43337316988225) false).map Grid.toRows)
private def box18909_10_gram10_left : Option (Grid 12) := box18909_10_gram10_leftRows.map Grid.ofRows
private theorem box18909_10_gram10_left_eq : splitChild? row18909Orientation.signs box18909_10_gram10_run0 0 0 5 9 (43337316988225) false = box18909_10_gram10_left := by decide +kernel

private def box18909_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram10_run0 0 0 5 9 (43337316988225) true).map Grid.toRows)
private def box18909_10_gram10_right : Option (Grid 12) := box18909_10_gram10_rightRows.map Grid.ofRows
private theorem box18909_10_gram10_right_eq : splitChild? row18909Orientation.signs box18909_10_gram10_run0 0 0 5 9 (43337316988225) true = box18909_10_gram10_right := by decide +kernel

private def box18909_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram10_left.bind (run row18909Orientation.signs 32 0x21303210549642966395986521536532859140513210986521536532859121303210986521536532859121303210549686956495985321536532854182315031213032105496645321536532759154915391))).map Grid.toRows)
private def box18909_10_gram11_run0 : Option (Grid 12) := box18909_10_gram11_run0Rows.map Grid.ofRows
private theorem box18909_10_gram11_run0_eq : (box18909_10_gram10_left.bind (run row18909Orientation.signs 32 0x21303210549642966395986521536532859140513210986521536532859121303210986521536532859121303210549686956495985321536532854182315031213032105496645321536532759154915391)) = box18909_10_gram11_run0 := by decide +kernel

private def box18909_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram11_run0.bind (run row18909Orientation.signs 9 0x213032105496429663959865215365328591))).map Grid.toRows)
private def box18909_10_gram11_run32 : Option (Grid 12) := box18909_10_gram11_run32Rows.map Grid.ofRows
private theorem box18909_10_gram11_run32_eq : (box18909_10_gram11_run0.bind (run row18909Orientation.signs 9 0x213032105496429663959865215365328591)) = box18909_10_gram11_run32 := by decide +kernel

private theorem box18909_10_gram11_run : box18909_10_gram10_left.bind (run row18909Orientation.signs 41 0x21303210549642966395986521536532859140513210986521536532859121303210986521536532859121303210549686956495985321536532854182315031213032105496645321536532759154915391) = box18909_10_gram11_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x21303210549642966395986521536532859140513210986521536532859121303210986521536532859121303210549686956495985321536532854182315031213032105496645321536532759154915391 box18909_10_gram11_run0_eq (box18909_10_gram11_run32_eq)

private def box18909_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram11_run32 0 0 3 9 (-119698437993549) false).map Grid.toRows)
private def box18909_10_gram11_left : Option (Grid 12) := box18909_10_gram11_leftRows.map Grid.ofRows
private theorem box18909_10_gram11_left_eq : splitChild? row18909Orientation.signs box18909_10_gram11_run32 0 0 3 9 (-119698437993549) false = box18909_10_gram11_left := by decide +kernel

private def box18909_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram11_run32 0 0 3 9 (-119698437993549) true).map Grid.toRows)
private def box18909_10_gram11_right : Option (Grid 12) := box18909_10_gram11_rightRows.map Grid.ofRows
private theorem box18909_10_gram11_right_eq : splitChild? row18909Orientation.signs box18909_10_gram11_run32 0 0 3 9 (-119698437993549) true = box18909_10_gram11_right := by decide +kernel

private def box18909_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram11_left.bind (run row18909Orientation.signs 32 0xb9a1a971b92192802130b298b19898b682b68695b195a195a975b9659865b26585947563926371639853b56265327691859175913240b598b198639754964296b986927686957695649563956195859475937293719372639853925342538143653276918591539143914051903143803210))).map Grid.toRows)
private def box18909_10_gram12_run0 : Option (Grid 12) := box18909_10_gram12_run0Rows.map Grid.ofRows
private theorem box18909_10_gram12_run0_eq : (box18909_10_gram11_left.bind (run row18909Orientation.signs 32 0xb9a1a971b92192802130b298b19898b682b68695b195a195a975b9659865b26585947563926371639853b56265327691859175913240b598b198639754964296b986927686957695649563956195859475937293719372639853925342538143653276918591539143914051903143803210)) = box18909_10_gram12_run0 := by decide +kernel

private def box18909_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram12_run0.bind (run row18909Orientation.signs 25 0xb9a1a971b92192802130b298b19898b682b68695b195a195a975b9659865b26585947563926371639853b562653276918591))).map Grid.toRows)
private def box18909_10_gram12_run32 : Option (Grid 12) := box18909_10_gram12_run32Rows.map Grid.ofRows
private theorem box18909_10_gram12_run32_eq : (box18909_10_gram12_run0.bind (run row18909Orientation.signs 25 0xb9a1a971b92192802130b298b19898b682b68695b195a195a975b9659865b26585947563926371639853b562653276918591)) = box18909_10_gram12_run32 := by decide +kernel

private theorem box18909_10_gram12_run : box18909_10_gram11_left.bind (run row18909Orientation.signs 57 0xb9a1a971b92192802130b298b19898b682b68695b195a195a975b9659865b26585947563926371639853b56265327691859175913240b598b198639754964296b986927686957695649563956195859475937293719372639853925342538143653276918591539143914051903143803210) = box18909_10_gram12_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0xb9a1a971b92192802130b298b19898b682b68695b195a195a975b9659865b26585947563926371639853b56265327691859175913240b598b198639754964296b986927686957695649563956195859475937293719372639853925342538143653276918591539143914051903143803210 box18909_10_gram12_run0_eq (box18909_10_gram12_run32_eq)

def box18909_10_gram12 : Tree 12 := .close 57 0xb9a1a971b92192802130b298b19898b682b68695b195a195a975b9659865b26585947563926371639853b56265327691859175913240b598b198639754964296b986927686957695649563956195859475937293719372639853925342538143653276918591539143914051903143803210
private theorem box18909_10_gram12_checked : box18909_10_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram12_run (by decide +kernel)

private def box18909_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram11_right.bind (run row18909Orientation.signs 32 0xa198a8b68695a195986581646532a6918591a971321086ba85a9a6b8a8b6a89586956495a19598658594a6918591a971a6712130321054962196a19561959865925365328591a971213032102196a1956195a97598658194759371939253653285915391))).map Grid.toRows)
private def box18909_10_gram13_run0 : Option (Grid 12) := box18909_10_gram13_run0Rows.map Grid.ofRows
private theorem box18909_10_gram13_run0_eq : (box18909_10_gram11_right.bind (run row18909Orientation.signs 32 0xa198a8b68695a195986581646532a6918591a971321086ba85a9a6b8a8b6a89586956495a19598658594a6918591a971a6712130321054962196a19561959865925365328591a971213032102196a1956195a97598658194759371939253653285915391)) = box18909_10_gram13_run0 := by decide +kernel

private def box18909_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram13_run0.bind (run row18909Orientation.signs 18 0xa198a8b68695a195986581646532a6918591a971321086ba85a9a6b8a8b6a89586956495))).map Grid.toRows)
private def box18909_10_gram13_run32 : Option (Grid 12) := box18909_10_gram13_run32Rows.map Grid.ofRows
private theorem box18909_10_gram13_run32_eq : (box18909_10_gram13_run0.bind (run row18909Orientation.signs 18 0xa198a8b68695a195986581646532a6918591a971321086ba85a9a6b8a8b6a89586956495)) = box18909_10_gram13_run32 := by decide +kernel

private theorem box18909_10_gram13_run : box18909_10_gram11_right.bind (run row18909Orientation.signs 50 0xa198a8b68695a195986581646532a6918591a971321086ba85a9a6b8a8b6a89586956495a19598658594a6918591a971a6712130321054962196a19561959865925365328591a971213032102196a1956195a97598658194759371939253653285915391) = box18909_10_gram13_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0xa198a8b68695a195986581646532a6918591a971321086ba85a9a6b8a8b6a89586956495a19598658594a6918591a971a6712130321054962196a19561959865925365328591a971213032102196a1956195a97598658194759371939253653285915391 box18909_10_gram13_run0_eq (box18909_10_gram13_run32_eq)

def box18909_10_gram13 : Tree 12 := .close 50 0xa198a8b68695a195986581646532a6918591a971321086ba85a9a6b8a8b6a89586956495a19598658594a6918591a971a6712130321054962196a19561959865925365328591a971213032102196a1956195a97598658194759371939253653285915391
private theorem box18909_10_gram13_checked : box18909_10_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram13_run (by decide +kernel)

def box18909_10_gram11 : Tree 12 := .split 41 0x21303210549642966395986521536532859140513210986521536532859121303210986521536532859121303210549686956495985321536532854182315031213032105496645321536532759154915391 3 9 (-119698437993549) box18909_10_gram12 box18909_10_gram13
private theorem box18909_10_gram11_checked : box18909_10_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram11_run box18909_10_gram11_left_eq box18909_10_gram11_right_eq box18909_10_gram12_checked box18909_10_gram13_checked

private def box18909_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram10_right.bind (run row18909Orientation.signs 13 0xa195a971a195a971a195a9718541a195a971a195a971a1955491))).map Grid.toRows)
private def box18909_10_gram14_run0 : Option (Grid 12) := box18909_10_gram14_run0Rows.map Grid.ofRows
private theorem box18909_10_gram14_run0_eq : (box18909_10_gram10_right.bind (run row18909Orientation.signs 13 0xa195a971a195a971a195a9718541a195a971a195a971a1955491)) = box18909_10_gram14_run0 := by decide +kernel

private theorem box18909_10_gram14_run : box18909_10_gram10_right.bind (run row18909Orientation.signs 13 0xa195a971a195a971a195a9718541a195a971a195a971a1955491) = box18909_10_gram14_run0 :=
  box18909_10_gram14_run0_eq

private def box18909_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram14_run0 0 0 3 9 (-119698437993549) false).map Grid.toRows)
private def box18909_10_gram14_left : Option (Grid 12) := box18909_10_gram14_leftRows.map Grid.ofRows
private theorem box18909_10_gram14_left_eq : splitChild? row18909Orientation.signs box18909_10_gram14_run0 0 0 3 9 (-119698437993549) false = box18909_10_gram14_left := by decide +kernel

private def box18909_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram14_run0 0 0 3 9 (-119698437993549) true).map Grid.toRows)
private def box18909_10_gram14_right : Option (Grid 12) := box18909_10_gram14_rightRows.map Grid.ofRows
private theorem box18909_10_gram14_right_eq : splitChild? row18909Orientation.signs box18909_10_gram14_run0 0 0 3 9 (-119698437993549) true = box18909_10_gram14_right := by decide +kernel

private def box18909_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram14_left.bind (run row18909Orientation.signs 32 0x65a9a6b8a8b6a895869598656532a6918591a9718541321086baa6b85397a8b654968695a195985364532153653275a1a6918591a971a83121303210a39763975397a3956395a19561957193985321538143653275a1a891859153914391a9719831))).map Grid.toRows)
private def box18909_10_gram15_run0 : Option (Grid 12) := box18909_10_gram15_run0Rows.map Grid.ofRows
private theorem box18909_10_gram15_run0_eq : (box18909_10_gram14_left.bind (run row18909Orientation.signs 32 0x65a9a6b8a8b6a895869598656532a6918591a9718541321086baa6b85397a8b654968695a195985364532153653275a1a6918591a971a83121303210a39763975397a3956395a19561957193985321538143653275a1a891859153914391a9719831)) = box18909_10_gram15_run0 := by decide +kernel

private def box18909_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram15_run0.bind (run row18909Orientation.signs 17 0x65a9a6b8a8b6a895869598656532a6918591a9718541321086baa6b85397a8b65496))).map Grid.toRows)
private def box18909_10_gram15_run32 : Option (Grid 12) := box18909_10_gram15_run32Rows.map Grid.ofRows
private theorem box18909_10_gram15_run32_eq : (box18909_10_gram15_run0.bind (run row18909Orientation.signs 17 0x65a9a6b8a8b6a895869598656532a6918591a9718541321086baa6b85397a8b65496)) = box18909_10_gram15_run32 := by decide +kernel

private theorem box18909_10_gram15_run : box18909_10_gram14_left.bind (run row18909Orientation.signs 49 0x65a9a6b8a8b6a895869598656532a6918591a9718541321086baa6b85397a8b654968695a195985364532153653275a1a6918591a971a83121303210a39763975397a3956395a19561957193985321538143653275a1a891859153914391a9719831) = box18909_10_gram15_run32 :=
  run_from_eq row18909Orientation.signs 32 17 0x65a9a6b8a8b6a895869598656532a6918591a9718541321086baa6b85397a8b654968695a195985364532153653275a1a6918591a971a83121303210a39763975397a3956395a19561957193985321538143653275a1a891859153914391a9719831 box18909_10_gram15_run0_eq (box18909_10_gram15_run32_eq)

def box18909_10_gram15 : Tree 12 := .close 49 0x65a9a6b8a8b6a895869598656532a6918591a9718541321086baa6b85397a8b654968695a195985364532153653275a1a6918591a971a83121303210a39763975397a3956395a19561957193985321538143653275a1a891859153914391a9719831
private theorem box18909_10_gram15_checked : box18909_10_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram15_run (by decide +kernel)

private def box18909_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram14_right.bind (run row18909Orientation.signs 10 0x21535397a1956195653275a1a971a195a9717193))).map Grid.toRows)
private def box18909_10_gram16_run0 : Option (Grid 12) := box18909_10_gram16_run0Rows.map Grid.ofRows
private theorem box18909_10_gram16_run0_eq : (box18909_10_gram14_right.bind (run row18909Orientation.signs 10 0x21535397a1956195653275a1a971a195a9717193)) = box18909_10_gram16_run0 := by decide +kernel

private theorem box18909_10_gram16_run : box18909_10_gram14_right.bind (run row18909Orientation.signs 10 0x21535397a1956195653275a1a971a195a9717193) = box18909_10_gram16_run0 :=
  box18909_10_gram16_run0_eq

private def box18909_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram16_run0 0 0 1 9 (35640144304734) false).map Grid.toRows)
private def box18909_10_gram16_left : Option (Grid 12) := box18909_10_gram16_leftRows.map Grid.ofRows
private theorem box18909_10_gram16_left_eq : splitChild? row18909Orientation.signs box18909_10_gram16_run0 0 0 1 9 (35640144304734) false = box18909_10_gram16_left := by decide +kernel

private def box18909_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram16_run0 0 0 1 9 (35640144304734) true).map Grid.toRows)
private def box18909_10_gram16_right : Option (Grid 12) := box18909_10_gram16_rightRows.map Grid.ofRows
private theorem box18909_10_gram16_right_eq : splitChild? row18909Orientation.signs box18909_10_gram16_run0 0 0 1 9 (35640144304734) true = box18909_10_gram16_right := by decide +kernel

private def box18909_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram16_left.bind (run row18909Orientation.signs 28 0x829692a5a291a9719251984182312130321086baa8b68695a19571932153854381436532a891a6918591549153914391a971984198313210))).map Grid.toRows)
private def box18909_10_gram17_run0 : Option (Grid 12) := box18909_10_gram17_run0Rows.map Grid.ofRows
private theorem box18909_10_gram17_run0_eq : (box18909_10_gram16_left.bind (run row18909Orientation.signs 28 0x829692a5a291a9719251984182312130321086baa8b68695a19571932153854381436532a891a6918591549153914391a971984198313210)) = box18909_10_gram17_run0 := by decide +kernel

private theorem box18909_10_gram17_run : box18909_10_gram16_left.bind (run row18909Orientation.signs 28 0x829692a5a291a9719251984182312130321086baa8b68695a19571932153854381436532a891a6918591549153914391a971984198313210) = box18909_10_gram17_run0 :=
  box18909_10_gram17_run0_eq

def box18909_10_gram17 : Tree 12 := .close 28 0x829692a5a291a9719251984182312130321086baa8b68695a19571932153854381436532a891a6918591549153914391a971984198313210
private theorem box18909_10_gram17_checked : box18909_10_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram17_run (by decide +kernel)

private def box18909_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram16_right.bind (run row18909Orientation.signs 8 0x3120219692a5619464534391a971a251))).map Grid.toRows)
private def box18909_10_gram18_run0 : Option (Grid 12) := box18909_10_gram18_run0Rows.map Grid.ofRows
private theorem box18909_10_gram18_run0_eq : (box18909_10_gram16_right.bind (run row18909Orientation.signs 8 0x3120219692a5619464534391a971a251)) = box18909_10_gram18_run0 := by decide +kernel

private theorem box18909_10_gram18_run : box18909_10_gram16_right.bind (run row18909Orientation.signs 8 0x3120219692a5619464534391a971a251) = box18909_10_gram18_run0 :=
  box18909_10_gram18_run0_eq

def box18909_10_gram18 : Tree 12 := .close 8 0x3120219692a5619464534391a971a251
private theorem box18909_10_gram18_checked : box18909_10_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram18_run (by decide +kernel)

def box18909_10_gram16 : Tree 12 := .split 10 0x21535397a1956195653275a1a971a195a9717193 1 9 (35640144304734) box18909_10_gram17 box18909_10_gram18
private theorem box18909_10_gram16_checked : box18909_10_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram16_run box18909_10_gram16_left_eq box18909_10_gram16_right_eq box18909_10_gram17_checked box18909_10_gram18_checked

def box18909_10_gram14 : Tree 12 := .split 13 0xa195a971a195a971a195a9718541a195a971a195a971a1955491 3 9 (-119698437993549) box18909_10_gram15 box18909_10_gram16
private theorem box18909_10_gram14_checked : box18909_10_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram14_run box18909_10_gram14_left_eq box18909_10_gram14_right_eq box18909_10_gram15_checked box18909_10_gram16_checked

def box18909_10_gram10 : Tree 12 := .split 9 0x769381436395615265326390619443919051 5 9 (43337316988225) box18909_10_gram11 box18909_10_gram14
private theorem box18909_10_gram10_checked : box18909_10_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram10_run box18909_10_gram10_left_eq box18909_10_gram10_right_eq box18909_10_gram11_checked box18909_10_gram14_checked

private def box18909_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram9_right.bind (run row18909Orientation.signs 19 0x6152653265916321213032102196639561956194645392536152653253916390549143919051))).map Grid.toRows)
private def box18909_10_gram19_run0 : Option (Grid 12) := box18909_10_gram19_run0Rows.map Grid.ofRows
private theorem box18909_10_gram19_run0_eq : (box18909_10_gram9_right.bind (run row18909Orientation.signs 19 0x6152653265916321213032102196639561956194645392536152653253916390549143919051)) = box18909_10_gram19_run0 := by decide +kernel

private theorem box18909_10_gram19_run : box18909_10_gram9_right.bind (run row18909Orientation.signs 19 0x6152653265916321213032102196639561956194645392536152653253916390549143919051) = box18909_10_gram19_run0 :=
  box18909_10_gram19_run0_eq

def box18909_10_gram19 : Tree 12 := .close 19 0x6152653265916321213032102196639561956194645392536152653253916390549143919051
private theorem box18909_10_gram19_checked : box18909_10_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram19_run (by decide +kernel)

def box18909_10_gram9 : Tree 12 := .split 0 0x0 1 9 (46874569745218) box18909_10_gram10 box18909_10_gram19
private theorem box18909_10_gram9_checked : box18909_10_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram9_run box18909_10_gram9_left_eq box18909_10_gram9_right_eq box18909_10_gram10_checked box18909_10_gram19_checked

def box18909_10_gram5 : Tree 12 := .split 0 0x0 3 9 (-138756981819409) box18909_10_gram6 box18909_10_gram9
private theorem box18909_10_gram5_checked : box18909_10_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram5_run box18909_10_gram5_left_eq box18909_10_gram5_right_eq box18909_10_gram6_checked box18909_10_gram9_checked

def box18909_10_gram3 : Tree 12 := .split 0 0x0 5 9 (21667688265662) box18909_10_gram4 box18909_10_gram5
private theorem box18909_10_gram3_checked : box18909_10_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram3_run box18909_10_gram3_left_eq box18909_10_gram3_right_eq box18909_10_gram4_checked box18909_10_gram5_checked

private def box18909_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram2_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_10_gram20_run0 : Option (Grid 12) := box18909_10_gram20_run0Rows.map Grid.ofRows
private theorem box18909_10_gram20_run0_eq : (box18909_10_gram2_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_10_gram20_run0 := by decide +kernel

private theorem box18909_10_gram20_run : box18909_10_gram2_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_10_gram20_run0 :=
  box18909_10_gram20_run0_eq

def box18909_10_gram20 : Tree 12 := .close 1 0x9531
private theorem box18909_10_gram20_checked : box18909_10_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram20_run (by decide +kernel)

def box18909_10_gram2 : Tree 12 := .split 2 0x63979531 1 9 (69343420626186) box18909_10_gram3 box18909_10_gram20
theorem box18909_10_gram2_checked : box18909_10_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram2_run box18909_10_gram2_left_eq box18909_10_gram2_right_eq box18909_10_gram3_checked box18909_10_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
