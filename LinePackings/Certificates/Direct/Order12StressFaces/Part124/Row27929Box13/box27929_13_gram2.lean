module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13.Bounds

/-! # Gram checks for row 27929 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27929_13_gram2_run : box27929_13_gram1_left.bind (run row27929Orientation.signs 0 0x0) = box27929_13_gram1_left :=
  run_from_zero row27929Orientation.signs 0 box27929_13_gram1_left

private def box27929_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram1_left 0 0 3 7 (76870494558632) false).map Grid.toRows)
private def box27929_13_gram2_left : Option (Grid 12) := box27929_13_gram2_leftRows.map Grid.ofRows
private theorem box27929_13_gram2_left_eq : splitChild? row27929Orientation.signs box27929_13_gram1_left 0 0 3 7 (76870494558632) false = box27929_13_gram2_left := by decide +kernel

private def box27929_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram1_left 0 0 3 7 (76870494558632) true).map Grid.toRows)
private def box27929_13_gram2_right : Option (Grid 12) := box27929_13_gram2_rightRows.map Grid.ofRows
private theorem box27929_13_gram2_right_eq : splitChild? row27929Orientation.signs box27929_13_gram1_left 0 0 3 7 (76870494558632) true = box27929_13_gram2_right := by decide +kernel

private def box27929_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram2_left.bind (run row27929Orientation.signs 1 0x9153))).map Grid.toRows)
private def box27929_13_gram3_run0 : Option (Grid 12) := box27929_13_gram3_run0Rows.map Grid.ofRows
private theorem box27929_13_gram3_run0_eq : (box27929_13_gram2_left.bind (run row27929Orientation.signs 1 0x9153)) = box27929_13_gram3_run0 := by decide +kernel

private theorem box27929_13_gram3_run : box27929_13_gram2_left.bind (run row27929Orientation.signs 1 0x9153) = box27929_13_gram3_run0 :=
  box27929_13_gram3_run0_eq

private def box27929_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram3_run0 0 0 0 7 (70495092847508) false).map Grid.toRows)
private def box27929_13_gram3_left : Option (Grid 12) := box27929_13_gram3_leftRows.map Grid.ofRows
private theorem box27929_13_gram3_left_eq : splitChild? row27929Orientation.signs box27929_13_gram3_run0 0 0 0 7 (70495092847508) false = box27929_13_gram3_left := by decide +kernel

private def box27929_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram3_run0 0 0 0 7 (70495092847508) true).map Grid.toRows)
private def box27929_13_gram3_right : Option (Grid 12) := box27929_13_gram3_rightRows.map Grid.ofRows
private theorem box27929_13_gram3_right_eq : splitChild? row27929Orientation.signs box27929_13_gram3_run0 0 0 0 7 (70495092847508) true = box27929_13_gram3_right := by decide +kernel

private def box27929_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram3_left.bind (run row27929Orientation.signs 23 0x53212130321094a675b3526353212130321064a85263862121303210213032102130321021306173827132707130))).map Grid.toRows)
private def box27929_13_gram4_run0 : Option (Grid 12) := box27929_13_gram4_run0Rows.map Grid.ofRows
private theorem box27929_13_gram4_run0_eq : (box27929_13_gram3_left.bind (run row27929Orientation.signs 23 0x53212130321094a675b3526353212130321064a85263862121303210213032102130321021306173827132707130)) = box27929_13_gram4_run0 := by decide +kernel

private theorem box27929_13_gram4_run : box27929_13_gram3_left.bind (run row27929Orientation.signs 23 0x53212130321094a675b3526353212130321064a85263862121303210213032102130321021306173827132707130) = box27929_13_gram4_run0 :=
  box27929_13_gram4_run0_eq

private def box27929_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram4_run0 0 0 3 7 (54794006694653) false).map Grid.toRows)
private def box27929_13_gram4_left : Option (Grid 12) := box27929_13_gram4_leftRows.map Grid.ofRows
private theorem box27929_13_gram4_left_eq : splitChild? row27929Orientation.signs box27929_13_gram4_run0 0 0 3 7 (54794006694653) false = box27929_13_gram4_left := by decide +kernel

private def box27929_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram4_run0 0 0 3 7 (54794006694653) true).map Grid.toRows)
private def box27929_13_gram4_right : Option (Grid 12) := box27929_13_gram4_rightRows.map Grid.ofRows
private theorem box27929_13_gram4_right_eq : splitChild? row27929Orientation.signs box27929_13_gram4_run0 0 0 3 7 (54794006694653) true = box27929_13_gram4_right := by decide +kernel

private def box27929_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram4_left.bind (run row27929Orientation.signs 32 0xa07575a4a074a75475b35471a751a7417541532154a885b7528782a6a596a185a17475b39573a291a7517541a041532154a885b7a1859175a174754154a885b7a785754154a885b7a5967541951054a885b7a59675b395735273507375415321951054a885b7a59675b395735273507375415321951054a8a59675b395735273507385715321951075b352739073507382717130))).map Grid.toRows)
private def box27929_13_gram5_run0 : Option (Grid 12) := box27929_13_gram5_run0Rows.map Grid.ofRows
private theorem box27929_13_gram5_run0_eq : (box27929_13_gram4_left.bind (run row27929Orientation.signs 32 0xa07575a4a074a75475b35471a751a7417541532154a885b7528782a6a596a185a17475b39573a291a7517541a041532154a885b7a1859175a174754154a885b7a785754154a885b7a5967541951054a885b7a59675b395735273507375415321951054a885b7a59675b395735273507375415321951054a8a59675b395735273507385715321951075b352739073507382717130)) = box27929_13_gram5_run0 := by decide +kernel

private def box27929_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram5_run0.bind (run row27929Orientation.signs 32 0xa07575a4a074a75475b35471a751a7417541532154a885b7528782a6a596a185a17475b39573a291a7517541a041532154a885b7a1859175a174754154a885b7a785754154a885b7a5967541951054a885b7a596))).map Grid.toRows)
private def box27929_13_gram5_run32 : Option (Grid 12) := box27929_13_gram5_run32Rows.map Grid.ofRows
private theorem box27929_13_gram5_run32_eq : (box27929_13_gram5_run0.bind (run row27929Orientation.signs 32 0xa07575a4a074a75475b35471a751a7417541532154a885b7528782a6a596a185a17475b39573a291a7517541a041532154a885b7a1859175a174754154a885b7a785754154a885b7a5967541951054a885b7a596)) = box27929_13_gram5_run32 := by decide +kernel

private def box27929_13_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram5_run32.bind (run row27929Orientation.signs 10 0xa07575a4a074a75475b35471a751a74175415321))).map Grid.toRows)
private def box27929_13_gram5_run64 : Option (Grid 12) := box27929_13_gram5_run64Rows.map Grid.ofRows
private theorem box27929_13_gram5_run64_eq : (box27929_13_gram5_run32.bind (run row27929Orientation.signs 10 0xa07575a4a074a75475b35471a751a74175415321)) = box27929_13_gram5_run64 := by decide +kernel

private theorem box27929_13_gram5_run : box27929_13_gram4_left.bind (run row27929Orientation.signs 74 0xa07575a4a074a75475b35471a751a7417541532154a885b7528782a6a596a185a17475b39573a291a7517541a041532154a885b7a1859175a174754154a885b7a785754154a885b7a5967541951054a885b7a59675b395735273507375415321951054a885b7a59675b395735273507375415321951054a8a59675b395735273507385715321951075b352739073507382717130) = box27929_13_gram5_run64 :=
  run_from_eq row27929Orientation.signs 32 42 0xa07575a4a074a75475b35471a751a7417541532154a885b7528782a6a596a185a17475b39573a291a7517541a041532154a885b7a1859175a174754154a885b7a785754154a885b7a5967541951054a885b7a59675b395735273507375415321951054a885b7a59675b395735273507375415321951054a8a59675b395735273507385715321951075b352739073507382717130 box27929_13_gram5_run0_eq (run_from_eq row27929Orientation.signs 32 10 0xa07575a4a074a75475b35471a751a7417541532154a885b7528782a6a596a185a17475b39573a291a7517541a041532154a885b7a1859175a174754154a885b7a785754154a885b7a5967541951054a885b7a596 box27929_13_gram5_run32_eq (box27929_13_gram5_run64_eq))

def box27929_13_gram5 : Tree 12 := .close 74 0xa07575a4a074a75475b35471a751a7417541532154a885b7528782a6a596a185a17475b39573a291a7517541a041532154a885b7a1859175a174754154a885b7a785754154a885b7a5967541951054a885b7a59675b395735273507375415321951054a885b7a59675b395735273507375415321951054a8a59675b395735273507385715321951075b352739073507382717130
private theorem box27929_13_gram5_checked : box27929_13_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram5_run (by decide +kernel)

private def box27929_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram4_right.bind (run row27929Orientation.signs 32 0x96a464534351632153219470547053702130321064a943b775b352b390735073b463b65361325471632153219470213043b7b387b28775b397838273907352638271753132707130))).map Grid.toRows)
private def box27929_13_gram6_run0 : Option (Grid 12) := box27929_13_gram6_run0Rows.map Grid.ofRows
private theorem box27929_13_gram6_run0_eq : (box27929_13_gram4_right.bind (run row27929Orientation.signs 32 0x96a464534351632153219470547053702130321064a943b775b352b390735073b463b65361325471632153219470213043b7b387b28775b397838273907352638271753132707130)) = box27929_13_gram6_run0 := by decide +kernel

private def box27929_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram6_run0.bind (run row27929Orientation.signs 4 0x96a4645343516321))).map Grid.toRows)
private def box27929_13_gram6_run32 : Option (Grid 12) := box27929_13_gram6_run32Rows.map Grid.ofRows
private theorem box27929_13_gram6_run32_eq : (box27929_13_gram6_run0.bind (run row27929Orientation.signs 4 0x96a4645343516321)) = box27929_13_gram6_run32 := by decide +kernel

private theorem box27929_13_gram6_run : box27929_13_gram4_right.bind (run row27929Orientation.signs 36 0x96a464534351632153219470547053702130321064a943b775b352b390735073b463b65361325471632153219470213043b7b387b28775b397838273907352638271753132707130) = box27929_13_gram6_run32 :=
  run_from_eq row27929Orientation.signs 32 4 0x96a464534351632153219470547053702130321064a943b775b352b390735073b463b65361325471632153219470213043b7b387b28775b397838273907352638271753132707130 box27929_13_gram6_run0_eq (box27929_13_gram6_run32_eq)

def box27929_13_gram6 : Tree 12 := .close 36 0x96a464534351632153219470547053702130321064a943b775b352b390735073b463b65361325471632153219470213043b7b387b28775b397838273907352638271753132707130
private theorem box27929_13_gram6_checked : box27929_13_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram6_run (by decide +kernel)

def box27929_13_gram4 : Tree 12 := .split 23 0x53212130321094a675b3526353212130321064a85263862121303210213032102130321021306173827132707130 3 7 (54794006694653) box27929_13_gram5 box27929_13_gram6
private theorem box27929_13_gram4_checked : box27929_13_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram4_run box27929_13_gram4_left_eq box27929_13_gram4_right_eq box27929_13_gram5_checked box27929_13_gram6_checked

private theorem box27929_13_gram7_run : box27929_13_gram3_right.bind (run row27929Orientation.signs 0 0x0) = box27929_13_gram3_right :=
  run_from_zero row27929Orientation.signs 0 box27929_13_gram3_right

private def box27929_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram3_right 0 0 3 7 (54794006694653) false).map Grid.toRows)
private def box27929_13_gram7_left : Option (Grid 12) := box27929_13_gram7_leftRows.map Grid.ofRows
private theorem box27929_13_gram7_left_eq : splitChild? row27929Orientation.signs box27929_13_gram3_right 0 0 3 7 (54794006694653) false = box27929_13_gram7_left := by decide +kernel

private def box27929_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram3_right 0 0 3 7 (54794006694653) true).map Grid.toRows)
private def box27929_13_gram7_right : Option (Grid 12) := box27929_13_gram7_rightRows.map Grid.ofRows
private theorem box27929_13_gram7_right_eq : splitChild? row27929Orientation.signs box27929_13_gram3_right 0 0 3 7 (54794006694653) true = box27929_13_gram7_right := by decide +kernel

private def box27929_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram7_left.bind (run row27929Orientation.signs 2 0x957375b3))).map Grid.toRows)
private def box27929_13_gram8_run0 : Option (Grid 12) := box27929_13_gram8_run0Rows.map Grid.ofRows
private theorem box27929_13_gram8_run0_eq : (box27929_13_gram7_left.bind (run row27929Orientation.signs 2 0x957375b3)) = box27929_13_gram8_run0 := by decide +kernel

private theorem box27929_13_gram8_run : box27929_13_gram7_left.bind (run row27929Orientation.signs 2 0x957375b3) = box27929_13_gram8_run0 :=
  box27929_13_gram8_run0_eq

private def box27929_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram8_run0 0 0 0 7 (85931424286424) false).map Grid.toRows)
private def box27929_13_gram8_left : Option (Grid 12) := box27929_13_gram8_leftRows.map Grid.ofRows
private theorem box27929_13_gram8_left_eq : splitChild? row27929Orientation.signs box27929_13_gram8_run0 0 0 0 7 (85931424286424) false = box27929_13_gram8_left := by decide +kernel

private def box27929_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram8_run0 0 0 0 7 (85931424286424) true).map Grid.toRows)
private def box27929_13_gram8_right : Option (Grid 12) := box27929_13_gram8_rightRows.map Grid.ofRows
private theorem box27929_13_gram8_right_eq : splitChild? row27929Orientation.signs box27929_13_gram8_run0 0 0 0 7 (85931424286424) true = box27929_13_gram8_right := by decide +kernel

private def box27929_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram8_left.bind (run row27929Orientation.signs 16 0x64a854a8a596a386403186212130951090735073857143718271437032707130))).map Grid.toRows)
private def box27929_13_gram9_run0 : Option (Grid 12) := box27929_13_gram9_run0Rows.map Grid.ofRows
private theorem box27929_13_gram9_run0_eq : (box27929_13_gram8_left.bind (run row27929Orientation.signs 16 0x64a854a8a596a386403186212130951090735073857143718271437032707130)) = box27929_13_gram9_run0 := by decide +kernel

private theorem box27929_13_gram9_run : box27929_13_gram8_left.bind (run row27929Orientation.signs 16 0x64a854a8a596a386403186212130951090735073857143718271437032707130) = box27929_13_gram9_run0 :=
  box27929_13_gram9_run0_eq

private def box27929_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram9_run0 0 0 3 7 (43755762762663) false).map Grid.toRows)
private def box27929_13_gram9_left : Option (Grid 12) := box27929_13_gram9_leftRows.map Grid.ofRows
private theorem box27929_13_gram9_left_eq : splitChild? row27929Orientation.signs box27929_13_gram9_run0 0 0 3 7 (43755762762663) false = box27929_13_gram9_left := by decide +kernel

private def box27929_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram9_run0 0 0 3 7 (43755762762663) true).map Grid.toRows)
private def box27929_13_gram9_right : Option (Grid 12) := box27929_13_gram9_rightRows.map Grid.ofRows
private theorem box27929_13_gram9_right_eq : splitChild? row27929Orientation.signs box27929_13_gram9_run0 0 0 3 7 (43755762762663) true = box27929_13_gram9_right := by decide +kernel

private def box27929_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram9_left.bind (run row27929Orientation.signs 28 0x716575a46174a79361737541764064a954a894a6a5966485a37585a4a75475b3a79360838673957380737632547175414031947043707130))).map Grid.toRows)
private def box27929_13_gram10_run0 : Option (Grid 12) := box27929_13_gram10_run0Rows.map Grid.ofRows
private theorem box27929_13_gram10_run0_eq : (box27929_13_gram9_left.bind (run row27929Orientation.signs 28 0x716575a46174a79361737541764064a954a894a6a5966485a37585a4a75475b3a79360838673957380737632547175414031947043707130)) = box27929_13_gram10_run0 := by decide +kernel

private theorem box27929_13_gram10_run : box27929_13_gram9_left.bind (run row27929Orientation.signs 28 0x716575a46174a79361737541764064a954a894a6a5966485a37585a4a75475b3a79360838673957380737632547175414031947043707130) = box27929_13_gram10_run0 :=
  box27929_13_gram10_run0_eq

def box27929_13_gram10 : Tree 12 := .close 28 0x716575a46174a79361737541764064a954a894a6a5966485a37585a4a75475b3a79360838673957380737632547175414031947043707130
private theorem box27929_13_gram10_checked : box27929_13_gram10.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram10_run (by decide +kernel)

private def box27929_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram9_right.bind (run row27929Orientation.signs 17 0xa074a793a083a031403143a9a397a375a75475b3a793978380735471753194707130))).map Grid.toRows)
private def box27929_13_gram11_run0 : Option (Grid 12) := box27929_13_gram11_run0Rows.map Grid.ofRows
private theorem box27929_13_gram11_run0_eq : (box27929_13_gram9_right.bind (run row27929Orientation.signs 17 0xa074a793a083a031403143a9a397a375a75475b3a793978380735471753194707130)) = box27929_13_gram11_run0 := by decide +kernel

private theorem box27929_13_gram11_run : box27929_13_gram9_right.bind (run row27929Orientation.signs 17 0xa074a793a083a031403143a9a397a375a75475b3a793978380735471753194707130) = box27929_13_gram11_run0 :=
  box27929_13_gram11_run0_eq

def box27929_13_gram11 : Tree 12 := .close 17 0xa074a793a083a031403143a9a397a375a75475b3a793978380735471753194707130
private theorem box27929_13_gram11_checked : box27929_13_gram11.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram11_run (by decide +kernel)

def box27929_13_gram9 : Tree 12 := .split 16 0x64a854a8a596a386403186212130951090735073857143718271437032707130 3 7 (43755762762663) box27929_13_gram10 box27929_13_gram11
private theorem box27929_13_gram9_checked : box27929_13_gram9.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram9_run box27929_13_gram9_left_eq box27929_13_gram9_right_eq box27929_13_gram10_checked box27929_13_gram11_checked

private theorem box27929_13_gram12_run : box27929_13_gram8_right.bind (run row27929Orientation.signs 0 0x0) = box27929_13_gram8_right :=
  run_from_zero row27929Orientation.signs 0 box27929_13_gram8_right

private def box27929_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram8_right 0 0 3 7 (43755762762663) false).map Grid.toRows)
private def box27929_13_gram12_left : Option (Grid 12) := box27929_13_gram12_leftRows.map Grid.ofRows
private theorem box27929_13_gram12_left_eq : splitChild? row27929Orientation.signs box27929_13_gram8_right 0 0 3 7 (43755762762663) false = box27929_13_gram12_left := by decide +kernel

private def box27929_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram8_right 0 0 3 7 (43755762762663) true).map Grid.toRows)
private def box27929_13_gram12_right : Option (Grid 12) := box27929_13_gram12_rightRows.map Grid.ofRows
private theorem box27929_13_gram12_right_eq : splitChild? row27929Orientation.signs box27929_13_gram8_right 0 0 3 7 (43755762762663) true = box27929_13_gram12_right := by decide +kernel

private def box27929_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram12_left.bind (run row27929Orientation.signs 30 0x75a475a1a751a596a175a174a754a79395735471a596a375a75475b3a793951054a8b387a596a3869783908386739573857390738073507354717130))).map Grid.toRows)
private def box27929_13_gram13_run0 : Option (Grid 12) := box27929_13_gram13_run0Rows.map Grid.ofRows
private theorem box27929_13_gram13_run0_eq : (box27929_13_gram12_left.bind (run row27929Orientation.signs 30 0x75a475a1a751a596a175a174a754a79395735471a596a375a75475b3a793951054a8b387a596a3869783908386739573857390738073507354717130)) = box27929_13_gram13_run0 := by decide +kernel

private theorem box27929_13_gram13_run : box27929_13_gram12_left.bind (run row27929Orientation.signs 30 0x75a475a1a751a596a175a174a754a79395735471a596a375a75475b3a793951054a8b387a596a3869783908386739573857390738073507354717130) = box27929_13_gram13_run0 :=
  box27929_13_gram13_run0_eq

def box27929_13_gram13 : Tree 12 := .close 30 0x75a475a1a751a596a175a174a754a79395735471a596a375a75475b3a793951054a8b387a596a3869783908386739573857390738073507354717130
private theorem box27929_13_gram13_checked : box27929_13_gram13.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram13_run (by decide +kernel)

private def box27929_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram12_right.bind (run row27929Orientation.signs 28 0x30a9a397a097a375a754a091547154a8a596a084a17475b3a793957391739510a098b387a79675b397839083807350737632857132707130))).map Grid.toRows)
private def box27929_13_gram14_run0 : Option (Grid 12) := box27929_13_gram14_run0Rows.map Grid.ofRows
private theorem box27929_13_gram14_run0_eq : (box27929_13_gram12_right.bind (run row27929Orientation.signs 28 0x30a9a397a097a375a754a091547154a8a596a084a17475b3a793957391739510a098b387a79675b397839083807350737632857132707130)) = box27929_13_gram14_run0 := by decide +kernel

private theorem box27929_13_gram14_run : box27929_13_gram12_right.bind (run row27929Orientation.signs 28 0x30a9a397a097a375a754a091547154a8a596a084a17475b3a793957391739510a098b387a79675b397839083807350737632857132707130) = box27929_13_gram14_run0 :=
  box27929_13_gram14_run0_eq

def box27929_13_gram14 : Tree 12 := .close 28 0x30a9a397a097a375a754a091547154a8a596a084a17475b3a793957391739510a098b387a79675b397839083807350737632857132707130
private theorem box27929_13_gram14_checked : box27929_13_gram14.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram14_run (by decide +kernel)

def box27929_13_gram12 : Tree 12 := .split 0 0x0 3 7 (43755762762663) box27929_13_gram13 box27929_13_gram14
private theorem box27929_13_gram12_checked : box27929_13_gram12.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram12_run box27929_13_gram12_left_eq box27929_13_gram12_right_eq box27929_13_gram13_checked box27929_13_gram14_checked

def box27929_13_gram8 : Tree 12 := .split 2 0x957375b3 0 7 (85931424286424) box27929_13_gram9 box27929_13_gram12
private theorem box27929_13_gram8_checked : box27929_13_gram8.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram8_run box27929_13_gram8_left_eq box27929_13_gram8_right_eq box27929_13_gram9_checked box27929_13_gram12_checked

private def box27929_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram7_right.bind (run row27929Orientation.signs 7 0xa596957375b3b387b08797838073))).map Grid.toRows)
private def box27929_13_gram15_run0 : Option (Grid 12) := box27929_13_gram15_run0Rows.map Grid.ofRows
private theorem box27929_13_gram15_run0_eq : (box27929_13_gram7_right.bind (run row27929Orientation.signs 7 0xa596957375b3b387b08797838073)) = box27929_13_gram15_run0 := by decide +kernel

private theorem box27929_13_gram15_run : box27929_13_gram7_right.bind (run row27929Orientation.signs 7 0xa596957375b3b387b08797838073) = box27929_13_gram15_run0 :=
  box27929_13_gram15_run0_eq

private def box27929_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram15_run0 0 0 0 7 (85931424286424) false).map Grid.toRows)
private def box27929_13_gram15_left : Option (Grid 12) := box27929_13_gram15_leftRows.map Grid.ofRows
private theorem box27929_13_gram15_left_eq : splitChild? row27929Orientation.signs box27929_13_gram15_run0 0 0 0 7 (85931424286424) false = box27929_13_gram15_left := by decide +kernel

private def box27929_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram15_run0 0 0 0 7 (85931424286424) true).map Grid.toRows)
private def box27929_13_gram15_right : Option (Grid 12) := box27929_13_gram15_rightRows.map Grid.ofRows
private theorem box27929_13_gram15_right_eq : splitChild? row27929Orientation.signs box27929_13_gram15_run0 0 0 0 7 (85931424286424) true = box27929_13_gram15_right := by decide +kernel

private def box27929_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram15_left.bind (run row27929Orientation.signs 15 0x71a5a175a174a75454a8a596a78585a475b3957385715471537175317130))).map Grid.toRows)
private def box27929_13_gram16_run0 : Option (Grid 12) := box27929_13_gram16_run0Rows.map Grid.ofRows
private theorem box27929_13_gram16_run0_eq : (box27929_13_gram15_left.bind (run row27929Orientation.signs 15 0x71a5a175a174a75454a8a596a78585a475b3957385715471537175317130)) = box27929_13_gram16_run0 := by decide +kernel

private theorem box27929_13_gram16_run : box27929_13_gram15_left.bind (run row27929Orientation.signs 15 0x71a5a175a174a75454a8a596a78585a475b3957385715471537175317130) = box27929_13_gram16_run0 :=
  box27929_13_gram16_run0_eq

def box27929_13_gram16 : Tree 12 := .close 15 0x71a5a175a174a75454a8a596a78585a475b3957385715471537175317130
private theorem box27929_13_gram16_checked : box27929_13_gram16.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram16_run (by decide +kernel)

private def box27929_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram15_right.bind (run row27929Orientation.signs 20 0x54a8a596a386a174957386218130213043b7a78575b3827361738073857153718271b47032707130))).map Grid.toRows)
private def box27929_13_gram17_run0 : Option (Grid 12) := box27929_13_gram17_run0Rows.map Grid.ofRows
private theorem box27929_13_gram17_run0_eq : (box27929_13_gram15_right.bind (run row27929Orientation.signs 20 0x54a8a596a386a174957386218130213043b7a78575b3827361738073857153718271b47032707130)) = box27929_13_gram17_run0 := by decide +kernel

private theorem box27929_13_gram17_run : box27929_13_gram15_right.bind (run row27929Orientation.signs 20 0x54a8a596a386a174957386218130213043b7a78575b3827361738073857153718271b47032707130) = box27929_13_gram17_run0 :=
  box27929_13_gram17_run0_eq

private def box27929_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram17_run0 0 0 3 7 (65832250626642) false).map Grid.toRows)
private def box27929_13_gram17_left : Option (Grid 12) := box27929_13_gram17_leftRows.map Grid.ofRows
private theorem box27929_13_gram17_left_eq : splitChild? row27929Orientation.signs box27929_13_gram17_run0 0 0 3 7 (65832250626642) false = box27929_13_gram17_left := by decide +kernel

private def box27929_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram17_run0 0 0 3 7 (65832250626642) true).map Grid.toRows)
private def box27929_13_gram17_right : Option (Grid 12) := box27929_13_gram17_rightRows.map Grid.ofRows
private theorem box27929_13_gram17_right_eq : splitChild? row27929Orientation.signs box27929_13_gram17_run0 0 0 3 7 (65832250626642) true = box27929_13_gram17_right := by decide +kernel

private def box27929_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram17_left.bind (run row27929Orientation.signs 19 0xa76575a4a574a754a7935471a596a35475b397839573a3627632a28154715371437132707130))).map Grid.toRows)
private def box27929_13_gram18_run0 : Option (Grid 12) := box27929_13_gram18_run0Rows.map Grid.ofRows
private theorem box27929_13_gram18_run0_eq : (box27929_13_gram17_left.bind (run row27929Orientation.signs 19 0xa76575a4a574a754a7935471a596a35475b397839573a3627632a28154715371437132707130)) = box27929_13_gram18_run0 := by decide +kernel

private theorem box27929_13_gram18_run : box27929_13_gram17_left.bind (run row27929Orientation.signs 19 0xa76575a4a574a754a7935471a596a35475b397839573a3627632a28154715371437132707130) = box27929_13_gram18_run0 :=
  box27929_13_gram18_run0_eq

def box27929_13_gram18 : Tree 12 := .close 19 0xa76575a4a574a754a7935471a596a35475b397839573a3627632a28154715371437132707130
private theorem box27929_13_gram18_checked : box27929_13_gram18.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram18_run (by decide +kernel)

private def box27929_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram17_right.bind (run row27929Orientation.signs 16 0x71a5a785a174a75475b3b387a596a78585a49573857385715471537175317130))).map Grid.toRows)
private def box27929_13_gram19_run0 : Option (Grid 12) := box27929_13_gram19_run0Rows.map Grid.ofRows
private theorem box27929_13_gram19_run0_eq : (box27929_13_gram17_right.bind (run row27929Orientation.signs 16 0x71a5a785a174a75475b3b387a596a78585a49573857385715471537175317130)) = box27929_13_gram19_run0 := by decide +kernel

private theorem box27929_13_gram19_run : box27929_13_gram17_right.bind (run row27929Orientation.signs 16 0x71a5a785a174a75475b3b387a596a78585a49573857385715471537175317130) = box27929_13_gram19_run0 :=
  box27929_13_gram19_run0_eq

def box27929_13_gram19 : Tree 12 := .close 16 0x71a5a785a174a75475b3b387a596a78585a49573857385715471537175317130
private theorem box27929_13_gram19_checked : box27929_13_gram19.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram19_run (by decide +kernel)

def box27929_13_gram17 : Tree 12 := .split 20 0x54a8a596a386a174957386218130213043b7a78575b3827361738073857153718271b47032707130 3 7 (65832250626642) box27929_13_gram18 box27929_13_gram19
private theorem box27929_13_gram17_checked : box27929_13_gram17.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram17_run box27929_13_gram17_left_eq box27929_13_gram17_right_eq box27929_13_gram18_checked box27929_13_gram19_checked

def box27929_13_gram15 : Tree 12 := .split 7 0xa596957375b3b387b08797838073 0 7 (85931424286424) box27929_13_gram16 box27929_13_gram17
private theorem box27929_13_gram15_checked : box27929_13_gram15.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram15_run box27929_13_gram15_left_eq box27929_13_gram15_right_eq box27929_13_gram16_checked box27929_13_gram17_checked

def box27929_13_gram7 : Tree 12 := .split 0 0x0 3 7 (54794006694653) box27929_13_gram8 box27929_13_gram15
private theorem box27929_13_gram7_checked : box27929_13_gram7.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram7_run box27929_13_gram7_left_eq box27929_13_gram7_right_eq box27929_13_gram8_checked box27929_13_gram15_checked

def box27929_13_gram3 : Tree 12 := .split 1 0x9153 0 7 (70495092847508) box27929_13_gram4 box27929_13_gram7
private theorem box27929_13_gram3_checked : box27929_13_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram3_run box27929_13_gram3_left_eq box27929_13_gram3_right_eq box27929_13_gram4_checked box27929_13_gram7_checked

private def box27929_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram2_right.bind (run row27929Orientation.signs 12 0x32102130321021303210213032102130b38775b376533270))).map Grid.toRows)
private def box27929_13_gram20_run0 : Option (Grid 12) := box27929_13_gram20_run0Rows.map Grid.ofRows
private theorem box27929_13_gram20_run0_eq : (box27929_13_gram2_right.bind (run row27929Orientation.signs 12 0x32102130321021303210213032102130b38775b376533270)) = box27929_13_gram20_run0 := by decide +kernel

private theorem box27929_13_gram20_run : box27929_13_gram2_right.bind (run row27929Orientation.signs 12 0x32102130321021303210213032102130b38775b376533270) = box27929_13_gram20_run0 :=
  box27929_13_gram20_run0_eq

private def box27929_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram20_run0 0 0 0 7 (70495092847508) false).map Grid.toRows)
private def box27929_13_gram20_left : Option (Grid 12) := box27929_13_gram20_leftRows.map Grid.ofRows
private theorem box27929_13_gram20_left_eq : splitChild? row27929Orientation.signs box27929_13_gram20_run0 0 0 0 7 (70495092847508) false = box27929_13_gram20_left := by decide +kernel

private def box27929_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram20_run0 0 0 0 7 (70495092847508) true).map Grid.toRows)
private def box27929_13_gram20_right : Option (Grid 12) := box27929_13_gram20_rightRows.map Grid.ofRows
private theorem box27929_13_gram20_right_eq : splitChild? row27929Orientation.signs box27929_13_gram20_run0 0 0 0 7 (70495092847508) true = box27929_13_gram20_right := by decide +kernel

private def box27929_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram20_left.bind (run row27929Orientation.signs 18 0x705353b25231537032702130b387b28775b3827350735263703282717531327071307320))).map Grid.toRows)
private def box27929_13_gram21_run0 : Option (Grid 12) := box27929_13_gram21_run0Rows.map Grid.ofRows
private theorem box27929_13_gram21_run0_eq : (box27929_13_gram20_left.bind (run row27929Orientation.signs 18 0x705353b25231537032702130b387b28775b3827350735263703282717531327071307320)) = box27929_13_gram21_run0 := by decide +kernel

private theorem box27929_13_gram21_run : box27929_13_gram20_left.bind (run row27929Orientation.signs 18 0x705353b25231537032702130b387b28775b3827350735263703282717531327071307320) = box27929_13_gram21_run0 :=
  box27929_13_gram21_run0_eq

def box27929_13_gram21 : Tree 12 := .close 18 0x705353b25231537032702130b387b28775b3827350735263703282717531327071307320
private theorem box27929_13_gram21_checked : box27929_13_gram21.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram21_run (by decide +kernel)

private def box27929_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram20_right.bind (run row27929Orientation.signs 5 0x32102130321021303270))).map Grid.toRows)
private def box27929_13_gram22_run0 : Option (Grid 12) := box27929_13_gram22_run0Rows.map Grid.ofRows
private theorem box27929_13_gram22_run0_eq : (box27929_13_gram20_right.bind (run row27929Orientation.signs 5 0x32102130321021303270)) = box27929_13_gram22_run0 := by decide +kernel

private theorem box27929_13_gram22_run : box27929_13_gram20_right.bind (run row27929Orientation.signs 5 0x32102130321021303270) = box27929_13_gram22_run0 :=
  box27929_13_gram22_run0_eq

private def box27929_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram22_run0 0 0 3 7 (98946982422611) false).map Grid.toRows)
private def box27929_13_gram22_left : Option (Grid 12) := box27929_13_gram22_leftRows.map Grid.ofRows
private theorem box27929_13_gram22_left_eq : splitChild? row27929Orientation.signs box27929_13_gram22_run0 0 0 3 7 (98946982422611) false = box27929_13_gram22_left := by decide +kernel

private def box27929_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram22_run0 0 0 3 7 (98946982422611) true).map Grid.toRows)
private def box27929_13_gram22_right : Option (Grid 12) := box27929_13_gram22_rightRows.map Grid.ofRows
private theorem box27929_13_gram22_right_eq : splitChild? row27929Orientation.signs box27929_13_gram22_run0 0 0 3 7 (98946982422611) true = box27929_13_gram22_right := by decide +kernel

private def box27929_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram22_left.bind (run row27929Orientation.signs 6 0x507375b3827343b7b3879783))).map Grid.toRows)
private def box27929_13_gram23_run0 : Option (Grid 12) := box27929_13_gram23_run0Rows.map Grid.ofRows
private theorem box27929_13_gram23_run0_eq : (box27929_13_gram22_left.bind (run row27929Orientation.signs 6 0x507375b3827343b7b3879783)) = box27929_13_gram23_run0 := by decide +kernel

private theorem box27929_13_gram23_run : box27929_13_gram22_left.bind (run row27929Orientation.signs 6 0x507375b3827343b7b3879783) = box27929_13_gram23_run0 :=
  box27929_13_gram23_run0_eq

private def box27929_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram23_run0 0 0 0 7 (85931424286424) false).map Grid.toRows)
private def box27929_13_gram23_left : Option (Grid 12) := box27929_13_gram23_leftRows.map Grid.ofRows
private theorem box27929_13_gram23_left_eq : splitChild? row27929Orientation.signs box27929_13_gram23_run0 0 0 0 7 (85931424286424) false = box27929_13_gram23_left := by decide +kernel

private def box27929_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_13_gram23_run0 0 0 0 7 (85931424286424) true).map Grid.toRows)
private def box27929_13_gram23_right : Option (Grid 12) := box27929_13_gram23_rightRows.map Grid.ofRows
private theorem box27929_13_gram23_right_eq : splitChild? row27929Orientation.signs box27929_13_gram23_run0 0 0 0 7 (85931424286424) true = box27929_13_gram23_right := by decide +kernel

private def box27929_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram23_left.bind (run row27929Orientation.signs 4 0x73b5753153707130))).map Grid.toRows)
private def box27929_13_gram24_run0 : Option (Grid 12) := box27929_13_gram24_run0Rows.map Grid.ofRows
private theorem box27929_13_gram24_run0_eq : (box27929_13_gram23_left.bind (run row27929Orientation.signs 4 0x73b5753153707130)) = box27929_13_gram24_run0 := by decide +kernel

private theorem box27929_13_gram24_run : box27929_13_gram23_left.bind (run row27929Orientation.signs 4 0x73b5753153707130) = box27929_13_gram24_run0 :=
  box27929_13_gram24_run0_eq

def box27929_13_gram24 : Tree 12 := .close 4 0x73b5753153707130
private theorem box27929_13_gram24_checked : box27929_13_gram24.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box27929_13_gram24_run (by decide +kernel)

private def box27929_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram23_right.bind (run row27929Orientation.signs 32 0x431040a9a075a75475b39470a740a596a0849573a06254715371403195106097a29675b350736092537143517621918092702130617390738073a281547132707130))).map Grid.toRows)
private def box27929_13_gram25_run0 : Option (Grid 12) := box27929_13_gram25_run0Rows.map Grid.ofRows
private theorem box27929_13_gram25_run0_eq : (box27929_13_gram23_right.bind (run row27929Orientation.signs 32 0x431040a9a075a75475b39470a740a596a0849573a06254715371403195106097a29675b350736092537143517621918092702130617390738073a281547132707130)) = box27929_13_gram25_run0 := by decide +kernel

private def box27929_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram25_run0.bind (run row27929Orientation.signs 1 0x4310))).map Grid.toRows)
private def box27929_13_gram25_run32 : Option (Grid 12) := box27929_13_gram25_run32Rows.map Grid.ofRows
private theorem box27929_13_gram25_run32_eq : (box27929_13_gram25_run0.bind (run row27929Orientation.signs 1 0x4310)) = box27929_13_gram25_run32 := by decide +kernel

private theorem box27929_13_gram25_run : box27929_13_gram23_right.bind (run row27929Orientation.signs 33 0x431040a9a075a75475b39470a740a596a0849573a06254715371403195106097a29675b350736092537143517621918092702130617390738073a281547132707130) = box27929_13_gram25_run32 :=
  run_from_eq row27929Orientation.signs 32 1 0x431040a9a075a75475b39470a740a596a0849573a06254715371403195106097a29675b350736092537143517621918092702130617390738073a281547132707130 box27929_13_gram25_run0_eq (box27929_13_gram25_run32_eq)

def box27929_13_gram25 : Tree 12 := .close 33 0x431040a9a075a75475b39470a740a596a0849573a06254715371403195106097a29675b350736092537143517621918092702130617390738073a281547132707130
private theorem box27929_13_gram25_checked : box27929_13_gram25.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram25_run (by decide +kernel)

def box27929_13_gram23 : Tree 12 := .split 6 0x507375b3827343b7b3879783 0 7 (85931424286424) box27929_13_gram24 box27929_13_gram25
private theorem box27929_13_gram23_checked : box27929_13_gram23.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram23_run box27929_13_gram23_left_eq box27929_13_gram23_right_eq box27929_13_gram24_checked box27929_13_gram25_checked

private def box27929_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram22_right.bind (run row27929Orientation.signs 32 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b273927350737153a162a062b132a08140817621532195702130951032106097ba96a296917561756075a18475b352b38193b273927360735073b6537153a1629132a28176215321957021309510321050979175617575b352b3b9739573b27392738273543176215321a0219180213043b73297b38752b39783b27390738073613232707130))).map Grid.toRows)
private def box27929_13_gram26_run0 : Option (Grid 12) := box27929_13_gram26_run0Rows.map Grid.ofRows
private theorem box27929_13_gram26_run0_eq : (box27929_13_gram22_right.bind (run row27929Orientation.signs 32 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b273927350737153a162a062b132a08140817621532195702130951032106097ba96a296917561756075a18475b352b38193b273927360735073b6537153a1629132a28176215321957021309510321050979175617575b352b3b9739573b27392738273543176215321a0219180213043b73297b38752b39783b27390738073613232707130)) = box27929_13_gram26_run0 := by decide +kernel

private def box27929_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram26_run0.bind (run row27929Orientation.signs 32 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b273927350737153a162a062b132a08140817621532195702130951032106097ba96a296917561756075a18475b352b38193b273927360735073b6537153a1629132a2817621))).map Grid.toRows)
private def box27929_13_gram26_run32 : Option (Grid 12) := box27929_13_gram26_run32Rows.map Grid.ofRows
private theorem box27929_13_gram26_run32_eq : (box27929_13_gram26_run0.bind (run row27929Orientation.signs 32 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b273927350737153a162a062b132a08140817621532195702130951032106097ba96a296917561756075a18475b352b38193b273927360735073b6537153a1629132a2817621)) = box27929_13_gram26_run32 := by decide +kernel

private def box27929_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram26_run32.bind (run row27929Orientation.signs 32 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b27392735073))).map Grid.toRows)
private def box27929_13_gram26_run64 : Option (Grid 12) := box27929_13_gram26_run64Rows.map Grid.ofRows
private theorem box27929_13_gram26_run64_eq : (box27929_13_gram26_run32.bind (run row27929Orientation.signs 32 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b27392735073)) = box27929_13_gram26_run64 := by decide +kernel

private def box27929_13_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram26_run64.bind (run row27929Orientation.signs 32 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073))).map Grid.toRows)
private def box27929_13_gram26_run96 : Option (Grid 12) := box27929_13_gram26_run96Rows.map Grid.ofRows
private theorem box27929_13_gram26_run96_eq : (box27929_13_gram26_run64.bind (run row27929Orientation.signs 32 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073)) = box27929_13_gram26_run96 := by decide +kernel

private def box27929_13_gram26_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_13_gram26_run96.bind (run row27929Orientation.signs 25 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b6217621))).map Grid.toRows)
private def box27929_13_gram26_run128 : Option (Grid 12) := box27929_13_gram26_run128Rows.map Grid.ofRows
private theorem box27929_13_gram26_run128_eq : (box27929_13_gram26_run96.bind (run row27929Orientation.signs 25 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b6217621)) = box27929_13_gram26_run128 := by decide +kernel

private theorem box27929_13_gram26_run : box27929_13_gram22_right.bind (run row27929Orientation.signs 153 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b273927350737153a162a062b132a08140817621532195702130951032106097ba96a296917561756075a18475b352b38193b273927360735073b6537153a1629132a28176215321957021309510321050979175617575b352b3b9739573b27392738273543176215321a0219180213043b73297b38752b39783b27390738073613232707130) = box27929_13_gram26_run128 :=
  run_from_eq row27929Orientation.signs 32 121 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b273927350737153a162a062b132a08140817621532195702130951032106097ba96a296917561756075a18475b352b38193b273927360735073b6537153a1629132a28176215321957021309510321050979175617575b352b3b9739573b27392738273543176215321a0219180213043b73297b38752b39783b27390738073613232707130 box27929_13_gram26_run0_eq (run_from_eq row27929Orientation.signs 32 89 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b273927350737153a162a062b132a08140817621532195702130951032106097ba96a296917561756075a18475b352b38193b273927360735073b6537153a1629132a2817621 box27929_13_gram26_run32_eq (run_from_eq row27929Orientation.signs 32 57 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b27392735073 box27929_13_gram26_run64_eq (run_from_eq row27929Orientation.signs 32 25 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073 box27929_13_gram26_run96_eq (box27929_13_gram26_run128_eq))))

def box27929_13_gram26 : Tree 12 := .close 153 0x541050ba40a954a885b784b7b087a5969576a0b5b0a5ba7475b39073b463b653a062a281a0814081507143517051b62176215321a890a79094809570ba50b150a740b130713021308510321064a960a980b76397b087a5969576b0a56175607571a4a184ba7475b352b38193b27390735073b453a162a062a08140815471b05170517621532194a0a890a79094809570a7402130321060a9a596a2969576917561756075a18475b352b38193b273927350737153a162a062b132a08140817621532195702130951032106097ba96a296917561756075a18475b352b38193b273927360735073b6537153a1629132a28176215321957021309510321050979175617575b352b3b9739573b27392738273543176215321a0219180213043b73297b38752b39783b27390738073613232707130
private theorem box27929_13_gram26_checked : box27929_13_gram26.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27929_13_gram26_run (by decide +kernel)

def box27929_13_gram22 : Tree 12 := .split 5 0x32102130321021303270 3 7 (98946982422611) box27929_13_gram23 box27929_13_gram26
private theorem box27929_13_gram22_checked : box27929_13_gram22.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram22_run box27929_13_gram22_left_eq box27929_13_gram22_right_eq box27929_13_gram23_checked box27929_13_gram26_checked

def box27929_13_gram20 : Tree 12 := .split 12 0x32102130321021303210213032102130b38775b376533270 0 7 (70495092847508) box27929_13_gram21 box27929_13_gram22
private theorem box27929_13_gram20_checked : box27929_13_gram20.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27929_13_gram20_run box27929_13_gram20_left_eq box27929_13_gram20_right_eq box27929_13_gram21_checked box27929_13_gram22_checked

def box27929_13_gram2 : Tree 12 := .split 0 0x0 3 7 (76870494558632) box27929_13_gram3 box27929_13_gram20
theorem box27929_13_gram2_checked : box27929_13_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27929_13_gram2_run box27929_13_gram2_left_eq box27929_13_gram2_right_eq box27929_13_gram3_checked box27929_13_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
