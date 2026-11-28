module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram942_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_17_gram960_run0 : Option (Grid 12) := box27686_17_gram960_run0Rows.map Grid.ofRows
private theorem box27686_17_gram960_run0_eq : (box27686_17_gram942_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_17_gram960_run0 := by decide +kernel

private theorem box27686_17_gram960_run : box27686_17_gram942_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_17_gram960_run0 :=
  box27686_17_gram960_run0_eq

private def box27686_17_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram960_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram960_left : Option (Grid 12) := box27686_17_gram960_leftRows.map Grid.ofRows
private theorem box27686_17_gram960_left_eq : splitChild? row27686Orientation.signs box27686_17_gram960_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram960_left := by decide +kernel

private def box27686_17_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram960_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram960_right : Option (Grid 12) := box27686_17_gram960_rightRows.map Grid.ofRows
private theorem box27686_17_gram960_right_eq : splitChild? row27686Orientation.signs box27686_17_gram960_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram960_right := by decide +kernel

private def box27686_17_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram960_left.bind (run row27686Orientation.signs 4 0xa273a072a3717031))).map Grid.toRows)
private def box27686_17_gram961_run0 : Option (Grid 12) := box27686_17_gram961_run0Rows.map Grid.ofRows
private theorem box27686_17_gram961_run0_eq : (box27686_17_gram960_left.bind (run row27686Orientation.signs 4 0xa273a072a3717031)) = box27686_17_gram961_run0 := by decide +kernel

private theorem box27686_17_gram961_run : box27686_17_gram960_left.bind (run row27686Orientation.signs 4 0xa273a072a3717031) = box27686_17_gram961_run0 :=
  box27686_17_gram961_run0_eq

private def box27686_17_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram961_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram961_left : Option (Grid 12) := box27686_17_gram961_leftRows.map Grid.ofRows
private theorem box27686_17_gram961_left_eq : splitChild? row27686Orientation.signs box27686_17_gram961_run0 0 0 1 10 (103422215487222) false = box27686_17_gram961_left := by decide +kernel

private def box27686_17_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram961_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram961_right : Option (Grid 12) := box27686_17_gram961_rightRows.map Grid.ofRows
private theorem box27686_17_gram961_right_eq : splitChild? row27686Orientation.signs box27686_17_gram961_run0 0 0 1 10 (103422215487222) true = box27686_17_gram961_right := by decide +kernel

private def box27686_17_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram961_left.bind (run row27686Orientation.signs 12 0x984084a054714031849043a7a073807387a175a184a1a471))).map Grid.toRows)
private def box27686_17_gram962_run0 : Option (Grid 12) := box27686_17_gram962_run0Rows.map Grid.ofRows
private theorem box27686_17_gram962_run0_eq : (box27686_17_gram961_left.bind (run row27686Orientation.signs 12 0x984084a054714031849043a7a073807387a175a184a1a471)) = box27686_17_gram962_run0 := by decide +kernel

private theorem box27686_17_gram962_run : box27686_17_gram961_left.bind (run row27686Orientation.signs 12 0x984084a054714031849043a7a073807387a175a184a1a471) = box27686_17_gram962_run0 :=
  box27686_17_gram962_run0_eq

private def box27686_17_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram962_run0 0 0 3 7 (105765654809207) false).map Grid.toRows)
private def box27686_17_gram962_left : Option (Grid 12) := box27686_17_gram962_leftRows.map Grid.ofRows
private theorem box27686_17_gram962_left_eq : splitChild? row27686Orientation.signs box27686_17_gram962_run0 0 0 3 7 (105765654809207) false = box27686_17_gram962_left := by decide +kernel

private def box27686_17_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram962_run0 0 0 3 7 (105765654809207) true).map Grid.toRows)
private def box27686_17_gram962_right : Option (Grid 12) := box27686_17_gram962_rightRows.map Grid.ofRows
private theorem box27686_17_gram962_right_eq : splitChild? row27686Orientation.signs box27686_17_gram962_run0 0 0 3 7 (105765654809207) true = box27686_17_gram962_right := by decide +kernel

private def box27686_17_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram962_left.bind (run row27686Orientation.signs 32 0x7251752152b6b265b562b28182a0b597b297b19791748193978382739173b79287a1b781957195419731b297b1979174819397839173817387a1b78197318731b184917481939783b183b79287a192a08490b3989174b79397838173807387a1a271a9409840b39881935273817321739731403184a08490327098409174a9839783a0738073a072a37143717031))).map Grid.toRows)
private def box27686_17_gram963_run0 : Option (Grid 12) := box27686_17_gram963_run0Rows.map Grid.ofRows
private theorem box27686_17_gram963_run0_eq : (box27686_17_gram962_left.bind (run row27686Orientation.signs 32 0x7251752152b6b265b562b28182a0b597b297b19791748193978382739173b79287a1b781957195419731b297b1979174819397839173817387a1b78197318731b184917481939783b183b79287a192a08490b3989174b79397838173807387a1a271a9409840b39881935273817321739731403184a08490327098409174a9839783a0738073a072a37143717031)) = box27686_17_gram963_run0 := by decide +kernel

private def box27686_17_gram963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram963_run0.bind (run row27686Orientation.signs 32 0x7251752152b6b265b562b28182a0b597b297b19791748193978382739173b79287a1b781957195419731b297b1979174819397839173817387a1b78197318731b184917481939783b183b79287a1))).map Grid.toRows)
private def box27686_17_gram963_run32 : Option (Grid 12) := box27686_17_gram963_run32Rows.map Grid.ofRows
private theorem box27686_17_gram963_run32_eq : (box27686_17_gram963_run0.bind (run row27686Orientation.signs 32 0x7251752152b6b265b562b28182a0b597b297b19791748193978382739173b79287a1b781957195419731b297b1979174819397839173817387a1b78197318731b184917481939783b183b79287a1)) = box27686_17_gram963_run32 := by decide +kernel

private def box27686_17_gram963_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram963_run32.bind (run row27686Orientation.signs 7 0x7251752152b6b265b562b28182a0))).map Grid.toRows)
private def box27686_17_gram963_run64 : Option (Grid 12) := box27686_17_gram963_run64Rows.map Grid.ofRows
private theorem box27686_17_gram963_run64_eq : (box27686_17_gram963_run32.bind (run row27686Orientation.signs 7 0x7251752152b6b265b562b28182a0)) = box27686_17_gram963_run64 := by decide +kernel

private theorem box27686_17_gram963_run : box27686_17_gram962_left.bind (run row27686Orientation.signs 71 0x7251752152b6b265b562b28182a0b597b297b19791748193978382739173b79287a1b781957195419731b297b1979174819397839173817387a1b78197318731b184917481939783b183b79287a192a08490b3989174b79397838173807387a1a271a9409840b39881935273817321739731403184a08490327098409174a9839783a0738073a072a37143717031) = box27686_17_gram963_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x7251752152b6b265b562b28182a0b597b297b19791748193978382739173b79287a1b781957195419731b297b1979174819397839173817387a1b78197318731b184917481939783b183b79287a192a08490b3989174b79397838173807387a1a271a9409840b39881935273817321739731403184a08490327098409174a9839783a0738073a072a37143717031 box27686_17_gram963_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x7251752152b6b265b562b28182a0b597b297b19791748193978382739173b79287a1b781957195419731b297b1979174819397839173817387a1b78197318731b184917481939783b183b79287a1 box27686_17_gram963_run32_eq (box27686_17_gram963_run64_eq))

def box27686_17_gram963 : Tree 12 := .close 71 0x7251752152b6b265b562b28182a0b597b297b19791748193978382739173b79287a1b781957195419731b297b1979174819397839173817387a1b78197318731b184917481939783b183b79287a192a08490b3989174b79397838173807387a1a271a9409840b39881935273817321739731403184a08490327098409174a9839783a0738073a072a37143717031
private theorem box27686_17_gram963_checked : box27686_17_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram962_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram963_run (by decide +kernel)

private def box27686_17_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram962_right.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b197917481939783917381739753b79287a1b781954192a021a0a9809840b398917481939783b18381738073975387a1a271954184a021a084909174b79381939783817387a1a9409840b3989174b193819397835273817380739843914387a1a271403184a0327043a732a79174978381732173a0738073a072a37153714371873170313270))).map Grid.toRows)
private def box27686_17_gram964_run0 : Option (Grid 12) := box27686_17_gram964_run0Rows.map Grid.ofRows
private theorem box27686_17_gram964_run0_eq : (box27686_17_gram962_right.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b197917481939783917381739753b79287a1b781954192a021a0a9809840b398917481939783b18381738073975387a1a271954184a021a084909174b79381939783817387a1a9409840b3989174b193819397835273817380739843914387a1a271403184a0327043a732a79174978381732173a0738073a072a37153714371873170313270)) = box27686_17_gram964_run0 := by decide +kernel

private def box27686_17_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram964_run0.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b197917481939783917381739753b79287a1b781954192a021a0a9809840b398917481939783b18381738073975387a1a271954184a021a084909174b79381939783817387a1))).map Grid.toRows)
private def box27686_17_gram964_run32 : Option (Grid 12) := box27686_17_gram964_run32Rows.map Grid.ofRows
private theorem box27686_17_gram964_run32_eq : (box27686_17_gram964_run0.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b197917481939783917381739753b79287a1b781954192a021a0a9809840b398917481939783b18381738073975387a1a271954184a021a084909174b79381939783817387a1)) = box27686_17_gram964_run32 := by decide +kernel

private def box27686_17_gram964_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram964_run32.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b19791748193))).map Grid.toRows)
private def box27686_17_gram964_run64 : Option (Grid 12) := box27686_17_gram964_run64Rows.map Grid.ofRows
private theorem box27686_17_gram964_run64_eq : (box27686_17_gram964_run32.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b19791748193)) = box27686_17_gram964_run64 := by decide +kernel

private def box27686_17_gram964_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram964_run64.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b1979174819397838273))).map Grid.toRows)
private def box27686_17_gram964_run96 : Option (Grid 12) := box27686_17_gram964_run96Rows.map Grid.ofRows
private theorem box27686_17_gram964_run96_eq : (box27686_17_gram964_run64.bind (run row27686Orientation.signs 32 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b1979174819397838273)) = box27686_17_gram964_run96 := by decide +kernel

private def box27686_17_gram964_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram964_run96.bind (run row27686Orientation.signs 2 0x32b5b395))).map Grid.toRows)
private def box27686_17_gram964_run128 : Option (Grid 12) := box27686_17_gram964_run128Rows.map Grid.ofRows
private theorem box27686_17_gram964_run128_eq : (box27686_17_gram964_run96.bind (run row27686Orientation.signs 2 0x32b5b395)) = box27686_17_gram964_run128 := by decide +kernel

private theorem box27686_17_gram964_run : box27686_17_gram962_right.bind (run row27686Orientation.signs 130 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b197917481939783917381739753b79287a1b781954192a021a0a9809840b398917481939783b18381738073975387a1a271954184a021a084909174b79381939783817387a1a9409840b3989174b193819397835273817380739843914387a1a271403184a0327043a732a79174978381732173a0738073a072a37153714371873170313270) = box27686_17_gram964_run128 :=
  run_from_eq row27686Orientation.signs 32 98 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b197917481939783917381739753b79287a1b781954192a021a0a9809840b398917481939783b18381738073975387a1a271954184a021a084909174b79381939783817387a1a9409840b3989174b193819397835273817380739843914387a1a271403184a0327043a732a79174978381732173a0738073a072a37153714371873170313270 box27686_17_gram964_run0_eq (run_from_eq row27686Orientation.signs 32 66 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b197917481939783917381739753b79287a1b781954192a021a0a9809840b398917481939783b18381738073975387a1a271954184a021a084909174b79381939783817387a1 box27686_17_gram964_run32_eq (run_from_eq row27686Orientation.signs 32 34 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b19791748193 box27686_17_gram964_run64_eq (run_from_eq row27686Orientation.signs 32 2 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b1979174819397838273 box27686_17_gram964_run96_eq (box27686_17_gram964_run128_eq))))

def box27686_17_gram964 : Tree 12 := .close 130 0x32b5b3953275b265b253b562b2819571b597b19752b6917481939783827391738173b79287a1b781b281957195419731873182a021a0b597b297b19791748193978382739173b79287a1b29791748193978381739753b79287a1b7819541873192a0b297b197917481939783917381739753b79287a1b7819571a2719541b197917481939783917381739753b79287a1b781954192a021a0a9809840b398917481939783b18381738073975387a1a271954184a021a084909174b79381939783817387a1a9409840b3989174b193819397835273817380739843914387a1a271403184a0327043a732a79174978381732173a0738073a072a37153714371873170313270
private theorem box27686_17_gram964_checked : box27686_17_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram962_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram964_run (by decide +kernel)

def box27686_17_gram962 : Tree 12 := .split 12 0x984084a054714031849043a7a073807387a175a184a1a471 3 7 (105765654809207) box27686_17_gram963 box27686_17_gram964
private theorem box27686_17_gram962_checked : box27686_17_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram961_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram962_run box27686_17_gram962_left_eq box27686_17_gram962_right_eq box27686_17_gram963_checked box27686_17_gram964_checked

private def box27686_17_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram961_right.bind (run row27686Orientation.signs 11 0x984084a04031849043a7a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram965_run0 : Option (Grid 12) := box27686_17_gram965_run0Rows.map Grid.ofRows
private theorem box27686_17_gram965_run0_eq : (box27686_17_gram961_right.bind (run row27686Orientation.signs 11 0x984084a04031849043a7a073807387a175a1a471a371)) = box27686_17_gram965_run0 := by decide +kernel

private theorem box27686_17_gram965_run : box27686_17_gram961_right.bind (run row27686Orientation.signs 11 0x984084a04031849043a7a073807387a175a1a471a371) = box27686_17_gram965_run0 :=
  box27686_17_gram965_run0_eq

private def box27686_17_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram965_run0 0 0 3 7 (105765654809207) false).map Grid.toRows)
private def box27686_17_gram965_left : Option (Grid 12) := box27686_17_gram965_leftRows.map Grid.ofRows
private theorem box27686_17_gram965_left_eq : splitChild? row27686Orientation.signs box27686_17_gram965_run0 0 0 3 7 (105765654809207) false = box27686_17_gram965_left := by decide +kernel

private def box27686_17_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram965_run0 0 0 3 7 (105765654809207) true).map Grid.toRows)
private def box27686_17_gram965_right : Option (Grid 12) := box27686_17_gram965_rightRows.map Grid.ofRows
private theorem box27686_17_gram965_right_eq : splitChild? row27686Orientation.signs box27686_17_gram965_run0 0 0 3 7 (105765654809207) true = box27686_17_gram965_right := by decide +kernel

private def box27686_17_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram965_left.bind (run row27686Orientation.signs 18 0x6372769292a081939783a27391433270a94043a732a7a983a073a072a371537143717031))).map Grid.toRows)
private def box27686_17_gram966_run0 : Option (Grid 12) := box27686_17_gram966_run0Rows.map Grid.ofRows
private theorem box27686_17_gram966_run0_eq : (box27686_17_gram965_left.bind (run row27686Orientation.signs 18 0x6372769292a081939783a27391433270a94043a732a7a983a073a072a371537143717031)) = box27686_17_gram966_run0 := by decide +kernel

private theorem box27686_17_gram966_run : box27686_17_gram965_left.bind (run row27686Orientation.signs 18 0x6372769292a081939783a27391433270a94043a732a7a983a073a072a371537143717031) = box27686_17_gram966_run0 :=
  box27686_17_gram966_run0_eq

private def box27686_17_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram966_run0 0 0 1 10 (109182803865760) false).map Grid.toRows)
private def box27686_17_gram966_left : Option (Grid 12) := box27686_17_gram966_leftRows.map Grid.ofRows
private theorem box27686_17_gram966_left_eq : splitChild? row27686Orientation.signs box27686_17_gram966_run0 0 0 1 10 (109182803865760) false = box27686_17_gram966_left := by decide +kernel

private def box27686_17_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram966_run0 0 0 1 10 (109182803865760) true).map Grid.toRows)
private def box27686_17_gram966_right : Option (Grid 12) := box27686_17_gram966_rightRows.map Grid.ofRows
private theorem box27686_17_gram966_right_eq : splitChild? row27686Orientation.signs box27686_17_gram966_run0 0 0 1 10 (109182803865760) true = box27686_17_gram966_right := by decide +kernel

private def box27686_17_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram966_left.bind (run row27686Orientation.signs 32 0x30a990a8a09898b696758675978385738073975387a185a18671957185719541762121a0a940984061a5849381939783a65391437692967263525371a271403184a021a043a7a983a27352738173a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram967_run0 : Option (Grid 12) := box27686_17_gram967_run0Rows.map Grid.ofRows
private theorem box27686_17_gram967_run0_eq : (box27686_17_gram966_left.bind (run row27686Orientation.signs 32 0x30a990a8a09898b696758675978385738073975387a185a18671957185719541762121a0a940984061a5849381939783a65391437692967263525371a271403184a021a043a7a983a27352738173a073807387a175a154a1a471a371)) = box27686_17_gram967_run0 := by decide +kernel

private def box27686_17_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram967_run0.bind (run row27686Orientation.signs 14 0x30a990a8a09898b696758675978385738073975387a185a186719571))).map Grid.toRows)
private def box27686_17_gram967_run32 : Option (Grid 12) := box27686_17_gram967_run32Rows.map Grid.ofRows
private theorem box27686_17_gram967_run32_eq : (box27686_17_gram967_run0.bind (run row27686Orientation.signs 14 0x30a990a8a09898b696758675978385738073975387a185a186719571)) = box27686_17_gram967_run32 := by decide +kernel

private theorem box27686_17_gram967_run : box27686_17_gram966_left.bind (run row27686Orientation.signs 46 0x30a990a8a09898b696758675978385738073975387a185a18671957185719541762121a0a940984061a5849381939783a65391437692967263525371a271403184a021a043a7a983a27352738173a073807387a175a154a1a471a371) = box27686_17_gram967_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x30a990a8a09898b696758675978385738073975387a185a18671957185719541762121a0a940984061a5849381939783a65391437692967263525371a271403184a021a043a7a983a27352738173a073807387a175a154a1a471a371 box27686_17_gram967_run0_eq (box27686_17_gram967_run32_eq)

def box27686_17_gram967 : Tree 12 := .close 46 0x30a990a8a09898b696758675978385738073975387a185a18671957185719541762121a0a940984061a5849381939783a65391437692967263525371a271403184a021a043a7a983a27352738173a073807387a175a154a1a471a371
private theorem box27686_17_gram967_checked : box27686_17_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram966_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram967_run (by decide +kernel)

private def box27686_17_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram966_right.bind (run row27686Orientation.signs 32 0x409898b6967586759753957195418621762184a082a0984021a761a58493978385738073a653635252a15371a271213032a75273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram968_run0 : Option (Grid 12) := box27686_17_gram968_run0Rows.map Grid.ofRows
private theorem box27686_17_gram968_run0_eq : (box27686_17_gram966_right.bind (run row27686Orientation.signs 32 0x409898b6967586759753957195418621762184a082a0984021a761a58493978385738073a653635252a15371a271213032a75273a07387a175a154a1a471a371)) = box27686_17_gram968_run0 := by decide +kernel

private theorem box27686_17_gram968_run : box27686_17_gram966_right.bind (run row27686Orientation.signs 32 0x409898b6967586759753957195418621762184a082a0984021a761a58493978385738073a653635252a15371a271213032a75273a07387a175a154a1a471a371) = box27686_17_gram968_run0 :=
  box27686_17_gram968_run0_eq

def box27686_17_gram968 : Tree 12 := .close 32 0x409898b6967586759753957195418621762184a082a0984021a761a58493978385738073a653635252a15371a271213032a75273a07387a175a154a1a471a371
private theorem box27686_17_gram968_checked : box27686_17_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram966_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram968_run (by decide +kernel)

def box27686_17_gram966 : Tree 12 := .split 18 0x6372769292a081939783a27391433270a94043a732a7a983a073a072a371537143717031 1 10 (109182803865760) box27686_17_gram967 box27686_17_gram968
private theorem box27686_17_gram966_checked : box27686_17_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram965_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram966_run box27686_17_gram966_left_eq box27686_17_gram966_right_eq box27686_17_gram967_checked box27686_17_gram968_checked

private def box27686_17_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram965_right.bind (run row27686Orientation.signs 32 0x8621618086b996b896758675617586736073762182a0984061a5a65376929672635252a19571a27184a092a0a9402130632084938573527391439043a271403160213270213043a732a787a3a9839783a0738073a0726072a3716371537170313270))).map Grid.toRows)
private def box27686_17_gram969_run0 : Option (Grid 12) := box27686_17_gram969_run0Rows.map Grid.ofRows
private theorem box27686_17_gram969_run0_eq : (box27686_17_gram965_right.bind (run row27686Orientation.signs 32 0x8621618086b996b896758675617586736073762182a0984061a5a65376929672635252a19571a27184a092a0a9402130632084938573527391439043a271403160213270213043a732a787a3a9839783a0738073a0726072a3716371537170313270)) = box27686_17_gram969_run0 := by decide +kernel

private def box27686_17_gram969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram969_run0.bind (run row27686Orientation.signs 17 0x8621618086b996b896758675617586736073762182a0984061a5a653769296726352))).map Grid.toRows)
private def box27686_17_gram969_run32 : Option (Grid 12) := box27686_17_gram969_run32Rows.map Grid.ofRows
private theorem box27686_17_gram969_run32_eq : (box27686_17_gram969_run0.bind (run row27686Orientation.signs 17 0x8621618086b996b896758675617586736073762182a0984061a5a653769296726352)) = box27686_17_gram969_run32 := by decide +kernel

private theorem box27686_17_gram969_run : box27686_17_gram965_right.bind (run row27686Orientation.signs 49 0x8621618086b996b896758675617586736073762182a0984061a5a65376929672635252a19571a27184a092a0a9402130632084938573527391439043a271403160213270213043a732a787a3a9839783a0738073a0726072a3716371537170313270) = box27686_17_gram969_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x8621618086b996b896758675617586736073762182a0984061a5a65376929672635252a19571a27184a092a0a9402130632084938573527391439043a271403160213270213043a732a787a3a9839783a0738073a0726072a3716371537170313270 box27686_17_gram969_run0_eq (box27686_17_gram969_run32_eq)

def box27686_17_gram969 : Tree 12 := .close 49 0x8621618086b996b896758675617586736073762182a0984061a5a65376929672635252a19571a27184a092a0a9402130632084938573527391439043a271403160213270213043a732a787a3a9839783a0738073a0726072a3716371537170313270
private theorem box27686_17_gram969_checked : box27686_17_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram965_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram969_run (by decide +kernel)

def box27686_17_gram965 : Tree 12 := .split 11 0x984084a04031849043a7a073807387a175a1a471a371 3 7 (105765654809207) box27686_17_gram966 box27686_17_gram969
private theorem box27686_17_gram965_checked : box27686_17_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram961_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram965_run box27686_17_gram965_left_eq box27686_17_gram965_right_eq box27686_17_gram966_checked box27686_17_gram969_checked

def box27686_17_gram961 : Tree 12 := .split 4 0xa273a072a3717031 1 10 (103422215487222) box27686_17_gram962 box27686_17_gram965
private theorem box27686_17_gram961_checked : box27686_17_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram960_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram961_run box27686_17_gram961_left_eq box27686_17_gram961_right_eq box27686_17_gram962_checked box27686_17_gram965_checked

private def box27686_17_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram960_right.bind (run row27686Orientation.signs 8 0x21733270a273a0726072a37176517031))).map Grid.toRows)
private def box27686_17_gram970_run0 : Option (Grid 12) := box27686_17_gram970_run0Rows.map Grid.ofRows
private theorem box27686_17_gram970_run0_eq : (box27686_17_gram960_right.bind (run row27686Orientation.signs 8 0x21733270a273a0726072a37176517031)) = box27686_17_gram970_run0 := by decide +kernel

private theorem box27686_17_gram970_run : box27686_17_gram960_right.bind (run row27686Orientation.signs 8 0x21733270a273a0726072a37176517031) = box27686_17_gram970_run0 :=
  box27686_17_gram970_run0_eq

private def box27686_17_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram970_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram970_left : Option (Grid 12) := box27686_17_gram970_leftRows.map Grid.ofRows
private theorem box27686_17_gram970_left_eq : splitChild? row27686Orientation.signs box27686_17_gram970_run0 0 0 1 10 (103422215487222) false = box27686_17_gram970_left := by decide +kernel

private def box27686_17_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram970_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram970_right : Option (Grid 12) := box27686_17_gram970_rightRows.map Grid.ofRows
private theorem box27686_17_gram970_right_eq : splitChild? row27686Orientation.signs box27686_17_gram970_run0 0 0 1 10 (103422215487222) true = box27686_17_gram970_right := by decide +kernel

private def box27686_17_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram970_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471))).map Grid.toRows)
private def box27686_17_gram971_run0 : Option (Grid 12) := box27686_17_gram971_run0Rows.map Grid.ofRows
private theorem box27686_17_gram971_run0_eq : (box27686_17_gram970_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471)) = box27686_17_gram971_run0 := by decide +kernel

private theorem box27686_17_gram971_run : box27686_17_gram970_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471) = box27686_17_gram971_run0 :=
  box27686_17_gram971_run0_eq

private def box27686_17_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram971_run0 0 0 3 7 (105765654809207) false).map Grid.toRows)
private def box27686_17_gram971_left : Option (Grid 12) := box27686_17_gram971_leftRows.map Grid.ofRows
private theorem box27686_17_gram971_left_eq : splitChild? row27686Orientation.signs box27686_17_gram971_run0 0 0 3 7 (105765654809207) false = box27686_17_gram971_left := by decide +kernel

private def box27686_17_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram971_run0 0 0 3 7 (105765654809207) true).map Grid.toRows)
private def box27686_17_gram971_right : Option (Grid 12) := box27686_17_gram971_rightRows.map Grid.ofRows
private theorem box27686_17_gram971_right_eq : splitChild? row27686Orientation.signs box27686_17_gram971_run0 0 0 3 7 (105765654809207) true = box27686_17_gram971_right := by decide +kernel

private def box27686_17_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram971_left.bind (run row27686Orientation.signs 13 0x984084a08490405150313270a07380735073a072a37153717031))).map Grid.toRows)
private def box27686_17_gram972_run0 : Option (Grid 12) := box27686_17_gram972_run0Rows.map Grid.ofRows
private theorem box27686_17_gram972_run0_eq : (box27686_17_gram971_left.bind (run row27686Orientation.signs 13 0x984084a08490405150313270a07380735073a072a37153717031)) = box27686_17_gram972_run0 := by decide +kernel

private theorem box27686_17_gram972_run : box27686_17_gram971_left.bind (run row27686Orientation.signs 13 0x984084a08490405150313270a07380735073a072a37153717031) = box27686_17_gram972_run0 :=
  box27686_17_gram972_run0_eq

private def box27686_17_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram972_run0 0 0 1 7 (-28534566566229) false).map Grid.toRows)
private def box27686_17_gram972_left : Option (Grid 12) := box27686_17_gram972_leftRows.map Grid.ofRows
private theorem box27686_17_gram972_left_eq : splitChild? row27686Orientation.signs box27686_17_gram972_run0 0 0 1 7 (-28534566566229) false = box27686_17_gram972_left := by decide +kernel

private def box27686_17_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram972_run0 0 0 1 7 (-28534566566229) true).map Grid.toRows)
private def box27686_17_gram972_right : Option (Grid 12) := box27686_17_gram972_rightRows.map Grid.ofRows
private theorem box27686_17_gram972_right_eq : splitChild? row27686Orientation.signs box27686_17_gram972_run0 0 0 1 7 (-28534566566229) true = box27686_17_gram972_right := by decide +kernel

private def box27686_17_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram972_left.bind (run row27686Orientation.signs 32 0x218686756175762186b996b821a786a561a581938573a27382732173a65398439143967263525371437184a092a082a03270a940632043a732a787a3a9839783a2735273a0738073a07287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_17_gram973_run0 : Option (Grid 12) := box27686_17_gram973_run0Rows.map Grid.ofRows
private theorem box27686_17_gram973_run0_eq : (box27686_17_gram972_left.bind (run row27686Orientation.signs 32 0x218686756175762186b996b821a786a561a581938573a27382732173a65398439143967263525371437184a092a082a03270a940632043a732a787a3a9839783a2735273a0738073a07287a175a1a471a37153717031)) = box27686_17_gram973_run0 := by decide +kernel

private def box27686_17_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram973_run0.bind (run row27686Orientation.signs 11 0x218686756175762186b996b821a786a561a581938573))).map Grid.toRows)
private def box27686_17_gram973_run32 : Option (Grid 12) := box27686_17_gram973_run32Rows.map Grid.ofRows
private theorem box27686_17_gram973_run32_eq : (box27686_17_gram973_run0.bind (run row27686Orientation.signs 11 0x218686756175762186b996b821a786a561a581938573)) = box27686_17_gram973_run32 := by decide +kernel

private theorem box27686_17_gram973_run : box27686_17_gram972_left.bind (run row27686Orientation.signs 43 0x218686756175762186b996b821a786a561a581938573a27382732173a65398439143967263525371437184a092a082a03270a940632043a732a787a3a9839783a2735273a0738073a07287a175a1a471a37153717031) = box27686_17_gram973_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x218686756175762186b996b821a786a561a581938573a27382732173a65398439143967263525371437184a092a082a03270a940632043a732a787a3a9839783a2735273a0738073a07287a175a1a471a37153717031 box27686_17_gram973_run0_eq (box27686_17_gram973_run32_eq)

def box27686_17_gram973 : Tree 12 := .close 43 0x218686756175762186b996b821a786a561a581938573a27382732173a65398439143967263525371437184a092a082a03270a940632043a732a787a3a9839783a2735273a0738073a07287a175a1a471a37153717031
private theorem box27686_17_gram973_checked : box27686_17_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram972_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram973_run (by decide +kernel)

private def box27686_17_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram972_right.bind (run row27686Orientation.signs 30 0x96b898b69675867595417621983096b821a786a561a597838573a27321738073a65391436352547153713270632087a3527375a1a371537143717031))).map Grid.toRows)
private def box27686_17_gram974_run0 : Option (Grid 12) := box27686_17_gram974_run0Rows.map Grid.ofRows
private theorem box27686_17_gram974_run0_eq : (box27686_17_gram972_right.bind (run row27686Orientation.signs 30 0x96b898b69675867595417621983096b821a786a561a597838573a27321738073a65391436352547153713270632087a3527375a1a371537143717031)) = box27686_17_gram974_run0 := by decide +kernel

private theorem box27686_17_gram974_run : box27686_17_gram972_right.bind (run row27686Orientation.signs 30 0x96b898b69675867595417621983096b821a786a561a597838573a27321738073a65391436352547153713270632087a3527375a1a371537143717031) = box27686_17_gram974_run0 :=
  box27686_17_gram974_run0_eq

def box27686_17_gram974 : Tree 12 := .close 30 0x96b898b69675867595417621983096b821a786a561a597838573a27321738073a65391436352547153713270632087a3527375a1a371537143717031
private theorem box27686_17_gram974_checked : box27686_17_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram972_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram974_run (by decide +kernel)

def box27686_17_gram972 : Tree 12 := .split 13 0x984084a08490405150313270a07380735073a072a37153717031 1 7 (-28534566566229) box27686_17_gram973 box27686_17_gram974
private theorem box27686_17_gram972_checked : box27686_17_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram971_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram972_run box27686_17_gram972_left_eq box27686_17_gram972_right_eq box27686_17_gram973_checked box27686_17_gram974_checked

private def box27686_17_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram971_right.bind (run row27686Orientation.signs 21 0x21a7a271405184a0849050a184a098302130632043a732a78173a07380735073a0726072a37170313270))).map Grid.toRows)
private def box27686_17_gram975_run0 : Option (Grid 12) := box27686_17_gram975_run0Rows.map Grid.ofRows
private theorem box27686_17_gram975_run0_eq : (box27686_17_gram971_right.bind (run row27686Orientation.signs 21 0x21a7a271405184a0849050a184a098302130632043a732a78173a07380735073a0726072a37170313270)) = box27686_17_gram975_run0 := by decide +kernel

private theorem box27686_17_gram975_run : box27686_17_gram971_right.bind (run row27686Orientation.signs 21 0x21a7a271405184a0849050a184a098302130632043a732a78173a07380735073a0726072a37170313270) = box27686_17_gram975_run0 :=
  box27686_17_gram975_run0_eq

private def box27686_17_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram975_run0 0 0 1 7 (-28534566566229) false).map Grid.toRows)
private def box27686_17_gram975_left : Option (Grid 12) := box27686_17_gram975_leftRows.map Grid.ofRows
private theorem box27686_17_gram975_left_eq : splitChild? row27686Orientation.signs box27686_17_gram975_run0 0 0 1 7 (-28534566566229) false = box27686_17_gram975_left := by decide +kernel

private def box27686_17_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram975_run0 0 0 1 7 (-28534566566229) true).map Grid.toRows)
private def box27686_17_gram975_right : Option (Grid 12) := box27686_17_gram975_rightRows.map Grid.ofRows
private theorem box27686_17_gram975_right_eq : splitChild? row27686Orientation.signs box27686_17_gram975_run0 0 0 1 7 (-28534566566229) true = box27686_17_gram975_right := by decide +kernel

private def box27686_17_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram975_left.bind (run row27686Orientation.signs 32 0x846264717621648086b996b842a761a560848493827342738073a6536453984396726472635252a142a154715371437140519731503184a092a03270a9408640213043a732a787a3a98397835273a0738073645391436472a072607287a175a184a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_17_gram976_run0 : Option (Grid 12) := box27686_17_gram976_run0Rows.map Grid.ofRows
private theorem box27686_17_gram976_run0_eq : (box27686_17_gram975_left.bind (run row27686Orientation.signs 32 0x846264717621648086b996b842a761a560848493827342738073a6536453984396726472635252a142a154715371437140519731503184a092a03270a9408640213043a732a787a3a98397835273a0738073645391436472a072607287a175a184a1a4715471a371637153714371a2717031)) = box27686_17_gram976_run0 := by decide +kernel

private def box27686_17_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram976_run0.bind (run row27686Orientation.signs 25 0x846264717621648086b996b842a761a560848493827342738073a6536453984396726472635252a142a15471537143714051))).map Grid.toRows)
private def box27686_17_gram976_run32 : Option (Grid 12) := box27686_17_gram976_run32Rows.map Grid.ofRows
private theorem box27686_17_gram976_run32_eq : (box27686_17_gram976_run0.bind (run row27686Orientation.signs 25 0x846264717621648086b996b842a761a560848493827342738073a6536453984396726472635252a142a15471537143714051)) = box27686_17_gram976_run32 := by decide +kernel

private theorem box27686_17_gram976_run : box27686_17_gram975_left.bind (run row27686Orientation.signs 57 0x846264717621648086b996b842a761a560848493827342738073a6536453984396726472635252a142a154715371437140519731503184a092a03270a9408640213043a732a787a3a98397835273a0738073645391436472a072607287a175a184a1a4715471a371637153714371a2717031) = box27686_17_gram976_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x846264717621648086b996b842a761a560848493827342738073a6536453984396726472635252a142a154715371437140519731503184a092a03270a9408640213043a732a787a3a98397835273a0738073645391436472a072607287a175a184a1a4715471a371637153714371a2717031 box27686_17_gram976_run0_eq (box27686_17_gram976_run32_eq)

def box27686_17_gram976 : Tree 12 := .close 57 0x846264717621648086b996b842a761a560848493827342738073a6536453984396726472635252a142a154715371437140519731503184a092a03270a9408640213043a732a787a3a98397835273a0738073645391436472a072607287a175a184a1a4715471a371637153714371a2717031
private theorem box27686_17_gram976_checked : box27686_17_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram975_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram976_run (by decide +kernel)

private def box27686_17_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram975_right.bind (run row27686Orientation.signs 27 0x218686a56175a621762182a0213021a761a585738073a653a07263525371a271527132702130321032a721a787a375a1a371a2717031))).map Grid.toRows)
private def box27686_17_gram977_run0 : Option (Grid 12) := box27686_17_gram977_run0Rows.map Grid.ofRows
private theorem box27686_17_gram977_run0_eq : (box27686_17_gram975_right.bind (run row27686Orientation.signs 27 0x218686a56175a621762182a0213021a761a585738073a653a07263525371a271527132702130321032a721a787a375a1a371a2717031)) = box27686_17_gram977_run0 := by decide +kernel

private theorem box27686_17_gram977_run : box27686_17_gram975_right.bind (run row27686Orientation.signs 27 0x218686a56175a621762182a0213021a761a585738073a653a07263525371a271527132702130321032a721a787a375a1a371a2717031) = box27686_17_gram977_run0 :=
  box27686_17_gram977_run0_eq

def box27686_17_gram977 : Tree 12 := .close 27 0x218686a56175a621762182a0213021a761a585738073a653a07263525371a271527132702130321032a721a787a375a1a371a2717031
private theorem box27686_17_gram977_checked : box27686_17_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram975_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram977_run (by decide +kernel)

def box27686_17_gram975 : Tree 12 := .split 21 0x21a7a271405184a0849050a184a098302130632043a732a78173a07380735073a0726072a37170313270 1 7 (-28534566566229) box27686_17_gram976 box27686_17_gram977
private theorem box27686_17_gram975_checked : box27686_17_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram971_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram975_run box27686_17_gram975_left_eq box27686_17_gram975_right_eq box27686_17_gram976_checked box27686_17_gram977_checked

def box27686_17_gram971 : Tree 12 := .split 4 0x87a175a154a1a471 3 7 (105765654809207) box27686_17_gram972 box27686_17_gram975
private theorem box27686_17_gram971_checked : box27686_17_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram970_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram971_run box27686_17_gram971_left_eq box27686_17_gram971_right_eq box27686_17_gram972_checked box27686_17_gram975_checked

private def box27686_17_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram970_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671637176216175762161a576a2a62161a5a621213063206120321021a7a27198402130321021a7a27184a0849097402130321021a79753a2714051954150312130321021a791435371a2719830213043a732a721a7a0738073507387a175a154a150a1a471a371a271))).map Grid.toRows)
private def box27686_17_gram978_run0 : Option (Grid 12) := box27686_17_gram978_run0Rows.map Grid.ofRows
private theorem box27686_17_gram978_run0_eq : (box27686_17_gram970_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671637176216175762161a576a2a62161a5a621213063206120321021a7a27198402130321021a7a27184a0849097402130321021a79753a2714051954150312130321021a791435371a2719830213043a732a721a7a0738073507387a175a154a150a1a471a371a271)) = box27686_17_gram978_run0 := by decide +kernel

private def box27686_17_gram978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram978_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b696718671637176216175762161a576a2a62161a5a621213063206120321021a7a27198402130321021a7a271))).map Grid.toRows)
private def box27686_17_gram978_run32 : Option (Grid 12) := box27686_17_gram978_run32Rows.map Grid.ofRows
private theorem box27686_17_gram978_run32_eq : (box27686_17_gram978_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b696718671637176216175762161a576a2a62161a5a621213063206120321021a7a27198402130321021a7a271)) = box27686_17_gram978_run32 := by decide +kernel

private theorem box27686_17_gram978_run : box27686_17_gram970_right.bind (run row27686Orientation.signs 58 0x63b996b8b39898b696718671637176216175762161a576a2a62161a5a621213063206120321021a7a27198402130321021a7a27184a0849097402130321021a79753a2714051954150312130321021a791435371a2719830213043a732a721a7a0738073507387a175a154a150a1a471a371a271) = box27686_17_gram978_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b696718671637176216175762161a576a2a62161a5a621213063206120321021a7a27198402130321021a7a27184a0849097402130321021a79753a2714051954150312130321021a791435371a2719830213043a732a721a7a0738073507387a175a154a150a1a471a371a271 box27686_17_gram978_run0_eq (box27686_17_gram978_run32_eq)

def box27686_17_gram978 : Tree 12 := .close 58 0x63b996b8b39898b696718671637176216175762161a576a2a62161a5a621213063206120321021a7a27198402130321021a7a27184a0849097402130321021a79753a2714051954150312130321021a791435371a2719830213043a732a721a7a0738073507387a175a154a150a1a471a371a271
private theorem box27686_17_gram978_checked : box27686_17_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram970_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram978_run (by decide +kernel)

def box27686_17_gram970 : Tree 12 := .split 8 0x21733270a273a0726072a37176517031 1 10 (103422215487222) box27686_17_gram971 box27686_17_gram978
private theorem box27686_17_gram970_checked : box27686_17_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram960_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram970_run box27686_17_gram970_left_eq box27686_17_gram970_right_eq box27686_17_gram971_checked box27686_17_gram978_checked

def box27686_17_gram960 : Tree 12 := .split 1 0x9230 1 7 (-34295154944767) box27686_17_gram961 box27686_17_gram970
theorem box27686_17_gram960_checked : box27686_17_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram942_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram960_run box27686_17_gram960_left_eq box27686_17_gram960_right_eq box27686_17_gram961_checked box27686_17_gram970_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
