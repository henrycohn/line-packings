module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_15_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram291_left.bind (run row18909Orientation.signs 1 0xa397))).map Grid.toRows)
private def box18909_15_gram292_run0 : Option (Grid 12) := box18909_15_gram292_run0Rows.map Grid.ofRows
private theorem box18909_15_gram292_run0_eq : (box18909_15_gram291_left.bind (run row18909Orientation.signs 1 0xa397)) = box18909_15_gram292_run0 := by decide +kernel

private theorem box18909_15_gram292_run : box18909_15_gram291_left.bind (run row18909Orientation.signs 1 0xa397) = box18909_15_gram292_run0 :=
  box18909_15_gram292_run0_eq

private def box18909_15_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram292_run0 0 0 5 9 (102962482818825) false).map Grid.toRows)
private def box18909_15_gram292_left : Option (Grid 12) := box18909_15_gram292_leftRows.map Grid.ofRows
private theorem box18909_15_gram292_left_eq : splitChild? row18909Orientation.signs box18909_15_gram292_run0 0 0 5 9 (102962482818825) false = box18909_15_gram292_left := by decide +kernel

private def box18909_15_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram292_run0 0 0 5 9 (102962482818825) true).map Grid.toRows)
private def box18909_15_gram292_right : Option (Grid 12) := box18909_15_gram292_rightRows.map Grid.ofRows
private theorem box18909_15_gram292_right_eq : splitChild? row18909Orientation.signs box18909_15_gram292_run0 0 0 5 9 (102962482818825) true = box18909_15_gram292_right := by decide +kernel

private theorem box18909_15_gram293_run : box18909_15_gram292_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram292_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram292_left

private def box18909_15_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram292_left 0 0 1 9 (110823262704823) false).map Grid.toRows)
private def box18909_15_gram293_left : Option (Grid 12) := box18909_15_gram293_leftRows.map Grid.ofRows
private theorem box18909_15_gram293_left_eq : splitChild? row18909Orientation.signs box18909_15_gram292_left 0 0 1 9 (110823262704823) false = box18909_15_gram293_left := by decide +kernel

private def box18909_15_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram292_left 0 0 1 9 (110823262704823) true).map Grid.toRows)
private def box18909_15_gram293_right : Option (Grid 12) := box18909_15_gram293_rightRows.map Grid.ofRows
private theorem box18909_15_gram293_right_eq : splitChild? row18909Orientation.signs box18909_15_gram292_left 0 0 1 9 (110823262704823) true = box18909_15_gram293_right := by decide +kernel

private def box18909_15_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram293_left.bind (run row18909Orientation.signs 32 0x605353625062605265326591639160316395619561946453615265326391321063956194645365326391639061946453215360526532503163903210639565936052935143519051534150316390659421535491539143919051))).map Grid.toRows)
private def box18909_15_gram294_run0 : Option (Grid 12) := box18909_15_gram294_run0Rows.map Grid.ofRows
private theorem box18909_15_gram294_run0_eq : (box18909_15_gram293_left.bind (run row18909Orientation.signs 32 0x605353625062605265326591639160316395619561946453615265326391321063956194645365326391639061946453215360526532503163903210639565936052935143519051534150316390659421535491539143919051)) = box18909_15_gram294_run0 := by decide +kernel

private def box18909_15_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram294_run0.bind (run row18909Orientation.signs 13 0x6053536250626052653265916391603163956195619464536152))).map Grid.toRows)
private def box18909_15_gram294_run32 : Option (Grid 12) := box18909_15_gram294_run32Rows.map Grid.ofRows
private theorem box18909_15_gram294_run32_eq : (box18909_15_gram294_run0.bind (run row18909Orientation.signs 13 0x6053536250626052653265916391603163956195619464536152)) = box18909_15_gram294_run32 := by decide +kernel

private theorem box18909_15_gram294_run : box18909_15_gram293_left.bind (run row18909Orientation.signs 45 0x605353625062605265326591639160316395619561946453615265326391321063956194645365326391639061946453215360526532503163903210639565936052935143519051534150316390659421535491539143919051) = box18909_15_gram294_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x605353625062605265326591639160316395619561946453615265326391321063956194645365326391639061946453215360526532503163903210639565936052935143519051534150316390659421535491539143919051 box18909_15_gram294_run0_eq (box18909_15_gram294_run32_eq)

def box18909_15_gram294 : Tree 12 := .close 45 0x605353625062605265326591639160316395619561946453615265326391321063956194645365326391639061946453215360526532503163903210639565936052935143519051534150316390659421535491539143919051
private theorem box18909_15_gram294_checked : box18909_15_gram294.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram293_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram294_run (by decide +kernel)

private def box18909_15_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram293_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_15_gram295_run0 : Option (Grid 12) := box18909_15_gram295_run0Rows.map Grid.ofRows
private theorem box18909_15_gram295_run0_eq : (box18909_15_gram293_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_15_gram295_run0 := by decide +kernel

private theorem box18909_15_gram295_run : box18909_15_gram293_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_15_gram295_run0 :=
  box18909_15_gram295_run0_eq

def box18909_15_gram295 : Tree 12 := .close 1 0x9531
private theorem box18909_15_gram295_checked : box18909_15_gram295.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram293_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram295_run (by decide +kernel)

def box18909_15_gram293 : Tree 12 := .split 0 0x0 1 9 (110823262704823) box18909_15_gram294 box18909_15_gram295
private theorem box18909_15_gram293_checked : box18909_15_gram293.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram292_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram293_run box18909_15_gram293_left_eq box18909_15_gram293_right_eq box18909_15_gram294_checked box18909_15_gram295_checked

private theorem box18909_15_gram296_run : box18909_15_gram292_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram292_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram292_right

private def box18909_15_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram292_right 0 0 1 9 (111968264630948) false).map Grid.toRows)
private def box18909_15_gram296_left : Option (Grid 12) := box18909_15_gram296_leftRows.map Grid.ofRows
private theorem box18909_15_gram296_left_eq : splitChild? row18909Orientation.signs box18909_15_gram292_right 0 0 1 9 (111968264630948) false = box18909_15_gram296_left := by decide +kernel

private def box18909_15_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram292_right 0 0 1 9 (111968264630948) true).map Grid.toRows)
private def box18909_15_gram296_right : Option (Grid 12) := box18909_15_gram296_rightRows.map Grid.ofRows
private theorem box18909_15_gram296_right_eq : splitChild? row18909Orientation.signs box18909_15_gram292_right 0 0 1 9 (111968264630948) true = box18909_15_gram296_right := by decide +kernel

private def box18909_15_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram296_left.bind (run row18909Orientation.signs 4 0x4351754154914391))).map Grid.toRows)
private def box18909_15_gram297_run0 : Option (Grid 12) := box18909_15_gram297_run0Rows.map Grid.ofRows
private theorem box18909_15_gram297_run0_eq : (box18909_15_gram296_left.bind (run row18909Orientation.signs 4 0x4351754154914391)) = box18909_15_gram297_run0 := by decide +kernel

private theorem box18909_15_gram297_run : box18909_15_gram296_left.bind (run row18909Orientation.signs 4 0x4351754154914391) = box18909_15_gram297_run0 :=
  box18909_15_gram297_run0_eq

private def box18909_15_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram297_run0 0 0 3 9 (-97309804089542) false).map Grid.toRows)
private def box18909_15_gram297_left : Option (Grid 12) := box18909_15_gram297_leftRows.map Grid.ofRows
private theorem box18909_15_gram297_left_eq : splitChild? row18909Orientation.signs box18909_15_gram297_run0 0 0 3 9 (-97309804089542) false = box18909_15_gram297_left := by decide +kernel

private def box18909_15_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram297_run0 0 0 3 9 (-97309804089542) true).map Grid.toRows)
private def box18909_15_gram297_right : Option (Grid 12) := box18909_15_gram297_rightRows.map Grid.ofRows
private theorem box18909_15_gram297_right_eq : splitChild? row18909Orientation.signs box18909_15_gram297_run0 0 0 3 9 (-97309804089542) true = box18909_15_gram297_right := by decide +kernel

private def box18909_15_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram297_left.bind (run row18909Orientation.signs 32 0x639161946451619461526532645163902130321061946093645321536152653263916390213032106194b184645321536052653250316390b4986395605298415341543150317290a397659481937093925353914391905195319031))).map Grid.toRows)
private def box18909_15_gram298_run0 : Option (Grid 12) := box18909_15_gram298_run0Rows.map Grid.ofRows
private theorem box18909_15_gram298_run0_eq : (box18909_15_gram297_left.bind (run row18909Orientation.signs 32 0x639161946451619461526532645163902130321061946093645321536152653263916390213032106194b184645321536052653250316390b4986395605298415341543150317290a397659481937093925353914391905195319031)) = box18909_15_gram298_run0 := by decide +kernel

private def box18909_15_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram298_run0.bind (run row18909Orientation.signs 14 0x63916194645161946152653264516390213032106194609364532153))).map Grid.toRows)
private def box18909_15_gram298_run32 : Option (Grid 12) := box18909_15_gram298_run32Rows.map Grid.ofRows
private theorem box18909_15_gram298_run32_eq : (box18909_15_gram298_run0.bind (run row18909Orientation.signs 14 0x63916194645161946152653264516390213032106194609364532153)) = box18909_15_gram298_run32 := by decide +kernel

private theorem box18909_15_gram298_run : box18909_15_gram297_left.bind (run row18909Orientation.signs 46 0x639161946451619461526532645163902130321061946093645321536152653263916390213032106194b184645321536052653250316390b4986395605298415341543150317290a397659481937093925353914391905195319031) = box18909_15_gram298_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x639161946451619461526532645163902130321061946093645321536152653263916390213032106194b184645321536052653250316390b4986395605298415341543150317290a397659481937093925353914391905195319031 box18909_15_gram298_run0_eq (box18909_15_gram298_run32_eq)

private def box18909_15_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram298_run32 0 0 5 9 (119821701344768) false).map Grid.toRows)
private def box18909_15_gram298_left : Option (Grid 12) := box18909_15_gram298_leftRows.map Grid.ofRows
private theorem box18909_15_gram298_left_eq : splitChild? row18909Orientation.signs box18909_15_gram298_run32 0 0 5 9 (119821701344768) false = box18909_15_gram298_left := by decide +kernel

private def box18909_15_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram298_run32 0 0 5 9 (119821701344768) true).map Grid.toRows)
private def box18909_15_gram298_right : Option (Grid 12) := box18909_15_gram298_rightRows.map Grid.ofRows
private theorem box18909_15_gram298_right_eq : splitChild? row18909Orientation.signs box18909_15_gram298_run32 0 0 5 9 (119821701344768) true = box18909_15_gram298_right := by decide +kernel

private def box18909_15_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram298_left.bind (run row18909Orientation.signs 32 0x5061605150216530613021306310321032a5a2939263a9532153536250626052653260515031639061303210a395a9757593215360526532539193516051754150316390213032102153549153919051))).map Grid.toRows)
private def box18909_15_gram299_run0 : Option (Grid 12) := box18909_15_gram299_run0Rows.map Grid.ofRows
private theorem box18909_15_gram299_run0_eq : (box18909_15_gram298_left.bind (run row18909Orientation.signs 32 0x5061605150216530613021306310321032a5a2939263a9532153536250626052653260515031639061303210a395a9757593215360526532539193516051754150316390213032102153549153919051)) = box18909_15_gram299_run0 := by decide +kernel

private def box18909_15_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram299_run0.bind (run row18909Orientation.signs 8 0x50616051502165306130213063103210))).map Grid.toRows)
private def box18909_15_gram299_run32 : Option (Grid 12) := box18909_15_gram299_run32Rows.map Grid.ofRows
private theorem box18909_15_gram299_run32_eq : (box18909_15_gram299_run0.bind (run row18909Orientation.signs 8 0x50616051502165306130213063103210)) = box18909_15_gram299_run32 := by decide +kernel

private theorem box18909_15_gram299_run : box18909_15_gram298_left.bind (run row18909Orientation.signs 40 0x5061605150216530613021306310321032a5a2939263a9532153536250626052653260515031639061303210a395a9757593215360526532539193516051754150316390213032102153549153919051) = box18909_15_gram299_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x5061605150216530613021306310321032a5a2939263a9532153536250626052653260515031639061303210a395a9757593215360526532539193516051754150316390213032102153549153919051 box18909_15_gram299_run0_eq (box18909_15_gram299_run32_eq)

def box18909_15_gram299 : Tree 12 := .close 40 0x5061605150216530613021306310321032a5a2939263a9532153536250626052653260515031639061303210a395a9757593215360526532539193516051754150316390213032102153549153919051
private theorem box18909_15_gram299_checked : box18909_15_gram299.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram298_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram299_run (by decide +kernel)

private def box18909_15_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram298_right.bind (run row18909Orientation.signs 32 0xa195a953a310a195a973a052a271a031a31072a5a195a973a05275a1a271a031a310a195a973a031a310a195a973a052a271a031a31072a5a195a97375a1a310a052a271a03172a5a195a975a05275a1a195a97575a1a27172a5a195a9757293925375a1a2712130321072a5a195a975a29372939253215375a121303210a195a9757593215321303210))).map Grid.toRows)
private def box18909_15_gram300_run0 : Option (Grid 12) := box18909_15_gram300_run0Rows.map Grid.ofRows
private theorem box18909_15_gram300_run0_eq : (box18909_15_gram298_right.bind (run row18909Orientation.signs 32 0xa195a953a310a195a973a052a271a031a31072a5a195a973a05275a1a271a031a310a195a973a031a310a195a973a052a271a031a31072a5a195a97375a1a310a052a271a03172a5a195a975a05275a1a195a97575a1a27172a5a195a9757293925375a1a2712130321072a5a195a975a29372939253215375a121303210a195a9757593215321303210)) = box18909_15_gram300_run0 := by decide +kernel

private def box18909_15_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram300_run0.bind (run row18909Orientation.signs 32 0xa195a953a310a195a973a052a271a031a31072a5a195a973a05275a1a271a031a310a195a973a031a310a195a973a052a271a031a31072a5a195a97375a1a310a052a271a03172a5a195))).map Grid.toRows)
private def box18909_15_gram300_run32 : Option (Grid 12) := box18909_15_gram300_run32Rows.map Grid.ofRows
private theorem box18909_15_gram300_run32_eq : (box18909_15_gram300_run0.bind (run row18909Orientation.signs 32 0xa195a953a310a195a973a052a271a031a31072a5a195a973a05275a1a271a031a310a195a973a031a310a195a973a052a271a031a31072a5a195a97375a1a310a052a271a03172a5a195)) = box18909_15_gram300_run32 := by decide +kernel

private def box18909_15_gram300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram300_run32.bind (run row18909Orientation.signs 5 0xa195a953a310a195a973))).map Grid.toRows)
private def box18909_15_gram300_run64 : Option (Grid 12) := box18909_15_gram300_run64Rows.map Grid.ofRows
private theorem box18909_15_gram300_run64_eq : (box18909_15_gram300_run32.bind (run row18909Orientation.signs 5 0xa195a953a310a195a973)) = box18909_15_gram300_run64 := by decide +kernel

private theorem box18909_15_gram300_run : box18909_15_gram298_right.bind (run row18909Orientation.signs 69 0xa195a953a310a195a973a052a271a031a31072a5a195a973a05275a1a271a031a310a195a973a031a310a195a973a052a271a031a31072a5a195a97375a1a310a052a271a03172a5a195a975a05275a1a195a97575a1a27172a5a195a9757293925375a1a2712130321072a5a195a975a29372939253215375a121303210a195a9757593215321303210) = box18909_15_gram300_run64 :=
  run_from_eq row18909Orientation.signs 32 37 0xa195a953a310a195a973a052a271a031a31072a5a195a973a05275a1a271a031a310a195a973a031a310a195a973a052a271a031a31072a5a195a97375a1a310a052a271a03172a5a195a975a05275a1a195a97575a1a27172a5a195a9757293925375a1a2712130321072a5a195a975a29372939253215375a121303210a195a9757593215321303210 box18909_15_gram300_run0_eq (run_from_eq row18909Orientation.signs 32 5 0xa195a953a310a195a973a052a271a031a31072a5a195a973a05275a1a271a031a310a195a973a031a310a195a973a052a271a031a31072a5a195a97375a1a310a052a271a03172a5a195 box18909_15_gram300_run32_eq (box18909_15_gram300_run64_eq))

private def box18909_15_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram300_run64 0 0 1 9 (99316750596599) false).map Grid.toRows)
private def box18909_15_gram300_left : Option (Grid 12) := box18909_15_gram300_leftRows.map Grid.ofRows
private theorem box18909_15_gram300_left_eq : splitChild? row18909Orientation.signs box18909_15_gram300_run64 0 0 1 9 (99316750596599) false = box18909_15_gram300_left := by decide +kernel

private def box18909_15_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram300_run64 0 0 1 9 (99316750596599) true).map Grid.toRows)
private def box18909_15_gram300_right : Option (Grid 12) := box18909_15_gram300_rightRows.map Grid.ofRows
private theorem box18909_15_gram300_right_eq : splitChild? row18909Orientation.signs box18909_15_gram300_run64 0 0 1 9 (99316750596599) true = box18909_15_gram300_right := by decide +kernel

private def box18909_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram300_left.bind (run row18909Orientation.signs 24 0x90b8b084b062605260a1b291b9615031403161a0b498b198b0966194b9a3925360a1a691539143919841a0319031a310))).map Grid.toRows)
private def box18909_15_gram301_run0 : Option (Grid 12) := box18909_15_gram301_run0Rows.map Grid.ofRows
private theorem box18909_15_gram301_run0_eq : (box18909_15_gram300_left.bind (run row18909Orientation.signs 24 0x90b8b084b062605260a1b291b9615031403161a0b498b198b0966194b9a3925360a1a691539143919841a0319031a310)) = box18909_15_gram301_run0 := by decide +kernel

private theorem box18909_15_gram301_run : box18909_15_gram300_left.bind (run row18909Orientation.signs 24 0x90b8b084b062605260a1b291b9615031403161a0b498b198b0966194b9a3925360a1a691539143919841a0319031a310) = box18909_15_gram301_run0 :=
  box18909_15_gram301_run0_eq

def box18909_15_gram301 : Tree 12 := .close 24 0x90b8b084b062605260a1b291b9615031403161a0b498b198b0966194b9a3925360a1a691539143919841a0319031a310
private theorem box18909_15_gram301_checked : box18909_15_gram301.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram300_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram301_run (by decide +kernel)

private def box18909_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram300_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_15_gram302_run0 : Option (Grid 12) := box18909_15_gram302_run0Rows.map Grid.ofRows
private theorem box18909_15_gram302_run0_eq : (box18909_15_gram300_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_15_gram302_run0 := by decide +kernel

private theorem box18909_15_gram302_run : box18909_15_gram300_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_15_gram302_run0 :=
  box18909_15_gram302_run0_eq

def box18909_15_gram302 : Tree 12 := .close 1 0x9531
private theorem box18909_15_gram302_checked : box18909_15_gram302.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram300_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram302_run (by decide +kernel)

def box18909_15_gram300 : Tree 12 := .split 69 0xa195a953a310a195a973a052a271a031a31072a5a195a973a05275a1a271a031a310a195a973a031a310a195a973a052a271a031a31072a5a195a97375a1a310a052a271a03172a5a195a975a05275a1a195a97575a1a27172a5a195a9757293925375a1a2712130321072a5a195a975a29372939253215375a121303210a195a9757593215321303210 1 9 (99316750596599) box18909_15_gram301 box18909_15_gram302
private theorem box18909_15_gram300_checked : box18909_15_gram300.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram298_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram300_run box18909_15_gram300_left_eq box18909_15_gram300_right_eq box18909_15_gram301_checked box18909_15_gram302_checked

def box18909_15_gram298 : Tree 12 := .split 46 0x639161946451619461526532645163902130321061946093645321536152653263916390213032106194b184645321536052653250316390b4986395605298415341543150317290a397659481937093925353914391905195319031 5 9 (119821701344768) box18909_15_gram299 box18909_15_gram300
private theorem box18909_15_gram298_checked : box18909_15_gram298.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram297_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram298_run box18909_15_gram298_left_eq box18909_15_gram298_right_eq box18909_15_gram299_checked box18909_15_gram300_checked

private def box18909_15_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram297_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_15_gram303_run0 : Option (Grid 12) := box18909_15_gram303_run0Rows.map Grid.ofRows
private theorem box18909_15_gram303_run0_eq : (box18909_15_gram297_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_15_gram303_run0 := by decide +kernel

private theorem box18909_15_gram303_run : box18909_15_gram297_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_15_gram303_run0 :=
  box18909_15_gram303_run0_eq

private def box18909_15_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram303_run0 0 0 5 9 (118101394998275) false).map Grid.toRows)
private def box18909_15_gram303_left : Option (Grid 12) := box18909_15_gram303_leftRows.map Grid.ofRows
private theorem box18909_15_gram303_left_eq : splitChild? row18909Orientation.signs box18909_15_gram303_run0 0 0 5 9 (118101394998275) false = box18909_15_gram303_left := by decide +kernel

private def box18909_15_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram303_run0 0 0 5 9 (118101394998275) true).map Grid.toRows)
private def box18909_15_gram303_right : Option (Grid 12) := box18909_15_gram303_rightRows.map Grid.ofRows
private theorem box18909_15_gram303_right_eq : splitChild? row18909Orientation.signs box18909_15_gram303_run0 0 0 5 9 (118101394998275) true = box18909_15_gram303_right := by decide +kernel

private def box18909_15_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram303_left.bind (run row18909Orientation.signs 17 0x21536194645365326391619464536532639060525031403143515341639554919051))).map Grid.toRows)
private def box18909_15_gram304_run0 : Option (Grid 12) := box18909_15_gram304_run0Rows.map Grid.ofRows
private theorem box18909_15_gram304_run0_eq : (box18909_15_gram303_left.bind (run row18909Orientation.signs 17 0x21536194645365326391619464536532639060525031403143515341639554919051)) = box18909_15_gram304_run0 := by decide +kernel

private theorem box18909_15_gram304_run : box18909_15_gram303_left.bind (run row18909Orientation.signs 17 0x21536194645365326391619464536532639060525031403143515341639554919051) = box18909_15_gram304_run0 :=
  box18909_15_gram304_run0_eq

private def box18909_15_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram304_run0 0 0 1 9 (99316750596599) false).map Grid.toRows)
private def box18909_15_gram304_left : Option (Grid 12) := box18909_15_gram304_leftRows.map Grid.ofRows
private theorem box18909_15_gram304_left_eq : splitChild? row18909Orientation.signs box18909_15_gram304_run0 0 0 1 9 (99316750596599) false = box18909_15_gram304_left := by decide +kernel

private def box18909_15_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram304_run0 0 0 1 9 (99316750596599) true).map Grid.toRows)
private def box18909_15_gram304_right : Option (Grid 12) := box18909_15_gram304_rightRows.map Grid.ofRows
private theorem box18909_15_gram304_right_eq : splitChild? row18909Orientation.signs box18909_15_gram304_run0 0 0 1 9 (99316750596599) true = box18909_15_gram304_right := by decide +kernel

private def box18909_15_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram304_left.bind (run row18909Orientation.signs 32 0x631061526052659160516195653263916390213032106194215360526451605150313210619464532153615265326391534163902130321021535491539143919051903121303210))).map Grid.toRows)
private def box18909_15_gram305_run0 : Option (Grid 12) := box18909_15_gram305_run0Rows.map Grid.ofRows
private theorem box18909_15_gram305_run0_eq : (box18909_15_gram304_left.bind (run row18909Orientation.signs 32 0x631061526052659160516195653263916390213032106194215360526451605150313210619464532153615265326391534163902130321021535491539143919051903121303210)) = box18909_15_gram305_run0 := by decide +kernel

private def box18909_15_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram305_run0.bind (run row18909Orientation.signs 4 0x6310615260526591))).map Grid.toRows)
private def box18909_15_gram305_run32 : Option (Grid 12) := box18909_15_gram305_run32Rows.map Grid.ofRows
private theorem box18909_15_gram305_run32_eq : (box18909_15_gram305_run0.bind (run row18909Orientation.signs 4 0x6310615260526591)) = box18909_15_gram305_run32 := by decide +kernel

private theorem box18909_15_gram305_run : box18909_15_gram304_left.bind (run row18909Orientation.signs 36 0x631061526052659160516195653263916390213032106194215360526451605150313210619464532153615265326391534163902130321021535491539143919051903121303210) = box18909_15_gram305_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x631061526052659160516195653263916390213032106194215360526451605150313210619464532153615265326391534163902130321021535491539143919051903121303210 box18909_15_gram305_run0_eq (box18909_15_gram305_run32_eq)

def box18909_15_gram305 : Tree 12 := .close 36 0x631061526052659160516195653263916390213032106194215360526451605150313210619464532153615265326391534163902130321021535491539143919051903121303210
private theorem box18909_15_gram305_checked : box18909_15_gram305.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram304_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram305_run (by decide +kernel)

private def box18909_15_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram304_right.bind (run row18909Orientation.signs 30 0x605265326591603163903290613061946093926364536052653263915031639032106194609460936453215365325491639153914391905190313210))).map Grid.toRows)
private def box18909_15_gram306_run0 : Option (Grid 12) := box18909_15_gram306_run0Rows.map Grid.ofRows
private theorem box18909_15_gram306_run0_eq : (box18909_15_gram304_right.bind (run row18909Orientation.signs 30 0x605265326591603163903290613061946093926364536052653263915031639032106194609460936453215365325491639153914391905190313210)) = box18909_15_gram306_run0 := by decide +kernel

private theorem box18909_15_gram306_run : box18909_15_gram304_right.bind (run row18909Orientation.signs 30 0x605265326591603163903290613061946093926364536052653263915031639032106194609460936453215365325491639153914391905190313210) = box18909_15_gram306_run0 :=
  box18909_15_gram306_run0_eq

def box18909_15_gram306 : Tree 12 := .close 30 0x605265326591603163903290613061946093926364536052653263915031639032106194609460936453215365325491639153914391905190313210
private theorem box18909_15_gram306_checked : box18909_15_gram306.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram304_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram306_run (by decide +kernel)

def box18909_15_gram304 : Tree 12 := .split 17 0x21536194645365326391619464536532639060525031403143515341639554919051 1 9 (99316750596599) box18909_15_gram305 box18909_15_gram306
private theorem box18909_15_gram304_checked : box18909_15_gram304.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram303_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram304_run box18909_15_gram304_left_eq box18909_15_gram304_right_eq box18909_15_gram305_checked box18909_15_gram306_checked

private def box18909_15_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram303_right.bind (run row18909Orientation.signs 4 0x7290709392539051))).map Grid.toRows)
private def box18909_15_gram307_run0 : Option (Grid 12) := box18909_15_gram307_run0Rows.map Grid.ofRows
private theorem box18909_15_gram307_run0_eq : (box18909_15_gram303_right.bind (run row18909Orientation.signs 4 0x7290709392539051)) = box18909_15_gram307_run0 := by decide +kernel

private theorem box18909_15_gram307_run : box18909_15_gram303_right.bind (run row18909Orientation.signs 4 0x7290709392539051) = box18909_15_gram307_run0 :=
  box18909_15_gram307_run0_eq

private def box18909_15_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram307_run0 0 0 1 9 (99316750596599) false).map Grid.toRows)
private def box18909_15_gram307_left : Option (Grid 12) := box18909_15_gram307_leftRows.map Grid.ofRows
private theorem box18909_15_gram307_left_eq : splitChild? row18909Orientation.signs box18909_15_gram307_run0 0 0 1 9 (99316750596599) false = box18909_15_gram307_left := by decide +kernel

private def box18909_15_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram307_run0 0 0 1 9 (99316750596599) true).map Grid.toRows)
private def box18909_15_gram307_right : Option (Grid 12) := box18909_15_gram307_rightRows.map Grid.ofRows
private theorem box18909_15_gram307_right_eq : splitChild? row18909Orientation.signs box18909_15_gram307_run0 0 0 1 9 (99316750596599) true = box18909_15_gram307_right := by decide +kernel

private def box18909_15_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram307_left.bind (run row18909Orientation.signs 30 0xa19561946391a971a27164516194729364539253215361526532a2516390a19560526532a97150316395a195a97153416390a1955491439190519031))).map Grid.toRows)
private def box18909_15_gram308_run0 : Option (Grid 12) := box18909_15_gram308_run0Rows.map Grid.ofRows
private theorem box18909_15_gram308_run0_eq : (box18909_15_gram307_left.bind (run row18909Orientation.signs 30 0xa19561946391a971a27164516194729364539253215361526532a2516390a19560526532a97150316395a195a97153416390a1955491439190519031)) = box18909_15_gram308_run0 := by decide +kernel

private theorem box18909_15_gram308_run : box18909_15_gram307_left.bind (run row18909Orientation.signs 30 0xa19561946391a971a27164516194729364539253215361526532a2516390a19560526532a97150316395a195a97153416390a1955491439190519031) = box18909_15_gram308_run0 :=
  box18909_15_gram308_run0_eq

private def box18909_15_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram308_run0 0 0 3 9 (-86070898733552) false).map Grid.toRows)
private def box18909_15_gram308_left : Option (Grid 12) := box18909_15_gram308_leftRows.map Grid.ofRows
private theorem box18909_15_gram308_left_eq : splitChild? row18909Orientation.signs box18909_15_gram308_run0 0 0 3 9 (-86070898733552) false = box18909_15_gram308_left := by decide +kernel

private def box18909_15_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram308_run0 0 0 3 9 (-86070898733552) true).map Grid.toRows)
private def box18909_15_gram308_right : Option (Grid 12) := box18909_15_gram308_rightRows.map Grid.ofRows
private theorem box18909_15_gram308_right_eq : splitChild? row18909Orientation.signs box18909_15_gram308_run0 0 0 3 9 (-86070898733552) true = box18909_15_gram308_right := by decide +kernel

private def box18909_15_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram308_left.bind (run row18909Orientation.signs 32 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052653275a1905160514051a031a621639032902130a195a975a2757293926350626152a0526052653275a1a27190516051503163903290213072a5a195a975759372939253215350626052653275a1a691a26198418541534150316390329021303210a397a195a9757593819360939253215375a1a69163915391439190313210))).map Grid.toRows)
private def box18909_15_gram309_run0 : Option (Grid 12) := box18909_15_gram309_run0Rows.map Grid.ofRows
private theorem box18909_15_gram309_run0_eq : (box18909_15_gram308_left.bind (run row18909Orientation.signs 32 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052653275a1905160514051a031a621639032902130a195a975a2757293926350626152a0526052653275a1a27190516051503163903290213072a5a195a975759372939253215350626052653275a1a691a26198418541534150316390329021303210a397a195a9757593819360939253215375a1a69163915391439190313210)) = box18909_15_gram309_run0 := by decide +kernel

private def box18909_15_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram309_run0.bind (run row18909Orientation.signs 32 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052653275a1905160514051a031a621639032902130a195a975a2757293926350626152a0526052653275a1a27190516051503163903290213072a5a195a9757593))).map Grid.toRows)
private def box18909_15_gram309_run32 : Option (Grid 12) := box18909_15_gram309_run32Rows.map Grid.ofRows
private theorem box18909_15_gram309_run32_eq : (box18909_15_gram309_run0.bind (run row18909Orientation.signs 32 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052653275a1905160514051a031a621639032902130a195a975a2757293926350626152a0526052653275a1a27190516051503163903290213072a5a195a9757593)) = box18909_15_gram309_run32 := by decide +kernel

private def box18909_15_gram309_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram309_run32.bind (run row18909Orientation.signs 32 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052))).map Grid.toRows)
private def box18909_15_gram309_run64 : Option (Grid 12) := box18909_15_gram309_run64Rows.map Grid.ofRows
private theorem box18909_15_gram309_run64_eq : (box18909_15_gram309_run32.bind (run row18909Orientation.signs 32 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052)) = box18909_15_gram309_run64 := by decide +kernel

private def box18909_15_gram309_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram309_run64.bind (run row18909Orientation.signs 21 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365))).map Grid.toRows)
private def box18909_15_gram309_run96 : Option (Grid 12) := box18909_15_gram309_run96Rows.map Grid.ofRows
private theorem box18909_15_gram309_run96_eq : (box18909_15_gram309_run64.bind (run row18909Orientation.signs 21 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365)) = box18909_15_gram309_run96 := by decide +kernel

private theorem box18909_15_gram309_run : box18909_15_gram308_left.bind (run row18909Orientation.signs 117 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052653275a1905160514051a031a621639032902130a195a975a2757293926350626152a0526052653275a1a27190516051503163903290213072a5a195a975759372939253215350626052653275a1a691a26198418541534150316390329021303210a397a195a9757593819360939253215375a1a69163915391439190313210) = box18909_15_gram309_run96 :=
  run_from_eq row18909Orientation.signs 32 85 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052653275a1905160514051a031a621639032902130a195a975a2757293926350626152a0526052653275a1a27190516051503163903290213072a5a195a975759372939253215350626052653275a1a691a26198418541534150316390329021303210a397a195a9757593819360939253215375a1a69163915391439190313210 box18909_15_gram309_run0_eq (run_from_eq row18909Orientation.signs 32 53 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052653275a1905160514051a031a621639032902130a195a975a2757293926350626152a0526052653275a1a27190516051503163903290213072a5a195a9757593 box18909_15_gram309_run32_eq (run_from_eq row18909Orientation.signs 32 21 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052 box18909_15_gram309_run64_eq (box18909_15_gram309_run96_eq)))

def box18909_15_gram309 : Tree 12 := .close 117 0xb096b084b4a3b483b362a49143519051405163903290b9809840a310b29882b6b2a6a495a195a275b365b065b9a375937293a97392638653b5625362b0625062a0526532905160514051a621869063908290329098402130a310b2a6a275b3657293926350626152a052653275a1905160514051a031a621639032902130a195a975a2757293926350626152a0526052653275a1a27190516051503163903290213072a5a195a975759372939253215350626052653275a1a691a26198418541534150316390329021303210a397a195a9757593819360939253215375a1a69163915391439190313210
private theorem box18909_15_gram309_checked : box18909_15_gram309.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram308_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram309_run (by decide +kernel)

private def box18909_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram308_right.bind (run row18909Orientation.signs 32 0xb4a0b48080baa0b8b084b4a3b062a052605260a1a491a971a271a0515031a621a8402130b3a85397b2a6a395a195b065729350626152a052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a19572936152a052653275a1a691a491a971a471a271a07192613290213072a5a495a195a2937293925321536152653275a1a9714031639032902130a097a195a9757593719370936093925375a1439190313290))).map Grid.toRows)
private def box18909_15_gram310_run0 : Option (Grid 12) := box18909_15_gram310_run0Rows.map Grid.ofRows
private theorem box18909_15_gram310_run0_eq : (box18909_15_gram308_right.bind (run row18909Orientation.signs 32 0xb4a0b48080baa0b8b084b4a3b062a052605260a1a491a971a271a0515031a621a8402130b3a85397b2a6a395a195b065729350626152a052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a19572936152a052653275a1a691a491a971a471a271a07192613290213072a5a495a195a2937293925321536152653275a1a9714031639032902130a097a195a9757593719370936093925375a1439190313290)) = box18909_15_gram310_run0 := by decide +kernel

private def box18909_15_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram310_run0.bind (run row18909Orientation.signs 32 0xb4a0b48080baa0b8b084b4a3b062a052605260a1a491a971a271a0515031a621a8402130b3a85397b2a6a395a195b065729350626152a052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a19572936152a052653275a1a691a491a971a471))).map Grid.toRows)
private def box18909_15_gram310_run32 : Option (Grid 12) := box18909_15_gram310_run32Rows.map Grid.ofRows
private theorem box18909_15_gram310_run32_eq : (box18909_15_gram310_run0.bind (run row18909Orientation.signs 32 0xb4a0b48080baa0b8b084b4a3b062a052605260a1a491a971a271a0515031a621a8402130b3a85397b2a6a395a195b065729350626152a052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a19572936152a052653275a1a691a491a971a471)) = box18909_15_gram310_run32 := by decide +kernel

private def box18909_15_gram310_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram310_run32.bind (run row18909Orientation.signs 23 0xb4a0b48080baa0b8b084b4a3b062a052605260a1a491a971a271a0515031a621a8402130b3a85397b2a6a395a195))).map Grid.toRows)
private def box18909_15_gram310_run64 : Option (Grid 12) := box18909_15_gram310_run64Rows.map Grid.ofRows
private theorem box18909_15_gram310_run64_eq : (box18909_15_gram310_run32.bind (run row18909Orientation.signs 23 0xb4a0b48080baa0b8b084b4a3b062a052605260a1a491a971a271a0515031a621a8402130b3a85397b2a6a395a195)) = box18909_15_gram310_run64 := by decide +kernel

private theorem box18909_15_gram310_run : box18909_15_gram308_right.bind (run row18909Orientation.signs 87 0xb4a0b48080baa0b8b084b4a3b062a052605260a1a491a971a271a0515031a621a8402130b3a85397b2a6a395a195b065729350626152a052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a19572936152a052653275a1a691a491a971a471a271a07192613290213072a5a495a195a2937293925321536152653275a1a9714031639032902130a097a195a9757593719370936093925375a1439190313290) = box18909_15_gram310_run64 :=
  run_from_eq row18909Orientation.signs 32 55 0xb4a0b48080baa0b8b084b4a3b062a052605260a1a491a971a271a0515031a621a8402130b3a85397b2a6a395a195b065729350626152a052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a19572936152a052653275a1a691a491a971a471a271a07192613290213072a5a495a195a2937293925321536152653275a1a9714031639032902130a097a195a9757593719370936093925375a1439190313290 box18909_15_gram310_run0_eq (run_from_eq row18909Orientation.signs 32 23 0xb4a0b48080baa0b8b084b4a3b062a052605260a1a491a971a271a0515031a621a8402130b3a85397b2a6a395a195b065729350626152a052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a19572936152a052653275a1a691a491a971a471 box18909_15_gram310_run32_eq (box18909_15_gram310_run64_eq))

def box18909_15_gram310 : Tree 12 := .close 87 0xb4a0b48080baa0b8b084b4a3b062a052605260a1a491a971a271a0515031a621a8402130b3a85397b2a6a395a195b065729350626152a052653275a160a1a691a4916391a971a271a0715031a6213290a8402130539792a572a5a19572936152a052653275a1a691a491a971a471a271a07192613290213072a5a495a195a2937293925321536152653275a1a9714031639032902130a097a195a9757593719370936093925375a1439190313290
private theorem box18909_15_gram310_checked : box18909_15_gram310.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram308_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram310_run (by decide +kernel)

def box18909_15_gram308 : Tree 12 := .split 30 0xa19561946391a971a27164516194729364539253215361526532a2516390a19560526532a97150316395a195a97153416390a1955491439190519031 3 9 (-86070898733552) box18909_15_gram309 box18909_15_gram310
private theorem box18909_15_gram308_checked : box18909_15_gram308.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram307_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram308_run box18909_15_gram308_left_eq box18909_15_gram308_right_eq box18909_15_gram309_checked box18909_15_gram310_checked

private def box18909_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram307_right.bind (run row18909Orientation.signs 32 0x98b68690b9809840b065b562b0625062605290516051b2655062615265326391605163903210619460946453215361526052653250314031639021303210639521536052653243515341503163906395549153914391905198319031))).map Grid.toRows)
private def box18909_15_gram311_run0 : Option (Grid 12) := box18909_15_gram311_run0Rows.map Grid.ofRows
private theorem box18909_15_gram311_run0_eq : (box18909_15_gram307_right.bind (run row18909Orientation.signs 32 0x98b68690b9809840b065b562b0625062605290516051b2655062615265326391605163903210619460946453215361526052653250314031639021303210639521536052653243515341503163906395549153914391905198319031)) = box18909_15_gram311_run0 := by decide +kernel

private def box18909_15_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram311_run0.bind (run row18909Orientation.signs 14 0x98b68690b9809840b065b562b0625062605290516051b26550626152))).map Grid.toRows)
private def box18909_15_gram311_run32 : Option (Grid 12) := box18909_15_gram311_run32Rows.map Grid.ofRows
private theorem box18909_15_gram311_run32_eq : (box18909_15_gram311_run0.bind (run row18909Orientation.signs 14 0x98b68690b9809840b065b562b0625062605290516051b26550626152)) = box18909_15_gram311_run32 := by decide +kernel

private theorem box18909_15_gram311_run : box18909_15_gram307_right.bind (run row18909Orientation.signs 46 0x98b68690b9809840b065b562b0625062605290516051b2655062615265326391605163903210619460946453215361526052653250314031639021303210639521536052653243515341503163906395549153914391905198319031) = box18909_15_gram311_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x98b68690b9809840b065b562b0625062605290516051b2655062615265326391605163903210619460946453215361526052653250314031639021303210639521536052653243515341503163906395549153914391905198319031 box18909_15_gram311_run0_eq (box18909_15_gram311_run32_eq)

def box18909_15_gram311 : Tree 12 := .close 46 0x98b68690b9809840b065b562b0625062605290516051b2655062615265326391605163903210619460946453215361526052653250314031639021303210639521536052653243515341503163906395549153914391905198319031
private theorem box18909_15_gram311_checked : box18909_15_gram311.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram307_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram311_run (by decide +kernel)

def box18909_15_gram307 : Tree 12 := .split 4 0x7290709392539051 1 9 (99316750596599) box18909_15_gram308 box18909_15_gram311
private theorem box18909_15_gram307_checked : box18909_15_gram307.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram303_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram307_run box18909_15_gram307_left_eq box18909_15_gram307_right_eq box18909_15_gram308_checked box18909_15_gram311_checked

def box18909_15_gram303 : Tree 12 := .split 1 0x9031 5 9 (118101394998275) box18909_15_gram304 box18909_15_gram307
private theorem box18909_15_gram303_checked : box18909_15_gram303.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram297_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram303_run box18909_15_gram303_left_eq box18909_15_gram303_right_eq box18909_15_gram304_checked box18909_15_gram307_checked

def box18909_15_gram297 : Tree 12 := .split 4 0x4351754154914391 3 9 (-97309804089542) box18909_15_gram298 box18909_15_gram303
private theorem box18909_15_gram297_checked : box18909_15_gram297.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram296_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram297_run box18909_15_gram297_left_eq box18909_15_gram297_right_eq box18909_15_gram298_checked box18909_15_gram303_checked

private def box18909_15_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram296_right.bind (run row18909Orientation.signs 32 0x4096609464536052653290519031503140316390329092a59174a2936093a953605265327491539143919351435190519031503163903210a397a3956395a9757194917475936593925321537591749154915391a9719351905195319031))).map Grid.toRows)
private def box18909_15_gram312_run0 : Option (Grid 12) := box18909_15_gram312_run0Rows.map Grid.ofRows
private theorem box18909_15_gram312_run0_eq : (box18909_15_gram296_right.bind (run row18909Orientation.signs 32 0x4096609464536052653290519031503140316390329092a59174a2936093a953605265327491539143919351435190519031503163903210a397a3956395a9757194917475936593925321537591749154915391a9719351905195319031)) = box18909_15_gram312_run0 := by decide +kernel

private def box18909_15_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram312_run0.bind (run row18909Orientation.signs 15 0x4096609464536052653290519031503140316390329092a59174a2936093))).map Grid.toRows)
private def box18909_15_gram312_run32 : Option (Grid 12) := box18909_15_gram312_run32Rows.map Grid.ofRows
private theorem box18909_15_gram312_run32_eq : (box18909_15_gram312_run0.bind (run row18909Orientation.signs 15 0x4096609464536052653290519031503140316390329092a59174a2936093)) = box18909_15_gram312_run32 := by decide +kernel

private theorem box18909_15_gram312_run : box18909_15_gram296_right.bind (run row18909Orientation.signs 47 0x4096609464536052653290519031503140316390329092a59174a2936093a953605265327491539143919351435190519031503163903210a397a3956395a9757194917475936593925321537591749154915391a9719351905195319031) = box18909_15_gram312_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x4096609464536052653290519031503140316390329092a59174a2936093a953605265327491539143919351435190519031503163903210a397a3956395a9757194917475936593925321537591749154915391a9719351905195319031 box18909_15_gram312_run0_eq (box18909_15_gram312_run32_eq)

def box18909_15_gram312 : Tree 12 := .close 47 0x4096609464536052653290519031503140316390329092a59174a2936093a953605265327491539143919351435190519031503163903210a397a3956395a9757194917475936593925321537591749154915391a9719351905195319031
private theorem box18909_15_gram312_checked : box18909_15_gram312.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram296_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram312_run (by decide +kernel)

def box18909_15_gram296 : Tree 12 := .split 0 0x0 1 9 (111968264630948) box18909_15_gram297 box18909_15_gram312
private theorem box18909_15_gram296_checked : box18909_15_gram296.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram292_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram296_run box18909_15_gram296_left_eq box18909_15_gram296_right_eq box18909_15_gram297_checked box18909_15_gram312_checked

def box18909_15_gram292 : Tree 12 := .split 1 0xa397 5 9 (102962482818825) box18909_15_gram293 box18909_15_gram296
theorem box18909_15_gram292_checked : box18909_15_gram292.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram291_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram292_run box18909_15_gram292_left_eq box18909_15_gram292_right_eq box18909_15_gram293_checked box18909_15_gram296_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
