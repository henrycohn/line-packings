module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram1038_run : box27686_9_gram1037_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1037_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1037_left

private def box27686_9_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1037_left 0 0 1 7 (-35791059235531) false).map Grid.toRows)
private def box27686_9_gram1038_left : Option (Grid 12) := box27686_9_gram1038_leftRows.map Grid.ofRows
private theorem box27686_9_gram1038_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1037_left 0 0 1 7 (-35791059235531) false = box27686_9_gram1038_left := by decide +kernel

private def box27686_9_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1037_left 0 0 1 7 (-35791059235531) true).map Grid.toRows)
private def box27686_9_gram1038_right : Option (Grid 12) := box27686_9_gram1038_rightRows.map Grid.ofRows
private theorem box27686_9_gram1038_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1037_left 0 0 1 7 (-35791059235531) true = box27686_9_gram1038_right := by decide +kernel

private def box27686_9_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1038_left.bind (run row27686Orientation.signs 16 0x8174817387a18490817487a140818490983084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_9_gram1039_run0 : Option (Grid 12) := box27686_9_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1039_run0_eq : (box27686_9_gram1038_left.bind (run row27686Orientation.signs 16 0x8174817387a18490817487a140818490983084a78173807387a1a47187317031)) = box27686_9_gram1039_run0 := by decide +kernel

private theorem box27686_9_gram1039_run : box27686_9_gram1038_left.bind (run row27686Orientation.signs 16 0x8174817387a18490817487a140818490983084a78173807387a1a47187317031) = box27686_9_gram1039_run0 :=
  box27686_9_gram1039_run0_eq

def box27686_9_gram1039 : Tree 12 := .close 16 0x8174817387a18490817487a140818490983084a78173807387a1a47187317031
private theorem box27686_9_gram1039_checked : box27686_9_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1038_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1039_run (by decide +kernel)

private def box27686_9_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1038_right.bind (run row27686Orientation.signs 10 0x9230a081a273807387a1a0739143a37143717031))).map Grid.toRows)
private def box27686_9_gram1040_run0 : Option (Grid 12) := box27686_9_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1040_run0_eq : (box27686_9_gram1038_right.bind (run row27686Orientation.signs 10 0x9230a081a273807387a1a0739143a37143717031)) = box27686_9_gram1040_run0 := by decide +kernel

private theorem box27686_9_gram1040_run : box27686_9_gram1038_right.bind (run row27686Orientation.signs 10 0x9230a081a273807387a1a0739143a37143717031) = box27686_9_gram1040_run0 :=
  box27686_9_gram1040_run0_eq

private def box27686_9_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1040_run0 0 0 3 7 (121386703453268) false).map Grid.toRows)
private def box27686_9_gram1040_left : Option (Grid 12) := box27686_9_gram1040_leftRows.map Grid.ofRows
private theorem box27686_9_gram1040_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1040_run0 0 0 3 7 (121386703453268) false = box27686_9_gram1040_left := by decide +kernel

private def box27686_9_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1040_run0 0 0 3 7 (121386703453268) true).map Grid.toRows)
private def box27686_9_gram1040_right : Option (Grid 12) := box27686_9_gram1040_rightRows.map Grid.ofRows
private theorem box27686_9_gram1040_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1040_run0 0 0 3 7 (121386703453268) true = box27686_9_gram1040_right := by decide +kernel

private def box27686_9_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1040_left.bind (run row27686Orientation.signs 7 0x2173327098306320607270313270))).map Grid.toRows)
private def box27686_9_gram1041_run0 : Option (Grid 12) := box27686_9_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1041_run0_eq : (box27686_9_gram1040_left.bind (run row27686Orientation.signs 7 0x2173327098306320607270313270)) = box27686_9_gram1041_run0 := by decide +kernel

private theorem box27686_9_gram1041_run : box27686_9_gram1040_left.bind (run row27686Orientation.signs 7 0x2173327098306320607270313270) = box27686_9_gram1041_run0 :=
  box27686_9_gram1041_run0_eq

private def box27686_9_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1041_run0 0 0 1 10 (76941210275700) false).map Grid.toRows)
private def box27686_9_gram1041_left : Option (Grid 12) := box27686_9_gram1041_leftRows.map Grid.ofRows
private theorem box27686_9_gram1041_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1041_run0 0 0 1 10 (76941210275700) false = box27686_9_gram1041_left := by decide +kernel

private def box27686_9_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1041_run0 0 0 1 10 (76941210275700) true).map Grid.toRows)
private def box27686_9_gram1041_right : Option (Grid 12) := box27686_9_gram1041_rightRows.map Grid.ofRows
private theorem box27686_9_gram1041_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1041_run0 0 0 1 10 (76941210275700) true = box27686_9_gram1041_right := by decide +kernel

private def box27686_9_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1041_left.bind (run row27686Orientation.signs 32 0x647292a021a0849043906320429761a5a685b1939783b1839183817387a1a0814081a2719831903192a021a03270b398918381738073607287a185a184a1a0817081a971983197319830b0a8a983b78391838573847381738073765387a175a1a471a371a271))).map Grid.toRows)
private def box27686_9_gram1042_run0 : Option (Grid 12) := box27686_9_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1042_run0_eq : (box27686_9_gram1041_left.bind (run row27686Orientation.signs 32 0x647292a021a0849043906320429761a5a685b1939783b1839183817387a1a0814081a2719831903192a021a03270b398918381738073607287a185a184a1a0817081a971983197319830b0a8a983b78391838573847381738073765387a175a1a471a371a271)) = box27686_9_gram1042_run0 := by decide +kernel

private def box27686_9_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1042_run0.bind (run row27686Orientation.signs 19 0x647292a021a0849043906320429761a5a685b1939783b1839183817387a1a0814081a2719831))).map Grid.toRows)
private def box27686_9_gram1042_run32 : Option (Grid 12) := box27686_9_gram1042_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1042_run32_eq : (box27686_9_gram1042_run0.bind (run row27686Orientation.signs 19 0x647292a021a0849043906320429761a5a685b1939783b1839183817387a1a0814081a2719831)) = box27686_9_gram1042_run32 := by decide +kernel

private theorem box27686_9_gram1042_run : box27686_9_gram1041_left.bind (run row27686Orientation.signs 51 0x647292a021a0849043906320429761a5a685b1939783b1839183817387a1a0814081a2719831903192a021a03270b398918381738073607287a185a184a1a0817081a971983197319830b0a8a983b78391838573847381738073765387a175a1a471a371a271) = box27686_9_gram1042_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x647292a021a0849043906320429761a5a685b1939783b1839183817387a1a0814081a2719831903192a021a03270b398918381738073607287a185a184a1a0817081a971983197319830b0a8a983b78391838573847381738073765387a175a1a471a371a271 box27686_9_gram1042_run0_eq (box27686_9_gram1042_run32_eq)

private def box27686_9_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1042_run32 0 0 1 7 (-27117531938008) false).map Grid.toRows)
private def box27686_9_gram1042_left : Option (Grid 12) := box27686_9_gram1042_leftRows.map Grid.ofRows
private theorem box27686_9_gram1042_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1042_run32 0 0 1 7 (-27117531938008) false = box27686_9_gram1042_left := by decide +kernel

private def box27686_9_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1042_run32 0 0 1 7 (-27117531938008) true).map Grid.toRows)
private def box27686_9_gram1042_right : Option (Grid 12) := box27686_9_gram1042_rightRows.map Grid.ofRows
private theorem box27686_9_gram1042_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1042_run32 0 0 1 7 (-27117531938008) true = box27686_9_gram1042_right := by decide +kernel

private def box27686_9_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1042_left.bind (run row27686Orientation.signs 30 0x90b8b072b781b2818271874121a08490b1809840b098b297b19781749783918382738173a073807387a184a1b7819871a471a371a271974187317031))).map Grid.toRows)
private def box27686_9_gram1043_run0 : Option (Grid 12) := box27686_9_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1043_run0_eq : (box27686_9_gram1042_left.bind (run row27686Orientation.signs 30 0x90b8b072b781b2818271874121a08490b1809840b098b297b19781749783918382738173a073807387a184a1b7819871a471a371a271974187317031)) = box27686_9_gram1043_run0 := by decide +kernel

private theorem box27686_9_gram1043_run : box27686_9_gram1042_left.bind (run row27686Orientation.signs 30 0x90b8b072b781b2818271874121a08490b1809840b098b297b19781749783918382738173a073807387a184a1b7819871a471a371a271974187317031) = box27686_9_gram1043_run0 :=
  box27686_9_gram1043_run0_eq

def box27686_9_gram1043 : Tree 12 := .close 30 0x90b8b072b781b2818271874121a08490b1809840b098b297b19781749783918382738173a073807387a184a1b7819871a471a371a271974187317031
private theorem box27686_9_gram1043_checked : box27686_9_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1042_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1043_run (by decide +kernel)

private def box27686_9_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1042_right.bind (run row27686Orientation.signs 32 0x4063645364726372607263717680762086b960a996b8429761a5a685967260728571547192a032708640a9839783a073807376536453607287a175a184a1a971a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_9_gram1044_run0 : Option (Grid 12) := box27686_9_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1044_run0_eq : (box27686_9_gram1042_right.bind (run row27686Orientation.signs 32 0x4063645364726372607263717680762086b960a996b8429761a5a685967260728571547192a032708640a9839783a073807376536453607287a175a184a1a971a4715471a371637153714371a271765197317031)) = box27686_9_gram1044_run0 := by decide +kernel

private def box27686_9_gram1044_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1044_run0.bind (run row27686Orientation.signs 10 0x4063645364726372607263717680762086b960a9))).map Grid.toRows)
private def box27686_9_gram1044_run32 : Option (Grid 12) := box27686_9_gram1044_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1044_run32_eq : (box27686_9_gram1044_run0.bind (run row27686Orientation.signs 10 0x4063645364726372607263717680762086b960a9)) = box27686_9_gram1044_run32 := by decide +kernel

private theorem box27686_9_gram1044_run : box27686_9_gram1042_right.bind (run row27686Orientation.signs 42 0x4063645364726372607263717680762086b960a996b8429761a5a685967260728571547192a032708640a9839783a073807376536453607287a175a184a1a971a4715471a371637153714371a271765197317031) = box27686_9_gram1044_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x4063645364726372607263717680762086b960a996b8429761a5a685967260728571547192a032708640a9839783a073807376536453607287a175a184a1a971a4715471a371637153714371a271765197317031 box27686_9_gram1044_run0_eq (box27686_9_gram1044_run32_eq)

def box27686_9_gram1044 : Tree 12 := .close 42 0x4063645364726372607263717680762086b960a996b8429761a5a685967260728571547192a032708640a9839783a073807376536453607287a175a184a1a971a4715471a371637153714371a271765197317031
private theorem box27686_9_gram1044_checked : box27686_9_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1042_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1044_run (by decide +kernel)

def box27686_9_gram1042 : Tree 12 := .split 51 0x647292a021a0849043906320429761a5a685b1939783b1839183817387a1a0814081a2719831903192a021a03270b398918381738073607287a185a184a1a0817081a971983197319830b0a8a983b78391838573847381738073765387a175a1a471a371a271 1 7 (-27117531938008) box27686_9_gram1043 box27686_9_gram1044
private theorem box27686_9_gram1042_checked : box27686_9_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1041_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1042_run box27686_9_gram1042_left_eq box27686_9_gram1042_right_eq box27686_9_gram1043_checked box27686_9_gram1044_checked

private def box27686_9_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1041_right.bind (run row27686Orientation.signs 14 0x40518490847350a1a0815471405181738073507387a175a154a1a471))).map Grid.toRows)
private def box27686_9_gram1045_run0 : Option (Grid 12) := box27686_9_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1045_run0_eq : (box27686_9_gram1041_right.bind (run row27686Orientation.signs 14 0x40518490847350a1a0815471405181738073507387a175a154a1a471)) = box27686_9_gram1045_run0 := by decide +kernel

private theorem box27686_9_gram1045_run : box27686_9_gram1041_right.bind (run row27686Orientation.signs 14 0x40518490847350a1a0815471405181738073507387a175a154a1a471) = box27686_9_gram1045_run0 :=
  box27686_9_gram1045_run0_eq

private def box27686_9_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1045_run0 0 0 1 7 (-27117531938008) false).map Grid.toRows)
private def box27686_9_gram1045_left : Option (Grid 12) := box27686_9_gram1045_leftRows.map Grid.ofRows
private theorem box27686_9_gram1045_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1045_run0 0 0 1 7 (-27117531938008) false = box27686_9_gram1045_left := by decide +kernel

private def box27686_9_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1045_run0 0 0 1 7 (-27117531938008) true).map Grid.toRows)
private def box27686_9_gram1045_right : Option (Grid 12) := box27686_9_gram1045_rightRows.map Grid.ofRows
private theorem box27686_9_gram1045_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1045_run0 0 0 1 7 (-27117531938008) true = box27686_9_gram1045_right := by decide +kernel

private def box27686_9_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1045_left.bind (run row27686Orientation.signs 32 0x861086b960a996b8a685819380739672857197418741854192a08490a980a94098408640612086b996b8608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a021a08490a980a94098408640632043a764a5a685a974918385738173a07380736453607287a175a184a154a18571a4715471a371637153714371a27187317031))).map Grid.toRows)
private def box27686_9_gram1046_run0 : Option (Grid 12) := box27686_9_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1046_run0_eq : (box27686_9_gram1045_left.bind (run row27686Orientation.signs 32 0x861086b960a996b8a685819380739672857197418741854192a08490a980a94098408640612086b996b8608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a021a08490a980a94098408640632043a764a5a685a974918385738173a07380736453607287a175a184a154a18571a4715471a371637153714371a27187317031)) = box27686_9_gram1046_run0 := by decide +kernel

private def box27686_9_gram1046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1046_run0.bind (run row27686Orientation.signs 32 0x861086b960a996b8a685819380739672857197418741854192a08490a980a94098408640612086b996b8608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a0))).map Grid.toRows)
private def box27686_9_gram1046_run32 : Option (Grid 12) := box27686_9_gram1046_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1046_run32_eq : (box27686_9_gram1046_run0.bind (run row27686Orientation.signs 32 0x861086b960a996b8a685819380739672857197418741854192a08490a980a94098408640612086b996b8608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a0)) = box27686_9_gram1046_run32 := by decide +kernel

private def box27686_9_gram1046_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1046_run32.bind (run row27686Orientation.signs 12 0x861086b960a996b8a6858193807396728571974187418541))).map Grid.toRows)
private def box27686_9_gram1046_run64 : Option (Grid 12) := box27686_9_gram1046_run64Rows.map Grid.ofRows
private theorem box27686_9_gram1046_run64_eq : (box27686_9_gram1046_run32.bind (run row27686Orientation.signs 12 0x861086b960a996b8a6858193807396728571974187418541)) = box27686_9_gram1046_run64 := by decide +kernel

private theorem box27686_9_gram1046_run : box27686_9_gram1045_left.bind (run row27686Orientation.signs 76 0x861086b960a996b8a685819380739672857197418741854192a08490a980a94098408640612086b996b8608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a021a08490a980a94098408640632043a764a5a685a974918385738173a07380736453607287a175a184a154a18571a4715471a371637153714371a27187317031) = box27686_9_gram1046_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x861086b960a996b8a685819380739672857197418741854192a08490a980a94098408640612086b996b8608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a021a08490a980a94098408640632043a764a5a685a974918385738173a07380736453607287a175a184a154a18571a4715471a371637153714371a27187317031 box27686_9_gram1046_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x861086b960a996b8a685819380739672857197418741854192a08490a980a94098408640612086b996b8608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a0 box27686_9_gram1046_run32_eq (box27686_9_gram1046_run64_eq))

def box27686_9_gram1046 : Tree 12 := .close 76 0x861086b960a996b8a685819380739672857197418741854192a08490a980a94098408640612086b996b8608491749783918381738073645398439672647287a142a1a08140818471547153714371a27176519741903192a021a08490a980a94098408640632043a764a5a685a974918385738173a07380736453607287a175a184a154a18571a4715471a371637153714371a27187317031
private theorem box27686_9_gram1046_checked : box27686_9_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1045_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1046_run (by decide +kernel)

private def box27686_9_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1045_right.bind (run row27686Orientation.signs 32 0x86b996b886b996b88640632086b996b86072864086b996b864537692967292a08640632086b996b86072a271864086b996b821a764537692967292a086406320607287a184a1a971a271954198319731439096b821a797838073765364539143a271405198314390864063208173217364536472607287a184a150a15471537176514051503132709830a98342738173a07380739143a07287a175a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_9_gram1047_run0 : Option (Grid 12) := box27686_9_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1047_run0_eq : (box27686_9_gram1045_right.bind (run row27686Orientation.signs 32 0x86b996b886b996b88640632086b996b86072864086b996b864537692967292a08640632086b996b86072a271864086b996b821a764537692967292a086406320607287a184a1a971a271954198319731439096b821a797838073765364539143a271405198314390864063208173217364536472607287a184a150a15471537176514051503132709830a98342738173a07380739143a07287a175a1a4715471a3716371537143717031)) = box27686_9_gram1047_run0 := by decide +kernel

private def box27686_9_gram1047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1047_run0.bind (run row27686Orientation.signs 32 0x86b996b886b996b88640632086b996b86072864086b996b864537692967292a08640632086b996b86072a271864086b996b821a764537692967292a086406320607287a184a1a971a271954198319731439096b821a797838073765364539143a2714051983143908640))).map Grid.toRows)
private def box27686_9_gram1047_run32 : Option (Grid 12) := box27686_9_gram1047_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1047_run32_eq : (box27686_9_gram1047_run0.bind (run row27686Orientation.signs 32 0x86b996b886b996b88640632086b996b86072864086b996b864537692967292a08640632086b996b86072a271864086b996b821a764537692967292a086406320607287a184a1a971a271954198319731439096b821a797838073765364539143a2714051983143908640)) = box27686_9_gram1047_run32 := by decide +kernel

private def box27686_9_gram1047_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1047_run32.bind (run row27686Orientation.signs 21 0x86b996b886b996b88640632086b996b86072864086b996b864537692967292a08640632086b996b86072))).map Grid.toRows)
private def box27686_9_gram1047_run64 : Option (Grid 12) := box27686_9_gram1047_run64Rows.map Grid.ofRows
private theorem box27686_9_gram1047_run64_eq : (box27686_9_gram1047_run32.bind (run row27686Orientation.signs 21 0x86b996b886b996b88640632086b996b86072864086b996b864537692967292a08640632086b996b86072)) = box27686_9_gram1047_run64 := by decide +kernel

private theorem box27686_9_gram1047_run : box27686_9_gram1045_right.bind (run row27686Orientation.signs 85 0x86b996b886b996b88640632086b996b86072864086b996b864537692967292a08640632086b996b86072a271864086b996b821a764537692967292a086406320607287a184a1a971a271954198319731439096b821a797838073765364539143a271405198314390864063208173217364536472607287a184a150a15471537176514051503132709830a98342738173a07380739143a07287a175a1a4715471a3716371537143717031) = box27686_9_gram1047_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x86b996b886b996b88640632086b996b86072864086b996b864537692967292a08640632086b996b86072a271864086b996b821a764537692967292a086406320607287a184a1a971a271954198319731439096b821a797838073765364539143a271405198314390864063208173217364536472607287a184a150a15471537176514051503132709830a98342738173a07380739143a07287a175a1a4715471a3716371537143717031 box27686_9_gram1047_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x86b996b886b996b88640632086b996b86072864086b996b864537692967292a08640632086b996b86072a271864086b996b821a764537692967292a086406320607287a184a1a971a271954198319731439096b821a797838073765364539143a2714051983143908640 box27686_9_gram1047_run32_eq (box27686_9_gram1047_run64_eq))

private def box27686_9_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1047_run64 0 0 3 7 (115368963508989) false).map Grid.toRows)
private def box27686_9_gram1047_left : Option (Grid 12) := box27686_9_gram1047_leftRows.map Grid.ofRows
private theorem box27686_9_gram1047_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1047_run64 0 0 3 7 (115368963508989) false = box27686_9_gram1047_left := by decide +kernel

private def box27686_9_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1047_run64 0 0 3 7 (115368963508989) true).map Grid.toRows)
private def box27686_9_gram1047_right : Option (Grid 12) := box27686_9_gram1047_rightRows.map Grid.ofRows
private theorem box27686_9_gram1047_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1047_run64 0 0 3 7 (115368963508989) true = box27686_9_gram1047_right := by decide +kernel

private def box27686_9_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1047_left.bind (run row27686Orientation.signs 32 0x9672976292a0768086b960a996b8a6858573807397539672a072607287a1a9718571a2719541983192a021a0864086b996b8a98391838173a0738073975376536453a0726072a37153717031))).map Grid.toRows)
private def box27686_9_gram1048_run0 : Option (Grid 12) := box27686_9_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1048_run0_eq : (box27686_9_gram1047_left.bind (run row27686Orientation.signs 32 0x9672976292a0768086b960a996b8a6858573807397539672a072607287a1a9718571a2719541983192a021a0864086b996b8a98391838173a0738073975376536453a0726072a37153717031)) = box27686_9_gram1048_run0 := by decide +kernel

private def box27686_9_gram1048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1048_run0.bind (run row27686Orientation.signs 6 0x9672976292a0768086b960a9))).map Grid.toRows)
private def box27686_9_gram1048_run32 : Option (Grid 12) := box27686_9_gram1048_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1048_run32_eq : (box27686_9_gram1048_run0.bind (run row27686Orientation.signs 6 0x9672976292a0768086b960a9)) = box27686_9_gram1048_run32 := by decide +kernel

private theorem box27686_9_gram1048_run : box27686_9_gram1047_left.bind (run row27686Orientation.signs 38 0x9672976292a0768086b960a996b8a6858573807397539672a072607287a1a9718571a2719541983192a021a0864086b996b8a98391838173a0738073975376536453a0726072a37153717031) = box27686_9_gram1048_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x9672976292a0768086b960a996b8a6858573807397539672a072607287a1a9718571a2719541983192a021a0864086b996b8a98391838173a0738073975376536453a0726072a37153717031 box27686_9_gram1048_run0_eq (box27686_9_gram1048_run32_eq)

def box27686_9_gram1048 : Tree 12 := .close 38 0x9672976292a0768086b960a996b8a6858573807397539672a072607287a1a9718571a2719541983192a021a0864086b996b8a98391838173a0738073975376536453a0726072a37153717031
private theorem box27686_9_gram1048_checked : box27686_9_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1047_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1048_run (by decide +kernel)

private def box27686_9_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1047_right.bind (run row27686Orientation.signs 22 0x86b996b898b686757692967285719831973192a086b98173a073914390439672a072a971a371437197317031))).map Grid.toRows)
private def box27686_9_gram1049_run0 : Option (Grid 12) := box27686_9_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1049_run0_eq : (box27686_9_gram1047_right.bind (run row27686Orientation.signs 22 0x86b996b898b686757692967285719831973192a086b98173a073914390439672a072a971a371437197317031)) = box27686_9_gram1049_run0 := by decide +kernel

private theorem box27686_9_gram1049_run : box27686_9_gram1047_right.bind (run row27686Orientation.signs 22 0x86b996b898b686757692967285719831973192a086b98173a073914390439672a072a971a371437197317031) = box27686_9_gram1049_run0 :=
  box27686_9_gram1049_run0_eq

def box27686_9_gram1049 : Tree 12 := .close 22 0x86b996b898b686757692967285719831973192a086b98173a073914390439672a072a971a371437197317031
private theorem box27686_9_gram1049_checked : box27686_9_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1047_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1049_run (by decide +kernel)

def box27686_9_gram1047 : Tree 12 := .split 85 0x86b996b886b996b88640632086b996b86072864086b996b864537692967292a08640632086b996b86072a271864086b996b821a764537692967292a086406320607287a184a1a971a271954198319731439096b821a797838073765364539143a271405198314390864063208173217364536472607287a184a150a15471537176514051503132709830a98342738173a07380739143a07287a175a1a4715471a3716371537143717031 3 7 (115368963508989) box27686_9_gram1048 box27686_9_gram1049
private theorem box27686_9_gram1047_checked : box27686_9_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1045_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1047_run box27686_9_gram1047_left_eq box27686_9_gram1047_right_eq box27686_9_gram1048_checked box27686_9_gram1049_checked

def box27686_9_gram1045 : Tree 12 := .split 14 0x40518490847350a1a0815471405181738073507387a175a154a1a471 1 7 (-27117531938008) box27686_9_gram1046 box27686_9_gram1047
private theorem box27686_9_gram1045_checked : box27686_9_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1041_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1045_run box27686_9_gram1045_left_eq box27686_9_gram1045_right_eq box27686_9_gram1046_checked box27686_9_gram1047_checked

def box27686_9_gram1041 : Tree 12 := .split 7 0x2173327098306320607270313270 1 10 (76941210275700) box27686_9_gram1042 box27686_9_gram1045
private theorem box27686_9_gram1041_checked : box27686_9_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1040_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1041_run box27686_9_gram1041_left_eq box27686_9_gram1041_right_eq box27686_9_gram1042_checked box27686_9_gram1045_checked

private def box27686_9_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1040_right.bind (run row27686Orientation.signs 32 0xb197b072b781b281b197b781b197b781b297b1979783b1838273b78170819831973192a0a98021803270b398b098b197b183918382738173807387a1b781a0817081a971a271983197319031b18021803270b398b098b197b783978391838173807387a1b781708182719831a9802180b0a882a7918382738173807398713271973187317031))).map Grid.toRows)
private def box27686_9_gram1050_run0 : Option (Grid 12) := box27686_9_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1050_run0_eq : (box27686_9_gram1040_right.bind (run row27686Orientation.signs 32 0xb197b072b781b281b197b781b197b781b297b1979783b1838273b78170819831973192a0a98021803270b398b098b197b183918382738173807387a1b781a0817081a971a271983197319031b18021803270b398b098b197b783978391838173807387a1b781708182719831a9802180b0a882a7918382738173807398713271973187317031)) = box27686_9_gram1050_run0 := by decide +kernel

private def box27686_9_gram1050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1050_run0.bind (run row27686Orientation.signs 32 0xb197b072b781b281b197b781b197b781b297b1979783b1838273b78170819831973192a0a98021803270b398b098b197b183918382738173807387a1b781a0817081a971a271))).map Grid.toRows)
private def box27686_9_gram1050_run32 : Option (Grid 12) := box27686_9_gram1050_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1050_run32_eq : (box27686_9_gram1050_run0.bind (run row27686Orientation.signs 32 0xb197b072b781b281b197b781b197b781b297b1979783b1838273b78170819831973192a0a98021803270b398b098b197b183918382738173807387a1b781a0817081a971a271)) = box27686_9_gram1050_run32 := by decide +kernel

private def box27686_9_gram1050_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1050_run32.bind (run row27686Orientation.signs 3 0xb197b072b781))).map Grid.toRows)
private def box27686_9_gram1050_run64 : Option (Grid 12) := box27686_9_gram1050_run64Rows.map Grid.ofRows
private theorem box27686_9_gram1050_run64_eq : (box27686_9_gram1050_run32.bind (run row27686Orientation.signs 3 0xb197b072b781)) = box27686_9_gram1050_run64 := by decide +kernel

private theorem box27686_9_gram1050_run : box27686_9_gram1040_right.bind (run row27686Orientation.signs 67 0xb197b072b781b281b197b781b197b781b297b1979783b1838273b78170819831973192a0a98021803270b398b098b197b183918382738173807387a1b781a0817081a971a271983197319031b18021803270b398b098b197b783978391838173807387a1b781708182719831a9802180b0a882a7918382738173807398713271973187317031) = box27686_9_gram1050_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb197b072b781b281b197b781b197b781b297b1979783b1838273b78170819831973192a0a98021803270b398b098b197b183918382738173807387a1b781a0817081a971a271983197319031b18021803270b398b098b197b783978391838173807387a1b781708182719831a9802180b0a882a7918382738173807398713271973187317031 box27686_9_gram1050_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb197b072b781b281b197b781b197b781b297b1979783b1838273b78170819831973192a0a98021803270b398b098b197b183918382738173807387a1b781a0817081a971a271 box27686_9_gram1050_run32_eq (box27686_9_gram1050_run64_eq))

private def box27686_9_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1050_run64 0 0 1 10 (76941210275700) false).map Grid.toRows)
private def box27686_9_gram1050_left : Option (Grid 12) := box27686_9_gram1050_leftRows.map Grid.ofRows
private theorem box27686_9_gram1050_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1050_run64 0 0 1 10 (76941210275700) false = box27686_9_gram1050_left := by decide +kernel

private def box27686_9_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1050_run64 0 0 1 10 (76941210275700) true).map Grid.toRows)
private def box27686_9_gram1050_right : Option (Grid 12) := box27686_9_gram1050_rightRows.map Grid.ofRows
private theorem box27686_9_gram1050_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1050_run64 0 0 1 10 (76941210275700) true = box27686_9_gram1050_right := by decide +kernel

private def box27686_9_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1050_left.bind (run row27686Orientation.signs 22 0x907397b2b792b2a1ba81b781ba71a27192a0a980b1802180b098b1979183718381738073b07287a1b781a081))).map Grid.toRows)
private def box27686_9_gram1051_run0 : Option (Grid 12) := box27686_9_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1051_run0_eq : (box27686_9_gram1050_left.bind (run row27686Orientation.signs 22 0x907397b2b792b2a1ba81b781ba71a27192a0a980b1802180b098b1979183718381738073b07287a1b781a081)) = box27686_9_gram1051_run0 := by decide +kernel

private theorem box27686_9_gram1051_run : box27686_9_gram1050_left.bind (run row27686Orientation.signs 22 0x907397b2b792b2a1ba81b781ba71a27192a0a980b1802180b098b1979183718381738073b07287a1b781a081) = box27686_9_gram1051_run0 :=
  box27686_9_gram1051_run0_eq

def box27686_9_gram1051 : Tree 12 := .close 22 0x907397b2b792b2a1ba81b781ba71a27192a0a980b1802180b098b1979183718381738073b07287a1b781a081
private theorem box27686_9_gram1051_checked : box27686_9_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1050_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1051_run (by decide +kernel)

private def box27686_9_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1050_right.bind (run row27686Orientation.signs 15 0x90b8b072b781b2a0b1a0ba80b0988073b07287a1b781b281a081ba71b780))).map Grid.toRows)
private def box27686_9_gram1052_run0 : Option (Grid 12) := box27686_9_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1052_run0_eq : (box27686_9_gram1050_right.bind (run row27686Orientation.signs 15 0x90b8b072b781b2a0b1a0ba80b0988073b07287a1b781b281a081ba71b780)) = box27686_9_gram1052_run0 := by decide +kernel

private theorem box27686_9_gram1052_run : box27686_9_gram1050_right.bind (run row27686Orientation.signs 15 0x90b8b072b781b2a0b1a0ba80b0988073b07287a1b781b281a081ba71b780) = box27686_9_gram1052_run0 :=
  box27686_9_gram1052_run0_eq

def box27686_9_gram1052 : Tree 12 := .close 15 0x90b8b072b781b2a0b1a0ba80b0988073b07287a1b781b281a081ba71b780
private theorem box27686_9_gram1052_checked : box27686_9_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1050_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1052_run (by decide +kernel)

def box27686_9_gram1050 : Tree 12 := .split 67 0xb197b072b781b281b197b781b197b781b297b1979783b1838273b78170819831973192a0a98021803270b398b098b197b183918382738173807387a1b781a0817081a971a271983197319031b18021803270b398b098b197b783978391838173807387a1b781708182719831a9802180b0a882a7918382738173807398713271973187317031 1 10 (76941210275700) box27686_9_gram1051 box27686_9_gram1052
private theorem box27686_9_gram1050_checked : box27686_9_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1040_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1050_run box27686_9_gram1050_left_eq box27686_9_gram1050_right_eq box27686_9_gram1051_checked box27686_9_gram1052_checked

def box27686_9_gram1040 : Tree 12 := .split 10 0x9230a081a273807387a1a0739143a37143717031 3 7 (121386703453268) box27686_9_gram1041 box27686_9_gram1050
private theorem box27686_9_gram1040_checked : box27686_9_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1038_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1040_run box27686_9_gram1040_left_eq box27686_9_gram1040_right_eq box27686_9_gram1041_checked box27686_9_gram1050_checked

def box27686_9_gram1038 : Tree 12 := .split 0 0x0 1 7 (-35791059235531) box27686_9_gram1039 box27686_9_gram1040
theorem box27686_9_gram1038_checked : box27686_9_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1037_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1038_run box27686_9_gram1038_left_eq box27686_9_gram1038_right_eq box27686_9_gram1039_checked box27686_9_gram1040_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
