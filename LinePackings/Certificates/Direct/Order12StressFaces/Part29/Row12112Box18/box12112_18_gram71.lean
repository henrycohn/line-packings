module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_18_gram71_run : box12112_18_gram70_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram70_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram70_left

private def box12112_18_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram70_left 0 0 2 3 (47626772998085) false).map Grid.toRows)
private def box12112_18_gram71_left : Option (Grid 12) := box12112_18_gram71_leftRows.map Grid.ofRows
private theorem box12112_18_gram71_left_eq : splitChild? row12112Orientation.signs box12112_18_gram70_left 0 0 2 3 (47626772998085) false = box12112_18_gram71_left := by decide +kernel

private def box12112_18_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram70_left 0 0 2 3 (47626772998085) true).map Grid.toRows)
private def box12112_18_gram71_right : Option (Grid 12) := box12112_18_gram71_rightRows.map Grid.ofRows
private theorem box12112_18_gram71_right_eq : splitChild? row12112Orientation.signs box12112_18_gram70_left 0 0 2 3 (47626772998085) true = box12112_18_gram71_right := by decide +kernel

private def box12112_18_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram71_left.bind (run row12112Orientation.signs 4 0x7683728386326032))).map Grid.toRows)
private def box12112_18_gram72_run0 : Option (Grid 12) := box12112_18_gram72_run0Rows.map Grid.ofRows
private theorem box12112_18_gram72_run0_eq : (box12112_18_gram71_left.bind (run row12112Orientation.signs 4 0x7683728386326032)) = box12112_18_gram72_run0 := by decide +kernel

private theorem box12112_18_gram72_run : box12112_18_gram71_left.bind (run row12112Orientation.signs 4 0x7683728386326032) = box12112_18_gram72_run0 :=
  box12112_18_gram72_run0_eq

private def box12112_18_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram72_run0 0 0 3 6 (-54697365799326) false).map Grid.toRows)
private def box12112_18_gram72_left : Option (Grid 12) := box12112_18_gram72_leftRows.map Grid.ofRows
private theorem box12112_18_gram72_left_eq : splitChild? row12112Orientation.signs box12112_18_gram72_run0 0 0 3 6 (-54697365799326) false = box12112_18_gram72_left := by decide +kernel

private def box12112_18_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram72_run0 0 0 3 6 (-54697365799326) true).map Grid.toRows)
private def box12112_18_gram72_right : Option (Grid 12) := box12112_18_gram72_rightRows.map Grid.ofRows
private theorem box12112_18_gram72_right_eq : splitChild? row12112Orientation.signs box12112_18_gram72_run0 0 0 3 6 (-54697365799326) true = box12112_18_gram72_right := by decide +kernel

private def box12112_18_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram72_left.bind (run row12112Orientation.signs 21 0x329692639362927121306398927676838673917263989276768386737263639893659586867386326532))).map Grid.toRows)
private def box12112_18_gram73_run0 : Option (Grid 12) := box12112_18_gram73_run0Rows.map Grid.ofRows
private theorem box12112_18_gram73_run0_eq : (box12112_18_gram72_left.bind (run row12112Orientation.signs 21 0x329692639362927121306398927676838673917263989276768386737263639893659586867386326532)) = box12112_18_gram73_run0 := by decide +kernel

private theorem box12112_18_gram73_run : box12112_18_gram72_left.bind (run row12112Orientation.signs 21 0x329692639362927121306398927676838673917263989276768386737263639893659586867386326532) = box12112_18_gram73_run0 :=
  box12112_18_gram73_run0_eq

def box12112_18_gram73 : Tree 12 := .close 21 0x329692639362927121306398927676838673917263989276768386737263639893659586867386326532
private theorem box12112_18_gram73_checked : box12112_18_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram72_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram73_run (by decide +kernel)

private def box12112_18_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram72_right.bind (run row12112Orientation.signs 4 0x8673756365326130))).map Grid.toRows)
private def box12112_18_gram74_run0 : Option (Grid 12) := box12112_18_gram74_run0Rows.map Grid.ofRows
private theorem box12112_18_gram74_run0_eq : (box12112_18_gram72_right.bind (run row12112Orientation.signs 4 0x8673756365326130)) = box12112_18_gram74_run0 := by decide +kernel

private theorem box12112_18_gram74_run : box12112_18_gram72_right.bind (run row12112Orientation.signs 4 0x8673756365326130) = box12112_18_gram74_run0 :=
  box12112_18_gram74_run0_eq

private def box12112_18_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram74_run0 0 0 2 8 (-181169491136245) false).map Grid.toRows)
private def box12112_18_gram74_left : Option (Grid 12) := box12112_18_gram74_leftRows.map Grid.ofRows
private theorem box12112_18_gram74_left_eq : splitChild? row12112Orientation.signs box12112_18_gram74_run0 0 0 2 8 (-181169491136245) false = box12112_18_gram74_left := by decide +kernel

private def box12112_18_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram74_run0 0 0 2 8 (-181169491136245) true).map Grid.toRows)
private def box12112_18_gram74_right : Option (Grid 12) := box12112_18_gram74_rightRows.map Grid.ofRows
private theorem box12112_18_gram74_right_eq : splitChild? row12112Orientation.signs box12112_18_gram74_run0 0 0 2 8 (-181169491136245) true = box12112_18_gram74_right := by decide +kernel

private def box12112_18_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram74_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_18_gram75_run0 : Option (Grid 12) := box12112_18_gram75_run0Rows.map Grid.ofRows
private theorem box12112_18_gram75_run0_eq : (box12112_18_gram74_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_18_gram75_run0 := by decide +kernel

private theorem box12112_18_gram75_run : box12112_18_gram74_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_18_gram75_run0 :=
  box12112_18_gram75_run0_eq

def box12112_18_gram75 : Tree 12 := .close 1 0x8120
private theorem box12112_18_gram75_checked : box12112_18_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram74_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram75_run (by decide +kernel)

private theorem box12112_18_gram76_run : box12112_18_gram74_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram74_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram74_right

private def box12112_18_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram74_right 0 0 2 3 (35472089929999) false).map Grid.toRows)
private def box12112_18_gram76_left : Option (Grid 12) := box12112_18_gram76_leftRows.map Grid.ofRows
private theorem box12112_18_gram76_left_eq : splitChild? row12112Orientation.signs box12112_18_gram74_right 0 0 2 3 (35472089929999) false = box12112_18_gram76_left := by decide +kernel

private def box12112_18_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram74_right 0 0 2 3 (35472089929999) true).map Grid.toRows)
private def box12112_18_gram76_right : Option (Grid 12) := box12112_18_gram76_rightRows.map Grid.ofRows
private theorem box12112_18_gram76_right_eq : splitChild? row12112Orientation.signs box12112_18_gram74_right 0 0 2 3 (35472089929999) true = box12112_18_gram76_right := by decide +kernel

private def box12112_18_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram76_left.bind (run row12112Orientation.signs 8 0x95829172728575329286728572832130))).map Grid.toRows)
private def box12112_18_gram77_run0 : Option (Grid 12) := box12112_18_gram77_run0Rows.map Grid.ofRows
private theorem box12112_18_gram77_run0_eq : (box12112_18_gram76_left.bind (run row12112Orientation.signs 8 0x95829172728575329286728572832130)) = box12112_18_gram77_run0 := by decide +kernel

private theorem box12112_18_gram77_run : box12112_18_gram76_left.bind (run row12112Orientation.signs 8 0x95829172728575329286728572832130) = box12112_18_gram77_run0 :=
  box12112_18_gram77_run0_eq

private def box12112_18_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram77_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram77_left : Option (Grid 12) := box12112_18_gram77_leftRows.map Grid.ofRows
private theorem box12112_18_gram77_left_eq : splitChild? row12112Orientation.signs box12112_18_gram77_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram77_left := by decide +kernel

private def box12112_18_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram77_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram77_right : Option (Grid 12) := box12112_18_gram77_rightRows.map Grid.ofRows
private theorem box12112_18_gram77_right_eq : splitChild? row12112Orientation.signs box12112_18_gram77_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram77_right := by decide +kernel

private def box12112_18_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram77_left.bind (run row12112Orientation.signs 32 0x31966193916393616194916364916481936184316197916364539761436181969176936581637163958243919271619792769176936576838673863265326132))).map Grid.toRows)
private def box12112_18_gram78_run0 : Option (Grid 12) := box12112_18_gram78_run0Rows.map Grid.ofRows
private theorem box12112_18_gram78_run0_eq : (box12112_18_gram77_left.bind (run row12112Orientation.signs 32 0x31966193916393616194916364916481936184316197916364539761436181969176936581637163958243919271619792769176936576838673863265326132)) = box12112_18_gram78_run0 := by decide +kernel

private theorem box12112_18_gram78_run : box12112_18_gram77_left.bind (run row12112Orientation.signs 32 0x31966193916393616194916364916481936184316197916364539761436181969176936581637163958243919271619792769176936576838673863265326132) = box12112_18_gram78_run0 :=
  box12112_18_gram78_run0_eq

def box12112_18_gram78 : Tree 12 := .close 32 0x31966193916393616194916364916481936184316197916364539761436181969176936581637163958243919271619792769176936576838673863265326132
private theorem box12112_18_gram78_checked : box12112_18_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram78_run (by decide +kernel)

private def box12112_18_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram77_right.bind (run row12112Orientation.signs 4 0x7683867365326132))).map Grid.toRows)
private def box12112_18_gram79_run0 : Option (Grid 12) := box12112_18_gram79_run0Rows.map Grid.ofRows
private theorem box12112_18_gram79_run0_eq : (box12112_18_gram77_right.bind (run row12112Orientation.signs 4 0x7683867365326132)) = box12112_18_gram79_run0 := by decide +kernel

private theorem box12112_18_gram79_run : box12112_18_gram77_right.bind (run row12112Orientation.signs 4 0x7683867365326132) = box12112_18_gram79_run0 :=
  box12112_18_gram79_run0_eq

private def box12112_18_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram79_run0 0 0 2 8 (-171235993021252) false).map Grid.toRows)
private def box12112_18_gram79_left : Option (Grid 12) := box12112_18_gram79_leftRows.map Grid.ofRows
private theorem box12112_18_gram79_left_eq : splitChild? row12112Orientation.signs box12112_18_gram79_run0 0 0 2 8 (-171235993021252) false = box12112_18_gram79_left := by decide +kernel

private def box12112_18_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram79_run0 0 0 2 8 (-171235993021252) true).map Grid.toRows)
private def box12112_18_gram79_right : Option (Grid 12) := box12112_18_gram79_rightRows.map Grid.ofRows
private theorem box12112_18_gram79_right_eq : splitChild? row12112Orientation.signs box12112_18_gram79_run0 0 0 2 8 (-171235993021252) true = box12112_18_gram79_right := by decide +kernel

private def box12112_18_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram79_left.bind (run row12112Orientation.signs 16 0x3196917693626132769192719761326163216197719692769176768372838632))).map Grid.toRows)
private def box12112_18_gram80_run0 : Option (Grid 12) := box12112_18_gram80_run0Rows.map Grid.ofRows
private theorem box12112_18_gram80_run0_eq : (box12112_18_gram79_left.bind (run row12112Orientation.signs 16 0x3196917693626132769192719761326163216197719692769176768372838632)) = box12112_18_gram80_run0 := by decide +kernel

private theorem box12112_18_gram80_run : box12112_18_gram79_left.bind (run row12112Orientation.signs 16 0x3196917693626132769192719761326163216197719692769176768372838632) = box12112_18_gram80_run0 :=
  box12112_18_gram80_run0_eq

def box12112_18_gram80 : Tree 12 := .close 16 0x3196917693626132769192719761326163216197719692769176768372838632
private theorem box12112_18_gram80_checked : box12112_18_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram79_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram80_run (by decide +kernel)

private def box12112_18_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram79_right.bind (run row12112Orientation.signs 11 0x819397839365a19495829176713292719286a2857285))).map Grid.toRows)
private def box12112_18_gram81_run0 : Option (Grid 12) := box12112_18_gram81_run0Rows.map Grid.ofRows
private theorem box12112_18_gram81_run0_eq : (box12112_18_gram79_right.bind (run row12112Orientation.signs 11 0x819397839365a19495829176713292719286a2857285)) = box12112_18_gram81_run0 := by decide +kernel

private theorem box12112_18_gram81_run : box12112_18_gram79_right.bind (run row12112Orientation.signs 11 0x819397839365a19495829176713292719286a2857285) = box12112_18_gram81_run0 :=
  box12112_18_gram81_run0_eq

private def box12112_18_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram81_run0 0 0 2 3 (29394748395956) false).map Grid.toRows)
private def box12112_18_gram81_left : Option (Grid 12) := box12112_18_gram81_leftRows.map Grid.ofRows
private theorem box12112_18_gram81_left_eq : splitChild? row12112Orientation.signs box12112_18_gram81_run0 0 0 2 3 (29394748395956) false = box12112_18_gram81_left := by decide +kernel

private def box12112_18_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram81_run0 0 0 2 3 (29394748395956) true).map Grid.toRows)
private def box12112_18_gram81_right : Option (Grid 12) := box12112_18_gram81_rightRows.map Grid.ofRows
private theorem box12112_18_gram81_right_eq : splitChild? row12112Orientation.signs box12112_18_gram81_run0 0 0 2 3 (29394748395956) true = box12112_18_gram81_right := by decide +kernel

private def box12112_18_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram81_left.bind (run row12112Orientation.signs 32 0xa253a243a372a3424231a7214321439842632163a253a3416431423184904398a3b743614031a72184906480849143919071403143986197819691767285936597839582b372a172906276327532653271327032849143919271619781969286b376b276917672859365768372839582538286528632753265328132713261328032603292712130))).map Grid.toRows)
private def box12112_18_gram82_run0 : Option (Grid 12) := box12112_18_gram82_run0Rows.map Grid.ofRows
private theorem box12112_18_gram82_run0_eq : (box12112_18_gram81_left.bind (run row12112Orientation.signs 32 0xa253a243a372a3424231a7214321439842632163a253a3416431423184904398a3b743614031a72184906480849143919071403143986197819691767285936597839582b372a172906276327532653271327032849143919271619781969286b376b276917672859365768372839582538286528632753265328132713261328032603292712130)) = box12112_18_gram82_run0 := by decide +kernel

private def box12112_18_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram82_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a3424231a7214321439842632163a253a3416431423184904398a3b743614031a72184906480849143919071403143986197819691767285936597839582b372a172))).map Grid.toRows)
private def box12112_18_gram82_run32 : Option (Grid 12) := box12112_18_gram82_run32Rows.map Grid.ofRows
private theorem box12112_18_gram82_run32_eq : (box12112_18_gram82_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a3424231a7214321439842632163a253a3416431423184904398a3b743614031a72184906480849143919071403143986197819691767285936597839582b372a172)) = box12112_18_gram82_run32 := by decide +kernel

private def box12112_18_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram82_run32.bind (run row12112Orientation.signs 4 0xa253a243a372a342))).map Grid.toRows)
private def box12112_18_gram82_run64 : Option (Grid 12) := box12112_18_gram82_run64Rows.map Grid.ofRows
private theorem box12112_18_gram82_run64_eq : (box12112_18_gram82_run32.bind (run row12112Orientation.signs 4 0xa253a243a372a342)) = box12112_18_gram82_run64 := by decide +kernel

private theorem box12112_18_gram82_run : box12112_18_gram81_left.bind (run row12112Orientation.signs 68 0xa253a243a372a3424231a7214321439842632163a253a3416431423184904398a3b743614031a72184906480849143919071403143986197819691767285936597839582b372a172906276327532653271327032849143919271619781969286b376b276917672859365768372839582538286528632753265328132713261328032603292712130) = box12112_18_gram82_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0xa253a243a372a3424231a7214321439842632163a253a3416431423184904398a3b743614031a72184906480849143919071403143986197819691767285936597839582b372a172906276327532653271327032849143919271619781969286b376b276917672859365768372839582538286528632753265328132713261328032603292712130 box12112_18_gram82_run0_eq (run_from_eq row12112Orientation.signs 32 4 0xa253a243a372a3424231a7214321439842632163a253a3416431423184904398a3b743614031a72184906480849143919071403143986197819691767285936597839582b372a172 box12112_18_gram82_run32_eq (box12112_18_gram82_run64_eq))

def box12112_18_gram82 : Tree 12 := .close 68 0xa253a243a372a3424231a7214321439842632163a253a3416431423184904398a3b743614031a72184906480849143919071403143986197819691767285936597839582b372a172906276327532653271327032849143919271619781969286b376b276917672859365768372839582538286528632753265328132713261328032603292712130
private theorem box12112_18_gram82_checked : box12112_18_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram81_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram82_run (by decide +kernel)

private def box12112_18_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram81_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130))).map Grid.toRows)
private def box12112_18_gram83_run0 : Option (Grid 12) := box12112_18_gram83_run0Rows.map Grid.ofRows
private theorem box12112_18_gram83_run0_eq : (box12112_18_gram81_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130)) = box12112_18_gram83_run0 := by decide +kernel

private theorem box12112_18_gram83_run : box12112_18_gram81_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130) = box12112_18_gram83_run0 :=
  box12112_18_gram83_run0_eq

def box12112_18_gram83 : Tree 12 := .close 6 0x928692638692863292712130
private theorem box12112_18_gram83_checked : box12112_18_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram81_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram83_run (by decide +kernel)

def box12112_18_gram81 : Tree 12 := .split 11 0x819397839365a19495829176713292719286a2857285 2 3 (29394748395956) box12112_18_gram82 box12112_18_gram83
private theorem box12112_18_gram81_checked : box12112_18_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram81_run box12112_18_gram81_left_eq box12112_18_gram81_right_eq box12112_18_gram82_checked box12112_18_gram83_checked

def box12112_18_gram79 : Tree 12 := .split 4 0x7683867365326132 2 8 (-171235993021252) box12112_18_gram80 box12112_18_gram81
private theorem box12112_18_gram79_checked : box12112_18_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram79_run box12112_18_gram79_left_eq box12112_18_gram79_right_eq box12112_18_gram80_checked box12112_18_gram81_checked

def box12112_18_gram77 : Tree 12 := .split 8 0x95829172728575329286728572832130 3 6 (-42788507160522) box12112_18_gram78 box12112_18_gram79
private theorem box12112_18_gram77_checked : box12112_18_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram77_run box12112_18_gram77_left_eq box12112_18_gram77_right_eq box12112_18_gram78_checked box12112_18_gram79_checked

private def box12112_18_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram76_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130))).map Grid.toRows)
private def box12112_18_gram84_run0 : Option (Grid 12) := box12112_18_gram84_run0Rows.map Grid.ofRows
private theorem box12112_18_gram84_run0_eq : (box12112_18_gram76_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130)) = box12112_18_gram84_run0 := by decide +kernel

private theorem box12112_18_gram84_run : box12112_18_gram76_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130) = box12112_18_gram84_run0 :=
  box12112_18_gram84_run0_eq

def box12112_18_gram84 : Tree 12 := .close 9 0x719676839183936286328132613292712130
private theorem box12112_18_gram84_checked : box12112_18_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram76_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram84_run (by decide +kernel)

def box12112_18_gram76 : Tree 12 := .split 0 0x0 2 3 (35472089929999) box12112_18_gram77 box12112_18_gram84
private theorem box12112_18_gram76_checked : box12112_18_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram74_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram76_run box12112_18_gram76_left_eq box12112_18_gram76_right_eq box12112_18_gram77_checked box12112_18_gram84_checked

def box12112_18_gram74 : Tree 12 := .split 4 0x8673756365326130 2 8 (-181169491136245) box12112_18_gram75 box12112_18_gram76
private theorem box12112_18_gram74_checked : box12112_18_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram72_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram74_run box12112_18_gram74_left_eq box12112_18_gram74_right_eq box12112_18_gram75_checked box12112_18_gram76_checked

def box12112_18_gram72 : Tree 12 := .split 4 0x7683728386326032 3 6 (-54697365799326) box12112_18_gram73 box12112_18_gram74
private theorem box12112_18_gram72_checked : box12112_18_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram71_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram72_run box12112_18_gram72_left_eq box12112_18_gram72_right_eq box12112_18_gram73_checked box12112_18_gram74_checked

private def box12112_18_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram71_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram85_run0 : Option (Grid 12) := box12112_18_gram85_run0Rows.map Grid.ofRows
private theorem box12112_18_gram85_run0_eq : (box12112_18_gram71_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram85_run0 := by decide +kernel

private theorem box12112_18_gram85_run : box12112_18_gram71_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram85_run0 :=
  box12112_18_gram85_run0_eq

def box12112_18_gram85 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram85_checked : box12112_18_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram71_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram85_run (by decide +kernel)

def box12112_18_gram71 : Tree 12 := .split 0 0x0 2 3 (47626772998085) box12112_18_gram72 box12112_18_gram85
theorem box12112_18_gram71_checked : box12112_18_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram71_run box12112_18_gram71_left_eq box12112_18_gram71_right_eq box12112_18_gram72_checked box12112_18_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
