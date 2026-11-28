module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram850_right.bind (run row27686Orientation.signs 3 0x923087a3a371))).map Grid.toRows)
private def box27686_15_gram864_run0 : Option (Grid 12) := box27686_15_gram864_run0Rows.map Grid.ofRows
private theorem box27686_15_gram864_run0_eq : (box27686_15_gram850_right.bind (run row27686Orientation.signs 3 0x923087a3a371)) = box27686_15_gram864_run0 := by decide +kernel

private theorem box27686_15_gram864_run : box27686_15_gram850_right.bind (run row27686Orientation.signs 3 0x923087a3a371) = box27686_15_gram864_run0 :=
  box27686_15_gram864_run0_eq

private def box27686_15_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram864_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram864_left : Option (Grid 12) := box27686_15_gram864_leftRows.map Grid.ofRows
private theorem box27686_15_gram864_left_eq : splitChild? row27686Orientation.signs box27686_15_gram864_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram864_left := by decide +kernel

private def box27686_15_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram864_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram864_right : Option (Grid 12) := box27686_15_gram864_rightRows.map Grid.ofRows
private theorem box27686_15_gram864_right_eq : splitChild? row27686Orientation.signs box27686_15_gram864_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram864_right := by decide +kernel

private def box27686_15_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram864_left.bind (run row27686Orientation.signs 17 0x984084932173437184a03270983084a743a7a273a0738073a07287a1a471a3717031))).map Grid.toRows)
private def box27686_15_gram865_run0 : Option (Grid 12) := box27686_15_gram865_run0Rows.map Grid.ofRows
private theorem box27686_15_gram865_run0_eq : (box27686_15_gram864_left.bind (run row27686Orientation.signs 17 0x984084932173437184a03270983084a743a7a273a0738073a07287a1a471a3717031)) = box27686_15_gram865_run0 := by decide +kernel

private theorem box27686_15_gram865_run : box27686_15_gram864_left.bind (run row27686Orientation.signs 17 0x984084932173437184a03270983084a743a7a273a0738073a07287a1a471a3717031) = box27686_15_gram865_run0 :=
  box27686_15_gram865_run0_eq

private def box27686_15_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram865_run0 0 0 1 10 (102650048262244) false).map Grid.toRows)
private def box27686_15_gram865_left : Option (Grid 12) := box27686_15_gram865_leftRows.map Grid.ofRows
private theorem box27686_15_gram865_left_eq : splitChild? row27686Orientation.signs box27686_15_gram865_run0 0 0 1 10 (102650048262244) false = box27686_15_gram865_left := by decide +kernel

private def box27686_15_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram865_run0 0 0 1 10 (102650048262244) true).map Grid.toRows)
private def box27686_15_gram865_right : Option (Grid 12) := box27686_15_gram865_rightRows.map Grid.ofRows
private theorem box27686_15_gram865_right_eq : splitChild? row27686Orientation.signs box27686_15_gram865_run0 0 0 1 10 (102650048262244) true = box27686_15_gram865_right := by decide +kernel

private def box27686_15_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram865_left.bind (run row27686Orientation.signs 32 0xb184917481939783b1838173975387a18490b3989174b793819397838173807387a19840b3989174819397838173807387a1847195418490984091748193978381738073975387a1917481939783817387a184719541917481939783817387a1917481939783817387a1917497838173975387a18193817387a1954184a09174819397838173807387a1917481939783817387a15471403191749783817387a175a1a471a271))).map Grid.toRows)
private def box27686_15_gram866_run0 : Option (Grid 12) := box27686_15_gram866_run0Rows.map Grid.ofRows
private theorem box27686_15_gram866_run0_eq : (box27686_15_gram865_left.bind (run row27686Orientation.signs 32 0xb184917481939783b1838173975387a18490b3989174b793819397838173807387a19840b3989174819397838173807387a1847195418490984091748193978381738073975387a1917481939783817387a184719541917481939783817387a1917481939783817387a1917497838173975387a18193817387a1954184a09174819397838173807387a1917481939783817387a15471403191749783817387a175a1a471a271)) = box27686_15_gram866_run0 := by decide +kernel

private def box27686_15_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram866_run0.bind (run row27686Orientation.signs 32 0xb184917481939783b1838173975387a18490b3989174b793819397838173807387a19840b3989174819397838173807387a1847195418490984091748193978381738073975387a1917481939783817387a184719541917481939783817387a1917481939783))).map Grid.toRows)
private def box27686_15_gram866_run32 : Option (Grid 12) := box27686_15_gram866_run32Rows.map Grid.ofRows
private theorem box27686_15_gram866_run32_eq : (box27686_15_gram866_run0.bind (run row27686Orientation.signs 32 0xb184917481939783b1838173975387a18490b3989174b793819397838173807387a19840b3989174819397838173807387a1847195418490984091748193978381738073975387a1917481939783817387a184719541917481939783817387a1917481939783)) = box27686_15_gram866_run32 := by decide +kernel

private def box27686_15_gram866_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram866_run32.bind (run row27686Orientation.signs 19 0xb184917481939783b1838173975387a18490b3989174b793819397838173807387a19840b398))).map Grid.toRows)
private def box27686_15_gram866_run64 : Option (Grid 12) := box27686_15_gram866_run64Rows.map Grid.ofRows
private theorem box27686_15_gram866_run64_eq : (box27686_15_gram866_run32.bind (run row27686Orientation.signs 19 0xb184917481939783b1838173975387a18490b3989174b793819397838173807387a19840b398)) = box27686_15_gram866_run64 := by decide +kernel

private theorem box27686_15_gram866_run : box27686_15_gram865_left.bind (run row27686Orientation.signs 83 0xb184917481939783b1838173975387a18490b3989174b793819397838173807387a19840b3989174819397838173807387a1847195418490984091748193978381738073975387a1917481939783817387a184719541917481939783817387a1917481939783817387a1917497838173975387a18193817387a1954184a09174819397838173807387a1917481939783817387a15471403191749783817387a175a1a471a271) = box27686_15_gram866_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb184917481939783b1838173975387a18490b3989174b793819397838173807387a19840b3989174819397838173807387a1847195418490984091748193978381738073975387a1917481939783817387a184719541917481939783817387a1917481939783817387a1917497838173975387a18193817387a1954184a09174819397838173807387a1917481939783817387a15471403191749783817387a175a1a471a271 box27686_15_gram866_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb184917481939783b1838173975387a18490b3989174b793819397838173807387a19840b3989174819397838173807387a1847195418490984091748193978381738073975387a1917481939783817387a184719541917481939783817387a1917481939783 box27686_15_gram866_run32_eq (box27686_15_gram866_run64_eq))

private def box27686_15_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram866_run64 0 0 3 7 (105154215565219) false).map Grid.toRows)
private def box27686_15_gram866_left : Option (Grid 12) := box27686_15_gram866_leftRows.map Grid.ofRows
private theorem box27686_15_gram866_left_eq : splitChild? row27686Orientation.signs box27686_15_gram866_run64 0 0 3 7 (105154215565219) false = box27686_15_gram866_left := by decide +kernel

private def box27686_15_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram866_run64 0 0 3 7 (105154215565219) true).map Grid.toRows)
private def box27686_15_gram866_right : Option (Grid 12) := box27686_15_gram866_rightRows.map Grid.ofRows
private theorem box27686_15_gram866_right_eq : splitChild? row27686Orientation.signs box27686_15_gram866_run64 0 0 3 7 (105154215565219) true = box27686_15_gram866_right := by decide +kernel

private def box27686_15_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram866_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b281b597b297b19781939783918382738173b79287a1b78195719731873192a082a0a940b184917481939783527391738173217387a1a27121a08490327091748193a98397838173a0738073a072a3717031))).map Grid.toRows)
private def box27686_15_gram867_run0 : Option (Grid 12) := box27686_15_gram867_run0Rows.map Grid.ofRows
private theorem box27686_15_gram867_run0_eq : (box27686_15_gram866_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b281b597b297b19781939783918382738173b79287a1b78195719731873192a082a0a940b184917481939783527391738173217387a1a27121a08490327091748193a98397838173a0738073a072a3717031)) = box27686_15_gram867_run0 := by decide +kernel

private def box27686_15_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram867_run0.bind (run row27686Orientation.signs 12 0x52b6b265b562b281b597b297b19781939783918382738173))).map Grid.toRows)
private def box27686_15_gram867_run32 : Option (Grid 12) := box27686_15_gram867_run32Rows.map Grid.ofRows
private theorem box27686_15_gram867_run32_eq : (box27686_15_gram867_run0.bind (run row27686Orientation.signs 12 0x52b6b265b562b281b597b297b19781939783918382738173)) = box27686_15_gram867_run32 := by decide +kernel

private theorem box27686_15_gram867_run : box27686_15_gram866_left.bind (run row27686Orientation.signs 44 0x52b6b265b562b281b597b297b19781939783918382738173b79287a1b78195719731873192a082a0a940b184917481939783527391738173217387a1a27121a08490327091748193a98397838173a0738073a072a3717031) = box27686_15_gram867_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b265b562b281b597b297b19781939783918382738173b79287a1b78195719731873192a082a0a940b184917481939783527391738173217387a1a27121a08490327091748193a98397838173a0738073a072a3717031 box27686_15_gram867_run0_eq (box27686_15_gram867_run32_eq)

def box27686_15_gram867 : Tree 12 := .close 44 0x52b6b265b562b281b597b297b19781939783918382738173b79287a1b78195719731873192a082a0a940b184917481939783527391738173217387a1a27121a08490327091748193a98397838173a0738073a072a3717031
private theorem box27686_15_gram867_checked : box27686_15_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram866_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram867_run (by decide +kernel)

private def box27686_15_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram866_right.bind (run row27686Orientation.signs 32 0x715252b6b28182a021a0b597b297b1979174819397838273527391738073b79287a1b781a27195419731873192a021a0a980a9409840b19791748193978391838173a07380739753a07287a1b7818471a3715371954187317031))).map Grid.toRows)
private def box27686_15_gram868_run0 : Option (Grid 12) := box27686_15_gram868_run0Rows.map Grid.ofRows
private theorem box27686_15_gram868_run0_eq : (box27686_15_gram866_right.bind (run row27686Orientation.signs 32 0x715252b6b28182a021a0b597b297b1979174819397838273527391738073b79287a1b781a27195419731873192a021a0a980a9409840b19791748193978391838173a07380739753a07287a1b7818471a3715371954187317031)) = box27686_15_gram868_run0 := by decide +kernel

private def box27686_15_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram868_run0.bind (run row27686Orientation.signs 13 0x715252b6b28182a021a0b597b297b19791748193978382735273))).map Grid.toRows)
private def box27686_15_gram868_run32 : Option (Grid 12) := box27686_15_gram868_run32Rows.map Grid.ofRows
private theorem box27686_15_gram868_run32_eq : (box27686_15_gram868_run0.bind (run row27686Orientation.signs 13 0x715252b6b28182a021a0b597b297b19791748193978382735273)) = box27686_15_gram868_run32 := by decide +kernel

private theorem box27686_15_gram868_run : box27686_15_gram866_right.bind (run row27686Orientation.signs 45 0x715252b6b28182a021a0b597b297b1979174819397838273527391738073b79287a1b781a27195419731873192a021a0a980a9409840b19791748193978391838173a07380739753a07287a1b7818471a3715371954187317031) = box27686_15_gram868_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x715252b6b28182a021a0b597b297b1979174819397838273527391738073b79287a1b781a27195419731873192a021a0a980a9409840b19791748193978391838173a07380739753a07287a1b7818471a3715371954187317031 box27686_15_gram868_run0_eq (box27686_15_gram868_run32_eq)

def box27686_15_gram868 : Tree 12 := .close 45 0x715252b6b28182a021a0b597b297b1979174819397838273527391738073b79287a1b781a27195419731873192a021a0a980a9409840b19791748193978391838173a07380739753a07287a1b7818471a3715371954187317031
private theorem box27686_15_gram868_checked : box27686_15_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram866_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram868_run (by decide +kernel)

def box27686_15_gram866 : Tree 12 := .split 83 0xb184917481939783b1838173975387a18490b3989174b793819397838173807387a19840b3989174819397838173807387a1847195418490984091748193978381738073975387a1917481939783817387a184719541917481939783817387a1917481939783817387a1917497838173975387a18193817387a1954184a09174819397838173807387a1917481939783817387a15471403191749783817387a175a1a471a271 3 7 (105154215565219) box27686_15_gram867 box27686_15_gram868
private theorem box27686_15_gram866_checked : box27686_15_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram865_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram866_run box27686_15_gram866_left_eq box27686_15_gram866_right_eq box27686_15_gram867_checked box27686_15_gram868_checked

private def box27686_15_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram865_right.bind (run row27686Orientation.signs 7 0x98405471403143a787a175a1a471))).map Grid.toRows)
private def box27686_15_gram869_run0 : Option (Grid 12) := box27686_15_gram869_run0Rows.map Grid.ofRows
private theorem box27686_15_gram869_run0_eq : (box27686_15_gram865_right.bind (run row27686Orientation.signs 7 0x98405471403143a787a175a1a471)) = box27686_15_gram869_run0 := by decide +kernel

private theorem box27686_15_gram869_run : box27686_15_gram865_right.bind (run row27686Orientation.signs 7 0x98405471403143a787a175a1a471) = box27686_15_gram869_run0 :=
  box27686_15_gram869_run0_eq

private def box27686_15_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram869_run0 0 0 3 7 (105154215565219) false).map Grid.toRows)
private def box27686_15_gram869_left : Option (Grid 12) := box27686_15_gram869_leftRows.map Grid.ofRows
private theorem box27686_15_gram869_left_eq : splitChild? row27686Orientation.signs box27686_15_gram869_run0 0 0 3 7 (105154215565219) false = box27686_15_gram869_left := by decide +kernel

private def box27686_15_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram869_run0 0 0 3 7 (105154215565219) true).map Grid.toRows)
private def box27686_15_gram869_right : Option (Grid 12) := box27686_15_gram869_rightRows.map Grid.ofRows
private theorem box27686_15_gram869_right_eq : splitChild? row27686Orientation.signs box27686_15_gram869_run0 0 0 3 7 (105154215565219) true = box27686_15_gram869_right := by decide +kernel

private def box27686_15_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram869_left.bind (run row27686Orientation.signs 32 0x409898b696758675762186b996b861a5a621862161a5a621984061a5a65363529571857184a082a0637076929672637292a0a94021308493819397838573a273827352738073975391437692967287a19541403192a03270a94043a732a78193a9839783a273a0739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram870_run0 : Option (Grid 12) := box27686_15_gram870_run0Rows.map Grid.ofRows
private theorem box27686_15_gram870_run0_eq : (box27686_15_gram869_left.bind (run row27686Orientation.signs 32 0x409898b696758675762186b996b861a5a621862161a5a621984061a5a65363529571857184a082a0637076929672637292a0a94021308493819397838573a273827352738073975391437692967287a19541403192a03270a94043a732a78193a9839783a273a0739143a0726072a3715371437170313270)) = box27686_15_gram870_run0 := by decide +kernel

private def box27686_15_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram870_run0.bind (run row27686Orientation.signs 28 0x409898b696758675762186b996b861a5a621862161a5a621984061a5a65363529571857184a082a0637076929672637292a0a94021308493))).map Grid.toRows)
private def box27686_15_gram870_run32 : Option (Grid 12) := box27686_15_gram870_run32Rows.map Grid.ofRows
private theorem box27686_15_gram870_run32_eq : (box27686_15_gram870_run0.bind (run row27686Orientation.signs 28 0x409898b696758675762186b996b861a5a621862161a5a621984061a5a65363529571857184a082a0637076929672637292a0a94021308493)) = box27686_15_gram870_run32 := by decide +kernel

private theorem box27686_15_gram870_run : box27686_15_gram869_left.bind (run row27686Orientation.signs 60 0x409898b696758675762186b996b861a5a621862161a5a621984061a5a65363529571857184a082a0637076929672637292a0a94021308493819397838573a273827352738073975391437692967287a19541403192a03270a94043a732a78193a9839783a273a0739143a0726072a3715371437170313270) = box27686_15_gram870_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x409898b696758675762186b996b861a5a621862161a5a621984061a5a65363529571857184a082a0637076929672637292a0a94021308493819397838573a273827352738073975391437692967287a19541403192a03270a94043a732a78193a9839783a273a0739143a0726072a3715371437170313270 box27686_15_gram870_run0_eq (box27686_15_gram870_run32_eq)

def box27686_15_gram870 : Tree 12 := .close 60 0x409898b696758675762186b996b861a5a621862161a5a621984061a5a65363529571857184a082a0637076929672637292a0a94021308493819397838573a273827352738073975391437692967287a19541403192a03270a94043a732a78193a9839783a273a0739143a0726072a3715371437170313270
private theorem box27686_15_gram870_checked : box27686_15_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram869_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram870_run (by decide +kernel)

private def box27686_15_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram869_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867586737621984061a5a65376929672635252a19571954192a021306320857352739143a271602184a03270a940213043a732a787a39783a0738073a0726072a371637153717031))).map Grid.toRows)
private def box27686_15_gram871_run0 : Option (Grid 12) := box27686_15_gram871_run0Rows.map Grid.ofRows
private theorem box27686_15_gram871_run0_eq : (box27686_15_gram869_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867586737621984061a5a65376929672635252a19571954192a021306320857352739143a271602184a03270a940213043a732a787a39783a0738073a0726072a371637153717031)) = box27686_15_gram871_run0 := by decide +kernel

private def box27686_15_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram871_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675867376219840))).map Grid.toRows)
private def box27686_15_gram871_run32 : Option (Grid 12) := box27686_15_gram871_run32Rows.map Grid.ofRows
private theorem box27686_15_gram871_run32_eq : (box27686_15_gram871_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675867376219840)) = box27686_15_gram871_run32 := by decide +kernel

private theorem box27686_15_gram871_run : box27686_15_gram869_right.bind (run row27686Orientation.signs 40 0x86b996b898b69675867586737621984061a5a65376929672635252a19571954192a021306320857352739143a271602184a03270a940213043a732a787a39783a0738073a0726072a371637153717031) = box27686_15_gram871_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69675867586737621984061a5a65376929672635252a19571954192a021306320857352739143a271602184a03270a940213043a732a787a39783a0738073a0726072a371637153717031 box27686_15_gram871_run0_eq (box27686_15_gram871_run32_eq)

def box27686_15_gram871 : Tree 12 := .close 40 0x86b996b898b69675867586737621984061a5a65376929672635252a19571954192a021306320857352739143a271602184a03270a940213043a732a787a39783a0738073a0726072a371637153717031
private theorem box27686_15_gram871_checked : box27686_15_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram869_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram871_run (by decide +kernel)

def box27686_15_gram869 : Tree 12 := .split 7 0x98405471403143a787a175a1a471 3 7 (105154215565219) box27686_15_gram870 box27686_15_gram871
private theorem box27686_15_gram869_checked : box27686_15_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram865_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram869_run box27686_15_gram869_left_eq box27686_15_gram869_right_eq box27686_15_gram870_checked box27686_15_gram871_checked

def box27686_15_gram865 : Tree 12 := .split 17 0x984084932173437184a03270983084a743a7a273a0738073a07287a1a471a3717031 1 10 (102650048262244) box27686_15_gram866 box27686_15_gram869
private theorem box27686_15_gram865_checked : box27686_15_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram864_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram865_run box27686_15_gram865_left_eq box27686_15_gram865_right_eq box27686_15_gram866_checked box27686_15_gram869_checked

private def box27686_15_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram864_right.bind (run row27686Orientation.signs 3 0x3270a0727031))).map Grid.toRows)
private def box27686_15_gram872_run0 : Option (Grid 12) := box27686_15_gram872_run0Rows.map Grid.ofRows
private theorem box27686_15_gram872_run0_eq : (box27686_15_gram864_right.bind (run row27686Orientation.signs 3 0x3270a0727031)) = box27686_15_gram872_run0 := by decide +kernel

private theorem box27686_15_gram872_run : box27686_15_gram864_right.bind (run row27686Orientation.signs 3 0x3270a0727031) = box27686_15_gram872_run0 :=
  box27686_15_gram872_run0_eq

private def box27686_15_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram872_run0 0 0 1 10 (102650048262244) false).map Grid.toRows)
private def box27686_15_gram872_left : Option (Grid 12) := box27686_15_gram872_leftRows.map Grid.ofRows
private theorem box27686_15_gram872_left_eq : splitChild? row27686Orientation.signs box27686_15_gram872_run0 0 0 1 10 (102650048262244) false = box27686_15_gram872_left := by decide +kernel

private def box27686_15_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram872_run0 0 0 1 10 (102650048262244) true).map Grid.toRows)
private def box27686_15_gram872_right : Option (Grid 12) := box27686_15_gram872_rightRows.map Grid.ofRows
private theorem box27686_15_gram872_right_eq : splitChild? row27686Orientation.signs box27686_15_gram872_run0 0 0 1 10 (102650048262244) true = box27686_15_gram872_right := by decide +kernel

private def box27686_15_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram872_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_15_gram873_run0 : Option (Grid 12) := box27686_15_gram873_run0Rows.map Grid.ofRows
private theorem box27686_15_gram873_run0_eq : (box27686_15_gram872_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_15_gram873_run0 := by decide +kernel

private theorem box27686_15_gram873_run : box27686_15_gram872_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_15_gram873_run0 :=
  box27686_15_gram873_run0_eq

private def box27686_15_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram873_run0 0 0 3 7 (105154215565219) false).map Grid.toRows)
private def box27686_15_gram873_left : Option (Grid 12) := box27686_15_gram873_leftRows.map Grid.ofRows
private theorem box27686_15_gram873_left_eq : splitChild? row27686Orientation.signs box27686_15_gram873_run0 0 0 3 7 (105154215565219) false = box27686_15_gram873_left := by decide +kernel

private def box27686_15_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram873_run0 0 0 3 7 (105154215565219) true).map Grid.toRows)
private def box27686_15_gram873_right : Option (Grid 12) := box27686_15_gram873_rightRows.map Grid.ofRows
private theorem box27686_15_gram873_right_eq : splitChild? row27686Orientation.signs box27686_15_gram873_run0 0 0 3 7 (105154215565219) true = box27686_15_gram873_right := by decide +kernel

private def box27686_15_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram873_left.bind (run row27686Orientation.signs 17 0x60727653632060725273765350a1405150313270632043a75073a072a37153717031))).map Grid.toRows)
private def box27686_15_gram874_run0 : Option (Grid 12) := box27686_15_gram874_run0Rows.map Grid.ofRows
private theorem box27686_15_gram874_run0_eq : (box27686_15_gram873_left.bind (run row27686Orientation.signs 17 0x60727653632060725273765350a1405150313270632043a75073a072a37153717031)) = box27686_15_gram874_run0 := by decide +kernel

private theorem box27686_15_gram874_run : box27686_15_gram873_left.bind (run row27686Orientation.signs 17 0x60727653632060725273765350a1405150313270632043a75073a072a37153717031) = box27686_15_gram874_run0 :=
  box27686_15_gram874_run0_eq

private def box27686_15_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram874_run0 0 0 1 7 (-27471537833772) false).map Grid.toRows)
private def box27686_15_gram874_left : Option (Grid 12) := box27686_15_gram874_leftRows.map Grid.ofRows
private theorem box27686_15_gram874_left_eq : splitChild? row27686Orientation.signs box27686_15_gram874_run0 0 0 1 7 (-27471537833772) false = box27686_15_gram874_left := by decide +kernel

private def box27686_15_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram874_run0 0 0 1 7 (-27471537833772) true).map Grid.toRows)
private def box27686_15_gram874_right : Option (Grid 12) := box27686_15_gram874_rightRows.map Grid.ofRows
private theorem box27686_15_gram874_right_eq : splitChild? row27686Orientation.signs box27686_15_gram874_run0 0 0 1 7 (-27471537833772) true = box27686_15_gram874_right := by decide +kernel

private def box27686_15_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram874_left.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807397539843954390438671547153714371405195415031762198a084a021a0a94043a721a761a587a3a273a0738073a65376539143a072635287a175a1a4715471a3715371437170316320))).map Grid.toRows)
private def box27686_15_gram875_run0 : Option (Grid 12) := box27686_15_gram875_run0Rows.map Grid.ofRows
private theorem box27686_15_gram875_run0_eq : (box27686_15_gram874_left.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807397539843954390438671547153714371405195415031762198a084a021a0a94043a721a761a587a3a273a0738073a65376539143a072635287a175a1a4715471a3715371437170316320)) = box27686_15_gram875_run0 := by decide +kernel

private def box27686_15_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram875_run0.bind (run row27686Orientation.signs 12 0x409898b69675867597838573807397539843954390438671))).map Grid.toRows)
private def box27686_15_gram875_run32 : Option (Grid 12) := box27686_15_gram875_run32Rows.map Grid.ofRows
private theorem box27686_15_gram875_run32_eq : (box27686_15_gram875_run0.bind (run row27686Orientation.signs 12 0x409898b69675867597838573807397539843954390438671)) = box27686_15_gram875_run32 := by decide +kernel

private theorem box27686_15_gram875_run : box27686_15_gram874_left.bind (run row27686Orientation.signs 44 0x409898b69675867597838573807397539843954390438671547153714371405195415031762198a084a021a0a94043a721a761a587a3a273a0738073a65376539143a072635287a175a1a4715471a3715371437170316320) = box27686_15_gram875_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409898b69675867597838573807397539843954390438671547153714371405195415031762198a084a021a0a94043a721a761a587a3a273a0738073a65376539143a072635287a175a1a4715471a3715371437170316320 box27686_15_gram875_run0_eq (box27686_15_gram875_run32_eq)

def box27686_15_gram875 : Tree 12 := .close 44 0x409898b69675867597838573807397539843954390438671547153714371405195415031762198a084a021a0a94043a721a761a587a3a273a0738073a65376539143a072635287a175a1a4715471a3715371437170316320
private theorem box27686_15_gram875_checked : box27686_15_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram874_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram875_run (by decide +kernel)

private def box27686_15_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram874_right.bind (run row27686Orientation.signs 32 0x98b69675867595417621984096b821a786a561a597838573a27321738073a65391436352547153714051503198a084a084903270a94032a7a97487a35273a0738073a07287a175a15471a371537143717031))).map Grid.toRows)
private def box27686_15_gram876_run0 : Option (Grid 12) := box27686_15_gram876_run0Rows.map Grid.ofRows
private theorem box27686_15_gram876_run0_eq : (box27686_15_gram874_right.bind (run row27686Orientation.signs 32 0x98b69675867595417621984096b821a786a561a597838573a27321738073a65391436352547153714051503198a084a084903270a94032a7a97487a35273a0738073a07287a175a15471a371537143717031)) = box27686_15_gram876_run0 := by decide +kernel

private def box27686_15_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram876_run0.bind (run row27686Orientation.signs 9 0x98b69675867595417621984096b821a786a5))).map Grid.toRows)
private def box27686_15_gram876_run32 : Option (Grid 12) := box27686_15_gram876_run32Rows.map Grid.ofRows
private theorem box27686_15_gram876_run32_eq : (box27686_15_gram876_run0.bind (run row27686Orientation.signs 9 0x98b69675867595417621984096b821a786a5)) = box27686_15_gram876_run32 := by decide +kernel

private theorem box27686_15_gram876_run : box27686_15_gram874_right.bind (run row27686Orientation.signs 41 0x98b69675867595417621984096b821a786a561a597838573a27321738073a65391436352547153714051503198a084a084903270a94032a7a97487a35273a0738073a07287a175a15471a371537143717031) = box27686_15_gram876_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b69675867595417621984096b821a786a561a597838573a27321738073a65391436352547153714051503198a084a084903270a94032a7a97487a35273a0738073a07287a175a15471a371537143717031 box27686_15_gram876_run0_eq (box27686_15_gram876_run32_eq)

def box27686_15_gram876 : Tree 12 := .close 41 0x98b69675867595417621984096b821a786a561a597838573a27321738073a65391436352547153714051503198a084a084903270a94032a7a97487a35273a0738073a07287a175a15471a371537143717031
private theorem box27686_15_gram876_checked : box27686_15_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram874_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram876_run (by decide +kernel)

def box27686_15_gram874 : Tree 12 := .split 17 0x60727653632060725273765350a1405150313270632043a75073a072a37153717031 1 7 (-27471537833772) box27686_15_gram875 box27686_15_gram876
private theorem box27686_15_gram874_checked : box27686_15_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram873_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram874_run box27686_15_gram874_left_eq box27686_15_gram874_right_eq box27686_15_gram875_checked box27686_15_gram876_checked

private def box27686_15_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram873_right.bind (run row27686Orientation.signs 23 0x21a781737653a271405184a08490983021306320807387a150a184a0327032a7a0735073a0726072a37153717031))).map Grid.toRows)
private def box27686_15_gram877_run0 : Option (Grid 12) := box27686_15_gram877_run0Rows.map Grid.ofRows
private theorem box27686_15_gram877_run0_eq : (box27686_15_gram873_right.bind (run row27686Orientation.signs 23 0x21a781737653a271405184a08490983021306320807387a150a184a0327032a7a0735073a0726072a37153717031)) = box27686_15_gram877_run0 := by decide +kernel

private theorem box27686_15_gram877_run : box27686_15_gram873_right.bind (run row27686Orientation.signs 23 0x21a781737653a271405184a08490983021306320807387a150a184a0327032a7a0735073a0726072a37153717031) = box27686_15_gram877_run0 :=
  box27686_15_gram877_run0_eq

private def box27686_15_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram877_run0 0 0 1 7 (-27471537833772) false).map Grid.toRows)
private def box27686_15_gram877_left : Option (Grid 12) := box27686_15_gram877_leftRows.map Grid.ofRows
private theorem box27686_15_gram877_left_eq : splitChild? row27686Orientation.signs box27686_15_gram877_run0 0 0 1 7 (-27471537833772) false = box27686_15_gram877_left := by decide +kernel

private def box27686_15_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram877_run0 0 0 1 7 (-27471537833772) true).map Grid.toRows)
private def box27686_15_gram877_right : Option (Grid 12) := box27686_15_gram877_rightRows.map Grid.ofRows
private theorem box27686_15_gram877_right_eq : splitChild? row27686Orientation.signs box27686_15_gram877_run0 0 0 1 7 (-27471537833772) true = box27686_15_gram877_right := by decide +kernel

private def box27686_15_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram877_left.bind (run row27686Orientation.signs 32 0x7641762164906480213086b996b821a761a5608484938073a6536453984390439672635252a1547153714371a27140519731503184a092a03270a9408640213043a732a721a787a3a9835273a073807364536472a072607287a175a184a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_15_gram878_run0 : Option (Grid 12) := box27686_15_gram878_run0Rows.map Grid.ofRows
private theorem box27686_15_gram878_run0_eq : (box27686_15_gram877_left.bind (run row27686Orientation.signs 32 0x7641762164906480213086b996b821a761a5608484938073a6536453984390439672635252a1547153714371a27140519731503184a092a03270a9408640213043a732a721a787a3a9835273a073807364536472a072607287a175a184a142a1a4715471a371637153714371a2717031)) = box27686_15_gram878_run0 := by decide +kernel

private def box27686_15_gram878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram878_run0.bind (run row27686Orientation.signs 24 0x7641762164906480213086b996b821a761a5608484938073a6536453984390439672635252a1547153714371a2714051))).map Grid.toRows)
private def box27686_15_gram878_run32 : Option (Grid 12) := box27686_15_gram878_run32Rows.map Grid.ofRows
private theorem box27686_15_gram878_run32_eq : (box27686_15_gram878_run0.bind (run row27686Orientation.signs 24 0x7641762164906480213086b996b821a761a5608484938073a6536453984390439672635252a1547153714371a2714051)) = box27686_15_gram878_run32 := by decide +kernel

private theorem box27686_15_gram878_run : box27686_15_gram877_left.bind (run row27686Orientation.signs 56 0x7641762164906480213086b996b821a761a5608484938073a6536453984390439672635252a1547153714371a27140519731503184a092a03270a9408640213043a732a721a787a3a9835273a073807364536472a072607287a175a184a142a1a4715471a371637153714371a2717031) = box27686_15_gram878_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x7641762164906480213086b996b821a761a5608484938073a6536453984390439672635252a1547153714371a27140519731503184a092a03270a9408640213043a732a721a787a3a9835273a073807364536472a072607287a175a184a142a1a4715471a371637153714371a2717031 box27686_15_gram878_run0_eq (box27686_15_gram878_run32_eq)

def box27686_15_gram878 : Tree 12 := .close 56 0x7641762164906480213086b996b821a761a5608484938073a6536453984390439672635252a1547153714371a27140519731503184a092a03270a9408640213043a732a721a787a3a9835273a073807364536472a072607287a175a184a142a1a4715471a371637153714371a2717031
private theorem box27686_15_gram878_checked : box27686_15_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram877_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram878_run (by decide +kernel)

private def box27686_15_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram877_right.bind (run row27686Orientation.signs 32 0x856252a18671527182618621762182a02130321086b996b821a786a561a585738073a6539672635252a15371a271527198a092a03270a9402130321032a721a787a3a9839783a073a07287a175a1a371a2717031))).map Grid.toRows)
private def box27686_15_gram879_run0 : Option (Grid 12) := box27686_15_gram879_run0Rows.map Grid.ofRows
private theorem box27686_15_gram879_run0_eq : (box27686_15_gram877_right.bind (run row27686Orientation.signs 32 0x856252a18671527182618621762182a02130321086b996b821a786a561a585738073a6539672635252a15371a271527198a092a03270a9402130321032a721a787a3a9839783a073a07287a175a1a371a2717031)) = box27686_15_gram879_run0 := by decide +kernel

private def box27686_15_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram879_run0.bind (run row27686Orientation.signs 10 0x856252a18671527182618621762182a021303210))).map Grid.toRows)
private def box27686_15_gram879_run32 : Option (Grid 12) := box27686_15_gram879_run32Rows.map Grid.ofRows
private theorem box27686_15_gram879_run32_eq : (box27686_15_gram879_run0.bind (run row27686Orientation.signs 10 0x856252a18671527182618621762182a021303210)) = box27686_15_gram879_run32 := by decide +kernel

private theorem box27686_15_gram879_run : box27686_15_gram877_right.bind (run row27686Orientation.signs 42 0x856252a18671527182618621762182a02130321086b996b821a786a561a585738073a6539672635252a15371a271527198a092a03270a9402130321032a721a787a3a9839783a073a07287a175a1a371a2717031) = box27686_15_gram879_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x856252a18671527182618621762182a02130321086b996b821a786a561a585738073a6539672635252a15371a271527198a092a03270a9402130321032a721a787a3a9839783a073a07287a175a1a371a2717031 box27686_15_gram879_run0_eq (box27686_15_gram879_run32_eq)

def box27686_15_gram879 : Tree 12 := .close 42 0x856252a18671527182618621762182a02130321086b996b821a786a561a585738073a6539672635252a15371a271527198a092a03270a9402130321032a721a787a3a9839783a073a07287a175a1a371a2717031
private theorem box27686_15_gram879_checked : box27686_15_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram877_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram879_run (by decide +kernel)

def box27686_15_gram877 : Tree 12 := .split 23 0x21a781737653a271405184a08490983021306320807387a150a184a0327032a7a0735073a0726072a37153717031 1 7 (-27471537833772) box27686_15_gram878 box27686_15_gram879
private theorem box27686_15_gram877_checked : box27686_15_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram873_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram877_run box27686_15_gram877_left_eq box27686_15_gram877_right_eq box27686_15_gram878_checked box27686_15_gram879_checked

def box27686_15_gram873 : Tree 12 := .split 3 0x75a154a1a471 3 7 (105154215565219) box27686_15_gram874 box27686_15_gram877
private theorem box27686_15_gram873_checked : box27686_15_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram872_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram873_run box27686_15_gram873_left_eq box27686_15_gram873_right_eq box27686_15_gram874_checked box27686_15_gram877_checked

private def box27686_15_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram872_right.bind (run row27686Orientation.signs 32 0x8261213086b996b898b69675617582738671762121a761a5a271a621321021a761a5a271a621984021306120321021a76072a27184a0849097402130321021a7975376a2a271405195412130321021a7507391435371a2719830213043a732a721a7a273a073807387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_15_gram880_run0 : Option (Grid 12) := box27686_15_gram880_run0Rows.map Grid.ofRows
private theorem box27686_15_gram880_run0_eq : (box27686_15_gram872_right.bind (run row27686Orientation.signs 32 0x8261213086b996b898b69675617582738671762121a761a5a271a621321021a761a5a271a621984021306120321021a76072a27184a0849097402130321021a7975376a2a271405195412130321021a7507391435371a2719830213043a732a721a7a273a073807387a175a154a150a1a471a371)) = box27686_15_gram880_run0 := by decide +kernel

private def box27686_15_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram880_run0.bind (run row27686Orientation.signs 26 0x8261213086b996b898b69675617582738671762121a761a5a271a621321021a761a5a271a621984021306120321021a76072a271))).map Grid.toRows)
private def box27686_15_gram880_run32 : Option (Grid 12) := box27686_15_gram880_run32Rows.map Grid.ofRows
private theorem box27686_15_gram880_run32_eq : (box27686_15_gram880_run0.bind (run row27686Orientation.signs 26 0x8261213086b996b898b69675617582738671762121a761a5a271a621321021a761a5a271a621984021306120321021a76072a271)) = box27686_15_gram880_run32 := by decide +kernel

private theorem box27686_15_gram880_run : box27686_15_gram872_right.bind (run row27686Orientation.signs 58 0x8261213086b996b898b69675617582738671762121a761a5a271a621321021a761a5a271a621984021306120321021a76072a27184a0849097402130321021a7975376a2a271405195412130321021a7507391435371a2719830213043a732a721a7a273a073807387a175a154a150a1a471a371) = box27686_15_gram880_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x8261213086b996b898b69675617582738671762121a761a5a271a621321021a761a5a271a621984021306120321021a76072a27184a0849097402130321021a7975376a2a271405195412130321021a7507391435371a2719830213043a732a721a7a273a073807387a175a154a150a1a471a371 box27686_15_gram880_run0_eq (box27686_15_gram880_run32_eq)

def box27686_15_gram880 : Tree 12 := .close 58 0x8261213086b996b898b69675617582738671762121a761a5a271a621321021a761a5a271a621984021306120321021a76072a27184a0849097402130321021a7975376a2a271405195412130321021a7507391435371a2719830213043a732a721a7a273a073807387a175a154a150a1a471a371
private theorem box27686_15_gram880_checked : box27686_15_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram872_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram880_run (by decide +kernel)

def box27686_15_gram872 : Tree 12 := .split 3 0x3270a0727031 1 10 (102650048262244) box27686_15_gram873 box27686_15_gram880
private theorem box27686_15_gram872_checked : box27686_15_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram864_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram872_run box27686_15_gram872_left_eq box27686_15_gram872_right_eq box27686_15_gram873_checked box27686_15_gram880_checked

def box27686_15_gram864 : Tree 12 := .split 3 0x923087a3a371 1 7 (-33254500174424) box27686_15_gram865 box27686_15_gram872
theorem box27686_15_gram864_checked : box27686_15_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram850_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram864_run box27686_15_gram864_left_eq box27686_15_gram864_right_eq box27686_15_gram865_checked box27686_15_gram872_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
