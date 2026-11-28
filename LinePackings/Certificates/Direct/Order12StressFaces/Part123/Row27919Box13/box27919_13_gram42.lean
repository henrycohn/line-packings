module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_13_gram42_run : box27919_13_gram32_right.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram32_right :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram32_right

private def box27919_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram32_right 0 0 1 7 (-82387224324217) false).map Grid.toRows)
private def box27919_13_gram42_left : Option (Grid 12) := box27919_13_gram42_leftRows.map Grid.ofRows
private theorem box27919_13_gram42_left_eq : splitChild? row27919Orientation.signs box27919_13_gram32_right 0 0 1 7 (-82387224324217) false = box27919_13_gram42_left := by decide +kernel

private def box27919_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram32_right 0 0 1 7 (-82387224324217) true).map Grid.toRows)
private def box27919_13_gram42_right : Option (Grid 12) := box27919_13_gram42_rightRows.map Grid.ofRows
private theorem box27919_13_gram42_right_eq : splitChild? row27919Orientation.signs box27919_13_gram32_right 0 0 1 7 (-82387224324217) true = box27919_13_gram42_right := by decide +kernel

private def box27919_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram42_left.bind (run row27919Orientation.signs 4 0x8571854181735471))).map Grid.toRows)
private def box27919_13_gram43_run0 : Option (Grid 12) := box27919_13_gram43_run0Rows.map Grid.ofRows
private theorem box27919_13_gram43_run0_eq : (box27919_13_gram42_left.bind (run row27919Orientation.signs 4 0x8571854181735471)) = box27919_13_gram43_run0 := by decide +kernel

private theorem box27919_13_gram43_run : box27919_13_gram42_left.bind (run row27919Orientation.signs 4 0x8571854181735471) = box27919_13_gram43_run0 :=
  box27919_13_gram43_run0_eq

private def box27919_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram43_run0 0 0 3 7 (44486342420100) false).map Grid.toRows)
private def box27919_13_gram43_left : Option (Grid 12) := box27919_13_gram43_leftRows.map Grid.ofRows
private theorem box27919_13_gram43_left_eq : splitChild? row27919Orientation.signs box27919_13_gram43_run0 0 0 3 7 (44486342420100) false = box27919_13_gram43_left := by decide +kernel

private def box27919_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram43_run0 0 0 3 7 (44486342420100) true).map Grid.toRows)
private def box27919_13_gram43_right : Option (Grid 12) := box27919_13_gram43_rightRows.map Grid.ofRows
private theorem box27919_13_gram43_right_eq : splitChild? row27919Orientation.signs box27919_13_gram43_run0 0 0 3 7 (44486342420100) true = box27919_13_gram43_right := by decide +kernel

private def box27919_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram43_left.bind (run row27919Orientation.signs 32 0x60b2763263b96387b0849673763263b96387b475b35296817681b387b785b28561849873857382735273917398539753615284715341403132708173807343717031))).map Grid.toRows)
private def box27919_13_gram44_run0 : Option (Grid 12) := box27919_13_gram44_run0Rows.map Grid.ofRows
private theorem box27919_13_gram44_run0_eq : (box27919_13_gram43_left.bind (run row27919Orientation.signs 32 0x60b2763263b96387b0849673763263b96387b475b35296817681b387b785b28561849873857382735273917398539753615284715341403132708173807343717031)) = box27919_13_gram44_run0 := by decide +kernel

private def box27919_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram44_run0.bind (run row27919Orientation.signs 1 0x60b2))).map Grid.toRows)
private def box27919_13_gram44_run32 : Option (Grid 12) := box27919_13_gram44_run32Rows.map Grid.ofRows
private theorem box27919_13_gram44_run32_eq : (box27919_13_gram44_run0.bind (run row27919Orientation.signs 1 0x60b2)) = box27919_13_gram44_run32 := by decide +kernel

private theorem box27919_13_gram44_run : box27919_13_gram43_left.bind (run row27919Orientation.signs 33 0x60b2763263b96387b0849673763263b96387b475b35296817681b387b785b28561849873857382735273917398539753615284715341403132708173807343717031) = box27919_13_gram44_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x60b2763263b96387b0849673763263b96387b475b35296817681b387b785b28561849873857382735273917398539753615284715341403132708173807343717031 box27919_13_gram44_run0_eq (box27919_13_gram44_run32_eq)

private def box27919_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram44_run32 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27919_13_gram44_left : Option (Grid 12) := box27919_13_gram44_leftRows.map Grid.ofRows
private theorem box27919_13_gram44_left_eq : splitChild? row27919Orientation.signs box27919_13_gram44_run32 0 0 1 7 (-87857717546406) false = box27919_13_gram44_left := by decide +kernel

private def box27919_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram44_run32 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27919_13_gram44_right : Option (Grid 12) := box27919_13_gram44_rightRows.map Grid.ofRows
private theorem box27919_13_gram44_right_eq : splitChild? row27919Orientation.signs box27919_13_gram44_run32 0 0 1 7 (-87857717546406) true = box27919_13_gram44_right := by decide +kernel

private def box27919_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram44_left.bind (run row27919Orientation.signs 32 0xa054a59395b2a062a352a291b290b25092a6b084a574a274a174908398736073507398539753925360b2a79184715341423140319670327063b9b475b375a194b08490838573527391738173217380736073985397539453b7815471537143717031))).map Grid.toRows)
private def box27919_13_gram45_run0 : Option (Grid 12) := box27919_13_gram45_run0Rows.map Grid.ofRows
private theorem box27919_13_gram45_run0_eq : (box27919_13_gram44_left.bind (run row27919Orientation.signs 32 0xa054a59395b2a062a352a291b290b25092a6b084a574a274a174908398736073507398539753925360b2a79184715341423140319670327063b9b475b375a194b08490838573527391738173217380736073985397539453b7815471537143717031)) = box27919_13_gram45_run0 := by decide +kernel

private def box27919_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram45_run0.bind (run row27919Orientation.signs 17 0xa054a59395b2a062a352a291b290b25092a6b084a574a274a1749083987360735073))).map Grid.toRows)
private def box27919_13_gram45_run32 : Option (Grid 12) := box27919_13_gram45_run32Rows.map Grid.ofRows
private theorem box27919_13_gram45_run32_eq : (box27919_13_gram45_run0.bind (run row27919Orientation.signs 17 0xa054a59395b2a062a352a291b290b25092a6b084a574a274a1749083987360735073)) = box27919_13_gram45_run32 := by decide +kernel

private theorem box27919_13_gram45_run : box27919_13_gram44_left.bind (run row27919Orientation.signs 49 0xa054a59395b2a062a352a291b290b25092a6b084a574a274a174908398736073507398539753925360b2a79184715341423140319670327063b9b475b375a194b08490838573527391738173217380736073985397539453b7815471537143717031) = box27919_13_gram45_run32 :=
  run_from_eq row27919Orientation.signs 32 17 0xa054a59395b2a062a352a291b290b25092a6b084a574a274a174908398736073507398539753925360b2a79184715341423140319670327063b9b475b375a194b08490838573527391738173217380736073985397539453b7815471537143717031 box27919_13_gram45_run0_eq (box27919_13_gram45_run32_eq)

def box27919_13_gram45 : Tree 12 := .close 49 0xa054a59395b2a062a352a291b290b25092a6b084a574a274a174908398736073507398539753925360b2a79184715341423140319670327063b9b475b375a194b08490838573527391738173217380736073985397539453b7815471537143717031
private theorem box27919_13_gram45_checked : box27919_13_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram45_run (by decide +kernel)

private def box27919_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram44_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a295a574a174a764a793a59391739253a35297327632a2916481639792a6a276a574a174a7649673527361732173975392537632a791648153416370327063b9b387b785a194967385739173817361736073975394535471537143717031))).map Grid.toRows)
private def box27919_13_gram46_run0 : Option (Grid 12) := box27919_13_gram46_run0Rows.map Grid.ofRows
private theorem box27919_13_gram46_run0_eq : (box27919_13_gram44_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a295a574a174a764a793a59391739253a35297327632a2916481639792a6a276a574a174a7649673527361732173975392537632a791648153416370327063b9b387b785a194967385739173817361736073975394535471537143717031)) = box27919_13_gram46_run0 := by decide +kernel

private def box27919_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram46_run0.bind (run row27919Orientation.signs 20 0x321021a992a532a5a395a295a574a174a764a793a59391739253a35297327632a2916481639792a6))).map Grid.toRows)
private def box27919_13_gram46_run32 : Option (Grid 12) := box27919_13_gram46_run32Rows.map Grid.ofRows
private theorem box27919_13_gram46_run32_eq : (box27919_13_gram46_run0.bind (run row27919Orientation.signs 20 0x321021a992a532a5a395a295a574a174a764a793a59391739253a35297327632a2916481639792a6)) = box27919_13_gram46_run32 := by decide +kernel

private theorem box27919_13_gram46_run : box27919_13_gram44_right.bind (run row27919Orientation.signs 52 0x321021a992a532a5a395a295a574a174a764a793a59391739253a35297327632a2916481639792a6a276a574a174a7649673527361732173975392537632a791648153416370327063b9b387b785a194967385739173817361736073975394535471537143717031) = box27919_13_gram46_run32 :=
  run_from_eq row27919Orientation.signs 32 20 0x321021a992a532a5a395a295a574a174a764a793a59391739253a35297327632a2916481639792a6a276a574a174a7649673527361732173975392537632a791648153416370327063b9b387b785a194967385739173817361736073975394535471537143717031 box27919_13_gram46_run0_eq (box27919_13_gram46_run32_eq)

def box27919_13_gram46 : Tree 12 := .close 52 0x321021a992a532a5a395a295a574a174a764a793a59391739253a35297327632a2916481639792a6a276a574a174a7649673527361732173975392537632a791648153416370327063b9b387b785a194967385739173817361736073975394535471537143717031
private theorem box27919_13_gram46_checked : box27919_13_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram46_run (by decide +kernel)

def box27919_13_gram44 : Tree 12 := .split 33 0x60b2763263b96387b0849673763263b96387b475b35296817681b387b785b28561849873857382735273917398539753615284715341403132708173807343717031 1 7 (-87857717546406) box27919_13_gram45 box27919_13_gram46
private theorem box27919_13_gram44_checked : box27919_13_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram44_run box27919_13_gram44_left_eq box27919_13_gram44_right_eq box27919_13_gram45_checked box27919_13_gram46_checked

private def box27919_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram43_right.bind (run row27919Orientation.signs 32 0x763263b99673763263b960b296817681b475b375b08498536152b387b785b285b4756384618498738573527391739753b781847182715341403132708173807343717031))).map Grid.toRows)
private def box27919_13_gram47_run0 : Option (Grid 12) := box27919_13_gram47_run0Rows.map Grid.ofRows
private theorem box27919_13_gram47_run0_eq : (box27919_13_gram43_right.bind (run row27919Orientation.signs 32 0x763263b99673763263b960b296817681b475b375b08498536152b387b785b285b4756384618498738573527391739753b781847182715341403132708173807343717031)) = box27919_13_gram47_run0 := by decide +kernel

private def box27919_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram47_run0.bind (run row27919Orientation.signs 2 0x763263b9))).map Grid.toRows)
private def box27919_13_gram47_run32 : Option (Grid 12) := box27919_13_gram47_run32Rows.map Grid.ofRows
private theorem box27919_13_gram47_run32_eq : (box27919_13_gram47_run0.bind (run row27919Orientation.signs 2 0x763263b9)) = box27919_13_gram47_run32 := by decide +kernel

private theorem box27919_13_gram47_run : box27919_13_gram43_right.bind (run row27919Orientation.signs 34 0x763263b99673763263b960b296817681b475b375b08498536152b387b785b285b4756384618498738573527391739753b781847182715341403132708173807343717031) = box27919_13_gram47_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x763263b99673763263b960b296817681b475b375b08498536152b387b785b285b4756384618498738573527391739753b781847182715341403132708173807343717031 box27919_13_gram47_run0_eq (box27919_13_gram47_run32_eq)

private def box27919_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram47_run32 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27919_13_gram47_left : Option (Grid 12) := box27919_13_gram47_leftRows.map Grid.ofRows
private theorem box27919_13_gram47_left_eq : splitChild? row27919Orientation.signs box27919_13_gram47_run32 0 0 1 7 (-87857717546406) false = box27919_13_gram47_left := by decide +kernel

private def box27919_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram47_run32 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27919_13_gram47_right : Option (Grid 12) := box27919_13_gram47_rightRows.map Grid.ofRows
private theorem box27919_13_gram47_right_eq : splitChild? row27919Orientation.signs box27919_13_gram47_run32 0 0 1 7 (-87857717546406) true = box27919_13_gram47_right := by decide +kernel

private def box27919_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram47_left.bind (run row27919Orientation.signs 32 0x50a4a593a062a35260b9a295a095b084a574a27490839873527350739753925360b2a79184715341a0414231403196703270b475a194b0849083917381732173807360739753945384715471537143717031))).map Grid.toRows)
private def box27919_13_gram48_run0 : Option (Grid 12) := box27919_13_gram48_run0Rows.map Grid.ofRows
private theorem box27919_13_gram48_run0_eq : (box27919_13_gram47_left.bind (run row27919Orientation.signs 32 0x50a4a593a062a35260b9a295a095b084a574a27490839873527350739753925360b2a79184715341a0414231403196703270b475a194b0849083917381732173807360739753945384715471537143717031)) = box27919_13_gram48_run0 := by decide +kernel

private def box27919_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram48_run0.bind (run row27919Orientation.signs 9 0x50a4a593a062a35260b9a295a095b084a574))).map Grid.toRows)
private def box27919_13_gram48_run32 : Option (Grid 12) := box27919_13_gram48_run32Rows.map Grid.ofRows
private theorem box27919_13_gram48_run32_eq : (box27919_13_gram48_run0.bind (run row27919Orientation.signs 9 0x50a4a593a062a35260b9a295a095b084a574)) = box27919_13_gram48_run32 := by decide +kernel

private theorem box27919_13_gram48_run : box27919_13_gram47_left.bind (run row27919Orientation.signs 41 0x50a4a593a062a35260b9a295a095b084a574a27490839873527350739753925360b2a79184715341a0414231403196703270b475a194b0849083917381732173807360739753945384715471537143717031) = box27919_13_gram48_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0x50a4a593a062a35260b9a295a095b084a574a27490839873527350739753925360b2a79184715341a0414231403196703270b475a194b0849083917381732173807360739753945384715471537143717031 box27919_13_gram48_run0_eq (box27919_13_gram48_run32_eq)

def box27919_13_gram48 : Tree 12 := .close 41 0x50a4a593a062a35260b9a295a095b084a574a27490839873527350739753925360b2a79184715341a0414231403196703270b475a194b0849083917381732173807360739753945384715471537143717031
private theorem box27919_13_gram48_checked : box27919_13_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram48_run (by decide +kernel)

private def box27919_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram47_right.bind (run row27919Orientation.signs 32 0xa593a54395b2a352a291a590b290b250a540213092a532a5a395a295a095b084a574a174a764a793a5939253a062a3527632a2916481637060b9639792a6a276b475b084a574a174908398739673527391736173217350739753925360b27632a791b78184715341403163703270b25063b960b9b387b785b475b375b175a194b084908396738573527391738173807350739753945384715471537143717031))).map Grid.toRows)
private def box27919_13_gram49_run0 : Option (Grid 12) := box27919_13_gram49_run0Rows.map Grid.ofRows
private theorem box27919_13_gram49_run0_eq : (box27919_13_gram47_right.bind (run row27919Orientation.signs 32 0xa593a54395b2a352a291a590b290b250a540213092a532a5a395a295a095b084a574a174a764a793a5939253a062a3527632a2916481637060b9639792a6a276b475b084a574a174908398739673527391736173217350739753925360b27632a791b78184715341403163703270b25063b960b9b387b785b475b375b175a194b084908396738573527391738173807350739753945384715471537143717031)) = box27919_13_gram49_run0 := by decide +kernel

private def box27919_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram49_run0.bind (run row27919Orientation.signs 32 0xa593a54395b2a352a291a590b290b250a540213092a532a5a395a295a095b084a574a174a764a793a5939253a062a3527632a2916481637060b9639792a6a276b475b084a574a174908398739673527391736173217350739753925360b27632))).map Grid.toRows)
private def box27919_13_gram49_run32 : Option (Grid 12) := box27919_13_gram49_run32Rows.map Grid.ofRows
private theorem box27919_13_gram49_run32_eq : (box27919_13_gram49_run0.bind (run row27919Orientation.signs 32 0xa593a54395b2a352a291a590b290b250a540213092a532a5a395a295a095b084a574a174a764a793a5939253a062a3527632a2916481637060b9639792a6a276b475b084a574a174908398739673527391736173217350739753925360b27632)) = box27919_13_gram49_run32 := by decide +kernel

private def box27919_13_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram49_run32.bind (run row27919Orientation.signs 16 0xa593a54395b2a352a291a590b290b250a540213092a532a5a395a295a095b084))).map Grid.toRows)
private def box27919_13_gram49_run64 : Option (Grid 12) := box27919_13_gram49_run64Rows.map Grid.ofRows
private theorem box27919_13_gram49_run64_eq : (box27919_13_gram49_run32.bind (run row27919Orientation.signs 16 0xa593a54395b2a352a291a590b290b250a540213092a532a5a395a295a095b084)) = box27919_13_gram49_run64 := by decide +kernel

private theorem box27919_13_gram49_run : box27919_13_gram47_right.bind (run row27919Orientation.signs 80 0xa593a54395b2a352a291a590b290b250a540213092a532a5a395a295a095b084a574a174a764a793a5939253a062a3527632a2916481637060b9639792a6a276b475b084a574a174908398739673527391736173217350739753925360b27632a791b78184715341403163703270b25063b960b9b387b785b475b375b175a194b084908396738573527391738173807350739753945384715471537143717031) = box27919_13_gram49_run64 :=
  run_from_eq row27919Orientation.signs 32 48 0xa593a54395b2a352a291a590b290b250a540213092a532a5a395a295a095b084a574a174a764a793a5939253a062a3527632a2916481637060b9639792a6a276b475b084a574a174908398739673527391736173217350739753925360b27632a791b78184715341403163703270b25063b960b9b387b785b475b375b175a194b084908396738573527391738173807350739753945384715471537143717031 box27919_13_gram49_run0_eq (run_from_eq row27919Orientation.signs 32 16 0xa593a54395b2a352a291a590b290b250a540213092a532a5a395a295a095b084a574a174a764a793a5939253a062a3527632a2916481637060b9639792a6a276b475b084a574a174908398739673527391736173217350739753925360b27632 box27919_13_gram49_run32_eq (box27919_13_gram49_run64_eq))

def box27919_13_gram49 : Tree 12 := .close 80 0xa593a54395b2a352a291a590b290b250a540213092a532a5a395a295a095b084a574a174a764a793a5939253a062a3527632a2916481637060b9639792a6a276b475b084a574a174908398739673527391736173217350739753925360b27632a791b78184715341403163703270b25063b960b9b387b785b475b375b175a194b084908396738573527391738173807350739753945384715471537143717031
private theorem box27919_13_gram49_checked : box27919_13_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram49_run (by decide +kernel)

def box27919_13_gram47 : Tree 12 := .split 34 0x763263b99673763263b960b296817681b475b375b08498536152b387b785b285b4756384618498738573527391739753b781847182715341403132708173807343717031 1 7 (-87857717546406) box27919_13_gram48 box27919_13_gram49
private theorem box27919_13_gram47_checked : box27919_13_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram47_run box27919_13_gram47_left_eq box27919_13_gram47_right_eq box27919_13_gram48_checked box27919_13_gram49_checked

def box27919_13_gram43 : Tree 12 := .split 4 0x8571854181735471 3 7 (44486342420100) box27919_13_gram44 box27919_13_gram47
private theorem box27919_13_gram43_checked : box27919_13_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram43_run box27919_13_gram43_left_eq box27919_13_gram43_right_eq box27919_13_gram44_checked box27919_13_gram47_checked

private def box27919_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram42_right.bind (run row27919Orientation.signs 4 0x6152857185418173))).map Grid.toRows)
private def box27919_13_gram50_run0 : Option (Grid 12) := box27919_13_gram50_run0Rows.map Grid.ofRows
private theorem box27919_13_gram50_run0_eq : (box27919_13_gram42_right.bind (run row27919Orientation.signs 4 0x6152857185418173)) = box27919_13_gram50_run0 := by decide +kernel

private theorem box27919_13_gram50_run : box27919_13_gram42_right.bind (run row27919Orientation.signs 4 0x6152857185418173) = box27919_13_gram50_run0 :=
  box27919_13_gram50_run0_eq

private def box27919_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram50_run0 0 0 3 7 (44486342420100) false).map Grid.toRows)
private def box27919_13_gram50_left : Option (Grid 12) := box27919_13_gram50_leftRows.map Grid.ofRows
private theorem box27919_13_gram50_left_eq : splitChild? row27919Orientation.signs box27919_13_gram50_run0 0 0 3 7 (44486342420100) false = box27919_13_gram50_left := by decide +kernel

private def box27919_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram50_run0 0 0 3 7 (44486342420100) true).map Grid.toRows)
private def box27919_13_gram50_right : Option (Grid 12) := box27919_13_gram50_rightRows.map Grid.ofRows
private theorem box27919_13_gram50_right_eq : splitChild? row27919Orientation.signs box27919_13_gram50_run0 0 0 3 7 (44486342420100) true = box27919_13_gram50_right := by decide +kernel

private def box27919_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram50_left.bind (run row27919Orientation.signs 32 0x63977632639760b2763263b9b0849673b352763263b9b3876387b287b785b4758573827352739753b352b781968176818471534140313270b7856184987385738473917381738073975343717031))).map Grid.toRows)
private def box27919_13_gram51_run0 : Option (Grid 12) := box27919_13_gram51_run0Rows.map Grid.ofRows
private theorem box27919_13_gram51_run0_eq : (box27919_13_gram50_left.bind (run row27919Orientation.signs 32 0x63977632639760b2763263b9b0849673b352763263b9b3876387b287b785b4758573827352739753b352b781968176818471534140313270b7856184987385738473917381738073975343717031)) = box27919_13_gram51_run0 := by decide +kernel

private def box27919_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram51_run0.bind (run row27919Orientation.signs 7 0x63977632639760b2763263b9b084))).map Grid.toRows)
private def box27919_13_gram51_run32 : Option (Grid 12) := box27919_13_gram51_run32Rows.map Grid.ofRows
private theorem box27919_13_gram51_run32_eq : (box27919_13_gram51_run0.bind (run row27919Orientation.signs 7 0x63977632639760b2763263b9b084)) = box27919_13_gram51_run32 := by decide +kernel

private theorem box27919_13_gram51_run : box27919_13_gram50_left.bind (run row27919Orientation.signs 39 0x63977632639760b2763263b9b0849673b352763263b9b3876387b287b785b4758573827352739753b352b781968176818471534140313270b7856184987385738473917381738073975343717031) = box27919_13_gram51_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x63977632639760b2763263b9b0849673b352763263b9b3876387b287b785b4758573827352739753b352b781968176818471534140313270b7856184987385738473917381738073975343717031 box27919_13_gram51_run0_eq (box27919_13_gram51_run32_eq)

private def box27919_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram51_run32 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27919_13_gram51_left : Option (Grid 12) := box27919_13_gram51_leftRows.map Grid.ofRows
private theorem box27919_13_gram51_left_eq : splitChild? row27919Orientation.signs box27919_13_gram51_run32 0 0 1 7 (-76916731102028) false = box27919_13_gram51_left := by decide +kernel

private def box27919_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram51_run32 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27919_13_gram51_right : Option (Grid 12) := box27919_13_gram51_rightRows.map Grid.ofRows
private theorem box27919_13_gram51_right_eq : splitChild? row27919Orientation.signs box27919_13_gram51_run32 0 0 1 7 (-76916731102028) true = box27919_13_gram51_right := by decide +kernel

private def box27919_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram51_left.bind (run row27919Orientation.signs 32 0x732032a5a395a295a574a764a7939253a592a35297327632a2916481639792a6a276a574a174a76496735273917361732173975392537632a79164815341637032706397a1945273917381736173607397539453763294715471537143717031))).map Grid.toRows)
private def box27919_13_gram52_run0 : Option (Grid 12) := box27919_13_gram52_run0Rows.map Grid.ofRows
private theorem box27919_13_gram52_run0_eq : (box27919_13_gram51_left.bind (run row27919Orientation.signs 32 0x732032a5a395a295a574a764a7939253a592a35297327632a2916481639792a6a276a574a174a76496735273917361732173975392537632a79164815341637032706397a1945273917381736173607397539453763294715471537143717031)) = box27919_13_gram52_run0 := by decide +kernel

private def box27919_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram52_run0.bind (run row27919Orientation.signs 16 0x732032a5a395a295a574a764a7939253a592a35297327632a2916481639792a6))).map Grid.toRows)
private def box27919_13_gram52_run32 : Option (Grid 12) := box27919_13_gram52_run32Rows.map Grid.ofRows
private theorem box27919_13_gram52_run32_eq : (box27919_13_gram52_run0.bind (run row27919Orientation.signs 16 0x732032a5a395a295a574a764a7939253a592a35297327632a2916481639792a6)) = box27919_13_gram52_run32 := by decide +kernel

private theorem box27919_13_gram52_run : box27919_13_gram51_left.bind (run row27919Orientation.signs 48 0x732032a5a395a295a574a764a7939253a592a35297327632a2916481639792a6a276a574a174a76496735273917361732173975392537632a79164815341637032706397a1945273917381736173607397539453763294715471537143717031) = box27919_13_gram52_run32 :=
  run_from_eq row27919Orientation.signs 32 16 0x732032a5a395a295a574a764a7939253a592a35297327632a2916481639792a6a276a574a174a76496735273917361732173975392537632a79164815341637032706397a1945273917381736173607397539453763294715471537143717031 box27919_13_gram52_run0_eq (box27919_13_gram52_run32_eq)

def box27919_13_gram52 : Tree 12 := .close 48 0x732032a5a395a295a574a764a7939253a592a35297327632a2916481639792a6a276a574a174a76496735273917361732173975392537632a79164815341637032706397a1945273917381736173607397539453763294715471537143717031
private theorem box27919_13_gram52_checked : box27919_13_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram52_run (by decide +kernel)

private def box27919_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram51_right.bind (run row27919Orientation.signs 32 0x32a5a395a295a574a764a793a5939253a35297327632639792a6a276a574a764967352737632a7916481534132706397a1949173817361739753945392535471537143717031))).map Grid.toRows)
private def box27919_13_gram53_run0 : Option (Grid 12) := box27919_13_gram53_run0Rows.map Grid.ofRows
private theorem box27919_13_gram53_run0_eq : (box27919_13_gram51_right.bind (run row27919Orientation.signs 32 0x32a5a395a295a574a764a793a5939253a35297327632639792a6a276a574a764967352737632a7916481534132706397a1949173817361739753945392535471537143717031)) = box27919_13_gram53_run0 := by decide +kernel

private def box27919_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram53_run0.bind (run row27919Orientation.signs 3 0x32a5a395a295))).map Grid.toRows)
private def box27919_13_gram53_run32 : Option (Grid 12) := box27919_13_gram53_run32Rows.map Grid.ofRows
private theorem box27919_13_gram53_run32_eq : (box27919_13_gram53_run0.bind (run row27919Orientation.signs 3 0x32a5a395a295)) = box27919_13_gram53_run32 := by decide +kernel

private theorem box27919_13_gram53_run : box27919_13_gram51_right.bind (run row27919Orientation.signs 35 0x32a5a395a295a574a764a793a5939253a35297327632639792a6a276a574a764967352737632a7916481534132706397a1949173817361739753945392535471537143717031) = box27919_13_gram53_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0x32a5a395a295a574a764a793a5939253a35297327632639792a6a276a574a764967352737632a7916481534132706397a1949173817361739753945392535471537143717031 box27919_13_gram53_run0_eq (box27919_13_gram53_run32_eq)

def box27919_13_gram53 : Tree 12 := .close 35 0x32a5a395a295a574a764a793a5939253a35297327632639792a6a276a574a764967352737632a7916481534132706397a1949173817361739753945392535471537143717031
private theorem box27919_13_gram53_checked : box27919_13_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram53_run (by decide +kernel)

def box27919_13_gram51 : Tree 12 := .split 39 0x63977632639760b2763263b9b0849673b352763263b9b3876387b287b785b4758573827352739753b352b781968176818471534140313270b7856184987385738473917381738073975343717031 1 7 (-76916731102028) box27919_13_gram52 box27919_13_gram53
private theorem box27919_13_gram51_checked : box27919_13_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram51_run box27919_13_gram51_left_eq box27919_13_gram51_right_eq box27919_13_gram52_checked box27919_13_gram53_checked

private def box27919_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram50_right.bind (run row27919Orientation.signs 32 0x639776326397763263977632639776326397967360b26387b084763263b96387b475b35296817681b387b785b2856184987385738273527391739853975384715341403132708173807343717031))).map Grid.toRows)
private def box27919_13_gram54_run0 : Option (Grid 12) := box27919_13_gram54_run0Rows.map Grid.ofRows
private theorem box27919_13_gram54_run0_eq : (box27919_13_gram50_right.bind (run row27919Orientation.signs 32 0x639776326397763263977632639776326397967360b26387b084763263b96387b475b35296817681b387b785b2856184987385738273527391739853975384715341403132708173807343717031)) = box27919_13_gram54_run0 := by decide +kernel

private def box27919_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram54_run0.bind (run row27919Orientation.signs 7 0x6397763263977632639776326397))).map Grid.toRows)
private def box27919_13_gram54_run32 : Option (Grid 12) := box27919_13_gram54_run32Rows.map Grid.ofRows
private theorem box27919_13_gram54_run32_eq : (box27919_13_gram54_run0.bind (run row27919Orientation.signs 7 0x6397763263977632639776326397)) = box27919_13_gram54_run32 := by decide +kernel

private theorem box27919_13_gram54_run : box27919_13_gram50_right.bind (run row27919Orientation.signs 39 0x639776326397763263977632639776326397967360b26387b084763263b96387b475b35296817681b387b785b2856184987385738273527391739853975384715341403132708173807343717031) = box27919_13_gram54_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x639776326397763263977632639776326397967360b26387b084763263b96387b475b35296817681b387b785b2856184987385738273527391739853975384715341403132708173807343717031 box27919_13_gram54_run0_eq (box27919_13_gram54_run32_eq)

private def box27919_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram54_run32 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27919_13_gram54_left : Option (Grid 12) := box27919_13_gram54_leftRows.map Grid.ofRows
private theorem box27919_13_gram54_left_eq : splitChild? row27919Orientation.signs box27919_13_gram54_run32 0 0 1 7 (-76916731102028) false = box27919_13_gram54_left := by decide +kernel

private def box27919_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram54_run32 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27919_13_gram54_right : Option (Grid 12) := box27919_13_gram54_rightRows.map Grid.ofRows
private theorem box27919_13_gram54_right_eq : splitChild? row27919Orientation.signs box27919_13_gram54_run32 0 0 1 7 (-76916731102028) true = box27919_13_gram54_right := by decide +kernel

private def box27919_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram54_left.bind (run row27919Orientation.signs 32 0x42a994b898b592a5b475a574a76494a3a793a593b78398739573b753a253a543a592b392a3529832973276326481b2506397b38792a6a395a295b084a574a764a793967361739253a592a35276326481423150316370639792a6a276b785b475a574a76496738573527361732173507398539753925360b27632a791b781648184715341403163703270b25060b96397a194b08490835273917381736173807350739753945384715471537143717031))).map Grid.toRows)
private def box27919_13_gram55_run0 : Option (Grid 12) := box27919_13_gram55_run0Rows.map Grid.ofRows
private theorem box27919_13_gram55_run0_eq : (box27919_13_gram54_left.bind (run row27919Orientation.signs 32 0x42a994b898b592a5b475a574a76494a3a793a593b78398739573b753a253a543a592b392a3529832973276326481b2506397b38792a6a395a295b084a574a764a793967361739253a592a35276326481423150316370639792a6a276b785b475a574a76496738573527361732173507398539753925360b27632a791b781648184715341403163703270b25060b96397a194b08490835273917381736173807350739753945384715471537143717031)) = box27919_13_gram55_run0 := by decide +kernel

private def box27919_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram55_run0.bind (run row27919Orientation.signs 32 0x42a994b898b592a5b475a574a76494a3a793a593b78398739573b753a253a543a592b392a3529832973276326481b2506397b38792a6a395a295b084a574a764a793967361739253a592a35276326481423150316370639792a6a276b785b475a574a764967385735273617321735073))).map Grid.toRows)
private def box27919_13_gram55_run32 : Option (Grid 12) := box27919_13_gram55_run32Rows.map Grid.ofRows
private theorem box27919_13_gram55_run32_eq : (box27919_13_gram55_run0.bind (run row27919Orientation.signs 32 0x42a994b898b592a5b475a574a76494a3a793a593b78398739573b753a253a543a592b392a3529832973276326481b2506397b38792a6a395a295b084a574a764a793967361739253a592a35276326481423150316370639792a6a276b785b475a574a764967385735273617321735073)) = box27919_13_gram55_run32 := by decide +kernel

private def box27919_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram55_run32.bind (run row27919Orientation.signs 24 0x42a994b898b592a5b475a574a76494a3a793a593b78398739573b753a253a543a592b392a3529832973276326481b250))).map Grid.toRows)
private def box27919_13_gram55_run64 : Option (Grid 12) := box27919_13_gram55_run64Rows.map Grid.ofRows
private theorem box27919_13_gram55_run64_eq : (box27919_13_gram55_run32.bind (run row27919Orientation.signs 24 0x42a994b898b592a5b475a574a76494a3a793a593b78398739573b753a253a543a592b392a3529832973276326481b250)) = box27919_13_gram55_run64 := by decide +kernel

private theorem box27919_13_gram55_run : box27919_13_gram54_left.bind (run row27919Orientation.signs 88 0x42a994b898b592a5b475a574a76494a3a793a593b78398739573b753a253a543a592b392a3529832973276326481b2506397b38792a6a395a295b084a574a764a793967361739253a592a35276326481423150316370639792a6a276b785b475a574a76496738573527361732173507398539753925360b27632a791b781648184715341403163703270b25060b96397a194b08490835273917381736173807350739753945384715471537143717031) = box27919_13_gram55_run64 :=
  run_from_eq row27919Orientation.signs 32 56 0x42a994b898b592a5b475a574a76494a3a793a593b78398739573b753a253a543a592b392a3529832973276326481b2506397b38792a6a395a295b084a574a764a793967361739253a592a35276326481423150316370639792a6a276b785b475a574a76496738573527361732173507398539753925360b27632a791b781648184715341403163703270b25060b96397a194b08490835273917381736173807350739753945384715471537143717031 box27919_13_gram55_run0_eq (run_from_eq row27919Orientation.signs 32 24 0x42a994b898b592a5b475a574a76494a3a793a593b78398739573b753a253a543a592b392a3529832973276326481b2506397b38792a6a395a295b084a574a764a793967361739253a592a35276326481423150316370639792a6a276b785b475a574a764967385735273617321735073 box27919_13_gram55_run32_eq (box27919_13_gram55_run64_eq))

def box27919_13_gram55 : Tree 12 := .close 88 0x42a994b898b592a5b475a574a76494a3a793a593b78398739573b753a253a543a592b392a3529832973276326481b2506397b38792a6a395a295b084a574a764a793967361739253a592a35276326481423150316370639792a6a276b785b475a574a76496738573527361732173507398539753925360b27632a791b781648184715341403163703270b25060b96397a194b08490835273917381736173807350739753945384715471537143717031
private theorem box27919_13_gram55_checked : box27919_13_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram55_run (by decide +kernel)

private def box27919_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram54_right.bind (run row27919Orientation.signs 32 0x3120219792a532a5a395a295a574a764a793a5939173a35297327632a29164716370639792a6a276a1946184a574a7649673527391736173217397539453925360b27632a791648184715341637032706397a194b084917381736173807360739753945376325471537143717031))).map Grid.toRows)
private def box27919_13_gram56_run0 : Option (Grid 12) := box27919_13_gram56_run0Rows.map Grid.ofRows
private theorem box27919_13_gram56_run0_eq : (box27919_13_gram54_right.bind (run row27919Orientation.signs 32 0x3120219792a532a5a395a295a574a764a793a5939173a35297327632a29164716370639792a6a276a1946184a574a7649673527391736173217397539453925360b27632a791648184715341637032706397a194b084917381736173807360739753945376325471537143717031)) = box27919_13_gram56_run0 := by decide +kernel

private def box27919_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram56_run0.bind (run row27919Orientation.signs 23 0x3120219792a532a5a395a295a574a764a793a5939173a35297327632a29164716370639792a6a276a1946184a574))).map Grid.toRows)
private def box27919_13_gram56_run32 : Option (Grid 12) := box27919_13_gram56_run32Rows.map Grid.ofRows
private theorem box27919_13_gram56_run32_eq : (box27919_13_gram56_run0.bind (run row27919Orientation.signs 23 0x3120219792a532a5a395a295a574a764a793a5939173a35297327632a29164716370639792a6a276a1946184a574)) = box27919_13_gram56_run32 := by decide +kernel

private theorem box27919_13_gram56_run : box27919_13_gram54_right.bind (run row27919Orientation.signs 55 0x3120219792a532a5a395a295a574a764a793a5939173a35297327632a29164716370639792a6a276a1946184a574a7649673527391736173217397539453925360b27632a791648184715341637032706397a194b084917381736173807360739753945376325471537143717031) = box27919_13_gram56_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0x3120219792a532a5a395a295a574a764a793a5939173a35297327632a29164716370639792a6a276a1946184a574a7649673527391736173217397539453925360b27632a791648184715341637032706397a194b084917381736173807360739753945376325471537143717031 box27919_13_gram56_run0_eq (box27919_13_gram56_run32_eq)

def box27919_13_gram56 : Tree 12 := .close 55 0x3120219792a532a5a395a295a574a764a793a5939173a35297327632a29164716370639792a6a276a1946184a574a7649673527391736173217397539453925360b27632a791648184715341637032706397a194b084917381736173807360739753945376325471537143717031
private theorem box27919_13_gram56_checked : box27919_13_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram56_run (by decide +kernel)

def box27919_13_gram54 : Tree 12 := .split 39 0x639776326397763263977632639776326397967360b26387b084763263b96387b475b35296817681b387b785b2856184987385738273527391739853975384715341403132708173807343717031 1 7 (-76916731102028) box27919_13_gram55 box27919_13_gram56
private theorem box27919_13_gram54_checked : box27919_13_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram54_run box27919_13_gram54_left_eq box27919_13_gram54_right_eq box27919_13_gram55_checked box27919_13_gram56_checked

def box27919_13_gram50 : Tree 12 := .split 4 0x6152857185418173 3 7 (44486342420100) box27919_13_gram51 box27919_13_gram54
private theorem box27919_13_gram50_checked : box27919_13_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram50_run box27919_13_gram50_left_eq box27919_13_gram50_right_eq box27919_13_gram51_checked box27919_13_gram54_checked

def box27919_13_gram42 : Tree 12 := .split 0 0x0 1 7 (-82387224324217) box27919_13_gram43 box27919_13_gram50
theorem box27919_13_gram42_checked : box27919_13_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram42_run box27919_13_gram42_left_eq box27919_13_gram42_right_eq box27919_13_gram43_checked box27919_13_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
