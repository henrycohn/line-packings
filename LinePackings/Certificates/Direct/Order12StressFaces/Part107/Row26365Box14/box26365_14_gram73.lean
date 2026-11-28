module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

/-! # Gram checks for row 26365 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_14_gram73_run : box26365_14_gram59_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram59_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram59_right

private def box26365_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram59_right 0 0 2 9 (-152907215653820) false).map Grid.toRows)
private def box26365_14_gram73_left : Option (Grid 12) := box26365_14_gram73_leftRows.map Grid.ofRows
private theorem box26365_14_gram73_left_eq : splitChild? row26365Orientation.signs box26365_14_gram59_right 0 0 2 9 (-152907215653820) false = box26365_14_gram73_left := by decide +kernel

private def box26365_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram59_right 0 0 2 9 (-152907215653820) true).map Grid.toRows)
private def box26365_14_gram73_right : Option (Grid 12) := box26365_14_gram73_rightRows.map Grid.ofRows
private theorem box26365_14_gram73_right_eq : splitChild? row26365Orientation.signs box26365_14_gram59_right 0 0 2 9 (-152907215653820) true = box26365_14_gram73_right := by decide +kernel

private theorem box26365_14_gram74_run : box26365_14_gram73_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram73_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram73_left

private def box26365_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram73_left 0 0 2 4 (-114139855271246) false).map Grid.toRows)
private def box26365_14_gram74_left : Option (Grid 12) := box26365_14_gram74_leftRows.map Grid.ofRows
private theorem box26365_14_gram74_left_eq : splitChild? row26365Orientation.signs box26365_14_gram73_left 0 0 2 4 (-114139855271246) false = box26365_14_gram74_left := by decide +kernel

private def box26365_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram73_left 0 0 2 4 (-114139855271246) true).map Grid.toRows)
private def box26365_14_gram74_right : Option (Grid 12) := box26365_14_gram74_rightRows.map Grid.ofRows
private theorem box26365_14_gram74_right_eq : splitChild? row26365Orientation.signs box26365_14_gram73_left 0 0 2 4 (-114139855271246) true = box26365_14_gram74_right := by decide +kernel

private def box26365_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram74_left.bind (run row26365Orientation.signs 7 0x70427492a9629642843232402140))).map Grid.toRows)
private def box26365_14_gram75_run0 : Option (Grid 12) := box26365_14_gram75_run0Rows.map Grid.ofRows
private theorem box26365_14_gram75_run0_eq : (box26365_14_gram74_left.bind (run row26365Orientation.signs 7 0x70427492a9629642843232402140)) = box26365_14_gram75_run0 := by decide +kernel

private theorem box26365_14_gram75_run : box26365_14_gram74_left.bind (run row26365Orientation.signs 7 0x70427492a9629642843232402140) = box26365_14_gram75_run0 :=
  box26365_14_gram75_run0_eq

private def box26365_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram75_run0 0 0 2 9 (-158549436262689) false).map Grid.toRows)
private def box26365_14_gram75_left : Option (Grid 12) := box26365_14_gram75_leftRows.map Grid.ofRows
private theorem box26365_14_gram75_left_eq : splitChild? row26365Orientation.signs box26365_14_gram75_run0 0 0 2 9 (-158549436262689) false = box26365_14_gram75_left := by decide +kernel

private def box26365_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram75_run0 0 0 2 9 (-158549436262689) true).map Grid.toRows)
private def box26365_14_gram75_right : Option (Grid 12) := box26365_14_gram75_rightRows.map Grid.ofRows
private theorem box26365_14_gram75_right_eq : splitChild? row26365Orientation.signs box26365_14_gram75_run0 0 0 2 9 (-158549436262689) true = box26365_14_gram75_right := by decide +kernel

private def box26365_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram75_left.bind (run row26365Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26365_14_gram76_run0 : Option (Grid 12) := box26365_14_gram76_run0Rows.map Grid.ofRows
private theorem box26365_14_gram76_run0_eq : (box26365_14_gram75_left.bind (run row26365Orientation.signs 1 0x9072)) = box26365_14_gram76_run0 := by decide +kernel

private theorem box26365_14_gram76_run : box26365_14_gram75_left.bind (run row26365Orientation.signs 1 0x9072) = box26365_14_gram76_run0 :=
  box26365_14_gram76_run0_eq

private def box26365_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram76_run0 0 0 2 4 (-117888479404515) false).map Grid.toRows)
private def box26365_14_gram76_left : Option (Grid 12) := box26365_14_gram76_leftRows.map Grid.ofRows
private theorem box26365_14_gram76_left_eq : splitChild? row26365Orientation.signs box26365_14_gram76_run0 0 0 2 4 (-117888479404515) false = box26365_14_gram76_left := by decide +kernel

private def box26365_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram76_run0 0 0 2 4 (-117888479404515) true).map Grid.toRows)
private def box26365_14_gram76_right : Option (Grid 12) := box26365_14_gram76_rightRows.map Grid.ofRows
private theorem box26365_14_gram76_right_eq : splitChild? row26365Orientation.signs box26365_14_gram76_run0 0 0 2 4 (-117888479404515) true = box26365_14_gram76_right := by decide +kernel

private def box26365_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram76_left.bind (run row26365Orientation.signs 17 0x5321a165659352937142704253219140a29752937492639290428432913232402140))).map Grid.toRows)
private def box26365_14_gram77_run0 : Option (Grid 12) := box26365_14_gram77_run0Rows.map Grid.ofRows
private theorem box26365_14_gram77_run0_eq : (box26365_14_gram76_left.bind (run row26365Orientation.signs 17 0x5321a165659352937142704253219140a29752937492639290428432913232402140)) = box26365_14_gram77_run0 := by decide +kernel

private theorem box26365_14_gram77_run : box26365_14_gram76_left.bind (run row26365Orientation.signs 17 0x5321a165659352937142704253219140a29752937492639290428432913232402140) = box26365_14_gram77_run0 :=
  box26365_14_gram77_run0_eq

private def box26365_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram77_run0 0 0 2 9 (-161370546567123) false).map Grid.toRows)
private def box26365_14_gram77_left : Option (Grid 12) := box26365_14_gram77_leftRows.map Grid.ofRows
private theorem box26365_14_gram77_left_eq : splitChild? row26365Orientation.signs box26365_14_gram77_run0 0 0 2 9 (-161370546567123) false = box26365_14_gram77_left := by decide +kernel

private def box26365_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram77_run0 0 0 2 9 (-161370546567123) true).map Grid.toRows)
private def box26365_14_gram77_right : Option (Grid 12) := box26365_14_gram77_rightRows.map Grid.ofRows
private theorem box26365_14_gram77_right_eq : splitChild? row26365Orientation.signs box26365_14_gram77_run0 0 0 2 9 (-161370546567123) true = box26365_14_gram77_right := by decide +kernel

private def box26365_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram77_left.bind (run row26365Orientation.signs 32 0x7140741071b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b321714085ba82b7b387b287b1a6a186b1a5a165617473645293b692639271427042b53265a1876153217140b287a18671946194876452937692749291629642a821))).map Grid.toRows)
private def box26365_14_gram78_run0 : Option (Grid 12) := box26365_14_gram78_run0Rows.map Grid.ofRows
private theorem box26365_14_gram78_run0_eq : (box26365_14_gram77_left.bind (run row26365Orientation.signs 32 0x7140741071b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b321714085ba82b7b387b287b1a6a186b1a5a165617473645293b692639271427042b53265a1876153217140b287a18671946194876452937692749291629642a821)) = box26365_14_gram78_run0 := by decide +kernel

private def box26365_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram78_run0.bind (run row26365Orientation.signs 16 0x7140741071b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b321))).map Grid.toRows)
private def box26365_14_gram78_run32 : Option (Grid 12) := box26365_14_gram78_run32Rows.map Grid.ofRows
private theorem box26365_14_gram78_run32_eq : (box26365_14_gram78_run0.bind (run row26365Orientation.signs 16 0x7140741071b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b321)) = box26365_14_gram78_run32 := by decide +kernel

private theorem box26365_14_gram78_run : box26365_14_gram77_left.bind (run row26365Orientation.signs 48 0x7140741071b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b321714085ba82b7b387b287b1a6a186b1a5a165617473645293b692639271427042b53265a1876153217140b287a18671946194876452937692749291629642a821) = box26365_14_gram78_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0x7140741071b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b321714085ba82b7b387b287b1a6a186b1a5a165617473645293b692639271427042b53265a1876153217140b287a18671946194876452937692749291629642a821 box26365_14_gram78_run0_eq (box26365_14_gram78_run32_eq)

def box26365_14_gram78 : Tree 12 := .close 48 0x7140741071b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b321714085ba82b7b387b287b1a6a186b1a5a165617473645293b692639271427042b53265a1876153217140b287a18671946194876452937692749291629642a821
private theorem box26365_14_gram78_checked : box26365_14_gram78.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram78_run (by decide +kernel)

private def box26365_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram77_right.bind (run row26365Orientation.signs 32 0x87618731732171b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b3215321714085ba82b7b387b287b1a6a186b1a5a165617473645293b692b97271427042b53265a1876153217140b287a1866394719461948764529376927492639291629642a821))).map Grid.toRows)
private def box26365_14_gram79_run0 : Option (Grid 12) := box26365_14_gram79_run0Rows.map Grid.ofRows
private theorem box26365_14_gram79_run0_eq : (box26365_14_gram77_right.bind (run row26365Orientation.signs 32 0x87618731732171b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b3215321714085ba82b7b387b287b1a6a186b1a5a165617473645293b692b97271427042b53265a1876153217140b287a1866394719461948764529376927492639291629642a821)) = box26365_14_gram79_run0 := by decide +kernel

private def box26365_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram79_run0.bind (run row26365Orientation.signs 20 0x87618731732171b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b3215321714085ba))).map Grid.toRows)
private def box26365_14_gram79_run32 : Option (Grid 12) := box26365_14_gram79_run32Rows.map Grid.ofRows
private theorem box26365_14_gram79_run32_eq : (box26365_14_gram79_run0.bind (run row26365Orientation.signs 20 0x87618731732171b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b3215321714085ba)) = box26365_14_gram79_run32 := by decide +kernel

private theorem box26365_14_gram79_run : box26365_14_gram77_right.bind (run row26365Orientation.signs 52 0x87618731732171b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b3215321714085ba82b7b387b287b1a6a186b1a5a165617473645293b692b97271427042b53265a1876153217140b287a1866394719461948764529376927492639291629642a821) = box26365_14_gram79_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0x87618731732171b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b3215321714085ba82b7b387b287b1a6a186b1a5a165617473645293b692b97271427042b53265a1876153217140b287a1866394719461948764529376927492639291629642a821 box26365_14_gram79_run0_eq (box26365_14_gram79_run32_eq)

def box26365_14_gram79 : Tree 12 := .close 52 0x87618731732171b881b771b6b1a5a165b582b182b5328532b13265a1b6818761b3215321714085ba82b7b387b287b1a6a186b1a5a165617473645293b692b97271427042b53265a1876153217140b287a1866394719461948764529376927492639291629642a821
private theorem box26365_14_gram79_checked : box26365_14_gram79.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram79_run (by decide +kernel)

def box26365_14_gram77 : Tree 12 := .split 17 0x5321a165659352937142704253219140a29752937492639290428432913232402140 2 9 (-161370546567123) box26365_14_gram78 box26365_14_gram79
private theorem box26365_14_gram77_checked : box26365_14_gram77.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram77_run box26365_14_gram77_left_eq box26365_14_gram77_right_eq box26365_14_gram78_checked box26365_14_gram79_checked

private def box26365_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram76_right.bind (run row26365Orientation.signs 5 0xa16591409130a2979042))).map Grid.toRows)
private def box26365_14_gram80_run0 : Option (Grid 12) := box26365_14_gram80_run0Rows.map Grid.ofRows
private theorem box26365_14_gram80_run0_eq : (box26365_14_gram76_right.bind (run row26365Orientation.signs 5 0xa16591409130a2979042)) = box26365_14_gram80_run0 := by decide +kernel

private theorem box26365_14_gram80_run : box26365_14_gram76_right.bind (run row26365Orientation.signs 5 0xa16591409130a2979042) = box26365_14_gram80_run0 :=
  box26365_14_gram80_run0_eq

private def box26365_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram80_run0 0 0 2 9 (-161370546567123) false).map Grid.toRows)
private def box26365_14_gram80_left : Option (Grid 12) := box26365_14_gram80_leftRows.map Grid.ofRows
private theorem box26365_14_gram80_left_eq : splitChild? row26365Orientation.signs box26365_14_gram80_run0 0 0 2 9 (-161370546567123) false = box26365_14_gram80_left := by decide +kernel

private def box26365_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram80_run0 0 0 2 9 (-161370546567123) true).map Grid.toRows)
private def box26365_14_gram80_right : Option (Grid 12) := box26365_14_gram80_rightRows.map Grid.ofRows
private theorem box26365_14_gram80_right_eq : splitChild? row26365Orientation.signs box26365_14_gram80_run0 0 0 2 9 (-161370546567123) true = box26365_14_gram80_right := by decide +kernel

private def box26365_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram80_left.bind (run row26365Orientation.signs 14 0x61a565935321216093406340a186639461946094529396429042a821))).map Grid.toRows)
private def box26365_14_gram81_run0 : Option (Grid 12) := box26365_14_gram81_run0Rows.map Grid.ofRows
private theorem box26365_14_gram81_run0_eq : (box26365_14_gram80_left.bind (run row26365Orientation.signs 14 0x61a565935321216093406340a186639461946094529396429042a821)) = box26365_14_gram81_run0 := by decide +kernel

private theorem box26365_14_gram81_run : box26365_14_gram80_left.bind (run row26365Orientation.signs 14 0x61a565935321216093406340a186639461946094529396429042a821) = box26365_14_gram81_run0 :=
  box26365_14_gram81_run0_eq

def box26365_14_gram81 : Tree 12 := .close 14 0x61a565935321216093406340a186639461946094529396429042a821
private theorem box26365_14_gram81_checked : box26365_14_gram81.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram81_run (by decide +kernel)

private def box26365_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram80_right.bind (run row26365Orientation.signs 13 0x61a56593532193406340a186639461946094529396429042a821))).map Grid.toRows)
private def box26365_14_gram82_run0 : Option (Grid 12) := box26365_14_gram82_run0Rows.map Grid.ofRows
private theorem box26365_14_gram82_run0_eq : (box26365_14_gram80_right.bind (run row26365Orientation.signs 13 0x61a56593532193406340a186639461946094529396429042a821)) = box26365_14_gram82_run0 := by decide +kernel

private theorem box26365_14_gram82_run : box26365_14_gram80_right.bind (run row26365Orientation.signs 13 0x61a56593532193406340a186639461946094529396429042a821) = box26365_14_gram82_run0 :=
  box26365_14_gram82_run0_eq

def box26365_14_gram82 : Tree 12 := .close 13 0x61a56593532193406340a186639461946094529396429042a821
private theorem box26365_14_gram82_checked : box26365_14_gram82.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram82_run (by decide +kernel)

def box26365_14_gram80 : Tree 12 := .split 5 0xa16591409130a2979042 2 9 (-161370546567123) box26365_14_gram81 box26365_14_gram82
private theorem box26365_14_gram80_checked : box26365_14_gram80.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram80_run box26365_14_gram80_left_eq box26365_14_gram80_right_eq box26365_14_gram81_checked box26365_14_gram82_checked

def box26365_14_gram76 : Tree 12 := .split 1 0x9072 2 4 (-117888479404515) box26365_14_gram77 box26365_14_gram80
private theorem box26365_14_gram76_checked : box26365_14_gram76.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram76_run box26365_14_gram76_left_eq box26365_14_gram76_right_eq box26365_14_gram77_checked box26365_14_gram80_checked

private def box26365_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram75_right.bind (run row26365Orientation.signs 3 0xa297a1659072))).map Grid.toRows)
private def box26365_14_gram83_run0 : Option (Grid 12) := box26365_14_gram83_run0Rows.map Grid.ofRows
private theorem box26365_14_gram83_run0_eq : (box26365_14_gram75_right.bind (run row26365Orientation.signs 3 0xa297a1659072)) = box26365_14_gram83_run0 := by decide +kernel

private theorem box26365_14_gram83_run : box26365_14_gram75_right.bind (run row26365Orientation.signs 3 0xa297a1659072) = box26365_14_gram83_run0 :=
  box26365_14_gram83_run0_eq

private def box26365_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram83_run0 0 0 2 4 (-117888479404515) false).map Grid.toRows)
private def box26365_14_gram83_left : Option (Grid 12) := box26365_14_gram83_leftRows.map Grid.ofRows
private theorem box26365_14_gram83_left_eq : splitChild? row26365Orientation.signs box26365_14_gram83_run0 0 0 2 4 (-117888479404515) false = box26365_14_gram83_left := by decide +kernel

private def box26365_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram83_run0 0 0 2 4 (-117888479404515) true).map Grid.toRows)
private def box26365_14_gram83_right : Option (Grid 12) := box26365_14_gram83_rightRows.map Grid.ofRows
private theorem box26365_14_gram83_right_eq : splitChild? row26365Orientation.signs box26365_14_gram83_run0 0 0 2 4 (-117888479404515) true = box26365_14_gram83_right := by decide +kernel

private def box26365_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram83_left.bind (run row26365Orientation.signs 17 0x5321529353215293714270429140a386749263929642904284329132a82132402140))).map Grid.toRows)
private def box26365_14_gram84_run0 : Option (Grid 12) := box26365_14_gram84_run0Rows.map Grid.ofRows
private theorem box26365_14_gram84_run0_eq : (box26365_14_gram83_left.bind (run row26365Orientation.signs 17 0x5321529353215293714270429140a386749263929642904284329132a82132402140)) = box26365_14_gram84_run0 := by decide +kernel

private theorem box26365_14_gram84_run : box26365_14_gram83_left.bind (run row26365Orientation.signs 17 0x5321529353215293714270429140a386749263929642904284329132a82132402140) = box26365_14_gram84_run0 :=
  box26365_14_gram84_run0_eq

private def box26365_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram84_run0 0 0 2 9 (-155728325958255) false).map Grid.toRows)
private def box26365_14_gram84_left : Option (Grid 12) := box26365_14_gram84_leftRows.map Grid.ofRows
private theorem box26365_14_gram84_left_eq : splitChild? row26365Orientation.signs box26365_14_gram84_run0 0 0 2 9 (-155728325958255) false = box26365_14_gram84_left := by decide +kernel

private def box26365_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram84_run0 0 0 2 9 (-155728325958255) true).map Grid.toRows)
private def box26365_14_gram84_right : Option (Grid 12) := box26365_14_gram84_rightRows.map Grid.ofRows
private theorem box26365_14_gram84_right_eq : splitChild? row26365Orientation.signs box26365_14_gram84_run0 0 0 2 9 (-155728325958255) true = box26365_14_gram84_right := by decide +kernel

private def box26365_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram84_left.bind (run row26365Orientation.signs 32 0x82b7b281876182b77196b1a591a5a165a962b53265a18761a251b32153217140b387b287b1a6a186b1a5a16561747364529371427042b53265a1876153217140b287a186639471946194876493645293b69276927492639291629642))).map Grid.toRows)
private def box26365_14_gram85_run0 : Option (Grid 12) := box26365_14_gram85_run0Rows.map Grid.ofRows
private theorem box26365_14_gram85_run0_eq : (box26365_14_gram84_left.bind (run row26365Orientation.signs 32 0x82b7b281876182b77196b1a591a5a165a962b53265a18761a251b32153217140b387b287b1a6a186b1a5a16561747364529371427042b53265a1876153217140b287a186639471946194876493645293b69276927492639291629642)) = box26365_14_gram85_run0 := by decide +kernel

private def box26365_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram85_run0.bind (run row26365Orientation.signs 14 0x82b7b281876182b77196b1a591a5a165a962b53265a18761a251b321))).map Grid.toRows)
private def box26365_14_gram85_run32 : Option (Grid 12) := box26365_14_gram85_run32Rows.map Grid.ofRows
private theorem box26365_14_gram85_run32_eq : (box26365_14_gram85_run0.bind (run row26365Orientation.signs 14 0x82b7b281876182b77196b1a591a5a165a962b53265a18761a251b321)) = box26365_14_gram85_run32 := by decide +kernel

private theorem box26365_14_gram85_run : box26365_14_gram84_left.bind (run row26365Orientation.signs 46 0x82b7b281876182b77196b1a591a5a165a962b53265a18761a251b32153217140b387b287b1a6a186b1a5a16561747364529371427042b53265a1876153217140b287a186639471946194876493645293b69276927492639291629642) = box26365_14_gram85_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0x82b7b281876182b77196b1a591a5a165a962b53265a18761a251b32153217140b387b287b1a6a186b1a5a16561747364529371427042b53265a1876153217140b287a186639471946194876493645293b69276927492639291629642 box26365_14_gram85_run0_eq (box26365_14_gram85_run32_eq)

def box26365_14_gram85 : Tree 12 := .close 46 0x82b7b281876182b77196b1a591a5a165a962b53265a18761a251b32153217140b387b287b1a6a186b1a5a16561747364529371427042b53265a1876153217140b287a186639471946194876493645293b69276927492639291629642
private theorem box26365_14_gram85_checked : box26365_14_gram85.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram85_run (by decide +kernel)

private def box26365_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram84_right.bind (run row26365Orientation.signs 32 0x823132909340214082b781a6a19561942194a96290428761a2519041a2977196a18691a561745293a953a962a251a321532191407140a297a386a1867194619493645293a95376927492639290729642a321))).map Grid.toRows)
private def box26365_14_gram86_run0 : Option (Grid 12) := box26365_14_gram86_run0Rows.map Grid.ofRows
private theorem box26365_14_gram86_run0_eq : (box26365_14_gram84_right.bind (run row26365Orientation.signs 32 0x823132909340214082b781a6a19561942194a96290428761a2519041a2977196a18691a561745293a953a962a251a321532191407140a297a386a1867194619493645293a95376927492639290729642a321)) = box26365_14_gram86_run0 := by decide +kernel

private def box26365_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram86_run0.bind (run row26365Orientation.signs 9 0x823132909340214082b781a6a19561942194))).map Grid.toRows)
private def box26365_14_gram86_run32 : Option (Grid 12) := box26365_14_gram86_run32Rows.map Grid.ofRows
private theorem box26365_14_gram86_run32_eq : (box26365_14_gram86_run0.bind (run row26365Orientation.signs 9 0x823132909340214082b781a6a19561942194)) = box26365_14_gram86_run32 := by decide +kernel

private theorem box26365_14_gram86_run : box26365_14_gram84_right.bind (run row26365Orientation.signs 41 0x823132909340214082b781a6a19561942194a96290428761a2519041a2977196a18691a561745293a953a962a251a321532191407140a297a386a1867194619493645293a95376927492639290729642a321) = box26365_14_gram86_run32 :=
  run_from_eq row26365Orientation.signs 32 9 0x823132909340214082b781a6a19561942194a96290428761a2519041a2977196a18691a561745293a953a962a251a321532191407140a297a386a1867194619493645293a95376927492639290729642a321 box26365_14_gram86_run0_eq (box26365_14_gram86_run32_eq)

def box26365_14_gram86 : Tree 12 := .close 41 0x823132909340214082b781a6a19561942194a96290428761a2519041a2977196a18691a561745293a953a962a251a321532191407140a297a386a1867194619493645293a95376927492639290729642a321
private theorem box26365_14_gram86_checked : box26365_14_gram86.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram86_run (by decide +kernel)

def box26365_14_gram84 : Tree 12 := .split 17 0x5321529353215293714270429140a386749263929642904284329132a82132402140 2 9 (-155728325958255) box26365_14_gram85 box26365_14_gram86
private theorem box26365_14_gram84_checked : box26365_14_gram84.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram84_run box26365_14_gram84_left_eq box26365_14_gram84_right_eq box26365_14_gram85_checked box26365_14_gram86_checked

private def box26365_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram83_right.bind (run row26365Orientation.signs 1 0xa821))).map Grid.toRows)
private def box26365_14_gram87_run0 : Option (Grid 12) := box26365_14_gram87_run0Rows.map Grid.ofRows
private theorem box26365_14_gram87_run0_eq : (box26365_14_gram83_right.bind (run row26365Orientation.signs 1 0xa821)) = box26365_14_gram87_run0 := by decide +kernel

private theorem box26365_14_gram87_run : box26365_14_gram83_right.bind (run row26365Orientation.signs 1 0xa821) = box26365_14_gram87_run0 :=
  box26365_14_gram87_run0_eq

private def box26365_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram87_run0 0 0 2 9 (-155728325958255) false).map Grid.toRows)
private def box26365_14_gram87_left : Option (Grid 12) := box26365_14_gram87_leftRows.map Grid.ofRows
private theorem box26365_14_gram87_left_eq : splitChild? row26365Orientation.signs box26365_14_gram87_run0 0 0 2 9 (-155728325958255) false = box26365_14_gram87_left := by decide +kernel

private def box26365_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram87_run0 0 0 2 9 (-155728325958255) true).map Grid.toRows)
private def box26365_14_gram87_right : Option (Grid 12) := box26365_14_gram87_rightRows.map Grid.ofRows
private theorem box26365_14_gram87_right_eq : splitChild? row26365Orientation.signs box26365_14_gram87_run0 0 0 2 9 (-155728325958255) true = box26365_14_gram87_right := by decide +kernel

private def box26365_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram87_left.bind (run row26365Orientation.signs 13 0x61a5659353212160934063406140a18663946094529396429042))).map Grid.toRows)
private def box26365_14_gram88_run0 : Option (Grid 12) := box26365_14_gram88_run0Rows.map Grid.ofRows
private theorem box26365_14_gram88_run0_eq : (box26365_14_gram87_left.bind (run row26365Orientation.signs 13 0x61a5659353212160934063406140a18663946094529396429042)) = box26365_14_gram88_run0 := by decide +kernel

private theorem box26365_14_gram88_run : box26365_14_gram87_left.bind (run row26365Orientation.signs 13 0x61a5659353212160934063406140a18663946094529396429042) = box26365_14_gram88_run0 :=
  box26365_14_gram88_run0_eq

def box26365_14_gram88 : Tree 12 := .close 13 0x61a5659353212160934063406140a18663946094529396429042
private theorem box26365_14_gram88_checked : box26365_14_gram88.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram87_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram88_run (by decide +kernel)

private def box26365_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram87_right.bind (run row26365Orientation.signs 32 0xb472b462b681b281b471b27171b6b176b1a5a165b58265a1b681852185bab1a6b681a861a821a297b1a6b1a5a1655293a953b692b53265a1a165b38265a1532182b7b287a16565a18761a261a386a186a1656174529365a1a821a32153217140a186a165719461949364659352937142704291409130876476927492639290729642))).map Grid.toRows)
private def box26365_14_gram89_run0 : Option (Grid 12) := box26365_14_gram89_run0Rows.map Grid.ofRows
private theorem box26365_14_gram89_run0_eq : (box26365_14_gram87_right.bind (run row26365Orientation.signs 32 0xb472b462b681b281b471b27171b6b176b1a5a165b58265a1b681852185bab1a6b681a861a821a297b1a6b1a5a1655293a953b692b53265a1a165b38265a1532182b7b287a16565a18761a261a386a186a1656174529365a1a821a32153217140a186a165719461949364659352937142704291409130876476927492639290729642)) = box26365_14_gram89_run0 := by decide +kernel

private def box26365_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram89_run0.bind (run row26365Orientation.signs 32 0xb472b462b681b281b471b27171b6b176b1a5a165b58265a1b681852185bab1a6b681a861a821a297b1a6b1a5a1655293a953b692b53265a1a165b38265a1532182b7))).map Grid.toRows)
private def box26365_14_gram89_run32 : Option (Grid 12) := box26365_14_gram89_run32Rows.map Grid.ofRows
private theorem box26365_14_gram89_run32_eq : (box26365_14_gram89_run0.bind (run row26365Orientation.signs 32 0xb472b462b681b281b471b27171b6b176b1a5a165b58265a1b681852185bab1a6b681a861a821a297b1a6b1a5a1655293a953b692b53265a1a165b38265a1532182b7)) = box26365_14_gram89_run32 := by decide +kernel

private def box26365_14_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram89_run32.bind (run row26365Orientation.signs 1 0xb472))).map Grid.toRows)
private def box26365_14_gram89_run64 : Option (Grid 12) := box26365_14_gram89_run64Rows.map Grid.ofRows
private theorem box26365_14_gram89_run64_eq : (box26365_14_gram89_run32.bind (run row26365Orientation.signs 1 0xb472)) = box26365_14_gram89_run64 := by decide +kernel

private theorem box26365_14_gram89_run : box26365_14_gram87_right.bind (run row26365Orientation.signs 65 0xb472b462b681b281b471b27171b6b176b1a5a165b58265a1b681852185bab1a6b681a861a821a297b1a6b1a5a1655293a953b692b53265a1a165b38265a1532182b7b287a16565a18761a261a386a186a1656174529365a1a821a32153217140a186a165719461949364659352937142704291409130876476927492639290729642) = box26365_14_gram89_run64 :=
  run_from_eq row26365Orientation.signs 32 33 0xb472b462b681b281b471b27171b6b176b1a5a165b58265a1b681852185bab1a6b681a861a821a297b1a6b1a5a1655293a953b692b53265a1a165b38265a1532182b7b287a16565a18761a261a386a186a1656174529365a1a821a32153217140a186a165719461949364659352937142704291409130876476927492639290729642 box26365_14_gram89_run0_eq (run_from_eq row26365Orientation.signs 32 1 0xb472b462b681b281b471b27171b6b176b1a5a165b58265a1b681852185bab1a6b681a861a821a297b1a6b1a5a1655293a953b692b53265a1a165b38265a1532182b7 box26365_14_gram89_run32_eq (box26365_14_gram89_run64_eq))

def box26365_14_gram89 : Tree 12 := .close 65 0xb472b462b681b281b471b27171b6b176b1a5a165b58265a1b681852185bab1a6b681a861a821a297b1a6b1a5a1655293a953b692b53265a1a165b38265a1532182b7b287a16565a18761a261a386a186a1656174529365a1a821a32153217140a186a165719461949364659352937142704291409130876476927492639290729642
private theorem box26365_14_gram89_checked : box26365_14_gram89.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram89_run (by decide +kernel)

def box26365_14_gram87 : Tree 12 := .split 1 0xa821 2 9 (-155728325958255) box26365_14_gram88 box26365_14_gram89
private theorem box26365_14_gram87_checked : box26365_14_gram87.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram87_run box26365_14_gram87_left_eq box26365_14_gram87_right_eq box26365_14_gram88_checked box26365_14_gram89_checked

def box26365_14_gram83 : Tree 12 := .split 3 0xa297a1659072 2 4 (-117888479404515) box26365_14_gram84 box26365_14_gram87
private theorem box26365_14_gram83_checked : box26365_14_gram83.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram83_run box26365_14_gram83_left_eq box26365_14_gram83_right_eq box26365_14_gram84_checked box26365_14_gram87_checked

def box26365_14_gram75 : Tree 12 := .split 7 0x70427492a9629642843232402140 2 9 (-158549436262689) box26365_14_gram76 box26365_14_gram83
private theorem box26365_14_gram75_checked : box26365_14_gram75.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram75_run box26365_14_gram75_left_eq box26365_14_gram75_right_eq box26365_14_gram76_checked box26365_14_gram83_checked

private def box26365_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram74_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_14_gram90_run0 : Option (Grid 12) := box26365_14_gram90_run0Rows.map Grid.ofRows
private theorem box26365_14_gram90_run0_eq : (box26365_14_gram74_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_14_gram90_run0 := by decide +kernel

private theorem box26365_14_gram90_run : box26365_14_gram74_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_14_gram90_run0 :=
  box26365_14_gram90_run0_eq

private def box26365_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram90_run0 0 0 2 9 (-158549436262689) false).map Grid.toRows)
private def box26365_14_gram90_left : Option (Grid 12) := box26365_14_gram90_leftRows.map Grid.ofRows
private theorem box26365_14_gram90_left_eq : splitChild? row26365Orientation.signs box26365_14_gram90_run0 0 0 2 9 (-158549436262689) false = box26365_14_gram90_left := by decide +kernel

private def box26365_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram90_run0 0 0 2 9 (-158549436262689) true).map Grid.toRows)
private def box26365_14_gram90_right : Option (Grid 12) := box26365_14_gram90_rightRows.map Grid.ofRows
private theorem box26365_14_gram90_right_eq : splitChild? row26365Orientation.signs box26365_14_gram90_run0 0 0 2 9 (-158549436262689) true = box26365_14_gram90_right := by decide +kernel

private def box26365_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram90_left.bind (run row26365Orientation.signs 20 0xa195a962a261a951a2512140a186619421945293a8213290934091409130a297a165659396429042))).map Grid.toRows)
private def box26365_14_gram91_run0 : Option (Grid 12) := box26365_14_gram91_run0Rows.map Grid.ofRows
private theorem box26365_14_gram91_run0_eq : (box26365_14_gram90_left.bind (run row26365Orientation.signs 20 0xa195a962a261a951a2512140a186619421945293a8213290934091409130a297a165659396429042)) = box26365_14_gram91_run0 := by decide +kernel

private theorem box26365_14_gram91_run : box26365_14_gram90_left.bind (run row26365Orientation.signs 20 0xa195a962a261a951a2512140a186619421945293a8213290934091409130a297a165659396429042) = box26365_14_gram91_run0 :=
  box26365_14_gram91_run0_eq

def box26365_14_gram91 : Tree 12 := .close 20 0xa195a962a261a951a2512140a186619421945293a8213290934091409130a297a165659396429042
private theorem box26365_14_gram91_checked : box26365_14_gram91.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram91_run (by decide +kernel)

private def box26365_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram90_right.bind (run row26365Orientation.signs 32 0x31a4a35454a2a462a452a352a15252a1a361a261a251542153212140a186a1656194219465935293a8213290934063409140a165609490429130a2976394659390729642))).map Grid.toRows)
private def box26365_14_gram92_run0 : Option (Grid 12) := box26365_14_gram92_run0Rows.map Grid.ofRows
private theorem box26365_14_gram92_run0_eq : (box26365_14_gram90_right.bind (run row26365Orientation.signs 32 0x31a4a35454a2a462a452a352a15252a1a361a261a251542153212140a186a1656194219465935293a8213290934063409140a165609490429130a2976394659390729642)) = box26365_14_gram92_run0 := by decide +kernel

private def box26365_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram92_run0.bind (run row26365Orientation.signs 2 0x31a4a354))).map Grid.toRows)
private def box26365_14_gram92_run32 : Option (Grid 12) := box26365_14_gram92_run32Rows.map Grid.ofRows
private theorem box26365_14_gram92_run32_eq : (box26365_14_gram92_run0.bind (run row26365Orientation.signs 2 0x31a4a354)) = box26365_14_gram92_run32 := by decide +kernel

private theorem box26365_14_gram92_run : box26365_14_gram90_right.bind (run row26365Orientation.signs 34 0x31a4a35454a2a462a452a352a15252a1a361a261a251542153212140a186a1656194219465935293a8213290934063409140a165609490429130a2976394659390729642) = box26365_14_gram92_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0x31a4a35454a2a462a452a352a15252a1a361a261a251542153212140a186a1656194219465935293a8213290934063409140a165609490429130a2976394659390729642 box26365_14_gram92_run0_eq (box26365_14_gram92_run32_eq)

def box26365_14_gram92 : Tree 12 := .close 34 0x31a4a35454a2a462a452a352a15252a1a361a261a251542153212140a186a1656194219465935293a8213290934063409140a165609490429130a2976394659390729642
private theorem box26365_14_gram92_checked : box26365_14_gram92.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram92_run (by decide +kernel)

def box26365_14_gram90 : Tree 12 := .split 3 0x907270427492 2 9 (-158549436262689) box26365_14_gram91 box26365_14_gram92
private theorem box26365_14_gram90_checked : box26365_14_gram90.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram90_run box26365_14_gram90_left_eq box26365_14_gram90_right_eq box26365_14_gram91_checked box26365_14_gram92_checked

def box26365_14_gram74 : Tree 12 := .split 0 0x0 2 4 (-114139855271246) box26365_14_gram75 box26365_14_gram90
private theorem box26365_14_gram74_checked : box26365_14_gram74.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram74_run box26365_14_gram74_left_eq box26365_14_gram74_right_eq box26365_14_gram75_checked box26365_14_gram90_checked

private theorem box26365_14_gram93_run : box26365_14_gram73_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram73_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram73_right

private def box26365_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram73_right 0 0 2 4 (-114139855271246) false).map Grid.toRows)
private def box26365_14_gram93_left : Option (Grid 12) := box26365_14_gram93_leftRows.map Grid.ofRows
private theorem box26365_14_gram93_left_eq : splitChild? row26365Orientation.signs box26365_14_gram73_right 0 0 2 4 (-114139855271246) false = box26365_14_gram93_left := by decide +kernel

private def box26365_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram73_right 0 0 2 4 (-114139855271246) true).map Grid.toRows)
private def box26365_14_gram93_right : Option (Grid 12) := box26365_14_gram93_rightRows.map Grid.ofRows
private theorem box26365_14_gram93_right_eq : splitChild? row26365Orientation.signs box26365_14_gram73_right 0 0 2 4 (-114139855271246) true = box26365_14_gram93_right := by decide +kernel

private def box26365_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram93_left.bind (run row26365Orientation.signs 20 0xa821a297a1656593a261a061a186a9627042a8216340a297a1656394804374929642843232402140))).map Grid.toRows)
private def box26365_14_gram94_run0 : Option (Grid 12) := box26365_14_gram94_run0Rows.map Grid.ofRows
private theorem box26365_14_gram94_run0_eq : (box26365_14_gram93_left.bind (run row26365Orientation.signs 20 0xa821a297a1656593a261a061a186a9627042a8216340a297a1656394804374929642843232402140)) = box26365_14_gram94_run0 := by decide +kernel

private theorem box26365_14_gram94_run : box26365_14_gram93_left.bind (run row26365Orientation.signs 20 0xa821a297a1656593a261a061a186a9627042a8216340a297a1656394804374929642843232402140) = box26365_14_gram94_run0 :=
  box26365_14_gram94_run0_eq

private def box26365_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram94_run0 0 0 2 9 (-147264995044952) false).map Grid.toRows)
private def box26365_14_gram94_left : Option (Grid 12) := box26365_14_gram94_leftRows.map Grid.ofRows
private theorem box26365_14_gram94_left_eq : splitChild? row26365Orientation.signs box26365_14_gram94_run0 0 0 2 9 (-147264995044952) false = box26365_14_gram94_left := by decide +kernel

private def box26365_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram94_run0 0 0 2 9 (-147264995044952) true).map Grid.toRows)
private def box26365_14_gram94_right : Option (Grid 12) := box26365_14_gram94_rightRows.map Grid.ofRows
private theorem box26365_14_gram94_right_eq : splitChild? row26365Orientation.signs box26365_14_gram94_run0 0 0 2 9 (-147264995044952) true = box26365_14_gram94_right := by decide +kernel

private def box26365_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram94_left.bind (run row26365Orientation.signs 9 0x5293532191409130a297a386529363929072))).map Grid.toRows)
private def box26365_14_gram95_run0 : Option (Grid 12) := box26365_14_gram95_run0Rows.map Grid.ofRows
private theorem box26365_14_gram95_run0_eq : (box26365_14_gram94_left.bind (run row26365Orientation.signs 9 0x5293532191409130a297a386529363929072)) = box26365_14_gram95_run0 := by decide +kernel

private theorem box26365_14_gram95_run : box26365_14_gram94_left.bind (run row26365Orientation.signs 9 0x5293532191409130a297a386529363929072) = box26365_14_gram95_run0 :=
  box26365_14_gram95_run0_eq

private def box26365_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram95_run0 0 0 2 4 (-117888479404515) false).map Grid.toRows)
private def box26365_14_gram95_left : Option (Grid 12) := box26365_14_gram95_leftRows.map Grid.ofRows
private theorem box26365_14_gram95_left_eq : splitChild? row26365Orientation.signs box26365_14_gram95_run0 0 0 2 4 (-117888479404515) false = box26365_14_gram95_left := by decide +kernel

private def box26365_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram95_run0 0 0 2 4 (-117888479404515) true).map Grid.toRows)
private def box26365_14_gram95_right : Option (Grid 12) := box26365_14_gram95_rightRows.map Grid.ofRows
private theorem box26365_14_gram95_right_eq : splitChild? row26365Orientation.signs box26365_14_gram95_run0 0 0 2 4 (-117888479404515) true = box26365_14_gram95_right := by decide +kernel

private def box26365_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram95_left.bind (run row26365Orientation.signs 32 0xa186a19561948143a962a25184609140a297a186619421945293a953609290429041a38691a56392a962a2515321a297a18661945293a9539642a821a321532132402140))).map Grid.toRows)
private def box26365_14_gram96_run0 : Option (Grid 12) := box26365_14_gram96_run0Rows.map Grid.ofRows
private theorem box26365_14_gram96_run0_eq : (box26365_14_gram95_left.bind (run row26365Orientation.signs 32 0xa186a19561948143a962a25184609140a297a186619421945293a953609290429041a38691a56392a962a2515321a297a18661945293a9539642a821a321532132402140)) = box26365_14_gram96_run0 := by decide +kernel

private def box26365_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram96_run0.bind (run row26365Orientation.signs 2 0xa186a195))).map Grid.toRows)
private def box26365_14_gram96_run32 : Option (Grid 12) := box26365_14_gram96_run32Rows.map Grid.ofRows
private theorem box26365_14_gram96_run32_eq : (box26365_14_gram96_run0.bind (run row26365Orientation.signs 2 0xa186a195)) = box26365_14_gram96_run32 := by decide +kernel

private theorem box26365_14_gram96_run : box26365_14_gram95_left.bind (run row26365Orientation.signs 34 0xa186a19561948143a962a25184609140a297a186619421945293a953609290429041a38691a56392a962a2515321a297a18661945293a9539642a821a321532132402140) = box26365_14_gram96_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0xa186a19561948143a962a25184609140a297a186619421945293a953609290429041a38691a56392a962a2515321a297a18661945293a9539642a821a321532132402140 box26365_14_gram96_run0_eq (box26365_14_gram96_run32_eq)

def box26365_14_gram96 : Tree 12 := .close 34 0xa186a19561948143a962a25184609140a297a186619421945293a953609290429041a38691a56392a962a2515321a297a18661945293a9539642a821a321532132402140
private theorem box26365_14_gram96_checked : box26365_14_gram96.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram96_run (by decide +kernel)

private def box26365_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram95_right.bind (run row26365Orientation.signs 3 0xa38663949642))).map Grid.toRows)
private def box26365_14_gram97_run0 : Option (Grid 12) := box26365_14_gram97_run0Rows.map Grid.ofRows
private theorem box26365_14_gram97_run0_eq : (box26365_14_gram95_right.bind (run row26365Orientation.signs 3 0xa38663949642)) = box26365_14_gram97_run0 := by decide +kernel

private theorem box26365_14_gram97_run : box26365_14_gram95_right.bind (run row26365Orientation.signs 3 0xa38663949642) = box26365_14_gram97_run0 :=
  box26365_14_gram97_run0_eq

private def box26365_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram97_run0 0 0 2 9 (-150086105349386) false).map Grid.toRows)
private def box26365_14_gram97_left : Option (Grid 12) := box26365_14_gram97_leftRows.map Grid.ofRows
private theorem box26365_14_gram97_left_eq : splitChild? row26365Orientation.signs box26365_14_gram97_run0 0 0 2 9 (-150086105349386) false = box26365_14_gram97_left := by decide +kernel

private def box26365_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram97_run0 0 0 2 9 (-150086105349386) true).map Grid.toRows)
private def box26365_14_gram97_right : Option (Grid 12) := box26365_14_gram97_rightRows.map Grid.ofRows
private theorem box26365_14_gram97_right_eq : splitChild? row26365Orientation.signs box26365_14_gram97_run0 0 0 2 9 (-150086105349386) true = box26365_14_gram97_right := by decide +kernel

private def box26365_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram97_left.bind (run row26365Orientation.signs 27 0x724070929042904191a5a962a251a1866174529353217140a297719493645293a95363927142704291407692749290729642a821a321))).map Grid.toRows)
private def box26365_14_gram98_run0 : Option (Grid 12) := box26365_14_gram98_run0Rows.map Grid.ofRows
private theorem box26365_14_gram98_run0_eq : (box26365_14_gram97_left.bind (run row26365Orientation.signs 27 0x724070929042904191a5a962a251a1866174529353217140a297719493645293a95363927142704291407692749290729642a821a321)) = box26365_14_gram98_run0 := by decide +kernel

private theorem box26365_14_gram98_run : box26365_14_gram97_left.bind (run row26365Orientation.signs 27 0x724070929042904191a5a962a251a1866174529353217140a297719493645293a95363927142704291407692749290729642a821a321) = box26365_14_gram98_run0 :=
  box26365_14_gram98_run0_eq

def box26365_14_gram98 : Tree 12 := .close 27 0x724070929042904191a5a962a251a1866174529353217140a297719493645293a95363927142704291407692749290729642a821a321
private theorem box26365_14_gram98_checked : box26365_14_gram98.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram97_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram98_run (by decide +kernel)

private def box26365_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram97_right.bind (run row26365Orientation.signs 32 0xb382b372b2713290b18093407340924071402140b1308130742082b7b387b087b0a680a6a086a076b1a5a1952194b074a04370926092b472a9629042b5328761a2519041a321532191407140a297b2877196a18691a5619421945293a9537092a962a25190415321a297a18691a56194936473645293a9536392a9628761a251a32153219140a297a386a18671946194876493645293a953b69276927492639290729642a821a321))).map Grid.toRows)
private def box26365_14_gram99_run0 : Option (Grid 12) := box26365_14_gram99_run0Rows.map Grid.ofRows
private theorem box26365_14_gram99_run0_eq : (box26365_14_gram97_right.bind (run row26365Orientation.signs 32 0xb382b372b2713290b18093407340924071402140b1308130742082b7b387b087b0a680a6a086a076b1a5a1952194b074a04370926092b472a9629042b5328761a2519041a321532191407140a297b2877196a18691a5619421945293a9537092a962a25190415321a297a18691a56194936473645293a9536392a9628761a251a32153219140a297a386a18671946194876493645293a953b69276927492639290729642a821a321)) = box26365_14_gram99_run0 := by decide +kernel

private def box26365_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram99_run0.bind (run row26365Orientation.signs 32 0xb382b372b2713290b18093407340924071402140b1308130742082b7b387b087b0a680a6a086a076b1a5a1952194b074a04370926092b472a9629042b5328761a2519041a321532191407140a297b2877196a18691a5619421945293a9537092a962a25190415321))).map Grid.toRows)
private def box26365_14_gram99_run32 : Option (Grid 12) := box26365_14_gram99_run32Rows.map Grid.ofRows
private theorem box26365_14_gram99_run32_eq : (box26365_14_gram99_run0.bind (run row26365Orientation.signs 32 0xb382b372b2713290b18093407340924071402140b1308130742082b7b387b087b0a680a6a086a076b1a5a1952194b074a04370926092b472a9629042b5328761a2519041a321532191407140a297b2877196a18691a5619421945293a9537092a962a25190415321)) = box26365_14_gram99_run32 := by decide +kernel

private def box26365_14_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram99_run32.bind (run row26365Orientation.signs 20 0xb382b372b2713290b18093407340924071402140b1308130742082b7b387b087b0a680a6a086a076))).map Grid.toRows)
private def box26365_14_gram99_run64 : Option (Grid 12) := box26365_14_gram99_run64Rows.map Grid.ofRows
private theorem box26365_14_gram99_run64_eq : (box26365_14_gram99_run32.bind (run row26365Orientation.signs 20 0xb382b372b2713290b18093407340924071402140b1308130742082b7b387b087b0a680a6a086a076)) = box26365_14_gram99_run64 := by decide +kernel

private theorem box26365_14_gram99_run : box26365_14_gram97_right.bind (run row26365Orientation.signs 84 0xb382b372b2713290b18093407340924071402140b1308130742082b7b387b087b0a680a6a086a076b1a5a1952194b074a04370926092b472a9629042b5328761a2519041a321532191407140a297b2877196a18691a5619421945293a9537092a962a25190415321a297a18691a56194936473645293a9536392a9628761a251a32153219140a297a386a18671946194876493645293a953b69276927492639290729642a821a321) = box26365_14_gram99_run64 :=
  run_from_eq row26365Orientation.signs 32 52 0xb382b372b2713290b18093407340924071402140b1308130742082b7b387b087b0a680a6a086a076b1a5a1952194b074a04370926092b472a9629042b5328761a2519041a321532191407140a297b2877196a18691a5619421945293a9537092a962a25190415321a297a18691a56194936473645293a9536392a9628761a251a32153219140a297a386a18671946194876493645293a953b69276927492639290729642a821a321 box26365_14_gram99_run0_eq (run_from_eq row26365Orientation.signs 32 20 0xb382b372b2713290b18093407340924071402140b1308130742082b7b387b087b0a680a6a086a076b1a5a1952194b074a04370926092b472a9629042b5328761a2519041a321532191407140a297b2877196a18691a5619421945293a9537092a962a25190415321 box26365_14_gram99_run32_eq (box26365_14_gram99_run64_eq))

def box26365_14_gram99 : Tree 12 := .close 84 0xb382b372b2713290b18093407340924071402140b1308130742082b7b387b087b0a680a6a086a076b1a5a1952194b074a04370926092b472a9629042b5328761a2519041a321532191407140a297b2877196a18691a5619421945293a9537092a962a25190415321a297a18691a56194936473645293a9536392a9628761a251a32153219140a297a386a18671946194876493645293a953b69276927492639290729642a821a321
private theorem box26365_14_gram99_checked : box26365_14_gram99.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram99_run (by decide +kernel)

def box26365_14_gram97 : Tree 12 := .split 3 0xa38663949642 2 9 (-150086105349386) box26365_14_gram98 box26365_14_gram99
private theorem box26365_14_gram97_checked : box26365_14_gram97.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram95_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram97_run box26365_14_gram97_left_eq box26365_14_gram97_right_eq box26365_14_gram98_checked box26365_14_gram99_checked

def box26365_14_gram95 : Tree 12 := .split 9 0x5293532191409130a297a386529363929072 2 4 (-117888479404515) box26365_14_gram96 box26365_14_gram97
private theorem box26365_14_gram95_checked : box26365_14_gram95.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram95_run box26365_14_gram95_left_eq box26365_14_gram95_right_eq box26365_14_gram96_checked box26365_14_gram97_checked

private def box26365_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram94_right.bind (run row26365Orientation.signs 28 0x52935321a2975293a953a3215321a18661945293a82153219140a2975293a9539041a3215321a386a1656394659352936392907296429132))).map Grid.toRows)
private def box26365_14_gram100_run0 : Option (Grid 12) := box26365_14_gram100_run0Rows.map Grid.ofRows
private theorem box26365_14_gram100_run0_eq : (box26365_14_gram94_right.bind (run row26365Orientation.signs 28 0x52935321a2975293a953a3215321a18661945293a82153219140a2975293a9539041a3215321a386a1656394659352936392907296429132)) = box26365_14_gram100_run0 := by decide +kernel

private theorem box26365_14_gram100_run : box26365_14_gram94_right.bind (run row26365Orientation.signs 28 0x52935321a2975293a953a3215321a18661945293a82153219140a2975293a9539041a3215321a386a1656394659352936392907296429132) = box26365_14_gram100_run0 :=
  box26365_14_gram100_run0_eq

private def box26365_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram100_run0 0 0 2 4 (-117888479404515) false).map Grid.toRows)
private def box26365_14_gram100_left : Option (Grid 12) := box26365_14_gram100_leftRows.map Grid.ofRows
private theorem box26365_14_gram100_left_eq : splitChild? row26365Orientation.signs box26365_14_gram100_run0 0 0 2 4 (-117888479404515) false = box26365_14_gram100_left := by decide +kernel

private def box26365_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram100_run0 0 0 2 4 (-117888479404515) true).map Grid.toRows)
private def box26365_14_gram100_right : Option (Grid 12) := box26365_14_gram100_rightRows.map Grid.ofRows
private theorem box26365_14_gram100_right_eq : splitChild? row26365Orientation.signs box26365_14_gram100_run0 0 0 2 4 (-117888479404515) true = box26365_14_gram100_right := by decide +kernel

private def box26365_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram100_left.bind (run row26365Orientation.signs 26 0x8064804360428431846081a6a19561946092a9629042a2519041a297a18691a561945293a953a9629642a251a321532132402140))).map Grid.toRows)
private def box26365_14_gram101_run0 : Option (Grid 12) := box26365_14_gram101_run0Rows.map Grid.ofRows
private theorem box26365_14_gram101_run0_eq : (box26365_14_gram100_left.bind (run row26365Orientation.signs 26 0x8064804360428431846081a6a19561946092a9629042a2519041a297a18691a561945293a953a9629642a251a321532132402140)) = box26365_14_gram101_run0 := by decide +kernel

private theorem box26365_14_gram101_run : box26365_14_gram100_left.bind (run row26365Orientation.signs 26 0x8064804360428431846081a6a19561946092a9629042a2519041a297a18691a561945293a953a9629642a251a321532132402140) = box26365_14_gram101_run0 :=
  box26365_14_gram101_run0_eq

def box26365_14_gram101 : Tree 12 := .close 26 0x8064804360428431846081a6a19561946092a9629042a2519041a297a18691a561945293a953a9629642a251a321532132402140
private theorem box26365_14_gram101_checked : box26365_14_gram101.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram100_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram101_run (by decide +kernel)

private def box26365_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram100_right.bind (run row26365Orientation.signs 32 0x61a56194659353219340634091402140a1866194219460929042904191a5a962a251a1866194219491a5a962a251a2975293a953a962a251a3215321a386a18663946194219463929642))).map Grid.toRows)
private def box26365_14_gram102_run0 : Option (Grid 12) := box26365_14_gram102_run0Rows.map Grid.ofRows
private theorem box26365_14_gram102_run0_eq : (box26365_14_gram100_right.bind (run row26365Orientation.signs 32 0x61a56194659353219340634091402140a1866194219460929042904191a5a962a251a1866194219491a5a962a251a2975293a953a962a251a3215321a386a18663946194219463929642)) = box26365_14_gram102_run0 := by decide +kernel

private def box26365_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram102_run0.bind (run row26365Orientation.signs 5 0x61a56194659353219340))).map Grid.toRows)
private def box26365_14_gram102_run32 : Option (Grid 12) := box26365_14_gram102_run32Rows.map Grid.ofRows
private theorem box26365_14_gram102_run32_eq : (box26365_14_gram102_run0.bind (run row26365Orientation.signs 5 0x61a56194659353219340)) = box26365_14_gram102_run32 := by decide +kernel

private theorem box26365_14_gram102_run : box26365_14_gram100_right.bind (run row26365Orientation.signs 37 0x61a56194659353219340634091402140a1866194219460929042904191a5a962a251a1866194219491a5a962a251a2975293a953a962a251a3215321a386a18663946194219463929642) = box26365_14_gram102_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0x61a56194659353219340634091402140a1866194219460929042904191a5a962a251a1866194219491a5a962a251a2975293a953a962a251a3215321a386a18663946194219463929642 box26365_14_gram102_run0_eq (box26365_14_gram102_run32_eq)

def box26365_14_gram102 : Tree 12 := .close 37 0x61a56194659353219340634091402140a1866194219460929042904191a5a962a251a1866194219491a5a962a251a2975293a953a962a251a3215321a386a18663946194219463929642
private theorem box26365_14_gram102_checked : box26365_14_gram102.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram100_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram102_run (by decide +kernel)

def box26365_14_gram100 : Tree 12 := .split 28 0x52935321a2975293a953a3215321a18661945293a82153219140a2975293a9539041a3215321a386a1656394659352936392907296429132 2 4 (-117888479404515) box26365_14_gram101 box26365_14_gram102
private theorem box26365_14_gram100_checked : box26365_14_gram100.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram100_run box26365_14_gram100_left_eq box26365_14_gram100_right_eq box26365_14_gram101_checked box26365_14_gram102_checked

def box26365_14_gram94 : Tree 12 := .split 20 0xa821a297a1656593a261a061a186a9627042a8216340a297a1656394804374929642843232402140 2 9 (-147264995044952) box26365_14_gram95 box26365_14_gram100
private theorem box26365_14_gram94_checked : box26365_14_gram94.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram94_run box26365_14_gram94_left_eq box26365_14_gram94_right_eq box26365_14_gram95_checked box26365_14_gram100_checked

private def box26365_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram93_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_14_gram103_run0 : Option (Grid 12) := box26365_14_gram103_run0Rows.map Grid.ofRows
private theorem box26365_14_gram103_run0_eq : (box26365_14_gram93_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_14_gram103_run0 := by decide +kernel

private theorem box26365_14_gram103_run : box26365_14_gram93_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_14_gram103_run0 :=
  box26365_14_gram103_run0_eq

private def box26365_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram103_run0 0 0 2 9 (-147264995044952) false).map Grid.toRows)
private def box26365_14_gram103_left : Option (Grid 12) := box26365_14_gram103_leftRows.map Grid.ofRows
private theorem box26365_14_gram103_left_eq : splitChild? row26365Orientation.signs box26365_14_gram103_run0 0 0 2 9 (-147264995044952) false = box26365_14_gram103_left := by decide +kernel

private def box26365_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram103_run0 0 0 2 9 (-147264995044952) true).map Grid.toRows)
private def box26365_14_gram103_right : Option (Grid 12) := box26365_14_gram103_rightRows.map Grid.ofRows
private theorem box26365_14_gram103_right_eq : splitChild? row26365Orientation.signs box26365_14_gram103_run0 0 0 2 9 (-147264995044952) true = box26365_14_gram103_right := by decide +kernel

private def box26365_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram103_left.bind (run row26365Orientation.signs 21 0x61a565935391934063409140a186619460949042a82191409130a16565939072a2976394709290729642))).map Grid.toRows)
private def box26365_14_gram104_run0 : Option (Grid 12) := box26365_14_gram104_run0Rows.map Grid.ofRows
private theorem box26365_14_gram104_run0_eq : (box26365_14_gram103_left.bind (run row26365Orientation.signs 21 0x61a565935391934063409140a186619460949042a82191409130a16565939072a2976394709290729642)) = box26365_14_gram104_run0 := by decide +kernel

private theorem box26365_14_gram104_run : box26365_14_gram103_left.bind (run row26365Orientation.signs 21 0x61a565935391934063409140a186619460949042a82191409130a16565939072a2976394709290729642) = box26365_14_gram104_run0 :=
  box26365_14_gram104_run0_eq

def box26365_14_gram104 : Tree 12 := .close 21 0x61a565935391934063409140a186619460949042a82191409130a16565939072a2976394709290729642
private theorem box26365_14_gram104_checked : box26365_14_gram104.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram103_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram104_run (by decide +kernel)

private def box26365_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram103_right.bind (run row26365Orientation.signs 9 0x91409072a8429130a29770929072a9629642))).map Grid.toRows)
private def box26365_14_gram105_run0 : Option (Grid 12) := box26365_14_gram105_run0Rows.map Grid.ofRows
private theorem box26365_14_gram105_run0_eq : (box26365_14_gram103_right.bind (run row26365Orientation.signs 9 0x91409072a8429130a29770929072a9629642)) = box26365_14_gram105_run0 := by decide +kernel

private theorem box26365_14_gram105_run : box26365_14_gram103_right.bind (run row26365Orientation.signs 9 0x91409072a8429130a29770929072a9629642) = box26365_14_gram105_run0 :=
  box26365_14_gram105_run0_eq

private def box26365_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram105_run0 0 0 2 4 (-110391231137977) false).map Grid.toRows)
private def box26365_14_gram105_left : Option (Grid 12) := box26365_14_gram105_leftRows.map Grid.ofRows
private theorem box26365_14_gram105_left_eq : splitChild? row26365Orientation.signs box26365_14_gram105_run0 0 0 2 4 (-110391231137977) false = box26365_14_gram105_left := by decide +kernel

private def box26365_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram105_run0 0 0 2 4 (-110391231137977) true).map Grid.toRows)
private def box26365_14_gram105_right : Option (Grid 12) := box26365_14_gram105_rightRows.map Grid.ofRows
private theorem box26365_14_gram105_right_eq : splitChild? row26365Orientation.signs box26365_14_gram105_run0 0 0 2 4 (-110391231137977) true = box26365_14_gram105_right := by decide +kernel

private def box26365_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram105_left.bind (run row26365Orientation.signs 28 0xa165a174a7546593a7427542549153915291a251216093406340914071406140a18663947194619421946094529374927092964290423240))).map Grid.toRows)
private def box26365_14_gram106_run0 : Option (Grid 12) := box26365_14_gram106_run0Rows.map Grid.ofRows
private theorem box26365_14_gram106_run0_eq : (box26365_14_gram105_left.bind (run row26365Orientation.signs 28 0xa165a174a7546593a7427542549153915291a251216093406340914071406140a18663947194619421946094529374927092964290423240)) = box26365_14_gram106_run0 := by decide +kernel

private theorem box26365_14_gram106_run : box26365_14_gram105_left.bind (run row26365Orientation.signs 28 0xa165a174a7546593a7427542549153915291a251216093406340914071406140a18663947194619421946094529374927092964290423240) = box26365_14_gram106_run0 :=
  box26365_14_gram106_run0_eq

def box26365_14_gram106 : Tree 12 := .close 28 0xa165a174a7546593a7427542549153915291a251216093406340914071406140a18663947194619421946094529374927092964290423240
private theorem box26365_14_gram106_checked : box26365_14_gram106.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram106_run (by decide +kernel)

private def box26365_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram105_right.bind (run row26365Orientation.signs 2 0x94209042))).map Grid.toRows)
private def box26365_14_gram107_run0 : Option (Grid 12) := box26365_14_gram107_run0Rows.map Grid.ofRows
private theorem box26365_14_gram107_run0_eq : (box26365_14_gram105_right.bind (run row26365Orientation.signs 2 0x94209042)) = box26365_14_gram107_run0 := by decide +kernel

private theorem box26365_14_gram107_run : box26365_14_gram105_right.bind (run row26365Orientation.signs 2 0x94209042) = box26365_14_gram107_run0 :=
  box26365_14_gram107_run0_eq

def box26365_14_gram107 : Tree 12 := .close 2 0x94209042
private theorem box26365_14_gram107_checked : box26365_14_gram107.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram107_run (by decide +kernel)

def box26365_14_gram105 : Tree 12 := .split 9 0x91409072a8429130a29770929072a9629642 2 4 (-110391231137977) box26365_14_gram106 box26365_14_gram107
private theorem box26365_14_gram105_checked : box26365_14_gram105.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram105_run box26365_14_gram105_left_eq box26365_14_gram105_right_eq box26365_14_gram106_checked box26365_14_gram107_checked

def box26365_14_gram103 : Tree 12 := .split 2 0x70427492 2 9 (-147264995044952) box26365_14_gram104 box26365_14_gram105
private theorem box26365_14_gram103_checked : box26365_14_gram103.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram103_run box26365_14_gram103_left_eq box26365_14_gram103_right_eq box26365_14_gram104_checked box26365_14_gram105_checked

def box26365_14_gram93 : Tree 12 := .split 0 0x0 2 4 (-114139855271246) box26365_14_gram94 box26365_14_gram103
private theorem box26365_14_gram93_checked : box26365_14_gram93.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram93_run box26365_14_gram93_left_eq box26365_14_gram93_right_eq box26365_14_gram94_checked box26365_14_gram103_checked

def box26365_14_gram73 : Tree 12 := .split 0 0x0 2 9 (-152907215653820) box26365_14_gram74 box26365_14_gram93
theorem box26365_14_gram73_checked : box26365_14_gram73.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram73_run box26365_14_gram73_left_eq box26365_14_gram73_right_eq box26365_14_gram74_checked box26365_14_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
