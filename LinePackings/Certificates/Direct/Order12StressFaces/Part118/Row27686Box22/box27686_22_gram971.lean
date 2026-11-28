module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram959_right.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27686_22_gram971_run0 : Option (Grid 12) := box27686_22_gram971_run0Rows.map Grid.ofRows
private theorem box27686_22_gram971_run0_eq : (box27686_22_gram959_right.bind (run row27686Orientation.signs 1 0x2130)) = box27686_22_gram971_run0 := by decide +kernel

private theorem box27686_22_gram971_run : box27686_22_gram959_right.bind (run row27686Orientation.signs 1 0x2130) = box27686_22_gram971_run0 :=
  box27686_22_gram971_run0_eq

private def box27686_22_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram971_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram971_left : Option (Grid 12) := box27686_22_gram971_leftRows.map Grid.ofRows
private theorem box27686_22_gram971_left_eq : splitChild? row27686Orientation.signs box27686_22_gram971_run0 0 0 3 7 (53975386756422) false = box27686_22_gram971_left := by decide +kernel

private def box27686_22_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram971_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram971_right : Option (Grid 12) := box27686_22_gram971_rightRows.map Grid.ofRows
private theorem box27686_22_gram971_right_eq : splitChild? row27686Orientation.signs box27686_22_gram971_run0 0 0 3 7 (53975386756422) true = box27686_22_gram971_right := by decide +kernel

private def box27686_22_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram971_left.bind (run row27686Orientation.signs 22 0x2130321021732130321021732130321021732130321021732130321021306320321087a321736072a3717031))).map Grid.toRows)
private def box27686_22_gram972_run0 : Option (Grid 12) := box27686_22_gram972_run0Rows.map Grid.ofRows
private theorem box27686_22_gram972_run0_eq : (box27686_22_gram971_left.bind (run row27686Orientation.signs 22 0x2130321021732130321021732130321021732130321021732130321021306320321087a321736072a3717031)) = box27686_22_gram972_run0 := by decide +kernel

private theorem box27686_22_gram972_run : box27686_22_gram971_left.bind (run row27686Orientation.signs 22 0x2130321021732130321021732130321021732130321021732130321021306320321087a321736072a3717031) = box27686_22_gram972_run0 :=
  box27686_22_gram972_run0_eq

private def box27686_22_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram972_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram972_left : Option (Grid 12) := box27686_22_gram972_leftRows.map Grid.ofRows
private theorem box27686_22_gram972_left_eq : splitChild? row27686Orientation.signs box27686_22_gram972_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram972_left := by decide +kernel

private def box27686_22_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram972_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram972_right : Option (Grid 12) := box27686_22_gram972_rightRows.map Grid.ofRows
private theorem box27686_22_gram972_right_eq : splitChild? row27686Orientation.signs box27686_22_gram972_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram972_right := by decide +kernel

private def box27686_22_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram972_left.bind (run row27686Orientation.signs 32 0x84938473817387a1817387a198408173807387a18473817387a1817387a1817387a1817387a1817387a1914084938173a653635287a1403152738173914387a15371437143a7817387a175a1a47170313210))).map Grid.toRows)
private def box27686_22_gram973_run0 : Option (Grid 12) := box27686_22_gram973_run0Rows.map Grid.ofRows
private theorem box27686_22_gram973_run0_eq : (box27686_22_gram972_left.bind (run row27686Orientation.signs 32 0x84938473817387a1817387a198408173807387a18473817387a1817387a1817387a1817387a1817387a1914084938173a653635287a1403152738173914387a15371437143a7817387a175a1a47170313210)) = box27686_22_gram973_run0 := by decide +kernel

private def box27686_22_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram973_run0.bind (run row27686Orientation.signs 9 0x84938473817387a1817387a1984081738073))).map Grid.toRows)
private def box27686_22_gram973_run32 : Option (Grid 12) := box27686_22_gram973_run32Rows.map Grid.ofRows
private theorem box27686_22_gram973_run32_eq : (box27686_22_gram973_run0.bind (run row27686Orientation.signs 9 0x84938473817387a1817387a1984081738073)) = box27686_22_gram973_run32 := by decide +kernel

private theorem box27686_22_gram973_run : box27686_22_gram972_left.bind (run row27686Orientation.signs 41 0x84938473817387a1817387a198408173807387a18473817387a1817387a1817387a1817387a1817387a1914084938173a653635287a1403152738173914387a15371437143a7817387a175a1a47170313210) = box27686_22_gram973_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x84938473817387a1817387a198408173807387a18473817387a1817387a1817387a1817387a1817387a1914084938173a653635287a1403152738173914387a15371437143a7817387a175a1a47170313210 box27686_22_gram973_run0_eq (box27686_22_gram973_run32_eq)

private def box27686_22_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram973_run32 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram973_left : Option (Grid 12) := box27686_22_gram973_leftRows.map Grid.ofRows
private theorem box27686_22_gram973_left_eq : splitChild? row27686Orientation.signs box27686_22_gram973_run32 0 0 1 10 (105357406632722) false = box27686_22_gram973_left := by decide +kernel

private def box27686_22_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram973_run32 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram973_right : Option (Grid 12) := box27686_22_gram973_rightRows.map Grid.ofRows
private theorem box27686_22_gram973_right_eq : splitChild? row27686Orientation.signs box27686_22_gram973_run32 0 0 1 10 (105357406632722) true = box27686_22_gram973_right := by decide +kernel

private def box27686_22_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram973_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621984096b861a591748493978382738173a653635287a1847153718621984061a58273527381738073765387a175a184a1a471a371))).map Grid.toRows)
private def box27686_22_gram974_run0 : Option (Grid 12) := box27686_22_gram974_run0Rows.map Grid.ofRows
private theorem box27686_22_gram974_run0_eq : (box27686_22_gram973_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621984096b861a591748493978382738173a653635287a1847153718621984061a58273527381738073765387a175a184a1a471a371)) = box27686_22_gram974_run0 := by decide +kernel

private def box27686_22_gram974_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram974_run0.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_22_gram974_run32 : Option (Grid 12) := box27686_22_gram974_run32Rows.map Grid.ofRows
private theorem box27686_22_gram974_run32_eq : (box27686_22_gram974_run0.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_22_gram974_run32 := by decide +kernel

private theorem box27686_22_gram974_run : box27686_22_gram973_left.bind (run row27686Orientation.signs 34 0x63b996b8b39898b69671973186217621984096b861a591748493978382738173a653635287a1847153718621984061a58273527381738073765387a175a184a1a471a371) = box27686_22_gram974_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b69671973186217621984096b861a591748493978382738173a653635287a1847153718621984061a58273527381738073765387a175a184a1a471a371 box27686_22_gram974_run0_eq (box27686_22_gram974_run32_eq)

def box27686_22_gram974 : Tree 12 := .close 34 0x63b996b8b39898b69671973186217621984096b861a591748493978382738173a653635287a1847153718621984061a58273527381738073765387a175a184a1a471a371
private theorem box27686_22_gram974_checked : box27686_22_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram973_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram974_run (by decide +kernel)

private def box27686_22_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram973_right.bind (run row27686Orientation.signs 32 0x8653638263728562768185718261862186b996b898b661758273817387a1967186217621984096b861a584939783827352738173807397537653954387a18471547153719541a6218621984061a58493a273827381738073a65387a175a184a154a1a471a3719840))).map Grid.toRows)
private def box27686_22_gram975_run0 : Option (Grid 12) := box27686_22_gram975_run0Rows.map Grid.ofRows
private theorem box27686_22_gram975_run0_eq : (box27686_22_gram973_right.bind (run row27686Orientation.signs 32 0x8653638263728562768185718261862186b996b898b661758273817387a1967186217621984096b861a584939783827352738173807397537653954387a18471547153719541a6218621984061a58493a273827381738073a65387a175a184a154a1a471a3719840)) = box27686_22_gram975_run0 := by decide +kernel

private def box27686_22_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram975_run0.bind (run row27686Orientation.signs 20 0x8653638263728562768185718261862186b996b898b661758273817387a1967186217621984096b8))).map Grid.toRows)
private def box27686_22_gram975_run32 : Option (Grid 12) := box27686_22_gram975_run32Rows.map Grid.ofRows
private theorem box27686_22_gram975_run32_eq : (box27686_22_gram975_run0.bind (run row27686Orientation.signs 20 0x8653638263728562768185718261862186b996b898b661758273817387a1967186217621984096b8)) = box27686_22_gram975_run32 := by decide +kernel

private theorem box27686_22_gram975_run : box27686_22_gram973_right.bind (run row27686Orientation.signs 52 0x8653638263728562768185718261862186b996b898b661758273817387a1967186217621984096b861a584939783827352738173807397537653954387a18471547153719541a6218621984061a58493a273827381738073a65387a175a184a154a1a471a3719840) = box27686_22_gram975_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8653638263728562768185718261862186b996b898b661758273817387a1967186217621984096b861a584939783827352738173807397537653954387a18471547153719541a6218621984061a58493a273827381738073a65387a175a184a154a1a471a3719840 box27686_22_gram975_run0_eq (box27686_22_gram975_run32_eq)

def box27686_22_gram975 : Tree 12 := .close 52 0x8653638263728562768185718261862186b996b898b661758273817387a1967186217621984096b861a584939783827352738173807397537653954387a18471547153719541a6218621984061a58493a273827381738073a65387a175a184a154a1a471a3719840
private theorem box27686_22_gram975_checked : box27686_22_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram973_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram975_run (by decide +kernel)

def box27686_22_gram973 : Tree 12 := .split 41 0x84938473817387a1817387a198408173807387a18473817387a1817387a1817387a1817387a1817387a1914084938173a653635287a1403152738173914387a15371437143a7817387a175a1a47170313210 1 10 (105357406632722) box27686_22_gram974 box27686_22_gram975
private theorem box27686_22_gram973_checked : box27686_22_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram972_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram973_run box27686_22_gram973_left_eq box27686_22_gram973_right_eq box27686_22_gram974_checked box27686_22_gram975_checked

private def box27686_22_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram972_right.bind (run row27686Orientation.signs 26 0x6175817387a17621213032106175817387a176216152a2735273817321737653703287a15371213032108173217387a175a1a371))).map Grid.toRows)
private def box27686_22_gram976_run0 : Option (Grid 12) := box27686_22_gram976_run0Rows.map Grid.ofRows
private theorem box27686_22_gram976_run0_eq : (box27686_22_gram972_right.bind (run row27686Orientation.signs 26 0x6175817387a17621213032106175817387a176216152a2735273817321737653703287a15371213032108173217387a175a1a371)) = box27686_22_gram976_run0 := by decide +kernel

private theorem box27686_22_gram976_run : box27686_22_gram972_right.bind (run row27686Orientation.signs 26 0x6175817387a17621213032106175817387a176216152a2735273817321737653703287a15371213032108173217387a175a1a371) = box27686_22_gram976_run0 :=
  box27686_22_gram976_run0_eq

private def box27686_22_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram976_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram976_left : Option (Grid 12) := box27686_22_gram976_leftRows.map Grid.ofRows
private theorem box27686_22_gram976_left_eq : splitChild? row27686Orientation.signs box27686_22_gram976_run0 0 0 1 10 (105357406632722) false = box27686_22_gram976_left := by decide +kernel

private def box27686_22_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram976_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram976_right : Option (Grid 12) := box27686_22_gram976_rightRows.map Grid.ofRows
private theorem box27686_22_gram976_right_eq : splitChild? row27686Orientation.signs box27686_22_gram976_run0 0 0 1 10 (105357406632722) true = box27686_22_gram976_right := by decide +kernel

private def box27686_22_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram976_left.bind (run row27686Orientation.signs 22 0x536263b8b3a6ba86a681867163715371a62163a8a68561758573a2735273817387a185a175a18671a371a621))).map Grid.toRows)
private def box27686_22_gram977_run0 : Option (Grid 12) := box27686_22_gram977_run0Rows.map Grid.ofRows
private theorem box27686_22_gram977_run0_eq : (box27686_22_gram976_left.bind (run row27686Orientation.signs 22 0x536263b8b3a6ba86a681867163715371a62163a8a68561758573a2735273817387a185a175a18671a371a621)) = box27686_22_gram977_run0 := by decide +kernel

private theorem box27686_22_gram977_run : box27686_22_gram976_left.bind (run row27686Orientation.signs 22 0x536263b8b3a6ba86a681867163715371a62163a8a68561758573a2735273817387a185a175a18671a371a621) = box27686_22_gram977_run0 :=
  box27686_22_gram977_run0_eq

def box27686_22_gram977 : Tree 12 := .close 22 0x536263b8b3a6ba86a681867163715371a62163a8a68561758573a2735273817387a185a175a18671a371a621
private theorem box27686_22_gram977_checked : box27686_22_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram976_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram977_run (by decide +kernel)

private def box27686_22_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram976_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86b375b781a68186716371a62176219840964096b8b58664a561a5b18385738173807387a184a1a6818671647185414031a6216021984084a743a76175a2738173807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram978_run0 : Option (Grid 12) := box27686_22_gram978_run0Rows.map Grid.ofRows
private theorem box27686_22_gram978_run0_eq : (box27686_22_gram976_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86b375b781a68186716371a62176219840964096b8b58664a561a5b18385738173807387a184a1a6818671647185414031a6216021984084a743a76175a2738173807387a175a154a1a471a371)) = box27686_22_gram978_run0 := by decide +kernel

private def box27686_22_gram978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram978_run0.bind (run row27686Orientation.signs 11 0x63b996b898b6b3a6ba86b375b781a68186716371a621))).map Grid.toRows)
private def box27686_22_gram978_run32 : Option (Grid 12) := box27686_22_gram978_run32Rows.map Grid.ofRows
private theorem box27686_22_gram978_run32_eq : (box27686_22_gram978_run0.bind (run row27686Orientation.signs 11 0x63b996b898b6b3a6ba86b375b781a68186716371a621)) = box27686_22_gram978_run32 := by decide +kernel

private theorem box27686_22_gram978_run : box27686_22_gram976_right.bind (run row27686Orientation.signs 43 0x63b996b898b6b3a6ba86b375b781a68186716371a62176219840964096b8b58664a561a5b18385738173807387a184a1a6818671647185414031a6216021984084a743a76175a2738173807387a175a154a1a471a371) = box27686_22_gram978_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b898b6b3a6ba86b375b781a68186716371a62176219840964096b8b58664a561a5b18385738173807387a184a1a6818671647185414031a6216021984084a743a76175a2738173807387a175a154a1a471a371 box27686_22_gram978_run0_eq (box27686_22_gram978_run32_eq)

def box27686_22_gram978 : Tree 12 := .close 43 0x63b996b898b6b3a6ba86b375b781a68186716371a62176219840964096b8b58664a561a5b18385738173807387a184a1a6818671647185414031a6216021984084a743a76175a2738173807387a175a154a1a471a371
private theorem box27686_22_gram978_checked : box27686_22_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram976_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram978_run (by decide +kernel)

def box27686_22_gram976 : Tree 12 := .split 26 0x6175817387a17621213032106175817387a176216152a2735273817321737653703287a15371213032108173217387a175a1a371 1 10 (105357406632722) box27686_22_gram977 box27686_22_gram978
private theorem box27686_22_gram976_checked : box27686_22_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram972_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram976_run box27686_22_gram976_left_eq box27686_22_gram976_right_eq box27686_22_gram977_checked box27686_22_gram978_checked

def box27686_22_gram972 : Tree 12 := .split 22 0x2130321021732130321021732130321021732130321021732130321021306320321087a321736072a3717031 1 7 (-36904747009045) box27686_22_gram973 box27686_22_gram976
private theorem box27686_22_gram972_checked : box27686_22_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram971_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram972_run box27686_22_gram972_left_eq box27686_22_gram972_right_eq box27686_22_gram973_checked box27686_22_gram976_checked

private def box27686_22_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram971_right.bind (run row27686Orientation.signs 3 0x213032102173))).map Grid.toRows)
private def box27686_22_gram979_run0 : Option (Grid 12) := box27686_22_gram979_run0Rows.map Grid.ofRows
private theorem box27686_22_gram979_run0_eq : (box27686_22_gram971_right.bind (run row27686Orientation.signs 3 0x213032102173)) = box27686_22_gram979_run0 := by decide +kernel

private theorem box27686_22_gram979_run : box27686_22_gram971_right.bind (run row27686Orientation.signs 3 0x213032102173) = box27686_22_gram979_run0 :=
  box27686_22_gram979_run0_eq

private def box27686_22_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram979_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram979_left : Option (Grid 12) := box27686_22_gram979_leftRows.map Grid.ofRows
private theorem box27686_22_gram979_left_eq : splitChild? row27686Orientation.signs box27686_22_gram979_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram979_left := by decide +kernel

private def box27686_22_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram979_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram979_right : Option (Grid 12) := box27686_22_gram979_rightRows.map Grid.ofRows
private theorem box27686_22_gram979_right_eq : splitChild? row27686Orientation.signs box27686_22_gram979_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram979_right := by decide +kernel

private def box27686_22_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram979_left.bind (run row27686Orientation.signs 29 0x8173217387a132108173217387a132108173217387a132108173217387a140313210817321734371321043a787a3217387a1a471a37170313210))).map Grid.toRows)
private def box27686_22_gram980_run0 : Option (Grid 12) := box27686_22_gram980_run0Rows.map Grid.ofRows
private theorem box27686_22_gram980_run0_eq : (box27686_22_gram979_left.bind (run row27686Orientation.signs 29 0x8173217387a132108173217387a132108173217387a132108173217387a140313210817321734371321043a787a3217387a1a471a37170313210)) = box27686_22_gram980_run0 := by decide +kernel

private theorem box27686_22_gram980_run : box27686_22_gram979_left.bind (run row27686Orientation.signs 29 0x8173217387a132108173217387a132108173217387a132108173217387a140313210817321734371321043a787a3217387a1a471a37170313210) = box27686_22_gram980_run0 :=
  box27686_22_gram980_run0_eq

private def box27686_22_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram980_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram980_left : Option (Grid 12) := box27686_22_gram980_leftRows.map Grid.ofRows
private theorem box27686_22_gram980_left_eq : splitChild? row27686Orientation.signs box27686_22_gram980_run0 0 0 1 10 (105357406632722) false = box27686_22_gram980_left := by decide +kernel

private def box27686_22_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram980_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram980_right : Option (Grid 12) := box27686_22_gram980_rightRows.map Grid.ofRows
private theorem box27686_22_gram980_right_eq : splitChild? row27686Orientation.signs box27686_22_gram980_run0 0 0 1 10 (105357406632722) true = box27686_22_gram980_right := by decide +kernel

private def box27686_22_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram980_left.bind (run row27686Orientation.signs 32 0x86728762763276818261862186b963a961a996b863a898b6a68561758265a974967186217621984086b996b86175917497838573827391738173807387a19671847186217621984086b996b86175917497838273917381732173807387a1967184719731862176219840321061a59174978382739173817321738073a6537653635287a18471854132108493a983978352738173217387a184a153719840321084a7817321738073637287a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_22_gram981_run0 : Option (Grid 12) := box27686_22_gram981_run0Rows.map Grid.ofRows
private theorem box27686_22_gram981_run0_eq : (box27686_22_gram980_left.bind (run row27686Orientation.signs 32 0x86728762763276818261862186b963a961a996b863a898b6a68561758265a974967186217621984086b996b86175917497838573827391738173807387a19671847186217621984086b996b86175917497838273917381732173807387a1967184719731862176219840321061a59174978382739173817321738073a6537653635287a18471854132108493a983978352738173217387a184a153719840321084a7817321738073637287a175a154a1a471a3713210)) = box27686_22_gram981_run0 := by decide +kernel

private def box27686_22_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram981_run0.bind (run row27686Orientation.signs 32 0x86728762763276818261862186b963a961a996b863a898b6a68561758265a974967186217621984086b996b86175917497838573827391738173807387a19671847186217621984086b996b86175917497838273917381732173807387a1967184719731862176219840321061a59174978382739173))).map Grid.toRows)
private def box27686_22_gram981_run32 : Option (Grid 12) := box27686_22_gram981_run32Rows.map Grid.ofRows
private theorem box27686_22_gram981_run32_eq : (box27686_22_gram981_run0.bind (run row27686Orientation.signs 32 0x86728762763276818261862186b963a961a996b863a898b6a68561758265a974967186217621984086b996b86175917497838573827391738173807387a19671847186217621984086b996b86175917497838273917381732173807387a1967184719731862176219840321061a59174978382739173)) = box27686_22_gram981_run32 := by decide +kernel

private def box27686_22_gram981_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram981_run32.bind (run row27686Orientation.signs 27 0x86728762763276818261862186b963a961a996b863a898b6a68561758265a974967186217621984086b996b861759174978385738273))).map Grid.toRows)
private def box27686_22_gram981_run64 : Option (Grid 12) := box27686_22_gram981_run64Rows.map Grid.ofRows
private theorem box27686_22_gram981_run64_eq : (box27686_22_gram981_run32.bind (run row27686Orientation.signs 27 0x86728762763276818261862186b963a961a996b863a898b6a68561758265a974967186217621984086b996b861759174978385738273)) = box27686_22_gram981_run64 := by decide +kernel

private theorem box27686_22_gram981_run : box27686_22_gram980_left.bind (run row27686Orientation.signs 91 0x86728762763276818261862186b963a961a996b863a898b6a68561758265a974967186217621984086b996b86175917497838573827391738173807387a19671847186217621984086b996b86175917497838273917381732173807387a1967184719731862176219840321061a59174978382739173817321738073a6537653635287a18471854132108493a983978352738173217387a184a153719840321084a7817321738073637287a175a154a1a471a3713210) = box27686_22_gram981_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x86728762763276818261862186b963a961a996b863a898b6a68561758265a974967186217621984086b996b86175917497838573827391738173807387a19671847186217621984086b996b86175917497838273917381732173807387a1967184719731862176219840321061a59174978382739173817321738073a6537653635287a18471854132108493a983978352738173217387a184a153719840321084a7817321738073637287a175a154a1a471a3713210 box27686_22_gram981_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x86728762763276818261862186b963a961a996b863a898b6a68561758265a974967186217621984086b996b86175917497838573827391738173807387a19671847186217621984086b996b86175917497838273917381732173807387a1967184719731862176219840321061a59174978382739173 box27686_22_gram981_run32_eq (box27686_22_gram981_run64_eq))

def box27686_22_gram981 : Tree 12 := .close 91 0x86728762763276818261862186b963a961a996b863a898b6a68561758265a974967186217621984086b996b86175917497838573827391738173807387a19671847186217621984086b996b86175917497838273917381732173807387a1967184719731862176219840321061a59174978382739173817321738073a6537653635287a18471854132108493a983978352738173217387a184a153719840321084a7817321738073637287a175a154a1a471a3713210
private theorem box27686_22_gram981_checked : box27686_22_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram980_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram981_run (by decide +kernel)

private def box27686_22_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram980_right.bind (run row27686Orientation.signs 18 0x8173635287a184a152738173807387a15371321084a743a78173637287a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram982_run0 : Option (Grid 12) := box27686_22_gram982_run0Rows.map Grid.ofRows
private theorem box27686_22_gram982_run0_eq : (box27686_22_gram980_right.bind (run row27686Orientation.signs 18 0x8173635287a184a152738173807387a15371321084a743a78173637287a175a1a471a371)) = box27686_22_gram982_run0 := by decide +kernel

private theorem box27686_22_gram982_run : box27686_22_gram980_right.bind (run row27686Orientation.signs 18 0x8173635287a184a152738173807387a15371321084a743a78173637287a175a1a471a371) = box27686_22_gram982_run0 :=
  box27686_22_gram982_run0_eq

private def box27686_22_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram982_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram982_left : Option (Grid 12) := box27686_22_gram982_leftRows.map Grid.ofRows
private theorem box27686_22_gram982_left_eq : splitChild? row27686Orientation.signs box27686_22_gram982_run0 0 0 3 7 (59900810191492) false = box27686_22_gram982_left := by decide +kernel

private def box27686_22_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram982_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram982_right : Option (Grid 12) := box27686_22_gram982_rightRows.map Grid.ofRows
private theorem box27686_22_gram982_right_eq : splitChild? row27686Orientation.signs box27686_22_gram982_run0 0 0 3 7 (59900810191492) true = box27686_22_gram982_right := by decide +kernel

private def box27686_22_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram982_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8617597838273817321738073914387a19671847197314031862176219840321043a761a587a3849397838273817321738073a65376539143635287a18471a3715371437170319840))).map Grid.toRows)
private def box27686_22_gram983_run0 : Option (Grid 12) := box27686_22_gram983_run0Rows.map Grid.ofRows
private theorem box27686_22_gram983_run0_eq : (box27686_22_gram982_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8617597838273817321738073914387a19671847197314031862176219840321043a761a587a3849397838273817321738073a65376539143635287a18471a3715371437170319840)) = box27686_22_gram983_run0 := by decide +kernel

private def box27686_22_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram983_run0.bind (run row27686Orientation.signs 11 0x98b6967186217621984086b996b86175978382738173))).map Grid.toRows)
private def box27686_22_gram983_run32 : Option (Grid 12) := box27686_22_gram983_run32Rows.map Grid.ofRows
private theorem box27686_22_gram983_run32_eq : (box27686_22_gram983_run0.bind (run row27686Orientation.signs 11 0x98b6967186217621984086b996b86175978382738173)) = box27686_22_gram983_run32 := by decide +kernel

private theorem box27686_22_gram983_run : box27686_22_gram982_left.bind (run row27686Orientation.signs 43 0x98b6967186217621984086b996b8617597838273817321738073914387a19671847197314031862176219840321043a761a587a3849397838273817321738073a65376539143635287a18471a3715371437170319840) = box27686_22_gram983_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b6967186217621984086b996b8617597838273817321738073914387a19671847197314031862176219840321043a761a587a3849397838273817321738073a65376539143635287a18471a3715371437170319840 box27686_22_gram983_run0_eq (box27686_22_gram983_run32_eq)

def box27686_22_gram983 : Tree 12 := .close 43 0x98b6967186217621984086b996b8617597838273817321738073914387a19671847197314031862176219840321043a761a587a3849397838273817321738073a65376539143635287a18471a3715371437170319840
private theorem box27686_22_gram983_checked : box27686_22_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram982_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram983_run (by decide +kernel)

private def box27686_22_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram982_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8617597838273217387a19671847197314031862176213270984061a584938273817321738073a6537653914387a18471a371437170319840))).map Grid.toRows)
private def box27686_22_gram984_run0 : Option (Grid 12) := box27686_22_gram984_run0Rows.map Grid.ofRows
private theorem box27686_22_gram984_run0_eq : (box27686_22_gram982_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8617597838273217387a19671847197314031862176213270984061a584938273817321738073a6537653914387a18471a371437170319840)) = box27686_22_gram984_run0 := by decide +kernel

private def box27686_22_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram984_run0.bind (run row27686Orientation.signs 3 0x98b696718621))).map Grid.toRows)
private def box27686_22_gram984_run32 : Option (Grid 12) := box27686_22_gram984_run32Rows.map Grid.ofRows
private theorem box27686_22_gram984_run32_eq : (box27686_22_gram984_run0.bind (run row27686Orientation.signs 3 0x98b696718621)) = box27686_22_gram984_run32 := by decide +kernel

private theorem box27686_22_gram984_run : box27686_22_gram982_right.bind (run row27686Orientation.signs 35 0x98b6967186217621984086b996b8617597838273217387a19671847197314031862176213270984061a584938273817321738073a6537653914387a18471a371437170319840) = box27686_22_gram984_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b6967186217621984086b996b8617597838273217387a19671847197314031862176213270984061a584938273817321738073a6537653914387a18471a371437170319840 box27686_22_gram984_run0_eq (box27686_22_gram984_run32_eq)

def box27686_22_gram984 : Tree 12 := .close 35 0x98b6967186217621984086b996b8617597838273217387a19671847197314031862176213270984061a584938273817321738073a6537653914387a18471a371437170319840
private theorem box27686_22_gram984_checked : box27686_22_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram982_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram984_run (by decide +kernel)

def box27686_22_gram982 : Tree 12 := .split 18 0x8173635287a184a152738173807387a15371321084a743a78173637287a175a1a471a371 3 7 (59900810191492) box27686_22_gram983 box27686_22_gram984
private theorem box27686_22_gram982_checked : box27686_22_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram980_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram982_run box27686_22_gram982_left_eq box27686_22_gram982_right_eq box27686_22_gram983_checked box27686_22_gram984_checked

def box27686_22_gram980 : Tree 12 := .split 29 0x8173217387a132108173217387a132108173217387a132108173217387a140313210817321734371321043a787a3217387a1a471a37170313210 1 10 (105357406632722) box27686_22_gram981 box27686_22_gram982
private theorem box27686_22_gram980_checked : box27686_22_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram979_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram980_run box27686_22_gram980_left_eq box27686_22_gram980_right_eq box27686_22_gram981_checked box27686_22_gram982_checked

private def box27686_22_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram979_right.bind (run row27686Orientation.signs 32 0x213032106175817387a1762121303210817387a161a58173a6537653635287a1213032105273817321735371403121306320321043a787a32173607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram985_run0 : Option (Grid 12) := box27686_22_gram985_run0Rows.map Grid.ofRows
private theorem box27686_22_gram985_run0_eq : (box27686_22_gram979_right.bind (run row27686Orientation.signs 32 0x213032106175817387a1762121303210817387a161a58173a6537653635287a1213032105273817321735371403121306320321043a787a32173607287a175a1a471a37143717031)) = box27686_22_gram985_run0 := by decide +kernel

private def box27686_22_gram985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram985_run0.bind (run row27686Orientation.signs 4 0x2130321061758173))).map Grid.toRows)
private def box27686_22_gram985_run32 : Option (Grid 12) := box27686_22_gram985_run32Rows.map Grid.ofRows
private theorem box27686_22_gram985_run32_eq : (box27686_22_gram985_run0.bind (run row27686Orientation.signs 4 0x2130321061758173)) = box27686_22_gram985_run32 := by decide +kernel

private theorem box27686_22_gram985_run : box27686_22_gram979_right.bind (run row27686Orientation.signs 36 0x213032106175817387a1762121303210817387a161a58173a6537653635287a1213032105273817321735371403121306320321043a787a32173607287a175a1a471a37143717031) = box27686_22_gram985_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x213032106175817387a1762121303210817387a161a58173a6537653635287a1213032105273817321735371403121306320321043a787a32173607287a175a1a471a37143717031 box27686_22_gram985_run0_eq (box27686_22_gram985_run32_eq)

private def box27686_22_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram985_run32 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram985_left : Option (Grid 12) := box27686_22_gram985_leftRows.map Grid.ofRows
private theorem box27686_22_gram985_left_eq : splitChild? row27686Orientation.signs box27686_22_gram985_run32 0 0 1 10 (105357406632722) false = box27686_22_gram985_left := by decide +kernel

private def box27686_22_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram985_run32 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram985_right : Option (Grid 12) := box27686_22_gram985_rightRows.map Grid.ofRows
private theorem box27686_22_gram985_right_eq : splitChild? row27686Orientation.signs box27686_22_gram985_run32 0 0 1 10 (105357406632722) true = box27686_22_gram985_right := by decide +kernel

private def box27686_22_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram985_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6867163719641649091809840964096b898b664a561a561758073607287a184a1a681768160818671a62176219840964096b864a561a581738073605287a184a1a6816081867150319840a68561758573527381738073507387a184a1647154715371a621762184a76175a273817387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_22_gram986_run0 : Option (Grid 12) := box27686_22_gram986_run0Rows.map Grid.ofRows
private theorem box27686_22_gram986_run0_eq : (box27686_22_gram985_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6867163719641649091809840964096b898b664a561a561758073607287a184a1a681768160818671a62176219840964096b864a561a581738073605287a184a1a6816081867150319840a68561758573527381738073507387a184a1647154715371a621762184a76175a273817387a175a154a1a471a3717621)) = box27686_22_gram986_run0 := by decide +kernel

private def box27686_22_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram986_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6867163719641649091809840964096b898b664a561a561758073607287a184a1a681768160818671a62176219840964096b864a561a581738073))).map Grid.toRows)
private def box27686_22_gram986_run32 : Option (Grid 12) := box27686_22_gram986_run32Rows.map Grid.ofRows
private theorem box27686_22_gram986_run32_eq : (box27686_22_gram986_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6867163719641649091809840964096b898b664a561a561758073607287a184a1a681768160818671a62176219840964096b864a561a581738073)) = box27686_22_gram986_run32 := by decide +kernel

private def box27686_22_gram986_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram986_run32.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_22_gram986_run64 : Option (Grid 12) := box27686_22_gram986_run64Rows.map Grid.ofRows
private theorem box27686_22_gram986_run64_eq : (box27686_22_gram986_run32.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_22_gram986_run64 := by decide +kernel

private theorem box27686_22_gram986_run : box27686_22_gram985_left.bind (run row27686Orientation.signs 65 0x63b996b8b39898b6867163719641649091809840964096b898b664a561a561758073607287a184a1a681768160818671a62176219840964096b864a561a581738073605287a184a1a6816081867150319840a68561758573527381738073507387a184a1647154715371a621762184a76175a273817387a175a154a1a471a3717621) = box27686_22_gram986_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x63b996b8b39898b6867163719641649091809840964096b898b664a561a561758073607287a184a1a681768160818671a62176219840964096b864a561a581738073605287a184a1a6816081867150319840a68561758573527381738073507387a184a1647154715371a621762184a76175a273817387a175a154a1a471a3717621 box27686_22_gram986_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b6867163719641649091809840964096b898b664a561a561758073607287a184a1a681768160818671a62176219840964096b864a561a581738073 box27686_22_gram986_run32_eq (box27686_22_gram986_run64_eq))

def box27686_22_gram986 : Tree 12 := .close 65 0x63b996b8b39898b6867163719641649091809840964096b898b664a561a561758073607287a184a1a681768160818671a62176219840964096b864a561a581738073605287a184a1a6816081867150319840a68561758573527381738073507387a184a1647154715371a621762184a76175a273817387a175a154a1a471a3717621
private theorem box27686_22_gram986_checked : box27686_22_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram985_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram986_run (by decide +kernel)

private def box27686_22_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram985_right.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b898b6b58685738173807387a184a1b781648186719840964096b898b6b175b1658173807387a184a1648186719840964096b8b586817380739753605287a184a164818671847164715031984064a5617552738173807387a184a163715371954185414031a621762184a743a7a6756175a2738173507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram987_run0 : Option (Grid 12) := box27686_22_gram987_run0Rows.map Grid.ofRows
private theorem box27686_22_gram987_run0_eq : (box27686_22_gram985_right.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b898b6b58685738173807387a184a1b781648186719840964096b898b6b175b1658173807387a184a1648186719840964096b8b586817380739753605287a184a164818671847164715031984064a5617552738173807387a184a163715371954185414031a621762184a743a7a6756175a2738173507387a175a154a1a471a371)) = box27686_22_gram987_run0 := by decide +kernel

private def box27686_22_gram987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram987_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b898b6b58685738173807387a184a1b781648186719840964096b898b6b175b1658173807387a184a1648186719840964096b8b586817380739753605287a184a1))).map Grid.toRows)
private def box27686_22_gram987_run32 : Option (Grid 12) := box27686_22_gram987_run32Rows.map Grid.ofRows
private theorem box27686_22_gram987_run32_eq : (box27686_22_gram987_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b898b6b58685738173807387a184a1b781648186719840964096b898b6b175b1658173807387a184a1648186719840964096b8b586817380739753605287a184a1)) = box27686_22_gram987_run32 := by decide +kernel

private def box27686_22_gram987_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram987_run32.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b8))).map Grid.toRows)
private def box27686_22_gram987_run64 : Option (Grid 12) := box27686_22_gram987_run64Rows.map Grid.ofRows
private theorem box27686_22_gram987_run64_eq : (box27686_22_gram987_run32.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b8)) = box27686_22_gram987_run64 := by decide +kernel

private def box27686_22_gram987_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram987_run64.bind (run row27686Orientation.signs 24 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b1769176637561759783))).map Grid.toRows)
private def box27686_22_gram987_run96 : Option (Grid 12) := box27686_22_gram987_run96Rows.map Grid.ofRows
private theorem box27686_22_gram987_run96_eq : (box27686_22_gram987_run64.bind (run row27686Orientation.signs 24 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b1769176637561759783)) = box27686_22_gram987_run96 := by decide +kernel

private theorem box27686_22_gram987_run : box27686_22_gram985_right.bind (run row27686Orientation.signs 120 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b898b6b58685738173807387a184a1b781648186719840964096b898b6b175b1658173807387a184a1648186719840964096b8b586817380739753605287a184a164818671847164715031984064a5617552738173807387a184a163715371954185414031a621762184a743a7a6756175a2738173507387a175a154a1a471a371) = box27686_22_gram987_run96 :=
  run_from_eq row27686Orientation.signs 32 88 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b898b6b58685738173807387a184a1b781648186719840964096b898b6b175b1658173807387a184a1648186719840964096b8b586817380739753605287a184a164818671847164715031984064a5617552738173807387a184a163715371954185414031a621762184a743a7a6756175a2738173507387a175a154a1a471a371 box27686_22_gram987_run0_eq (run_from_eq row27686Orientation.signs 32 56 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b898b6b58685738173807387a184a1b781648186719840964096b898b6b175b1658173807387a184a1648186719840964096b8b586817380739753605287a184a1 box27686_22_gram987_run32_eq (run_from_eq row27686Orientation.signs 32 24 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b8 box27686_22_gram987_run64_eq (box27686_22_gram987_run96_eq)))

def box27686_22_gram987 : Tree 12 := .close 120 0x61b8b19898b696756175b19397839753763287a1b38186716371954186b996b863b898b6b376b176917663756175978397537632b78195419840964096b863b898b6b1936481b381867196b898b6b186b1769176b785b175b7949783b1838173807387a184a1867185419840964096b898b6b58685738173807387a184a1b781648186719840964096b898b6b175b1658173807387a184a1648186719840964096b8b586817380739753605287a184a164818671847164715031984064a5617552738173807387a184a163715371954185414031a621762184a743a7a6756175a2738173507387a175a154a1a471a371
private theorem box27686_22_gram987_checked : box27686_22_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram985_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram987_run (by decide +kernel)

def box27686_22_gram985 : Tree 12 := .split 36 0x213032106175817387a1762121303210817387a161a58173a6537653635287a1213032105273817321735371403121306320321043a787a32173607287a175a1a471a37143717031 1 10 (105357406632722) box27686_22_gram986 box27686_22_gram987
private theorem box27686_22_gram985_checked : box27686_22_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram979_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram985_run box27686_22_gram985_left_eq box27686_22_gram985_right_eq box27686_22_gram986_checked box27686_22_gram987_checked

def box27686_22_gram979 : Tree 12 := .split 3 0x213032102173 1 7 (-36904747009045) box27686_22_gram980 box27686_22_gram985
private theorem box27686_22_gram979_checked : box27686_22_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram971_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram979_run box27686_22_gram979_left_eq box27686_22_gram979_right_eq box27686_22_gram980_checked box27686_22_gram985_checked

def box27686_22_gram971 : Tree 12 := .split 1 0x2130 3 7 (53975386756422) box27686_22_gram972 box27686_22_gram979
theorem box27686_22_gram971_checked : box27686_22_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram959_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram971_run box27686_22_gram971_left_eq box27686_22_gram971_right_eq box27686_22_gram972_checked box27686_22_gram979_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
