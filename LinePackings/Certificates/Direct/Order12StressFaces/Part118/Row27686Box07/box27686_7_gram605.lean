module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram604_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_7_gram605_run0 : Option (Grid 12) := box27686_7_gram605_run0Rows.map Grid.ofRows
private theorem box27686_7_gram605_run0_eq : (box27686_7_gram604_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_7_gram605_run0 := by decide +kernel

private theorem box27686_7_gram605_run : box27686_7_gram604_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_7_gram605_run0 :=
  box27686_7_gram605_run0_eq

private def box27686_7_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram605_run0 0 0 3 7 (96699644592924) false).map Grid.toRows)
private def box27686_7_gram605_left : Option (Grid 12) := box27686_7_gram605_leftRows.map Grid.ofRows
private theorem box27686_7_gram605_left_eq : splitChild? row27686Orientation.signs box27686_7_gram605_run0 0 0 3 7 (96699644592924) false = box27686_7_gram605_left := by decide +kernel

private def box27686_7_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram605_run0 0 0 3 7 (96699644592924) true).map Grid.toRows)
private def box27686_7_gram605_right : Option (Grid 12) := box27686_7_gram605_rightRows.map Grid.ofRows
private theorem box27686_7_gram605_right_eq : splitChild? row27686Orientation.signs box27686_7_gram605_run0 0 0 3 7 (96699644592924) true = box27686_7_gram605_right := by decide +kernel

private def box27686_7_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram605_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031))).map Grid.toRows)
private def box27686_7_gram606_run0 : Option (Grid 12) := box27686_7_gram606_run0Rows.map Grid.ofRows
private theorem box27686_7_gram606_run0_eq : (box27686_7_gram605_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031)) = box27686_7_gram606_run0 := by decide +kernel

private theorem box27686_7_gram606_run : box27686_7_gram605_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031) = box27686_7_gram606_run0 :=
  box27686_7_gram606_run0_eq

private def box27686_7_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram606_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram606_left : Option (Grid 12) := box27686_7_gram606_leftRows.map Grid.ofRows
private theorem box27686_7_gram606_left_eq : splitChild? row27686Orientation.signs box27686_7_gram606_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram606_left := by decide +kernel

private def box27686_7_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram606_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram606_right : Option (Grid 12) := box27686_7_gram606_rightRows.map Grid.ofRows
private theorem box27686_7_gram606_right_eq : splitChild? row27686Orientation.signs box27686_7_gram606_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram606_right := by decide +kernel

private def box27686_7_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram606_left.bind (run row27686Orientation.signs 32 0x7231321021b882a7b297b197719491748193978391838273817387a1b7818741973192a0b7908490b1809840b098b184a9749174819397839183b083817380739843b06287a1a08140818471a2718741903184909840b398917484938193a9839783a27381732173807398439143607287a184a198714371403184a08490327043a784a591748173a07387a18571a4715471a37143717031))).map Grid.toRows)
private def box27686_7_gram607_run0 : Option (Grid 12) := box27686_7_gram607_run0Rows.map Grid.ofRows
private theorem box27686_7_gram607_run0_eq : (box27686_7_gram606_left.bind (run row27686Orientation.signs 32 0x7231321021b882a7b297b197719491748193978391838273817387a1b7818741973192a0b7908490b1809840b098b184a9749174819397839183b083817380739843b06287a1a08140818471a2718741903184909840b398917484938193a9839783a27381732173807398439143607287a184a198714371403184a08490327043a784a591748173a07387a18571a4715471a37143717031)) = box27686_7_gram607_run0 := by decide +kernel

private def box27686_7_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram607_run0.bind (run row27686Orientation.signs 32 0x7231321021b882a7b297b197719491748193978391838273817387a1b7818741973192a0b7908490b1809840b098b184a9749174819397839183b083817380739843b06287a1a08140818471a2718741903184909840b398))).map Grid.toRows)
private def box27686_7_gram607_run32 : Option (Grid 12) := box27686_7_gram607_run32Rows.map Grid.ofRows
private theorem box27686_7_gram607_run32_eq : (box27686_7_gram607_run0.bind (run row27686Orientation.signs 32 0x7231321021b882a7b297b197719491748193978391838273817387a1b7818741973192a0b7908490b1809840b098b184a9749174819397839183b083817380739843b06287a1a08140818471a2718741903184909840b398)) = box27686_7_gram607_run32 := by decide +kernel

private def box27686_7_gram607_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram607_run32.bind (run row27686Orientation.signs 12 0x7231321021b882a7b297b197719491748193978391838273))).map Grid.toRows)
private def box27686_7_gram607_run64 : Option (Grid 12) := box27686_7_gram607_run64Rows.map Grid.ofRows
private theorem box27686_7_gram607_run64_eq : (box27686_7_gram607_run32.bind (run row27686Orientation.signs 12 0x7231321021b882a7b297b197719491748193978391838273)) = box27686_7_gram607_run64 := by decide +kernel

private theorem box27686_7_gram607_run : box27686_7_gram606_left.bind (run row27686Orientation.signs 76 0x7231321021b882a7b297b197719491748193978391838273817387a1b7818741973192a0b7908490b1809840b098b184a9749174819397839183b083817380739843b06287a1a08140818471a2718741903184909840b398917484938193a9839783a27381732173807398439143607287a184a198714371403184a08490327043a784a591748173a07387a18571a4715471a37143717031) = box27686_7_gram607_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x7231321021b882a7b297b197719491748193978391838273817387a1b7818741973192a0b7908490b1809840b098b184a9749174819397839183b083817380739843b06287a1a08140818471a2718741903184909840b398917484938193a9839783a27381732173807398439143607287a184a198714371403184a08490327043a784a591748173a07387a18571a4715471a37143717031 box27686_7_gram607_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x7231321021b882a7b297b197719491748193978391838273817387a1b7818741973192a0b7908490b1809840b098b184a9749174819397839183b083817380739843b06287a1a08140818471a2718741903184909840b398 box27686_7_gram607_run32_eq (box27686_7_gram607_run64_eq))

def box27686_7_gram607 : Tree 12 := .close 76 0x7231321021b882a7b297b197719491748193978391838273817387a1b7818741973192a0b7908490b1809840b098b184a9749174819397839183b083817380739843b06287a1a08140818471a2718741903184909840b398917484938193a9839783a27381732173807398439143607287a184a198714371403184a08490327043a784a591748173a07387a18571a4715471a37143717031
private theorem box27686_7_gram607_checked : box27686_7_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram606_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram607_run (by decide +kernel)

private def box27686_7_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram606_right.bind (run row27686Orientation.signs 4 0x5371327060727031))).map Grid.toRows)
private def box27686_7_gram608_run0 : Option (Grid 12) := box27686_7_gram608_run0Rows.map Grid.ofRows
private theorem box27686_7_gram608_run0_eq : (box27686_7_gram606_right.bind (run row27686Orientation.signs 4 0x5371327060727031)) = box27686_7_gram608_run0 := by decide +kernel

private theorem box27686_7_gram608_run : box27686_7_gram606_right.bind (run row27686Orientation.signs 4 0x5371327060727031) = box27686_7_gram608_run0 :=
  box27686_7_gram608_run0_eq

private def box27686_7_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram608_run0 0 0 1 10 (76084880933173) false).map Grid.toRows)
private def box27686_7_gram608_left : Option (Grid 12) := box27686_7_gram608_leftRows.map Grid.ofRows
private theorem box27686_7_gram608_left_eq : splitChild? row27686Orientation.signs box27686_7_gram608_run0 0 0 1 10 (76084880933173) false = box27686_7_gram608_left := by decide +kernel

private def box27686_7_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram608_run0 0 0 1 10 (76084880933173) true).map Grid.toRows)
private def box27686_7_gram608_right : Option (Grid 12) := box27686_7_gram608_rightRows.map Grid.ofRows
private theorem box27686_7_gram608_right_eq : splitChild? row27686Orientation.signs box27686_7_gram608_run0 0 0 1 10 (76084880933173) true = box27686_7_gram608_right := by decide +kernel

private def box27686_7_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram608_left.bind (run row27686Orientation.signs 22 0x9783984084a1405150318490632084a752738173607287a154715371817380735073765387a175a1a4716320))).map Grid.toRows)
private def box27686_7_gram609_run0 : Option (Grid 12) := box27686_7_gram609_run0Rows.map Grid.ofRows
private theorem box27686_7_gram609_run0_eq : (box27686_7_gram608_left.bind (run row27686Orientation.signs 22 0x9783984084a1405150318490632084a752738173607287a154715371817380735073765387a175a1a4716320)) = box27686_7_gram609_run0 := by decide +kernel

private theorem box27686_7_gram609_run : box27686_7_gram608_left.bind (run row27686Orientation.signs 22 0x9783984084a1405150318490632084a752738173607287a154715371817380735073765387a175a1a4716320) = box27686_7_gram609_run0 :=
  box27686_7_gram609_run0_eq

private def box27686_7_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram609_run0 0 0 3 7 (90668201138850) false).map Grid.toRows)
private def box27686_7_gram609_left : Option (Grid 12) := box27686_7_gram609_leftRows.map Grid.ofRows
private theorem box27686_7_gram609_left_eq : splitChild? row27686Orientation.signs box27686_7_gram609_run0 0 0 3 7 (90668201138850) false = box27686_7_gram609_left := by decide +kernel

private def box27686_7_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram609_run0 0 0 3 7 (90668201138850) true).map Grid.toRows)
private def box27686_7_gram609_right : Option (Grid 12) := box27686_7_gram609_rightRows.map Grid.ofRows
private theorem box27686_7_gram609_right_eq : splitChild? row27686Orientation.signs box27686_7_gram609_run0 0 0 3 7 (90668201138850) true = box27686_7_gram609_right := by decide +kernel

private def box27686_7_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram609_left.bind (run row27686Orientation.signs 29 0x2186817661a5a6858675617582658673857382738173763287a18571327063a886a5a6858573527381732173a653635287a1a371537170313270))).map Grid.toRows)
private def box27686_7_gram610_run0 : Option (Grid 12) := box27686_7_gram610_run0Rows.map Grid.ofRows
private theorem box27686_7_gram610_run0_eq : (box27686_7_gram609_left.bind (run row27686Orientation.signs 29 0x2186817661a5a6858675617582658673857382738173763287a18571327063a886a5a6858573527381732173a653635287a1a371537170313270)) = box27686_7_gram610_run0 := by decide +kernel

private theorem box27686_7_gram610_run : box27686_7_gram609_left.bind (run row27686Orientation.signs 29 0x2186817661a5a6858675617582658673857382738173763287a18571327063a886a5a6858573527381732173a653635287a1a371537170313270) = box27686_7_gram610_run0 :=
  box27686_7_gram610_run0_eq

def box27686_7_gram610 : Tree 12 := .close 29 0x2186817661a5a6858675617582658673857382738173763287a18571327063a886a5a6858573527381732173a653635287a1a371537170313270
private theorem box27686_7_gram610_checked : box27686_7_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram609_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram610_run (by decide +kernel)

private def box27686_7_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram609_right.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69675867597836352763287a19541327096b863a886a5a6859183857391738173a6537653635287a18571a37170313270))).map Grid.toRows)
private def box27686_7_gram611_run0 : Option (Grid 12) := box27686_7_gram611_run0Rows.map Grid.ofRows
private theorem box27686_7_gram611_run0_eq : (box27686_7_gram609_right.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69675867597836352763287a19541327096b863a886a5a6859183857391738173a6537653635287a18571a37170313270)) = box27686_7_gram611_run0 := by decide +kernel

private theorem box27686_7_gram611_run : box27686_7_gram609_right.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69675867597836352763287a19541327096b863a886a5a6859183857391738173a6537653635287a18571a37170313270) = box27686_7_gram611_run0 :=
  box27686_7_gram611_run0_eq

def box27686_7_gram611 : Tree 12 := .close 28 0x63b996b8b39898b69675867597836352763287a19541327096b863a886a5a6859183857391738173a6537653635287a18571a37170313270
private theorem box27686_7_gram611_checked : box27686_7_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram609_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram611_run (by decide +kernel)

def box27686_7_gram609 : Tree 12 := .split 22 0x9783984084a1405150318490632084a752738173607287a154715371817380735073765387a175a1a4716320 3 7 (90668201138850) box27686_7_gram610 box27686_7_gram611
private theorem box27686_7_gram609_checked : box27686_7_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram608_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram609_run box27686_7_gram609_left_eq box27686_7_gram609_right_eq box27686_7_gram610_checked box27686_7_gram611_checked

private def box27686_7_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram608_right.bind (run row27686Orientation.signs 16 0x6072817376536320607287a18173765387a16320527360725371765375a16320))).map Grid.toRows)
private def box27686_7_gram612_run0 : Option (Grid 12) := box27686_7_gram612_run0Rows.map Grid.ofRows
private theorem box27686_7_gram612_run0_eq : (box27686_7_gram608_right.bind (run row27686Orientation.signs 16 0x6072817376536320607287a18173765387a16320527360725371765375a16320)) = box27686_7_gram612_run0 := by decide +kernel

private theorem box27686_7_gram612_run : box27686_7_gram608_right.bind (run row27686Orientation.signs 16 0x6072817376536320607287a18173765387a16320527360725371765375a16320) = box27686_7_gram612_run0 :=
  box27686_7_gram612_run0_eq

private def box27686_7_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram612_run0 0 0 3 7 (90668201138850) false).map Grid.toRows)
private def box27686_7_gram612_left : Option (Grid 12) := box27686_7_gram612_leftRows.map Grid.ofRows
private theorem box27686_7_gram612_left_eq : splitChild? row27686Orientation.signs box27686_7_gram612_run0 0 0 3 7 (90668201138850) false = box27686_7_gram612_left := by decide +kernel

private def box27686_7_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram612_run0 0 0 3 7 (90668201138850) true).map Grid.toRows)
private def box27686_7_gram612_right : Option (Grid 12) := box27686_7_gram612_rightRows.map Grid.ofRows
private theorem box27686_7_gram612_right_eq : splitChild? row27686Orientation.signs box27686_7_gram612_run0 0 0 3 7 (90668201138850) true = box27686_7_gram612_right := by decide +kernel

private def box27686_7_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram612_left.bind (run row27686Orientation.signs 32 0x72313210218661a5a685867561758265867385738273527321736352763287a17621327063a886a561a5a6858573527381732173a6537653635287a1a3715371703132706320))).map Grid.toRows)
private def box27686_7_gram613_run0 : Option (Grid 12) := box27686_7_gram613_run0Rows.map Grid.ofRows
private theorem box27686_7_gram613_run0_eq : (box27686_7_gram612_left.bind (run row27686Orientation.signs 32 0x72313210218661a5a685867561758265867385738273527321736352763287a17621327063a886a561a5a6858573527381732173a6537653635287a1a3715371703132706320)) = box27686_7_gram613_run0 := by decide +kernel

private def box27686_7_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram613_run0.bind (run row27686Orientation.signs 3 0x723132102186))).map Grid.toRows)
private def box27686_7_gram613_run32 : Option (Grid 12) := box27686_7_gram613_run32Rows.map Grid.ofRows
private theorem box27686_7_gram613_run32_eq : (box27686_7_gram613_run0.bind (run row27686Orientation.signs 3 0x723132102186)) = box27686_7_gram613_run32 := by decide +kernel

private theorem box27686_7_gram613_run : box27686_7_gram612_left.bind (run row27686Orientation.signs 35 0x72313210218661a5a685867561758265867385738273527321736352763287a17621327063a886a561a5a6858573527381732173a6537653635287a1a3715371703132706320) = box27686_7_gram613_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x72313210218661a5a685867561758265867385738273527321736352763287a17621327063a886a561a5a6858573527381732173a6537653635287a1a3715371703132706320 box27686_7_gram613_run0_eq (box27686_7_gram613_run32_eq)

def box27686_7_gram613 : Tree 12 := .close 35 0x72313210218661a5a685867561758265867385738273527321736352763287a17621327063a886a561a5a6858573527381732173a6537653635287a1a3715371703132706320
private theorem box27686_7_gram613_checked : box27686_7_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram612_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram613_run (by decide +kernel)

private def box27686_7_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram612_right.bind (run row27686Orientation.signs 28 0x732121303210218661a5a68586756175826585738273817387a186718571762161a581732173a653635287a1327052738173a37153717031))).map Grid.toRows)
private def box27686_7_gram614_run0 : Option (Grid 12) := box27686_7_gram614_run0Rows.map Grid.ofRows
private theorem box27686_7_gram614_run0_eq : (box27686_7_gram612_right.bind (run row27686Orientation.signs 28 0x732121303210218661a5a68586756175826585738273817387a186718571762161a581732173a653635287a1327052738173a37153717031)) = box27686_7_gram614_run0 := by decide +kernel

private theorem box27686_7_gram614_run : box27686_7_gram612_right.bind (run row27686Orientation.signs 28 0x732121303210218661a5a68586756175826585738273817387a186718571762161a581732173a653635287a1327052738173a37153717031) = box27686_7_gram614_run0 :=
  box27686_7_gram614_run0_eq

def box27686_7_gram614 : Tree 12 := .close 28 0x732121303210218661a5a68586756175826585738273817387a186718571762161a581732173a653635287a1327052738173a37153717031
private theorem box27686_7_gram614_checked : box27686_7_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram612_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram614_run (by decide +kernel)

def box27686_7_gram612 : Tree 12 := .split 16 0x6072817376536320607287a18173765387a16320527360725371765375a16320 3 7 (90668201138850) box27686_7_gram613 box27686_7_gram614
private theorem box27686_7_gram612_checked : box27686_7_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram608_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram612_run box27686_7_gram612_left_eq box27686_7_gram612_right_eq box27686_7_gram613_checked box27686_7_gram614_checked

def box27686_7_gram608 : Tree 12 := .split 4 0x5371327060727031 1 10 (76084880933173) box27686_7_gram609 box27686_7_gram612
private theorem box27686_7_gram608_checked : box27686_7_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram606_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram608_run box27686_7_gram608_left_eq box27686_7_gram608_right_eq box27686_7_gram609_checked box27686_7_gram612_checked

def box27686_7_gram606 : Tree 12 := .split 6 0x923097833270983080737031 1 7 (-29110064266603) box27686_7_gram607 box27686_7_gram608
private theorem box27686_7_gram606_checked : box27686_7_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram605_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram606_run box27686_7_gram606_left_eq box27686_7_gram606_right_eq box27686_7_gram607_checked box27686_7_gram608_checked

private def box27686_7_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram605_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_7_gram615_run0 : Option (Grid 12) := box27686_7_gram615_run0Rows.map Grid.ofRows
private theorem box27686_7_gram615_run0_eq : (box27686_7_gram605_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_7_gram615_run0 := by decide +kernel

private theorem box27686_7_gram615_run : box27686_7_gram605_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_7_gram615_run0 :=
  box27686_7_gram615_run0_eq

private def box27686_7_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram615_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram615_left : Option (Grid 12) := box27686_7_gram615_leftRows.map Grid.ofRows
private theorem box27686_7_gram615_left_eq : splitChild? row27686Orientation.signs box27686_7_gram615_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram615_left := by decide +kernel

private def box27686_7_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram615_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram615_right : Option (Grid 12) := box27686_7_gram615_rightRows.map Grid.ofRows
private theorem box27686_7_gram615_right_eq : splitChild? row27686Orientation.signs box27686_7_gram615_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram615_right := by decide +kernel

private def box27686_7_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram615_left.bind (run row27686Orientation.signs 32 0x73212180321021b8b19882a7b297b197718481749783918382738173807387a1b7818741973192a08490a980b1809840b0989174b1938193b78397839183b08381738073984387a14081847187419031849091748193978391838173217380739843914387a184a1a08140814371a27184a0849032709830b3a843a784a5a27381732173a0738073a4715471a3717031))).map Grid.toRows)
private def box27686_7_gram616_run0 : Option (Grid 12) := box27686_7_gram616_run0Rows.map Grid.ofRows
private theorem box27686_7_gram616_run0_eq : (box27686_7_gram615_left.bind (run row27686Orientation.signs 32 0x73212180321021b8b19882a7b297b197718481749783918382738173807387a1b7818741973192a08490a980b1809840b0989174b1938193b78397839183b08381738073984387a14081847187419031849091748193978391838173217380739843914387a184a1a08140814371a27184a0849032709830b3a843a784a5a27381732173a0738073a4715471a3717031)) = box27686_7_gram616_run0 := by decide +kernel

private def box27686_7_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram616_run0.bind (run row27686Orientation.signs 32 0x73212180321021b8b19882a7b297b197718481749783918382738173807387a1b7818741973192a08490a980b1809840b0989174b1938193b78397839183b08381738073984387a14081847187419031))).map Grid.toRows)
private def box27686_7_gram616_run32 : Option (Grid 12) := box27686_7_gram616_run32Rows.map Grid.ofRows
private theorem box27686_7_gram616_run32_eq : (box27686_7_gram616_run0.bind (run row27686Orientation.signs 32 0x73212180321021b8b19882a7b297b197718481749783918382738173807387a1b7818741973192a08490a980b1809840b0989174b1938193b78397839183b08381738073984387a14081847187419031)) = box27686_7_gram616_run32 := by decide +kernel

private def box27686_7_gram616_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram616_run32.bind (run row27686Orientation.signs 8 0x73212180321021b8b19882a7b297b197))).map Grid.toRows)
private def box27686_7_gram616_run64 : Option (Grid 12) := box27686_7_gram616_run64Rows.map Grid.ofRows
private theorem box27686_7_gram616_run64_eq : (box27686_7_gram616_run32.bind (run row27686Orientation.signs 8 0x73212180321021b8b19882a7b297b197)) = box27686_7_gram616_run64 := by decide +kernel

private theorem box27686_7_gram616_run : box27686_7_gram615_left.bind (run row27686Orientation.signs 72 0x73212180321021b8b19882a7b297b197718481749783918382738173807387a1b7818741973192a08490a980b1809840b0989174b1938193b78397839183b08381738073984387a14081847187419031849091748193978391838173217380739843914387a184a1a08140814371a27184a0849032709830b3a843a784a5a27381732173a0738073a4715471a3717031) = box27686_7_gram616_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x73212180321021b8b19882a7b297b197718481749783918382738173807387a1b7818741973192a08490a980b1809840b0989174b1938193b78397839183b08381738073984387a14081847187419031849091748193978391838173217380739843914387a184a1a08140814371a27184a0849032709830b3a843a784a5a27381732173a0738073a4715471a3717031 box27686_7_gram616_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x73212180321021b8b19882a7b297b197718481749783918382738173807387a1b7818741973192a08490a980b1809840b0989174b1938193b78397839183b08381738073984387a14081847187419031 box27686_7_gram616_run32_eq (box27686_7_gram616_run64_eq))

def box27686_7_gram616 : Tree 12 := .close 72 0x73212180321021b8b19882a7b297b197718481749783918382738173807387a1b7818741973192a08490a980b1809840b0989174b1938193b78397839183b08381738073984387a14081847187419031849091748193978391838173217380739843914387a184a1a08140814371a27184a0849032709830b3a843a784a5a27381732173a0738073a4715471a3717031
private theorem box27686_7_gram616_checked : box27686_7_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram615_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram616_run (by decide +kernel)

private def box27686_7_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram615_right.bind (run row27686Orientation.signs 4 0x9143327043717031))).map Grid.toRows)
private def box27686_7_gram617_run0 : Option (Grid 12) := box27686_7_gram617_run0Rows.map Grid.ofRows
private theorem box27686_7_gram617_run0_eq : (box27686_7_gram615_right.bind (run row27686Orientation.signs 4 0x9143327043717031)) = box27686_7_gram617_run0 := by decide +kernel

private theorem box27686_7_gram617_run : box27686_7_gram615_right.bind (run row27686Orientation.signs 4 0x9143327043717031) = box27686_7_gram617_run0 :=
  box27686_7_gram617_run0_eq

private def box27686_7_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram617_run0 0 0 1 10 (76084880933173) false).map Grid.toRows)
private def box27686_7_gram617_left : Option (Grid 12) := box27686_7_gram617_leftRows.map Grid.ofRows
private theorem box27686_7_gram617_left_eq : splitChild? row27686Orientation.signs box27686_7_gram617_run0 0 0 1 10 (76084880933173) false = box27686_7_gram617_left := by decide +kernel

private def box27686_7_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram617_run0 0 0 1 10 (76084880933173) true).map Grid.toRows)
private def box27686_7_gram617_right : Option (Grid 12) := box27686_7_gram617_rightRows.map Grid.ofRows
private theorem box27686_7_gram617_right_eq : splitChild? row27686Orientation.signs box27686_7_gram617_run0 0 0 1 10 (76084880933173) true = box27686_7_gram617_right := by decide +kernel

private def box27686_7_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram617_left.bind (run row27686Orientation.signs 21 0x7653607263207653607263207653607287a184a1857154715371983084738173807387a175a1a4716320))).map Grid.toRows)
private def box27686_7_gram618_run0 : Option (Grid 12) := box27686_7_gram618_run0Rows.map Grid.ofRows
private theorem box27686_7_gram618_run0_eq : (box27686_7_gram617_left.bind (run row27686Orientation.signs 21 0x7653607263207653607263207653607287a184a1857154715371983084738173807387a175a1a4716320)) = box27686_7_gram618_run0 := by decide +kernel

private theorem box27686_7_gram618_run : box27686_7_gram617_left.bind (run row27686Orientation.signs 21 0x7653607263207653607263207653607287a184a1857154715371983084738173807387a175a1a4716320) = box27686_7_gram618_run0 :=
  box27686_7_gram618_run0_eq

private def box27686_7_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram618_run0 0 0 3 7 (102731088046997) false).map Grid.toRows)
private def box27686_7_gram618_left : Option (Grid 12) := box27686_7_gram618_leftRows.map Grid.ofRows
private theorem box27686_7_gram618_left_eq : splitChild? row27686Orientation.signs box27686_7_gram618_run0 0 0 3 7 (102731088046997) false = box27686_7_gram618_left := by decide +kernel

private def box27686_7_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram618_run0 0 0 3 7 (102731088046997) true).map Grid.toRows)
private def box27686_7_gram618_right : Option (Grid 12) := box27686_7_gram618_rightRows.map Grid.ofRows
private theorem box27686_7_gram618_right_eq : splitChild? row27686Orientation.signs box27686_7_gram618_run0 0 0 3 7 (102731088046997) true = box27686_7_gram618_right := by decide +kernel

private def box27686_7_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram618_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978376329541984096b863a886a5a685918385738073a6537653635287a184a18571849032706320527381736072a371537170313270))).map Grid.toRows)
private def box27686_7_gram619_run0 : Option (Grid 12) := box27686_7_gram619_run0Rows.map Grid.ofRows
private theorem box27686_7_gram619_run0_eq : (box27686_7_gram618_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978376329541984096b863a886a5a685918385738073a6537653635287a184a18571849032706320527381736072a371537170313270)) = box27686_7_gram619_run0 := by decide +kernel

private def box27686_7_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram619_run0.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_7_gram619_run32 : Option (Grid 12) := box27686_7_gram619_run32Rows.map Grid.ofRows
private theorem box27686_7_gram619_run32_eq : (box27686_7_gram619_run0.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_7_gram619_run32 := by decide +kernel

private theorem box27686_7_gram619_run : box27686_7_gram618_left.bind (run row27686Orientation.signs 34 0x63b996b8b39898b6967586756375978376329541984096b863a886a5a685918385738073a6537653635287a184a18571849032706320527381736072a371537170313270) = box27686_7_gram619_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b6967586756375978376329541984096b863a886a5a685918385738073a6537653635287a184a18571849032706320527381736072a371537170313270 box27686_7_gram619_run0_eq (box27686_7_gram619_run32_eq)

def box27686_7_gram619 : Tree 12 := .close 34 0x63b996b8b39898b6967586756375978376329541984096b863a886a5a685918385738073a6537653635287a184a18571849032706320527381736072a371537170313270
private theorem box27686_7_gram619_checked : box27686_7_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram618_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram619_run (by decide +kernel)

private def box27686_7_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram618_right.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762086b960a996b863a8a685a974978391838573a690864086b996b864539672857163719831903192a043908640632061a5a685a9749783817380736453607287a184a1a08185716371a2714051983150318490327064a561a5a685a9839183857381732173a073807350737653a3715371437170316320))).map Grid.toRows)
private def box27686_7_gram620_run0 : Option (Grid 12) := box27686_7_gram620_run0Rows.map Grid.ofRows
private theorem box27686_7_gram620_run0_eq : (box27686_7_gram618_right.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762086b960a996b863a8a685a974978391838573a690864086b996b864539672857163719831903192a043908640632061a5a685a9749783817380736453607287a184a1a08185716371a2714051983150318490327064a561a5a685a9839183857381732173a073807350737653a3715371437170316320)) = box27686_7_gram620_run0 := by decide +kernel

private def box27686_7_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram620_run0.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762086b960a996b863a8a685a974978391838573a690864086b996b864539672857163719831903192a043908640632061a5a685a9749783))).map Grid.toRows)
private def box27686_7_gram620_run32 : Option (Grid 12) := box27686_7_gram620_run32Rows.map Grid.ofRows
private theorem box27686_7_gram620_run32_eq : (box27686_7_gram620_run0.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762086b960a996b863a8a685a974978391838573a690864086b996b864539672857163719831903192a043908640632061a5a685a9749783)) = box27686_7_gram620_run32 := by decide +kernel

private def box27686_7_gram620_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram620_run32.bind (run row27686Orientation.signs 2 0x98b69675))).map Grid.toRows)
private def box27686_7_gram620_run64 : Option (Grid 12) := box27686_7_gram620_run64Rows.map Grid.ofRows
private theorem box27686_7_gram620_run64_eq : (box27686_7_gram620_run32.bind (run row27686Orientation.signs 2 0x98b69675)) = box27686_7_gram620_run64 := by decide +kernel

private theorem box27686_7_gram620_run : box27686_7_gram618_right.bind (run row27686Orientation.signs 66 0x98b696758675763295416370762086b960a996b863a8a685a974978391838573a690864086b996b864539672857163719831903192a043908640632061a5a685a9749783817380736453607287a184a1a08185716371a2714051983150318490327064a561a5a685a9839183857381732173a073807350737653a3715371437170316320) = box27686_7_gram620_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x98b696758675763295416370762086b960a996b863a8a685a974978391838573a690864086b996b864539672857163719831903192a043908640632061a5a685a9749783817380736453607287a184a1a08185716371a2714051983150318490327064a561a5a685a9839183857381732173a073807350737653a3715371437170316320 box27686_7_gram620_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x98b696758675763295416370762086b960a996b863a8a685a974978391838573a690864086b996b864539672857163719831903192a043908640632061a5a685a9749783 box27686_7_gram620_run32_eq (box27686_7_gram620_run64_eq))

def box27686_7_gram620 : Tree 12 := .close 66 0x98b696758675763295416370762086b960a996b863a8a685a974978391838573a690864086b996b864539672857163719831903192a043908640632061a5a685a9749783817380736453607287a184a1a08185716371a2714051983150318490327064a561a5a685a9839183857381732173a073807350737653a3715371437170316320
private theorem box27686_7_gram620_checked : box27686_7_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram618_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram620_run (by decide +kernel)

def box27686_7_gram618 : Tree 12 := .split 21 0x7653607263207653607263207653607287a184a1857154715371983084738173807387a175a1a4716320 3 7 (102731088046997) box27686_7_gram619 box27686_7_gram620
private theorem box27686_7_gram618_checked : box27686_7_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram617_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram618_run box27686_7_gram618_left_eq box27686_7_gram618_right_eq box27686_7_gram619_checked box27686_7_gram620_checked

private def box27686_7_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram617_right.bind (run row27686Orientation.signs 13 0x84a7765387a14051983063208173807350736072547175a1a471))).map Grid.toRows)
private def box27686_7_gram621_run0 : Option (Grid 12) := box27686_7_gram621_run0Rows.map Grid.ofRows
private theorem box27686_7_gram621_run0_eq : (box27686_7_gram617_right.bind (run row27686Orientation.signs 13 0x84a7765387a14051983063208173807350736072547175a1a471)) = box27686_7_gram621_run0 := by decide +kernel

private theorem box27686_7_gram621_run : box27686_7_gram617_right.bind (run row27686Orientation.signs 13 0x84a7765387a14051983063208173807350736072547175a1a471) = box27686_7_gram621_run0 :=
  box27686_7_gram621_run0_eq

private def box27686_7_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram621_run0 0 0 3 7 (102731088046997) false).map Grid.toRows)
private def box27686_7_gram621_left : Option (Grid 12) := box27686_7_gram621_leftRows.map Grid.ofRows
private theorem box27686_7_gram621_left_eq : splitChild? row27686Orientation.signs box27686_7_gram621_run0 0 0 3 7 (102731088046997) false = box27686_7_gram621_left := by decide +kernel

private def box27686_7_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram621_run0 0 0 3 7 (102731088046997) true).map Grid.toRows)
private def box27686_7_gram621_right : Option (Grid 12) := box27686_7_gram621_rightRows.map Grid.ofRows
private theorem box27686_7_gram621_right_eq : splitChild? row27686Orientation.signs box27686_7_gram621_run0 0 0 3 7 (102731088046997) true = box27686_7_gram621_right := by decide +kernel

private def box27686_7_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram621_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637595417621984096b886a561a5978391838573917381738073a6537653635287a184a198406320978352738173217387a184a14051503184a08490327098308173a073807350736072a37153717031))).map Grid.toRows)
private def box27686_7_gram622_run0 : Option (Grid 12) := box27686_7_gram622_run0Rows.map Grid.ofRows
private theorem box27686_7_gram622_run0_eq : (box27686_7_gram621_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637595417621984096b886a561a5978391838573917381738073a6537653635287a184a198406320978352738173217387a184a14051503184a08490327098308173a073807350736072a37153717031)) = box27686_7_gram622_run0 := by decide +kernel

private def box27686_7_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram622_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b696758675637595417621984096b886a561a59783))).map Grid.toRows)
private def box27686_7_gram622_run32 : Option (Grid 12) := box27686_7_gram622_run32Rows.map Grid.ofRows
private theorem box27686_7_gram622_run32_eq : (box27686_7_gram622_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b696758675637595417621984096b886a561a59783)) = box27686_7_gram622_run32 := by decide +kernel

private theorem box27686_7_gram622_run : box27686_7_gram621_left.bind (run row27686Orientation.signs 46 0x63b996b8b39898b696758675637595417621984096b886a561a5978391838573917381738073a6537653635287a184a198406320978352738173217387a184a14051503184a08490327098308173a073807350736072a37153717031) = box27686_7_gram622_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b696758675637595417621984096b886a561a5978391838573917381738073a6537653635287a184a198406320978352738173217387a184a14051503184a08490327098308173a073807350736072a37153717031 box27686_7_gram622_run0_eq (box27686_7_gram622_run32_eq)

def box27686_7_gram622 : Tree 12 := .close 46 0x63b996b8b39898b696758675637595417621984096b886a561a5978391838573917381738073a6537653635287a184a198406320978352738173217387a184a14051503184a08490327098308173a073807350736072a37153717031
private theorem box27686_7_gram622_checked : box27686_7_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram621_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram622_run (by decide +kernel)

private def box27686_7_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram621_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375762196b861a5a621862161a5a65363526320607276929672954192a096b882a798408640a97497839183827380736453a072607287a18571a271439098406320527321738073765384a14051503184a084903270632043a7a9838173a07350736072a371637153717031))).map Grid.toRows)
private def box27686_7_gram623_run0 : Option (Grid 12) := box27686_7_gram623_run0Rows.map Grid.ofRows
private theorem box27686_7_gram623_run0_eq : (box27686_7_gram621_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375762196b861a5a621862161a5a65363526320607276929672954192a096b882a798408640a97497839183827380736453a072607287a18571a271439098406320527321738073765384a14051503184a084903270632043a7a9838173a07350736072a371637153717031)) = box27686_7_gram623_run0 := by decide +kernel

private def box27686_7_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram623_run0.bind (run row27686Orientation.signs 28 0x63b996b8b39898b6967586756375762196b861a5a621862161a5a65363526320607276929672954192a096b882a798408640a97497839183))).map Grid.toRows)
private def box27686_7_gram623_run32 : Option (Grid 12) := box27686_7_gram623_run32Rows.map Grid.ofRows
private theorem box27686_7_gram623_run32_eq : (box27686_7_gram623_run0.bind (run row27686Orientation.signs 28 0x63b996b8b39898b6967586756375762196b861a5a621862161a5a65363526320607276929672954192a096b882a798408640a97497839183)) = box27686_7_gram623_run32 := by decide +kernel

private theorem box27686_7_gram623_run : box27686_7_gram621_right.bind (run row27686Orientation.signs 60 0x63b996b8b39898b6967586756375762196b861a5a621862161a5a65363526320607276929672954192a096b882a798408640a97497839183827380736453a072607287a18571a271439098406320527321738073765384a14051503184a084903270632043a7a9838173a07350736072a371637153717031) = box27686_7_gram623_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x63b996b8b39898b6967586756375762196b861a5a621862161a5a65363526320607276929672954192a096b882a798408640a97497839183827380736453a072607287a18571a271439098406320527321738073765384a14051503184a084903270632043a7a9838173a07350736072a371637153717031 box27686_7_gram623_run0_eq (box27686_7_gram623_run32_eq)

def box27686_7_gram623 : Tree 12 := .close 60 0x63b996b8b39898b6967586756375762196b861a5a621862161a5a65363526320607276929672954192a096b882a798408640a97497839183827380736453a072607287a18571a271439098406320527321738073765384a14051503184a084903270632043a7a9838173a07350736072a371637153717031
private theorem box27686_7_gram623_checked : box27686_7_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram621_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram623_run (by decide +kernel)

def box27686_7_gram621 : Tree 12 := .split 13 0x84a7765387a14051983063208173807350736072547175a1a471 3 7 (102731088046997) box27686_7_gram622 box27686_7_gram623
private theorem box27686_7_gram621_checked : box27686_7_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram617_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram621_run box27686_7_gram621_left_eq box27686_7_gram621_right_eq box27686_7_gram622_checked box27686_7_gram623_checked

def box27686_7_gram617 : Tree 12 := .split 4 0x9143327043717031 1 10 (76084880933173) box27686_7_gram618 box27686_7_gram621
private theorem box27686_7_gram617_checked : box27686_7_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram615_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram617_run box27686_7_gram617_left_eq box27686_7_gram617_right_eq box27686_7_gram618_checked box27686_7_gram621_checked

def box27686_7_gram615 : Tree 12 := .split 3 0x923032707031 1 7 (-29110064266603) box27686_7_gram616 box27686_7_gram617
private theorem box27686_7_gram615_checked : box27686_7_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram605_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram615_run box27686_7_gram615_left_eq box27686_7_gram615_right_eq box27686_7_gram616_checked box27686_7_gram617_checked

def box27686_7_gram605 : Tree 12 := .split 2 0x87a175a1 3 7 (96699644592924) box27686_7_gram606 box27686_7_gram615
theorem box27686_7_gram605_checked : box27686_7_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram604_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram605_run box27686_7_gram605_left_eq box27686_7_gram605_right_eq box27686_7_gram606_checked box27686_7_gram615_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
