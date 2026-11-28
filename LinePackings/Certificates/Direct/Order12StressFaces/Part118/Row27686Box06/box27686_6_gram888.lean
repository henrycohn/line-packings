module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram868_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_6_gram888_run0 : Option (Grid 12) := box27686_6_gram888_run0Rows.map Grid.ofRows
private theorem box27686_6_gram888_run0_eq : (box27686_6_gram868_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_6_gram888_run0 := by decide +kernel

private theorem box27686_6_gram888_run : box27686_6_gram868_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_6_gram888_run0 :=
  box27686_6_gram888_run0_eq

private def box27686_6_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram888_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram888_left : Option (Grid 12) := box27686_6_gram888_leftRows.map Grid.ofRows
private theorem box27686_6_gram888_left_eq : splitChild? row27686Orientation.signs box27686_6_gram888_run0 0 0 1 10 (134486167441727) false = box27686_6_gram888_left := by decide +kernel

private def box27686_6_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram888_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram888_right : Option (Grid 12) := box27686_6_gram888_rightRows.map Grid.ofRows
private theorem box27686_6_gram888_right_eq : splitChild? row27686Orientation.signs box27686_6_gram888_run0 0 0 1 10 (134486167441727) true = box27686_6_gram888_right := by decide +kernel

private def box27686_6_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram888_left.bind (run row27686Orientation.signs 3 0x87a154a1a471))).map Grid.toRows)
private def box27686_6_gram889_run0 : Option (Grid 12) := box27686_6_gram889_run0Rows.map Grid.ofRows
private theorem box27686_6_gram889_run0_eq : (box27686_6_gram888_left.bind (run row27686Orientation.signs 3 0x87a154a1a471)) = box27686_6_gram889_run0 := by decide +kernel

private theorem box27686_6_gram889_run : box27686_6_gram888_left.bind (run row27686Orientation.signs 3 0x87a154a1a471) = box27686_6_gram889_run0 :=
  box27686_6_gram889_run0_eq

private def box27686_6_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram889_run0 0 0 3 7 (96392489010586) false).map Grid.toRows)
private def box27686_6_gram889_left : Option (Grid 12) := box27686_6_gram889_leftRows.map Grid.ofRows
private theorem box27686_6_gram889_left_eq : splitChild? row27686Orientation.signs box27686_6_gram889_run0 0 0 3 7 (96392489010586) false = box27686_6_gram889_left := by decide +kernel

private def box27686_6_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram889_run0 0 0 3 7 (96392489010586) true).map Grid.toRows)
private def box27686_6_gram889_right : Option (Grid 12) := box27686_6_gram889_rightRows.map Grid.ofRows
private theorem box27686_6_gram889_right_eq : splitChild? row27686Orientation.signs box27686_6_gram889_run0 0 0 3 7 (96392489010586) true = box27686_6_gram889_right := by decide +kernel

private def box27686_6_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram889_left.bind (run row27686Orientation.signs 7 0x40313270923043a7a273a3717031))).map Grid.toRows)
private def box27686_6_gram890_run0 : Option (Grid 12) := box27686_6_gram890_run0Rows.map Grid.ofRows
private theorem box27686_6_gram890_run0_eq : (box27686_6_gram889_left.bind (run row27686Orientation.signs 7 0x40313270923043a7a273a3717031)) = box27686_6_gram890_run0 := by decide +kernel

private theorem box27686_6_gram890_run : box27686_6_gram889_left.bind (run row27686Orientation.signs 7 0x40313270923043a7a273a3717031) = box27686_6_gram890_run0 :=
  box27686_6_gram890_run0_eq

private def box27686_6_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram890_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram890_left : Option (Grid 12) := box27686_6_gram890_leftRows.map Grid.ofRows
private theorem box27686_6_gram890_left_eq : splitChild? row27686Orientation.signs box27686_6_gram890_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram890_left := by decide +kernel

private def box27686_6_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram890_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram890_right : Option (Grid 12) := box27686_6_gram890_rightRows.map Grid.ofRows
private theorem box27686_6_gram890_right_eq : splitChild? row27686Orientation.signs box27686_6_gram890_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram890_right := by decide +kernel

private def box27686_6_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram890_left.bind (run row27686Orientation.signs 17 0x8193984021738073403184a0327084a787a380a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_6_gram891_run0 : Option (Grid 12) := box27686_6_gram891_run0Rows.map Grid.ofRows
private theorem box27686_6_gram891_run0_eq : (box27686_6_gram890_left.bind (run row27686Orientation.signs 17 0x8193984021738073403184a0327084a787a380a3a0739143a072a471a37143717031)) = box27686_6_gram891_run0 := by decide +kernel

private theorem box27686_6_gram891_run : box27686_6_gram890_left.bind (run row27686Orientation.signs 17 0x8193984021738073403184a0327084a787a380a3a0739143a072a471a37143717031) = box27686_6_gram891_run0 :=
  box27686_6_gram891_run0_eq

private def box27686_6_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram891_run0 0 0 1 10 (122720377213218) false).map Grid.toRows)
private def box27686_6_gram891_left : Option (Grid 12) := box27686_6_gram891_leftRows.map Grid.ofRows
private theorem box27686_6_gram891_left_eq : splitChild? row27686Orientation.signs box27686_6_gram891_run0 0 0 1 10 (122720377213218) false = box27686_6_gram891_left := by decide +kernel

private def box27686_6_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram891_run0 0 0 1 10 (122720377213218) true).map Grid.toRows)
private def box27686_6_gram891_right : Option (Grid 12) := box27686_6_gram891_rightRows.map Grid.ofRows
private theorem box27686_6_gram891_right_eq : splitChild? row27686Orientation.signs box27686_6_gram891_run0 0 0 1 10 (122720377213218) true = box27686_6_gram891_right := by decide +kernel

private def box27686_6_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram891_left.bind (run row27686Orientation.signs 32 0x98b6967596718671762196b861a5a621862161a5a65376929672635292a0632021a7a273827360729840527321737692967284a092a03270a94082a79783975387a19571a051705195415031984084938193a2738073507391435471537143a7a983978387a175a1a471a371))).map Grid.toRows)
private def box27686_6_gram892_run0 : Option (Grid 12) := box27686_6_gram892_run0Rows.map Grid.ofRows
private theorem box27686_6_gram892_run0_eq : (box27686_6_gram891_left.bind (run row27686Orientation.signs 32 0x98b6967596718671762196b861a5a621862161a5a65376929672635292a0632021a7a273827360729840527321737692967284a092a03270a94082a79783975387a19571a051705195415031984084938193a2738073507391435471537143a7a983978387a175a1a471a371)) = box27686_6_gram892_run0 := by decide +kernel

private def box27686_6_gram892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram892_run0.bind (run row27686Orientation.signs 22 0x98b6967596718671762196b861a5a621862161a5a65376929672635292a0632021a7a2738273607298405273))).map Grid.toRows)
private def box27686_6_gram892_run32 : Option (Grid 12) := box27686_6_gram892_run32Rows.map Grid.ofRows
private theorem box27686_6_gram892_run32_eq : (box27686_6_gram892_run0.bind (run row27686Orientation.signs 22 0x98b6967596718671762196b861a5a621862161a5a65376929672635292a0632021a7a2738273607298405273)) = box27686_6_gram892_run32 := by decide +kernel

private theorem box27686_6_gram892_run : box27686_6_gram891_left.bind (run row27686Orientation.signs 54 0x98b6967596718671762196b861a5a621862161a5a65376929672635292a0632021a7a273827360729840527321737692967284a092a03270a94082a79783975387a19571a051705195415031984084938193a2738073507391435471537143a7a983978387a175a1a471a371) = box27686_6_gram892_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b6967596718671762196b861a5a621862161a5a65376929672635292a0632021a7a273827360729840527321737692967284a092a03270a94082a79783975387a19571a051705195415031984084938193a2738073507391435471537143a7a983978387a175a1a471a371 box27686_6_gram892_run0_eq (box27686_6_gram892_run32_eq)

def box27686_6_gram892 : Tree 12 := .close 54 0x98b6967596718671762196b861a5a621862161a5a65376929672635292a0632021a7a273827360729840527321737692967284a092a03270a94082a79783975387a19571a051705195415031984084938193a2738073507391435471537143a7a983978387a175a1a471a371
private theorem box27686_6_gram892_checked : box27686_6_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram891_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram892_run (by decide +kernel)

private def box27686_6_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram891_right.bind (run row27686Orientation.signs 21 0x8176617587a3a372a2717621a3212130321021a761a5a271a6212130321032a721a761a5a27375a1a371))).map Grid.toRows)
private def box27686_6_gram893_run0 : Option (Grid 12) := box27686_6_gram893_run0Rows.map Grid.ofRows
private theorem box27686_6_gram893_run0_eq : (box27686_6_gram891_right.bind (run row27686Orientation.signs 21 0x8176617587a3a372a2717621a3212130321021a761a5a271a6212130321032a721a761a5a27375a1a371)) = box27686_6_gram893_run0 := by decide +kernel

private theorem box27686_6_gram893_run : box27686_6_gram891_right.bind (run row27686Orientation.signs 21 0x8176617587a3a372a2717621a3212130321021a761a5a271a6212130321032a721a761a5a27375a1a371) = box27686_6_gram893_run0 :=
  box27686_6_gram893_run0_eq

def box27686_6_gram893 : Tree 12 := .close 21 0x8176617587a3a372a2717621a3212130321021a761a5a271a6212130321032a721a761a5a27375a1a371
private theorem box27686_6_gram893_checked : box27686_6_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram891_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram893_run (by decide +kernel)

def box27686_6_gram891 : Tree 12 := .split 17 0x8193984021738073403184a0327084a787a380a3a0739143a072a471a37143717031 1 10 (122720377213218) box27686_6_gram892 box27686_6_gram893
private theorem box27686_6_gram891_checked : box27686_6_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram890_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram891_run box27686_6_gram891_left_eq box27686_6_gram891_right_eq box27686_6_gram892_checked box27686_6_gram893_checked

private def box27686_6_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram890_right.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a07380a2a382a3728732867182617621321096b821a78675617587a38573a27382738173a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541854132a097402130321021a7a2739143a07284715371403132a02130321084a743a732a7a974a2732173a073a072607287a175a15471a3714371765197417031))).map Grid.toRows)
private def box27686_6_gram894_run0 : Option (Grid 12) := box27686_6_gram894_run0Rows.map Grid.ofRows
private theorem box27686_6_gram894_run0_eq : (box27686_6_gram890_right.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a07380a2a382a3728732867182617621321096b821a78675617587a38573a27382738173a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541854132a097402130321021a7a2739143a07284715371403132a02130321084a743a732a7a974a2732173a073a072607287a175a15471a3714371765197417031)) = box27686_6_gram894_run0 := by decide +kernel

private def box27686_6_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram894_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a07380a2a382a3728732867182617621321096b821a78675617587a38573a27382738173a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541))).map Grid.toRows)
private def box27686_6_gram894_run32 : Option (Grid 12) := box27686_6_gram894_run32Rows.map Grid.ofRows
private theorem box27686_6_gram894_run32_eq : (box27686_6_gram894_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a380a3a07380a2a382a3728732867182617621321096b821a78675617587a38573a27382738173a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541)) = box27686_6_gram894_run32 := by decide +kernel

private def box27686_6_gram894_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram894_run32.bind (run row27686Orientation.signs 22 0x409884a798b6967587a380a3a07380a2a382a3728732867182617621321096b821a78675617587a38573a273))).map Grid.toRows)
private def box27686_6_gram894_run64 : Option (Grid 12) := box27686_6_gram894_run64Rows.map Grid.ofRows
private theorem box27686_6_gram894_run64_eq : (box27686_6_gram894_run32.bind (run row27686Orientation.signs 22 0x409884a798b6967587a380a3a07380a2a382a3728732867182617621321096b821a78675617587a38573a273)) = box27686_6_gram894_run64 := by decide +kernel

private theorem box27686_6_gram894_run : box27686_6_gram890_right.bind (run row27686Orientation.signs 86 0x409884a798b6967587a380a3a07380a2a382a3728732867182617621321096b821a78675617587a38573a27382738173a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541854132a097402130321021a7a2739143a07284715371403132a02130321084a743a732a7a974a2732173a073a072607287a175a15471a3714371765197417031) = box27686_6_gram894_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x409884a798b6967587a380a3a07380a2a382a3728732867182617621321096b821a78675617587a38573a27382738173a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541854132a097402130321021a7a2739143a07284715371403132a02130321084a743a732a7a974a2732173a073a072607287a175a15471a3714371765197417031 box27686_6_gram894_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x409884a798b6967587a380a3a07380a2a382a3728732867182617621321096b821a78675617587a38573a27382738173a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541 box27686_6_gram894_run32_eq (box27686_6_gram894_run64_eq))

def box27686_6_gram894 : Tree 12 := .close 86 0x409884a798b6967587a380a3a07380a2a382a3728732867182617621321096b821a78675617587a38573a27382738173a37287a18671762198a0a9402130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a3729541854132a097402130321021a7a2739143a07284715371403132a02130321084a743a732a7a974a2732173a073a072607287a175a15471a3714371765197417031
private theorem box27686_6_gram894_checked : box27686_6_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram890_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram894_run (by decide +kernel)

def box27686_6_gram890 : Tree 12 := .split 7 0x40313270923043a7a273a3717031 1 7 (-28594055385151) box27686_6_gram891 box27686_6_gram894
private theorem box27686_6_gram890_checked : box27686_6_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram889_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram890_run box27686_6_gram890_left_eq box27686_6_gram890_right_eq box27686_6_gram891_checked box27686_6_gram894_checked

private def box27686_6_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram889_right.bind (run row27686Orientation.signs 7 0x2130a273327043a732a7a3717031))).map Grid.toRows)
private def box27686_6_gram895_run0 : Option (Grid 12) := box27686_6_gram895_run0Rows.map Grid.ofRows
private theorem box27686_6_gram895_run0_eq : (box27686_6_gram889_right.bind (run row27686Orientation.signs 7 0x2130a273327043a732a7a3717031)) = box27686_6_gram895_run0 := by decide +kernel

private theorem box27686_6_gram895_run : box27686_6_gram889_right.bind (run row27686Orientation.signs 7 0x2130a273327043a732a7a3717031) = box27686_6_gram895_run0 :=
  box27686_6_gram895_run0_eq

private def box27686_6_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram895_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram895_left : Option (Grid 12) := box27686_6_gram895_leftRows.map Grid.ofRows
private theorem box27686_6_gram895_left_eq : splitChild? row27686Orientation.signs box27686_6_gram895_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram895_left := by decide +kernel

private def box27686_6_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram895_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram895_right : Option (Grid 12) := box27686_6_gram895_rightRows.map Grid.ofRows
private theorem box27686_6_gram895_right_eq : splitChild? row27686Orientation.signs box27686_6_gram895_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram895_right := by decide +kernel

private def box27686_6_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram895_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69675637598a3a9839783a3728671a2717621a3212130321021a761a587a3a3729571a271a621213063206120321021a7a271954198a0a9402130321021a78073975354715371a27195414031213032a721a787a3a0739143a072607275a1a4715471a3714371a2717031))).map Grid.toRows)
private def box27686_6_gram896_run0 : Option (Grid 12) := box27686_6_gram896_run0Rows.map Grid.ofRows
private theorem box27686_6_gram896_run0_eq : (box27686_6_gram895_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69675637598a3a9839783a3728671a2717621a3212130321021a761a587a3a3729571a271a621213063206120321021a7a271954198a0a9402130321021a78073975354715371a27195414031213032a721a787a3a0739143a072607275a1a4715471a3714371a2717031)) = box27686_6_gram896_run0 := by decide +kernel

private def box27686_6_gram896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram896_run0.bind (run row27686Orientation.signs 24 0x63b8b39898b69675637598a3a9839783a3728671a2717621a3212130321021a761a587a3a3729571a271a62121306320))).map Grid.toRows)
private def box27686_6_gram896_run32 : Option (Grid 12) := box27686_6_gram896_run32Rows.map Grid.ofRows
private theorem box27686_6_gram896_run32_eq : (box27686_6_gram896_run0.bind (run row27686Orientation.signs 24 0x63b8b39898b69675637598a3a9839783a3728671a2717621a3212130321021a761a587a3a3729571a271a62121306320)) = box27686_6_gram896_run32 := by decide +kernel

private theorem box27686_6_gram896_run : box27686_6_gram895_left.bind (run row27686Orientation.signs 56 0x63b8b39898b69675637598a3a9839783a3728671a2717621a3212130321021a761a587a3a3729571a271a621213063206120321021a7a271954198a0a9402130321021a78073975354715371a27195414031213032a721a787a3a0739143a072607275a1a4715471a3714371a2717031) = box27686_6_gram896_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b8b39898b69675637598a3a9839783a3728671a2717621a3212130321021a761a587a3a3729571a271a621213063206120321021a7a271954198a0a9402130321021a78073975354715371a27195414031213032a721a787a3a0739143a072607275a1a4715471a3714371a2717031 box27686_6_gram896_run0_eq (box27686_6_gram896_run32_eq)

def box27686_6_gram896 : Tree 12 := .close 56 0x63b8b39898b69675637598a3a9839783a3728671a2717621a3212130321021a761a587a3a3729571a271a621213063206120321021a7a271954198a0a9402130321021a78073975354715371a27195414031213032a721a787a3a0739143a072607275a1a4715471a3714371a2717031
private theorem box27686_6_gram896_checked : box27686_6_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram895_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram896_run (by decide +kernel)

private def box27686_6_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram895_right.bind (run row27686Orientation.signs 8 0x312021a7a2712130321032a721a7a371))).map Grid.toRows)
private def box27686_6_gram897_run0 : Option (Grid 12) := box27686_6_gram897_run0Rows.map Grid.ofRows
private theorem box27686_6_gram897_run0_eq : (box27686_6_gram895_right.bind (run row27686Orientation.signs 8 0x312021a7a2712130321032a721a7a371)) = box27686_6_gram897_run0 := by decide +kernel

private theorem box27686_6_gram897_run : box27686_6_gram895_right.bind (run row27686Orientation.signs 8 0x312021a7a2712130321032a721a7a371) = box27686_6_gram897_run0 :=
  box27686_6_gram897_run0_eq

def box27686_6_gram897 : Tree 12 := .close 8 0x312021a7a2712130321032a721a7a371
private theorem box27686_6_gram897_checked : box27686_6_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram895_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram897_run (by decide +kernel)

def box27686_6_gram895 : Tree 12 := .split 7 0x2130a273327043a732a7a3717031 1 7 (-28594055385151) box27686_6_gram896 box27686_6_gram897
private theorem box27686_6_gram895_checked : box27686_6_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram889_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram895_run box27686_6_gram895_left_eq box27686_6_gram895_right_eq box27686_6_gram896_checked box27686_6_gram897_checked

def box27686_6_gram889 : Tree 12 := .split 3 0x87a154a1a471 3 7 (96392489010586) box27686_6_gram890 box27686_6_gram895
private theorem box27686_6_gram889_checked : box27686_6_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram888_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram889_run box27686_6_gram889_left_eq box27686_6_gram889_right_eq box27686_6_gram890_checked box27686_6_gram895_checked

private def box27686_6_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram888_right.bind (run row27686Orientation.signs 31 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a2712130321021a7a271213032a721a7a273a371))).map Grid.toRows)
private def box27686_6_gram898_run0 : Option (Grid 12) := box27686_6_gram898_run0Rows.map Grid.ofRows
private theorem box27686_6_gram898_run0_eq : (box27686_6_gram888_right.bind (run row27686Orientation.signs 31 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a2712130321021a7a271213032a721a7a273a371)) = box27686_6_gram898_run0 := by decide +kernel

private theorem box27686_6_gram898_run : box27686_6_gram888_right.bind (run row27686Orientation.signs 31 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a2712130321021a7a271213032a721a7a273a371) = box27686_6_gram898_run0 :=
  box27686_6_gram898_run0_eq

def box27686_6_gram898 : Tree 12 := .close 31 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a2712130321021a7a271213032a721a7a273a371
private theorem box27686_6_gram898_checked : box27686_6_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram888_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram898_run (by decide +kernel)

def box27686_6_gram888 : Tree 12 := .split 2 0x32707031 1 10 (134486167441727) box27686_6_gram889 box27686_6_gram898
theorem box27686_6_gram888_checked : box27686_6_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram868_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram888_run box27686_6_gram888_left_eq box27686_6_gram888_right_eq box27686_6_gram889_checked box27686_6_gram898_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
