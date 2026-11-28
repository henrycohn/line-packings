module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1735_right.bind (run row27686Orientation.signs 2 0x61a5a471))).map Grid.toRows)
private def box27686_21_gram1763_run0 : Option (Grid 12) := box27686_21_gram1763_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1763_run0_eq : (box27686_21_gram1735_right.bind (run row27686Orientation.signs 2 0x61a5a471)) = box27686_21_gram1763_run0 := by decide +kernel

private theorem box27686_21_gram1763_run : box27686_21_gram1735_right.bind (run row27686Orientation.signs 2 0x61a5a471) = box27686_21_gram1763_run0 :=
  box27686_21_gram1763_run0_eq

private def box27686_21_gram1763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1763_run0 0 0 3 7 (101062625376039) false).map Grid.toRows)
private def box27686_21_gram1763_left : Option (Grid 12) := box27686_21_gram1763_leftRows.map Grid.ofRows
private theorem box27686_21_gram1763_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1763_run0 0 0 3 7 (101062625376039) false = box27686_21_gram1763_left := by decide +kernel

private def box27686_21_gram1763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1763_run0 0 0 3 7 (101062625376039) true).map Grid.toRows)
private def box27686_21_gram1763_right : Option (Grid 12) := box27686_21_gram1763_rightRows.map Grid.ofRows
private theorem box27686_21_gram1763_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1763_run0 0 0 3 7 (101062625376039) true = box27686_21_gram1763_right := by decide +kernel

private def box27686_21_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1763_left.bind (run row27686Orientation.signs 5 0x327043a7a273a3717031))).map Grid.toRows)
private def box27686_21_gram1764_run0 : Option (Grid 12) := box27686_21_gram1764_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1764_run0_eq : (box27686_21_gram1763_left.bind (run row27686Orientation.signs 5 0x327043a7a273a3717031)) = box27686_21_gram1764_run0 := by decide +kernel

private theorem box27686_21_gram1764_run : box27686_21_gram1763_left.bind (run row27686Orientation.signs 5 0x327043a7a273a3717031) = box27686_21_gram1764_run0 :=
  box27686_21_gram1764_run0_eq

private def box27686_21_gram1764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1764_run0 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1764_left : Option (Grid 12) := box27686_21_gram1764_leftRows.map Grid.ofRows
private theorem box27686_21_gram1764_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1764_run0 0 0 1 7 (-59244553927813) false = box27686_21_gram1764_left := by decide +kernel

private def box27686_21_gram1764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1764_run0 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1764_right : Option (Grid 12) := box27686_21_gram1764_rightRows.map Grid.ofRows
private theorem box27686_21_gram1764_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1764_run0 0 0 1 7 (-59244553927813) true = box27686_21_gram1764_right := by decide +kernel

private def box27686_21_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1764_left.bind (run row27686Orientation.signs 13 0x2130327053717051543132a78073507375a1a371437175317031))).map Grid.toRows)
private def box27686_21_gram1765_run0 : Option (Grid 12) := box27686_21_gram1765_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1765_run0_eq : (box27686_21_gram1764_left.bind (run row27686Orientation.signs 13 0x2130327053717051543132a78073507375a1a371437175317031)) = box27686_21_gram1765_run0 := by decide +kernel

private theorem box27686_21_gram1765_run : box27686_21_gram1764_left.bind (run row27686Orientation.signs 13 0x2130327053717051543132a78073507375a1a371437175317031) = box27686_21_gram1765_run0 :=
  box27686_21_gram1765_run0_eq

private def box27686_21_gram1765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1765_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1765_left : Option (Grid 12) := box27686_21_gram1765_leftRows.map Grid.ofRows
private theorem box27686_21_gram1765_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1765_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1765_left := by decide +kernel

private def box27686_21_gram1765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1765_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1765_right : Option (Grid 12) := box27686_21_gram1765_rightRows.map Grid.ofRows
private theorem box27686_21_gram1765_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1765_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1765_right := by decide +kernel

private def box27686_21_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1765_left.bind (run row27686Orientation.signs 32 0xa283826186b996b898b661a59675a6718621762182a032a086b9957696756175819395439571a271762198a0a940213043a732a761a59143a3514351a0515031a6213270974061a5975354715371a451705154314031a62143a775a1a471a371a271))).map Grid.toRows)
private def box27686_21_gram1766_run0 : Option (Grid 12) := box27686_21_gram1766_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1766_run0_eq : (box27686_21_gram1765_left.bind (run row27686Orientation.signs 32 0xa283826186b996b898b661a59675a6718621762182a032a086b9957696756175819395439571a271762198a0a940213043a732a761a59143a3514351a0515031a6213270974061a5975354715371a451705154314031a62143a775a1a471a371a271)) = box27686_21_gram1766_run0 := by decide +kernel

private def box27686_21_gram1766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1766_run0.bind (run row27686Orientation.signs 17 0xa283826186b996b898b661a59675a6718621762182a032a086b99576967561758193))).map Grid.toRows)
private def box27686_21_gram1766_run32 : Option (Grid 12) := box27686_21_gram1766_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1766_run32_eq : (box27686_21_gram1766_run0.bind (run row27686Orientation.signs 17 0xa283826186b996b898b661a59675a6718621762182a032a086b99576967561758193)) = box27686_21_gram1766_run32 := by decide +kernel

private theorem box27686_21_gram1766_run : box27686_21_gram1765_left.bind (run row27686Orientation.signs 49 0xa283826186b996b898b661a59675a6718621762182a032a086b9957696756175819395439571a271762198a0a940213043a732a761a59143a3514351a0515031a6213270974061a5975354715371a451705154314031a62143a775a1a471a371a271) = box27686_21_gram1766_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa283826186b996b898b661a59675a6718621762182a032a086b9957696756175819395439571a271762198a0a940213043a732a761a59143a3514351a0515031a6213270974061a5975354715371a451705154314031a62143a775a1a471a371a271 box27686_21_gram1766_run0_eq (box27686_21_gram1766_run32_eq)

def box27686_21_gram1766 : Tree 12 := .close 49 0xa283826186b996b898b661a59675a6718621762182a032a086b9957696756175819395439571a271762198a0a940213043a732a761a59143a3514351a0515031a6213270974061a5975354715371a451705154314031a62143a775a1a471a371a271
private theorem box27686_21_gram1766_checked : box27686_21_gram1766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1765_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1766_run (by decide +kernel)

private def box27686_21_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1765_right.bind (run row27686Orientation.signs 16 0x42a74271a4515431432121303210217442714231213042a732a7a273a451a351))).map Grid.toRows)
private def box27686_21_gram1767_run0 : Option (Grid 12) := box27686_21_gram1767_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1767_run0_eq : (box27686_21_gram1765_right.bind (run row27686Orientation.signs 16 0x42a74271a4515431432121303210217442714231213042a732a7a273a451a351)) = box27686_21_gram1767_run0 := by decide +kernel

private theorem box27686_21_gram1767_run : box27686_21_gram1765_right.bind (run row27686Orientation.signs 16 0x42a74271a4515431432121303210217442714231213042a732a7a273a451a351) = box27686_21_gram1767_run0 :=
  box27686_21_gram1767_run0_eq

def box27686_21_gram1767 : Tree 12 := .close 16 0x42a74271a4515431432121303210217442714231213042a732a7a273a451a351
private theorem box27686_21_gram1767_checked : box27686_21_gram1767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1765_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1767_run (by decide +kernel)

def box27686_21_gram1765 : Tree 12 := .split 13 0x2130327053717051543132a78073507375a1a371437175317031 1 10 (150695091889019) box27686_21_gram1766 box27686_21_gram1767
private theorem box27686_21_gram1765_checked : box27686_21_gram1765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1764_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1765_run box27686_21_gram1765_left_eq box27686_21_gram1765_right_eq box27686_21_gram1766_checked box27686_21_gram1767_checked

private def box27686_21_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1764_right.bind (run row27686Orientation.signs 21 0x764221746472a2714271213042a7a273a0739541423140313270213032a79143a4715471a37143717031))).map Grid.toRows)
private def box27686_21_gram1768_run0 : Option (Grid 12) := box27686_21_gram1768_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1768_run0_eq : (box27686_21_gram1764_right.bind (run row27686Orientation.signs 21 0x764221746472a2714271213042a7a273a0739541423140313270213032a79143a4715471a37143717031)) = box27686_21_gram1768_run0 := by decide +kernel

private theorem box27686_21_gram1768_run : box27686_21_gram1764_right.bind (run row27686Orientation.signs 21 0x764221746472a2714271213042a7a273a0739541423140313270213032a79143a4715471a37143717031) = box27686_21_gram1768_run0 :=
  box27686_21_gram1768_run0_eq

private def box27686_21_gram1768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1768_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1768_left : Option (Grid 12) := box27686_21_gram1768_leftRows.map Grid.ofRows
private theorem box27686_21_gram1768_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1768_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1768_left := by decide +kernel

private def box27686_21_gram1768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1768_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1768_right : Option (Grid 12) := box27686_21_gram1768_rightRows.map Grid.ofRows
private theorem box27686_21_gram1768_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1768_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1768_right := by decide +kernel

private def box27686_21_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1768_left.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b921a798b661a5967582a3a2738273a372a671867195717621a32198402130321084a721a7617587a380a397539543a372a07254715371a27176212130321021a761a587a175a1a471a271a621))).map Grid.toRows)
private def box27686_21_gram1769_run0 : Option (Grid 12) := box27686_21_gram1769_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1769_run0_eq : (box27686_21_gram1768_left.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b921a798b661a5967582a3a2738273a372a671867195717621a32198402130321084a721a7617587a380a397539543a372a07254715371a27176212130321021a761a587a175a1a471a271a621)) = box27686_21_gram1769_run0 := by decide +kernel

private def box27686_21_gram1769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1769_run0.bind (run row27686Orientation.signs 13 0xa382a372a27182612130321086b921a798b661a5967582a3a273))).map Grid.toRows)
private def box27686_21_gram1769_run32 : Option (Grid 12) := box27686_21_gram1769_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1769_run32_eq : (box27686_21_gram1769_run0.bind (run row27686Orientation.signs 13 0xa382a372a27182612130321086b921a798b661a5967582a3a273)) = box27686_21_gram1769_run32 := by decide +kernel

private theorem box27686_21_gram1769_run : box27686_21_gram1768_left.bind (run row27686Orientation.signs 45 0xa382a372a27182612130321086b921a798b661a5967582a3a2738273a372a671867195717621a32198402130321084a721a7617587a380a397539543a372a07254715371a27176212130321021a761a587a175a1a471a271a621) = box27686_21_gram1769_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa382a372a27182612130321086b921a798b661a5967582a3a2738273a372a671867195717621a32198402130321084a721a7617587a380a397539543a372a07254715371a27176212130321021a761a587a175a1a471a271a621 box27686_21_gram1769_run0_eq (box27686_21_gram1769_run32_eq)

def box27686_21_gram1769 : Tree 12 := .close 45 0xa382a372a27182612130321086b921a798b661a5967582a3a2738273a372a671867195717621a32198402130321084a721a7617587a380a397539543a372a07254715371a27176212130321021a761a587a175a1a471a271a621
private theorem box27686_21_gram1769_checked : box27686_21_gram1769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1768_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1769_run (by decide +kernel)

private def box27686_21_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1768_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_21_gram1770_run0 : Option (Grid 12) := box27686_21_gram1770_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1770_run0_eq : (box27686_21_gram1768_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_21_gram1770_run0 := by decide +kernel

private theorem box27686_21_gram1770_run : box27686_21_gram1768_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_21_gram1770_run0 :=
  box27686_21_gram1770_run0_eq

def box27686_21_gram1770 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_21_gram1770_checked : box27686_21_gram1770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1768_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1770_run (by decide +kernel)

def box27686_21_gram1768 : Tree 12 := .split 21 0x764221746472a2714271213042a7a273a0739541423140313270213032a79143a4715471a37143717031 1 10 (150695091889019) box27686_21_gram1769 box27686_21_gram1770
private theorem box27686_21_gram1768_checked : box27686_21_gram1768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1764_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1768_run box27686_21_gram1768_left_eq box27686_21_gram1768_right_eq box27686_21_gram1769_checked box27686_21_gram1770_checked

def box27686_21_gram1764 : Tree 12 := .split 5 0x327043a7a273a3717031 1 7 (-59244553927813) box27686_21_gram1765 box27686_21_gram1768
private theorem box27686_21_gram1764_checked : box27686_21_gram1764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1763_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1764_run box27686_21_gram1764_left_eq box27686_21_gram1764_right_eq box27686_21_gram1765_checked box27686_21_gram1768_checked

private def box27686_21_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1763_right.bind (run row27686Orientation.signs 7 0x321021303210213032a7a273a371))).map Grid.toRows)
private def box27686_21_gram1771_run0 : Option (Grid 12) := box27686_21_gram1771_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1771_run0_eq : (box27686_21_gram1763_right.bind (run row27686Orientation.signs 7 0x321021303210213032a7a273a371)) = box27686_21_gram1771_run0 := by decide +kernel

private theorem box27686_21_gram1771_run : box27686_21_gram1763_right.bind (run row27686Orientation.signs 7 0x321021303210213032a7a273a371) = box27686_21_gram1771_run0 :=
  box27686_21_gram1771_run0_eq

private def box27686_21_gram1771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1771_run0 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1771_left : Option (Grid 12) := box27686_21_gram1771_leftRows.map Grid.ofRows
private theorem box27686_21_gram1771_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1771_run0 0 0 1 7 (-59244553927813) false = box27686_21_gram1771_left := by decide +kernel

private def box27686_21_gram1771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1771_run0 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1771_right : Option (Grid 12) := box27686_21_gram1771_rightRows.map Grid.ofRows
private theorem box27686_21_gram1771_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1771_run0 0 0 1 7 (-59244553927813) true = box27686_21_gram1771_right := by decide +kernel

private def box27686_21_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1771_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_21_gram1772_run0 : Option (Grid 12) := box27686_21_gram1772_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1772_run0_eq : (box27686_21_gram1771_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_21_gram1772_run0 := by decide +kernel

private theorem box27686_21_gram1772_run : box27686_21_gram1771_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_21_gram1772_run0 :=
  box27686_21_gram1772_run0_eq

def box27686_21_gram1772 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_21_gram1772_checked : box27686_21_gram1772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1771_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1772_run (by decide +kernel)

private def box27686_21_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1771_right.bind (run row27686Orientation.signs 11 0x321021a7a273a3722130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_21_gram1773_run0 : Option (Grid 12) := box27686_21_gram1773_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1773_run0_eq : (box27686_21_gram1771_right.bind (run row27686Orientation.signs 11 0x321021a7a273a3722130321021a7a271213032a7a371)) = box27686_21_gram1773_run0 := by decide +kernel

private theorem box27686_21_gram1773_run : box27686_21_gram1771_right.bind (run row27686Orientation.signs 11 0x321021a7a273a3722130321021a7a271213032a7a371) = box27686_21_gram1773_run0 :=
  box27686_21_gram1773_run0_eq

def box27686_21_gram1773 : Tree 12 := .close 11 0x321021a7a273a3722130321021a7a271213032a7a371
private theorem box27686_21_gram1773_checked : box27686_21_gram1773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1771_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1773_run (by decide +kernel)

def box27686_21_gram1771 : Tree 12 := .split 7 0x321021303210213032a7a273a371 1 7 (-59244553927813) box27686_21_gram1772 box27686_21_gram1773
private theorem box27686_21_gram1771_checked : box27686_21_gram1771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1763_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1771_run box27686_21_gram1771_left_eq box27686_21_gram1771_right_eq box27686_21_gram1772_checked box27686_21_gram1773_checked

def box27686_21_gram1763 : Tree 12 := .split 2 0x61a5a471 3 7 (101062625376039) box27686_21_gram1764 box27686_21_gram1771
theorem box27686_21_gram1763_checked : box27686_21_gram1763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1735_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1763_run box27686_21_gram1763_left_eq box27686_21_gram1763_right_eq box27686_21_gram1764_checked box27686_21_gram1771_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
