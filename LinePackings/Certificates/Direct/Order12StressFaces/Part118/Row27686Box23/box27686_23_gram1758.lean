module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1736_right.bind (run row27686Orientation.signs 4 0x213043a72173a371))).map Grid.toRows)
private def box27686_23_gram1758_run0 : Option (Grid 12) := box27686_23_gram1758_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1758_run0_eq : (box27686_23_gram1736_right.bind (run row27686Orientation.signs 4 0x213043a72173a371)) = box27686_23_gram1758_run0 := by decide +kernel

private theorem box27686_23_gram1758_run : box27686_23_gram1736_right.bind (run row27686Orientation.signs 4 0x213043a72173a371) = box27686_23_gram1758_run0 :=
  box27686_23_gram1758_run0_eq

private def box27686_23_gram1758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1758_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1758_left : Option (Grid 12) := box27686_23_gram1758_leftRows.map Grid.ofRows
private theorem box27686_23_gram1758_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1758_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1758_left := by decide +kernel

private def box27686_23_gram1758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1758_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1758_right : Option (Grid 12) := box27686_23_gram1758_rightRows.map Grid.ofRows
private theorem box27686_23_gram1758_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1758_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1758_right := by decide +kernel

private def box27686_23_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1758_left.bind (run row27686Orientation.signs 6 0x6372a0725371703121303210))).map Grid.toRows)
private def box27686_23_gram1759_run0 : Option (Grid 12) := box27686_23_gram1759_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1759_run0_eq : (box27686_23_gram1758_left.bind (run row27686Orientation.signs 6 0x6372a0725371703121303210)) = box27686_23_gram1759_run0 := by decide +kernel

private theorem box27686_23_gram1759_run : box27686_23_gram1758_left.bind (run row27686Orientation.signs 6 0x6372a0725371703121303210) = box27686_23_gram1759_run0 :=
  box27686_23_gram1759_run0_eq

private def box27686_23_gram1759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1759_run0 0 0 1 10 (128228193209665) false).map Grid.toRows)
private def box27686_23_gram1759_left : Option (Grid 12) := box27686_23_gram1759_leftRows.map Grid.ofRows
private theorem box27686_23_gram1759_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1759_run0 0 0 1 10 (128228193209665) false = box27686_23_gram1759_left := by decide +kernel

private def box27686_23_gram1759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1759_run0 0 0 1 10 (128228193209665) true).map Grid.toRows)
private def box27686_23_gram1759_right : Option (Grid 12) := box27686_23_gram1759_rightRows.map Grid.ofRows
private theorem box27686_23_gram1759_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1759_run0 0 0 1 10 (128228193209665) true = box27686_23_gram1759_right := by decide +kernel

private def box27686_23_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1759_left.bind (run row27686Orientation.signs 15 0x52733210217353715341321043a787a3217387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_23_gram1760_run0 : Option (Grid 12) := box27686_23_gram1760_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1760_run0_eq : (box27686_23_gram1759_left.bind (run row27686Orientation.signs 15 0x52733210217353715341321043a787a3217387a175a154a1a471a3713210)) = box27686_23_gram1760_run0 := by decide +kernel

private theorem box27686_23_gram1760_run : box27686_23_gram1759_left.bind (run row27686Orientation.signs 15 0x52733210217353715341321043a787a3217387a175a154a1a471a3713210) = box27686_23_gram1760_run0 :=
  box27686_23_gram1760_run0_eq

private def box27686_23_gram1760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1760_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1760_left : Option (Grid 12) := box27686_23_gram1760_leftRows.map Grid.ofRows
private theorem box27686_23_gram1760_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1760_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1760_left := by decide +kernel

private def box27686_23_gram1760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1760_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1760_right : Option (Grid 12) := box27686_23_gram1760_rightRows.map Grid.ofRows
private theorem box27686_23_gram1760_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1760_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1760_right := by decide +kernel

private def box27686_23_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1760_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b66175827396719731862176219840321084a7617582738173217380739143904387a140317621321061a587a381732173a65376536352a371537143713270))).map Grid.toRows)
private def box27686_23_gram1761_run0 : Option (Grid 12) := box27686_23_gram1761_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1761_run0_eq : (box27686_23_gram1760_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b66175827396719731862176219840321084a7617582738173217380739143904387a140317621321061a587a381732173a65376536352a371537143713270)) = box27686_23_gram1761_run0 := by decide +kernel

private def box27686_23_gram1761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1761_run0.bind (run row27686Orientation.signs 4 0x8162826186b996b8))).map Grid.toRows)
private def box27686_23_gram1761_run32 : Option (Grid 12) := box27686_23_gram1761_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1761_run32_eq : (box27686_23_gram1761_run0.bind (run row27686Orientation.signs 4 0x8162826186b996b8)) = box27686_23_gram1761_run32 := by decide +kernel

private theorem box27686_23_gram1761_run : box27686_23_gram1760_left.bind (run row27686Orientation.signs 36 0x8162826186b996b898b66175827396719731862176219840321084a7617582738173217380739143904387a140317621321061a587a381732173a65376536352a371537143713270) = box27686_23_gram1761_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x8162826186b996b898b66175827396719731862176219840321084a7617582738173217380739143904387a140317621321061a587a381732173a65376536352a371537143713270 box27686_23_gram1761_run0_eq (box27686_23_gram1761_run32_eq)

def box27686_23_gram1761 : Tree 12 := .close 36 0x8162826186b996b898b66175827396719731862176219840321084a7617582738173217380739143904387a140317621321061a587a381732173a65376536352a371537143713270
private theorem box27686_23_gram1761_checked : box27686_23_gram1761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1760_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1761_run (by decide +kernel)

private def box27686_23_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1760_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175817387a19671973186217621984084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1762_run0 : Option (Grid 12) := box27686_23_gram1762_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1762_run0_eq : (box27686_23_gram1760_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175817387a19671973186217621984084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270)) = box27686_23_gram1762_run0 := by decide +kernel

private def box27686_23_gram1762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1762_run0.bind (run row27686Orientation.signs 5 0x826186b996b898b66175))).map Grid.toRows)
private def box27686_23_gram1762_run32 : Option (Grid 12) := box27686_23_gram1762_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1762_run32_eq : (box27686_23_gram1762_run0.bind (run row27686Orientation.signs 5 0x826186b996b898b66175)) = box27686_23_gram1762_run32 := by decide +kernel

private theorem box27686_23_gram1762_run : box27686_23_gram1760_right.bind (run row27686Orientation.signs 37 0x826186b996b898b66175817387a19671973186217621984084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270) = box27686_23_gram1762_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b898b66175817387a19671973186217621984084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270 box27686_23_gram1762_run0_eq (box27686_23_gram1762_run32_eq)

def box27686_23_gram1762 : Tree 12 := .close 37 0x826186b996b898b66175817387a19671973186217621984084a7617582738173217380739143904387a140317621327043a761a587a381732173a65376536352a3715371437170313270
private theorem box27686_23_gram1762_checked : box27686_23_gram1762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1760_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1762_run (by decide +kernel)

def box27686_23_gram1760 : Tree 12 := .split 15 0x52733210217353715341321043a787a3217387a175a154a1a471a3713210 3 7 (60268909748020) box27686_23_gram1761 box27686_23_gram1762
private theorem box27686_23_gram1760_checked : box27686_23_gram1760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1759_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1760_run box27686_23_gram1760_left_eq box27686_23_gram1760_right_eq box27686_23_gram1761_checked box27686_23_gram1762_checked

private def box27686_23_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1759_right.bind (run row27686Orientation.signs 28 0x32a0a2732173a073705132a0a273a07350737051503132a061a5a273a65376536352537132a0a2735273a073507387a175a1a471a3713210))).map Grid.toRows)
private def box27686_23_gram1763_run0 : Option (Grid 12) := box27686_23_gram1763_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1763_run0_eq : (box27686_23_gram1759_right.bind (run row27686Orientation.signs 28 0x32a0a2732173a073705132a0a273a07350737051503132a061a5a273a65376536352537132a0a2735273a073507387a175a1a471a3713210)) = box27686_23_gram1763_run0 := by decide +kernel

private theorem box27686_23_gram1763_run : box27686_23_gram1759_right.bind (run row27686Orientation.signs 28 0x32a0a2732173a073705132a0a273a07350737051503132a061a5a273a65376536352537132a0a2735273a073507387a175a1a471a3713210) = box27686_23_gram1763_run0 :=
  box27686_23_gram1763_run0_eq

private def box27686_23_gram1763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1763_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1763_left : Option (Grid 12) := box27686_23_gram1763_leftRows.map Grid.ofRows
private theorem box27686_23_gram1763_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1763_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1763_left := by decide +kernel

private def box27686_23_gram1763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1763_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1763_right : Option (Grid 12) := box27686_23_gram1763_rightRows.map Grid.ofRows
private theorem box27686_23_gram1763_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1763_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1763_right := by decide +kernel

private def box27686_23_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1763_left.bind (run row27686Orientation.signs 32 0x8576867587a385a375a3a38276326371826186b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3857381732173807387a182a1967197318621762132a09840617582a3a27382738173217380739143904382a14031762132a084a743a7617587a3a2732173a073a072a3715371437170317621))).map Grid.toRows)
private def box27686_23_gram1764_run0 : Option (Grid 12) := box27686_23_gram1764_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1764_run0_eq : (box27686_23_gram1763_left.bind (run row27686Orientation.signs 32 0x8576867587a385a375a3a38276326371826186b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3857381732173807387a182a1967197318621762132a09840617582a3a27382738173217380739143904382a14031762132a084a743a7617587a3a2732173a073a072a3715371437170317621)) = box27686_23_gram1764_run0 := by decide +kernel

private def box27686_23_gram1764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1764_run0.bind (run row27686Orientation.signs 31 0x8576867587a385a375a3a38276326371826186b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3857381732173807387a182a1))).map Grid.toRows)
private def box27686_23_gram1764_run32 : Option (Grid 12) := box27686_23_gram1764_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1764_run32_eq : (box27686_23_gram1764_run0.bind (run row27686Orientation.signs 31 0x8576867587a385a375a3a38276326371826186b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3857381732173807387a182a1)) = box27686_23_gram1764_run32 := by decide +kernel

private theorem box27686_23_gram1764_run : box27686_23_gram1763_left.bind (run row27686Orientation.signs 63 0x8576867587a385a375a3a38276326371826186b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3857381732173807387a182a1967197318621762132a09840617582a3a27382738173217380739143904382a14031762132a084a743a7617587a3a2732173a073a072a3715371437170317621) = box27686_23_gram1764_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x8576867587a385a375a3a38276326371826186b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3857381732173807387a182a1967197318621762132a09840617582a3a27382738173217380739143904382a14031762132a084a743a7617587a3a2732173a073a072a3715371437170317621 box27686_23_gram1764_run0_eq (box27686_23_gram1764_run32_eq)

def box27686_23_gram1764 : Tree 12 := .close 63 0x8576867587a385a375a3a38276326371826186b963b996b8b39898b66175967186217621984086b996b884a798b6617582a3857381732173807387a182a1967197318621762132a09840617582a3a27382738173217380739143904382a14031762132a084a743a7617587a3a2732173a073a072a3715371437170317621
private theorem box27686_23_gram1764_checked : box27686_23_gram1764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1763_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1764_run (by decide +kernel)

private def box27686_23_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1763_right.bind (run row27686Orientation.signs 32 0x218682a3a27381732173a38287328261862186b996b898b6617582a3967197318621762198a032a0a9406175a273827381732173a0738073914382a1705150314031762132a043a7617587a3a2732173a073a072a3715371437170317621))).map Grid.toRows)
private def box27686_23_gram1765_run0 : Option (Grid 12) := box27686_23_gram1765_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1765_run0_eq : (box27686_23_gram1763_right.bind (run row27686Orientation.signs 32 0x218682a3a27381732173a38287328261862186b996b898b6617582a3967197318621762198a032a0a9406175a273827381732173a0738073914382a1705150314031762132a043a7617587a3a2732173a073a072a3715371437170317621)) = box27686_23_gram1765_run0 := by decide +kernel

private def box27686_23_gram1765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1765_run0.bind (run row27686Orientation.signs 15 0x218682a3a27381732173a38287328261862186b996b898b6617582a39671))).map Grid.toRows)
private def box27686_23_gram1765_run32 : Option (Grid 12) := box27686_23_gram1765_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1765_run32_eq : (box27686_23_gram1765_run0.bind (run row27686Orientation.signs 15 0x218682a3a27381732173a38287328261862186b996b898b6617582a39671)) = box27686_23_gram1765_run32 := by decide +kernel

private theorem box27686_23_gram1765_run : box27686_23_gram1763_right.bind (run row27686Orientation.signs 47 0x218682a3a27381732173a38287328261862186b996b898b6617582a3967197318621762198a032a0a9406175a273827381732173a0738073914382a1705150314031762132a043a7617587a3a2732173a073a072a3715371437170317621) = box27686_23_gram1765_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x218682a3a27381732173a38287328261862186b996b898b6617582a3967197318621762198a032a0a9406175a273827381732173a0738073914382a1705150314031762132a043a7617587a3a2732173a073a072a3715371437170317621 box27686_23_gram1765_run0_eq (box27686_23_gram1765_run32_eq)

def box27686_23_gram1765 : Tree 12 := .close 47 0x218682a3a27381732173a38287328261862186b996b898b6617582a3967197318621762198a032a0a9406175a273827381732173a0738073914382a1705150314031762132a043a7617587a3a2732173a073a072a3715371437170317621
private theorem box27686_23_gram1765_checked : box27686_23_gram1765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1763_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1765_run (by decide +kernel)

def box27686_23_gram1763 : Tree 12 := .split 28 0x32a0a2732173a073705132a0a273a07350737051503132a061a5a273a65376536352537132a0a2735273a073507387a175a1a471a3713210 3 7 (60268909748020) box27686_23_gram1764 box27686_23_gram1765
private theorem box27686_23_gram1763_checked : box27686_23_gram1763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1759_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1763_run box27686_23_gram1763_left_eq box27686_23_gram1763_right_eq box27686_23_gram1764_checked box27686_23_gram1765_checked

def box27686_23_gram1759 : Tree 12 := .split 6 0x6372a0725371703121303210 1 10 (128228193209665) box27686_23_gram1760 box27686_23_gram1763
private theorem box27686_23_gram1759_checked : box27686_23_gram1759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1758_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1759_run box27686_23_gram1759_left_eq box27686_23_gram1759_right_eq box27686_23_gram1760_checked box27686_23_gram1763_checked

private def box27686_23_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1758_right.bind (run row27686Orientation.signs 27 0x762121303210213032102130321061a52173a6537653635253716320321052732173a072607275a15471a37153714371703121303210))).map Grid.toRows)
private def box27686_23_gram1766_run0 : Option (Grid 12) := box27686_23_gram1766_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1766_run0_eq : (box27686_23_gram1758_right.bind (run row27686Orientation.signs 27 0x762121303210213032102130321061a52173a6537653635253716320321052732173a072607275a15471a37153714371703121303210)) = box27686_23_gram1766_run0 := by decide +kernel

private theorem box27686_23_gram1766_run : box27686_23_gram1758_right.bind (run row27686Orientation.signs 27 0x762121303210213032102130321061a52173a6537653635253716320321052732173a072607275a15471a37153714371703121303210) = box27686_23_gram1766_run0 :=
  box27686_23_gram1766_run0_eq

private def box27686_23_gram1766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1766_run0 0 0 1 10 (128228193209665) false).map Grid.toRows)
private def box27686_23_gram1766_left : Option (Grid 12) := box27686_23_gram1766_leftRows.map Grid.ofRows
private theorem box27686_23_gram1766_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1766_run0 0 0 1 10 (128228193209665) false = box27686_23_gram1766_left := by decide +kernel

private def box27686_23_gram1766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1766_run0 0 0 1 10 (128228193209665) true).map Grid.toRows)
private def box27686_23_gram1766_right : Option (Grid 12) := box27686_23_gram1766_rightRows.map Grid.ofRows
private theorem box27686_23_gram1766_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1766_run0 0 0 1 10 (128228193209665) true = box27686_23_gram1766_right := by decide +kernel

private def box27686_23_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1766_left.bind (run row27686Orientation.signs 6 0x617587a375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1767_run0 : Option (Grid 12) := box27686_23_gram1767_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1767_run0_eq : (box27686_23_gram1766_left.bind (run row27686Orientation.signs 6 0x617587a375a154a1a471a371)) = box27686_23_gram1767_run0 := by decide +kernel

private theorem box27686_23_gram1767_run : box27686_23_gram1766_left.bind (run row27686Orientation.signs 6 0x617587a375a154a1a471a371) = box27686_23_gram1767_run0 :=
  box27686_23_gram1767_run0_eq

private def box27686_23_gram1767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1767_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1767_left : Option (Grid 12) := box27686_23_gram1767_leftRows.map Grid.ofRows
private theorem box27686_23_gram1767_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1767_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1767_left := by decide +kernel

private def box27686_23_gram1767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1767_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1767_right : Option (Grid 12) := box27686_23_gram1767_rightRows.map Grid.ofRows
private theorem box27686_23_gram1767_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1767_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1767_right := by decide +kernel

private def box27686_23_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1767_left.bind (run row27686Orientation.signs 32 0x218661a5a6858675617587a385a375a382a381a3a273a3828261854186b996b898b66175857396718471862176219840321096b898b6967561759574a2738273817321738073975387a184a19671826195419731862176219840321084a761758273817321738073914387a1403176212130321043a787a381732173a37153717031))).map Grid.toRows)
private def box27686_23_gram1768_run0 : Option (Grid 12) := box27686_23_gram1768_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1768_run0_eq : (box27686_23_gram1767_left.bind (run row27686Orientation.signs 32 0x218661a5a6858675617587a385a375a382a381a3a273a3828261854186b996b898b66175857396718471862176219840321096b898b6967561759574a2738273817321738073975387a184a19671826195419731862176219840321084a761758273817321738073914387a1403176212130321043a787a381732173a37153717031)) = box27686_23_gram1768_run0 := by decide +kernel

private def box27686_23_gram1768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1768_run0.bind (run row27686Orientation.signs 32 0x218661a5a6858675617587a385a375a382a381a3a273a3828261854186b996b898b66175857396718471862176219840321096b898b6967561759574a27382738173))).map Grid.toRows)
private def box27686_23_gram1768_run32 : Option (Grid 12) := box27686_23_gram1768_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1768_run32_eq : (box27686_23_gram1768_run0.bind (run row27686Orientation.signs 32 0x218661a5a6858675617587a385a375a382a381a3a273a3828261854186b996b898b66175857396718471862176219840321096b898b6967561759574a27382738173)) = box27686_23_gram1768_run32 := by decide +kernel

private def box27686_23_gram1768_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1768_run32.bind (run row27686Orientation.signs 1 0x2186))).map Grid.toRows)
private def box27686_23_gram1768_run64 : Option (Grid 12) := box27686_23_gram1768_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1768_run64_eq : (box27686_23_gram1768_run32.bind (run row27686Orientation.signs 1 0x2186)) = box27686_23_gram1768_run64 := by decide +kernel

private theorem box27686_23_gram1768_run : box27686_23_gram1767_left.bind (run row27686Orientation.signs 65 0x218661a5a6858675617587a385a375a382a381a3a273a3828261854186b996b898b66175857396718471862176219840321096b898b6967561759574a2738273817321738073975387a184a19671826195419731862176219840321084a761758273817321738073914387a1403176212130321043a787a381732173a37153717031) = box27686_23_gram1768_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x218661a5a6858675617587a385a375a382a381a3a273a3828261854186b996b898b66175857396718471862176219840321096b898b6967561759574a2738273817321738073975387a184a19671826195419731862176219840321084a761758273817321738073914387a1403176212130321043a787a381732173a37153717031 box27686_23_gram1768_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x218661a5a6858675617587a385a375a382a381a3a273a3828261854186b996b898b66175857396718471862176219840321096b898b6967561759574a27382738173 box27686_23_gram1768_run32_eq (box27686_23_gram1768_run64_eq))

def box27686_23_gram1768 : Tree 12 := .close 65 0x218661a5a6858675617587a385a375a382a381a3a273a3828261854186b996b898b66175857396718471862176219840321096b898b6967561759574a2738273817321738073975387a184a19671826195419731862176219840321084a761758273817321738073914387a1403176212130321043a787a381732173a37153717031
private theorem box27686_23_gram1768_checked : box27686_23_gram1768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1767_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1768_run (by decide +kernel)

private def box27686_23_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1767_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b696756175827386717621984096b898b6967581732173975387a184a1967186719541973176219840321084a76175817321738073914387a140317621321043a787a381732173a37143717031))).map Grid.toRows)
private def box27686_23_gram1769_run0 : Option (Grid 12) := box27686_23_gram1769_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1769_run0_eq : (box27686_23_gram1767_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b696756175827386717621984096b898b6967581732173975387a184a1967186719541973176219840321084a76175817321738073914387a140317621321043a787a381732173a37143717031)) = box27686_23_gram1769_run0 := by decide +kernel

private def box27686_23_gram1769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1769_run0.bind (run row27686Orientation.signs 11 0x8162826186b996b898b6967561758273867176219840))).map Grid.toRows)
private def box27686_23_gram1769_run32 : Option (Grid 12) := box27686_23_gram1769_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1769_run32_eq : (box27686_23_gram1769_run0.bind (run row27686Orientation.signs 11 0x8162826186b996b898b6967561758273867176219840)) = box27686_23_gram1769_run32 := by decide +kernel

private theorem box27686_23_gram1769_run : box27686_23_gram1767_right.bind (run row27686Orientation.signs 43 0x8162826186b996b898b696756175827386717621984096b898b6967581732173975387a184a1967186719541973176219840321084a76175817321738073914387a140317621321043a787a381732173a37143717031) = box27686_23_gram1769_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8162826186b996b898b696756175827386717621984096b898b6967581732173975387a184a1967186719541973176219840321084a76175817321738073914387a140317621321043a787a381732173a37143717031 box27686_23_gram1769_run0_eq (box27686_23_gram1769_run32_eq)

def box27686_23_gram1769 : Tree 12 := .close 43 0x8162826186b996b898b696756175827386717621984096b898b6967581732173975387a184a1967186719541973176219840321084a76175817321738073914387a140317621321043a787a381732173a37143717031
private theorem box27686_23_gram1769_checked : box27686_23_gram1769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1767_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1769_run (by decide +kernel)

def box27686_23_gram1767 : Tree 12 := .split 6 0x617587a375a154a1a471a371 3 7 (60268909748020) box27686_23_gram1768 box27686_23_gram1769
private theorem box27686_23_gram1767_checked : box27686_23_gram1767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1766_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1767_run box27686_23_gram1767_left_eq box27686_23_gram1767_right_eq box27686_23_gram1768_checked box27686_23_gram1769_checked

private def box27686_23_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1766_right.bind (run row27686Orientation.signs 12 0x32a06175a273537132a0a273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1770_run0 : Option (Grid 12) := box27686_23_gram1770_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1770_run0_eq : (box27686_23_gram1766_right.bind (run row27686Orientation.signs 12 0x32a06175a273537132a0a273a07387a175a154a1a471a371)) = box27686_23_gram1770_run0 := by decide +kernel

private theorem box27686_23_gram1770_run : box27686_23_gram1766_right.bind (run row27686Orientation.signs 12 0x32a06175a273537132a0a273a07387a175a154a1a471a371) = box27686_23_gram1770_run0 :=
  box27686_23_gram1770_run0_eq

private def box27686_23_gram1770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1770_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1770_left : Option (Grid 12) := box27686_23_gram1770_leftRows.map Grid.ofRows
private theorem box27686_23_gram1770_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1770_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1770_left := by decide +kernel

private def box27686_23_gram1770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1770_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1770_right : Option (Grid 12) := box27686_23_gram1770_rightRows.map Grid.ofRows
private theorem box27686_23_gram1770_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1770_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1770_right := by decide +kernel

private def box27686_23_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1770_left.bind (run row27686Orientation.signs 13 0x32a0a940a27382738173403132a043a787a3a073a072a3717031))).map Grid.toRows)
private def box27686_23_gram1771_run0 : Option (Grid 12) := box27686_23_gram1771_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1771_run0_eq : (box27686_23_gram1770_left.bind (run row27686Orientation.signs 13 0x32a0a940a27382738173403132a043a787a3a073a072a3717031)) = box27686_23_gram1771_run0 := by decide +kernel

private theorem box27686_23_gram1771_run : box27686_23_gram1770_left.bind (run row27686Orientation.signs 13 0x32a0a940a27382738173403132a043a787a3a073a072a3717031) = box27686_23_gram1771_run0 :=
  box27686_23_gram1771_run0_eq

private def box27686_23_gram1771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1771_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1771_left : Option (Grid 12) := box27686_23_gram1771_leftRows.map Grid.ofRows
private theorem box27686_23_gram1771_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1771_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1771_left := by decide +kernel

private def box27686_23_gram1771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1771_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1771_right : Option (Grid 12) := box27686_23_gram1771_rightRows.map Grid.ofRows
private theorem box27686_23_gram1771_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1771_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1771_right := by decide +kernel

private def box27686_23_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1771_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69671637197318621762198a0617582a380a3a27381732173a073807391439043a371437170317621))).map Grid.toRows)
private def box27686_23_gram1772_run0 : Option (Grid 12) := box27686_23_gram1772_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1772_run0_eq : (box27686_23_gram1771_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69671637197318621762198a0617582a380a3a27381732173a073807391439043a371437170317621)) = box27686_23_gram1772_run0 := by decide +kernel

private theorem box27686_23_gram1772_run : box27686_23_gram1771_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69671637197318621762198a0617582a380a3a27381732173a073807391439043a371437170317621) = box27686_23_gram1772_run0 :=
  box27686_23_gram1772_run0_eq

def box27686_23_gram1772 : Tree 12 := .close 24 0x63b996b8b39898b69671637197318621762198a0617582a380a3a27381732173a073807391439043a371437170317621
private theorem box27686_23_gram1772_checked : box27686_23_gram1772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1771_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1772_run (by decide +kernel)

private def box27686_23_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1771_right.bind (run row27686Orientation.signs 32 0x81b991b898b6b17686a596756175b79485a3b1938573817397539143a372b16275a1b781a6715371954153419731762198a032a0a94043a7b1756175b384a17487a384a390a380a3b783a27381732173a07380739143a07287a175a1a4715471a371437170317621))).map Grid.toRows)
private def box27686_23_gram1773_run0 : Option (Grid 12) := box27686_23_gram1773_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1773_run0_eq : (box27686_23_gram1771_right.bind (run row27686Orientation.signs 32 0x81b991b898b6b17686a596756175b79485a3b1938573817397539143a372b16275a1b781a6715371954153419731762198a032a0a94043a7b1756175b384a17487a384a390a380a3b783a27381732173a07380739143a07287a175a1a4715471a371437170317621)) = box27686_23_gram1773_run0 := by decide +kernel

private def box27686_23_gram1773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1773_run0.bind (run row27686Orientation.signs 20 0x81b991b898b6b17686a596756175b79485a3b1938573817397539143a372b16275a1b781a6715371))).map Grid.toRows)
private def box27686_23_gram1773_run32 : Option (Grid 12) := box27686_23_gram1773_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1773_run32_eq : (box27686_23_gram1773_run0.bind (run row27686Orientation.signs 20 0x81b991b898b6b17686a596756175b79485a3b1938573817397539143a372b16275a1b781a6715371)) = box27686_23_gram1773_run32 := by decide +kernel

private theorem box27686_23_gram1773_run : box27686_23_gram1771_right.bind (run row27686Orientation.signs 52 0x81b991b898b6b17686a596756175b79485a3b1938573817397539143a372b16275a1b781a6715371954153419731762198a032a0a94043a7b1756175b384a17487a384a390a380a3b783a27381732173a07380739143a07287a175a1a4715471a371437170317621) = box27686_23_gram1773_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x81b991b898b6b17686a596756175b79485a3b1938573817397539143a372b16275a1b781a6715371954153419731762198a032a0a94043a7b1756175b384a17487a384a390a380a3b783a27381732173a07380739143a07287a175a1a4715471a371437170317621 box27686_23_gram1773_run0_eq (box27686_23_gram1773_run32_eq)

def box27686_23_gram1773 : Tree 12 := .close 52 0x81b991b898b6b17686a596756175b79485a3b1938573817397539143a372b16275a1b781a6715371954153419731762198a032a0a94043a7b1756175b384a17487a384a390a380a3b783a27381732173a07380739143a07287a175a1a4715471a371437170317621
private theorem box27686_23_gram1773_checked : box27686_23_gram1773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1771_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1773_run (by decide +kernel)

def box27686_23_gram1771 : Tree 12 := .split 13 0x32a0a940a27382738173403132a043a787a3a073a072a3717031 1 7 (-31734926331189) box27686_23_gram1772 box27686_23_gram1773
private theorem box27686_23_gram1771_checked : box27686_23_gram1771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1770_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1771_run box27686_23_gram1771_left_eq box27686_23_gram1771_right_eq box27686_23_gram1772_checked box27686_23_gram1773_checked

private def box27686_23_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1770_right.bind (run row27686Orientation.signs 32 0x409884a798b69675957487a395a375a390a380a3a073a382a372873282618621762132a0a940984086b996b884a798b6617587a382a3a27381732173a07380739753a37287a19671954197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a1954153414031762132a043a787a3a2732173a073a072a37143717031))).map Grid.toRows)
private def box27686_23_gram1774_run0 : Option (Grid 12) := box27686_23_gram1774_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1774_run0_eq : (box27686_23_gram1770_right.bind (run row27686Orientation.signs 32 0x409884a798b69675957487a395a375a390a380a3a073a382a372873282618621762132a0a940984086b996b884a798b6617587a382a3a27381732173a07380739753a37287a19671954197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a1954153414031762132a043a787a3a2732173a073a072a37143717031)) = box27686_23_gram1774_run0 := by decide +kernel

private def box27686_23_gram1774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1774_run0.bind (run row27686Orientation.signs 32 0x409884a798b69675957487a395a375a390a380a3a073a382a372873282618621762132a0a940984086b996b884a798b6617587a382a3a27381732173a07380739753a37287a196719541973186217621))).map Grid.toRows)
private def box27686_23_gram1774_run32 : Option (Grid 12) := box27686_23_gram1774_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1774_run32_eq : (box27686_23_gram1774_run0.bind (run row27686Orientation.signs 32 0x409884a798b69675957487a395a375a390a380a3a073a382a372873282618621762132a0a940984086b996b884a798b6617587a382a3a27381732173a07380739753a37287a196719541973186217621)) = box27686_23_gram1774_run32 := by decide +kernel

private def box27686_23_gram1774_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1774_run32.bind (run row27686Orientation.signs 8 0x409884a798b69675957487a395a375a3))).map Grid.toRows)
private def box27686_23_gram1774_run64 : Option (Grid 12) := box27686_23_gram1774_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1774_run64_eq : (box27686_23_gram1774_run32.bind (run row27686Orientation.signs 8 0x409884a798b69675957487a395a375a3)) = box27686_23_gram1774_run64 := by decide +kernel

private theorem box27686_23_gram1774_run : box27686_23_gram1770_right.bind (run row27686Orientation.signs 72 0x409884a798b69675957487a395a375a390a380a3a073a382a372873282618621762132a0a940984086b996b884a798b6617587a382a3a27381732173a07380739753a37287a19671954197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a1954153414031762132a043a787a3a2732173a073a072a37143717031) = box27686_23_gram1774_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x409884a798b69675957487a395a375a390a380a3a073a382a372873282618621762132a0a940984086b996b884a798b6617587a382a3a27381732173a07380739753a37287a19671954197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a1954153414031762132a043a787a3a2732173a073a072a37143717031 box27686_23_gram1774_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x409884a798b69675957487a395a375a390a380a3a073a382a372873282618621762132a0a940984086b996b884a798b6617587a382a3a27381732173a07380739753a37287a196719541973186217621 box27686_23_gram1774_run32_eq (box27686_23_gram1774_run64_eq))

def box27686_23_gram1774 : Tree 12 := .close 72 0x409884a798b69675957487a395a375a390a380a3a073a382a372873282618621762132a0a940984086b996b884a798b6617587a382a3a27381732173a07380739753a37287a19671954197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a1954153414031762132a043a787a3a2732173a073a072a37143717031
private theorem box27686_23_gram1774_checked : box27686_23_gram1774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1770_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1774_run (by decide +kernel)

def box27686_23_gram1770 : Tree 12 := .split 12 0x32a06175a273537132a0a273a07387a175a154a1a471a371 3 7 (60268909748020) box27686_23_gram1771 box27686_23_gram1774
private theorem box27686_23_gram1770_checked : box27686_23_gram1770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1766_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1770_run box27686_23_gram1770_left_eq box27686_23_gram1770_right_eq box27686_23_gram1771_checked box27686_23_gram1774_checked

def box27686_23_gram1766 : Tree 12 := .split 27 0x762121303210213032102130321061a52173a6537653635253716320321052732173a072607275a15471a37153714371703121303210 1 10 (128228193209665) box27686_23_gram1767 box27686_23_gram1770
private theorem box27686_23_gram1766_checked : box27686_23_gram1766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1758_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1766_run box27686_23_gram1766_left_eq box27686_23_gram1766_right_eq box27686_23_gram1767_checked box27686_23_gram1770_checked

def box27686_23_gram1758 : Tree 12 := .split 4 0x213043a72173a371 1 7 (-37428029159915) box27686_23_gram1759 box27686_23_gram1766
theorem box27686_23_gram1758_checked : box27686_23_gram1758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1736_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1758_run box27686_23_gram1758_left_eq box27686_23_gram1758_right_eq box27686_23_gram1759_checked box27686_23_gram1766_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
