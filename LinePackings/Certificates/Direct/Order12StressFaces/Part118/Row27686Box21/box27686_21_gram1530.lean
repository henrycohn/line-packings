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
private def box27686_21_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1514_right.bind (run row27686Orientation.signs 6 0x6372321043a721737653a371))).map Grid.toRows)
private def box27686_21_gram1530_run0 : Option (Grid 12) := box27686_21_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1530_run0_eq : (box27686_21_gram1514_right.bind (run row27686Orientation.signs 6 0x6372321043a721737653a371)) = box27686_21_gram1530_run0 := by decide +kernel

private theorem box27686_21_gram1530_run : box27686_21_gram1514_right.bind (run row27686Orientation.signs 6 0x6372321043a721737653a371) = box27686_21_gram1530_run0 :=
  box27686_21_gram1530_run0_eq

private def box27686_21_gram1530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1530_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1530_left : Option (Grid 12) := box27686_21_gram1530_leftRows.map Grid.ofRows
private theorem box27686_21_gram1530_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1530_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1530_left := by decide +kernel

private def box27686_21_gram1530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1530_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1530_right : Option (Grid 12) := box27686_21_gram1530_rightRows.map Grid.ofRows
private theorem box27686_21_gram1530_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1530_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1530_right := by decide +kernel

private def box27686_21_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1530_left.bind (run row27686Orientation.signs 14 0x527321733210217332102173403132102173a07275a1537143717031))).map Grid.toRows)
private def box27686_21_gram1531_run0 : Option (Grid 12) := box27686_21_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1531_run0_eq : (box27686_21_gram1530_left.bind (run row27686Orientation.signs 14 0x527321733210217332102173403132102173a07275a1537143717031)) = box27686_21_gram1531_run0 := by decide +kernel

private theorem box27686_21_gram1531_run : box27686_21_gram1530_left.bind (run row27686Orientation.signs 14 0x527321733210217332102173403132102173a07275a1537143717031) = box27686_21_gram1531_run0 :=
  box27686_21_gram1531_run0_eq

private def box27686_21_gram1531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1531_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1531_left : Option (Grid 12) := box27686_21_gram1531_leftRows.map Grid.ofRows
private theorem box27686_21_gram1531_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1531_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1531_left := by decide +kernel

private def box27686_21_gram1531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1531_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1531_right : Option (Grid 12) := box27686_21_gram1531_rightRows.map Grid.ofRows
private theorem box27686_21_gram1531_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1531_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1531_right := by decide +kernel

private def box27686_21_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1531_left.bind (run row27686Orientation.signs 25 0x617587a176216175762161a581737653635253714031a62143a761a587a3a27352732173a653635287a175a1a471a3713210))).map Grid.toRows)
private def box27686_21_gram1532_run0 : Option (Grid 12) := box27686_21_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1532_run0_eq : (box27686_21_gram1531_left.bind (run row27686Orientation.signs 25 0x617587a176216175762161a581737653635253714031a62143a761a587a3a27352732173a653635287a175a1a471a3713210)) = box27686_21_gram1532_run0 := by decide +kernel

private theorem box27686_21_gram1532_run : box27686_21_gram1531_left.bind (run row27686Orientation.signs 25 0x617587a176216175762161a581737653635253714031a62143a761a587a3a27352732173a653635287a175a1a471a3713210) = box27686_21_gram1532_run0 :=
  box27686_21_gram1532_run0_eq

private def box27686_21_gram1532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1532_run0 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1532_left : Option (Grid 12) := box27686_21_gram1532_leftRows.map Grid.ofRows
private theorem box27686_21_gram1532_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1532_run0 0 0 3 7 (59533549310976) false = box27686_21_gram1532_left := by decide +kernel

private def box27686_21_gram1532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1532_run0 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1532_right : Option (Grid 12) := box27686_21_gram1532_rightRows.map Grid.ofRows
private theorem box27686_21_gram1532_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1532_run0 0 0 3 7 (59533549310976) true = box27686_21_gram1532_right := by decide +kernel

private def box27686_21_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1532_left.bind (run row27686Orientation.signs 26 0x826186b996b898b6617582738173217396719731862176219840321084a787a382a3a27382738173217380739143a37143717031))).map Grid.toRows)
private def box27686_21_gram1533_run0 : Option (Grid 12) := box27686_21_gram1533_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1533_run0_eq : (box27686_21_gram1532_left.bind (run row27686Orientation.signs 26 0x826186b996b898b6617582738173217396719731862176219840321084a787a382a3a27382738173217380739143a37143717031)) = box27686_21_gram1533_run0 := by decide +kernel

private theorem box27686_21_gram1533_run : box27686_21_gram1532_left.bind (run row27686Orientation.signs 26 0x826186b996b898b6617582738173217396719731862176219840321084a787a382a3a27382738173217380739143a37143717031) = box27686_21_gram1533_run0 :=
  box27686_21_gram1533_run0_eq

def box27686_21_gram1533 : Tree 12 := .close 26 0x826186b996b898b6617582738173217396719731862176219840321084a787a382a3a27382738173217380739143a37143717031
private theorem box27686_21_gram1533_checked : box27686_21_gram1533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1532_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1533_run (by decide +kernel)

private def box27686_21_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1532_right.bind (run row27686Orientation.signs 23 0x826186b996b898b6617582738173217396718671973176219840321084a787a38173217380739143a37143717031))).map Grid.toRows)
private def box27686_21_gram1534_run0 : Option (Grid 12) := box27686_21_gram1534_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1534_run0_eq : (box27686_21_gram1532_right.bind (run row27686Orientation.signs 23 0x826186b996b898b6617582738173217396718671973176219840321084a787a38173217380739143a37143717031)) = box27686_21_gram1534_run0 := by decide +kernel

private theorem box27686_21_gram1534_run : box27686_21_gram1532_right.bind (run row27686Orientation.signs 23 0x826186b996b898b6617582738173217396718671973176219840321084a787a38173217380739143a37143717031) = box27686_21_gram1534_run0 :=
  box27686_21_gram1534_run0_eq

def box27686_21_gram1534 : Tree 12 := .close 23 0x826186b996b898b6617582738173217396718671973176219840321084a787a38173217380739143a37143717031
private theorem box27686_21_gram1534_checked : box27686_21_gram1534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1532_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1534_run (by decide +kernel)

def box27686_21_gram1532 : Tree 12 := .split 25 0x617587a176216175762161a581737653635253714031a62143a761a587a3a27352732173a653635287a175a1a471a3713210 3 7 (59533549310976) box27686_21_gram1533 box27686_21_gram1534
private theorem box27686_21_gram1532_checked : box27686_21_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1531_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1532_run box27686_21_gram1532_left_eq box27686_21_gram1532_right_eq box27686_21_gram1533_checked box27686_21_gram1534_checked

private def box27686_21_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1531_right.bind (run row27686Orientation.signs 31 0x217332a06175a273a0737051762132a0a073507387a182a1705161a5a273817321735073a65376536352537132a087a3a2735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_21_gram1535_run0 : Option (Grid 12) := box27686_21_gram1535_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1535_run0_eq : (box27686_21_gram1531_right.bind (run row27686Orientation.signs 31 0x217332a06175a273a0737051762132a0a073507387a182a1705161a5a273817321735073a65376536352537132a087a3a2735273a07387a175a1a471a371)) = box27686_21_gram1535_run0 := by decide +kernel

private theorem box27686_21_gram1535_run : box27686_21_gram1531_right.bind (run row27686Orientation.signs 31 0x217332a06175a273a0737051762132a0a073507387a182a1705161a5a273817321735073a65376536352537132a087a3a2735273a07387a175a1a471a371) = box27686_21_gram1535_run0 :=
  box27686_21_gram1535_run0_eq

private def box27686_21_gram1535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1535_run0 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1535_left : Option (Grid 12) := box27686_21_gram1535_leftRows.map Grid.ofRows
private theorem box27686_21_gram1535_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1535_run0 0 0 3 7 (59533549310976) false = box27686_21_gram1535_left := by decide +kernel

private def box27686_21_gram1535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1535_run0 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1535_right : Option (Grid 12) := box27686_21_gram1535_rightRows.map Grid.ofRows
private theorem box27686_21_gram1535_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1535_run0 0 0 3 7 (59533549310976) true = box27686_21_gram1535_right := by decide +kernel

private def box27686_21_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1535_left.bind (run row27686Orientation.signs 32 0x817381628732826186b996b898b661759671973186217621984084a7617582738173217380739143904387a182a14031762132a043a787a3a27381732173a073a072a37143717031))).map Grid.toRows)
private def box27686_21_gram1536_run0 : Option (Grid 12) := box27686_21_gram1536_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1536_run0_eq : (box27686_21_gram1535_left.bind (run row27686Orientation.signs 32 0x817381628732826186b996b898b661759671973186217621984084a7617582738173217380739143904387a182a14031762132a043a787a3a27381732173a073a072a37143717031)) = box27686_21_gram1536_run0 := by decide +kernel

private def box27686_21_gram1536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1536_run0.bind (run row27686Orientation.signs 4 0x8173816287328261))).map Grid.toRows)
private def box27686_21_gram1536_run32 : Option (Grid 12) := box27686_21_gram1536_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1536_run32_eq : (box27686_21_gram1536_run0.bind (run row27686Orientation.signs 4 0x8173816287328261)) = box27686_21_gram1536_run32 := by decide +kernel

private theorem box27686_21_gram1536_run : box27686_21_gram1535_left.bind (run row27686Orientation.signs 36 0x817381628732826186b996b898b661759671973186217621984084a7617582738173217380739143904387a182a14031762132a043a787a3a27381732173a073a072a37143717031) = box27686_21_gram1536_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x817381628732826186b996b898b661759671973186217621984084a7617582738173217380739143904387a182a14031762132a043a787a3a27381732173a073a072a37143717031 box27686_21_gram1536_run0_eq (box27686_21_gram1536_run32_eq)

def box27686_21_gram1536 : Tree 12 := .close 36 0x817381628732826186b996b898b661759671973186217621984084a7617582738173217380739143904387a182a14031762132a043a787a3a27381732173a073a072a37143717031
private theorem box27686_21_gram1536_checked : box27686_21_gram1536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1535_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1536_run (by decide +kernel)

private def box27686_21_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1535_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967197318621762198a0a94086b996b898b66175827381732173a0738073914387a182a1967170519731503140318621762132a0984084a743a7617587a382a380a3a273827381732173a07380739143a072a3715371437170317621))).map Grid.toRows)
private def box27686_21_gram1537_run0 : Option (Grid 12) := box27686_21_gram1537_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1537_run0_eq : (box27686_21_gram1535_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967197318621762198a0a94086b996b898b66175827381732173a0738073914387a182a1967170519731503140318621762132a0984084a743a7617587a382a380a3a273827381732173a07380739143a072a3715371437170317621)) = box27686_21_gram1537_run0 := by decide +kernel

private def box27686_21_gram1537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1537_run0.bind (run row27686Orientation.signs 17 0x86b996b898b6967197318621762198a0a94086b996b898b66175827381732173a073))).map Grid.toRows)
private def box27686_21_gram1537_run32 : Option (Grid 12) := box27686_21_gram1537_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1537_run32_eq : (box27686_21_gram1537_run0.bind (run row27686Orientation.signs 17 0x86b996b898b6967197318621762198a0a94086b996b898b66175827381732173a073)) = box27686_21_gram1537_run32 := by decide +kernel

private theorem box27686_21_gram1537_run : box27686_21_gram1535_right.bind (run row27686Orientation.signs 49 0x86b996b898b6967197318621762198a0a94086b996b898b66175827381732173a0738073914387a182a1967170519731503140318621762132a0984084a743a7617587a382a380a3a273827381732173a07380739143a072a3715371437170317621) = box27686_21_gram1537_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b6967197318621762198a0a94086b996b898b66175827381732173a0738073914387a182a1967170519731503140318621762132a0984084a743a7617587a382a380a3a273827381732173a07380739143a072a3715371437170317621 box27686_21_gram1537_run0_eq (box27686_21_gram1537_run32_eq)

def box27686_21_gram1537 : Tree 12 := .close 49 0x86b996b898b6967197318621762198a0a94086b996b898b66175827381732173a0738073914387a182a1967170519731503140318621762132a0984084a743a7617587a382a380a3a273827381732173a07380739143a072a3715371437170317621
private theorem box27686_21_gram1537_checked : box27686_21_gram1537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1535_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1537_run (by decide +kernel)

def box27686_21_gram1535 : Tree 12 := .split 31 0x217332a06175a273a0737051762132a0a073507387a182a1705161a5a273817321735073a65376536352537132a087a3a2735273a07387a175a1a471a371 3 7 (59533549310976) box27686_21_gram1536 box27686_21_gram1537
private theorem box27686_21_gram1535_checked : box27686_21_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1531_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1535_run box27686_21_gram1535_left_eq box27686_21_gram1535_right_eq box27686_21_gram1536_checked box27686_21_gram1537_checked

def box27686_21_gram1531 : Tree 12 := .split 14 0x527321733210217332102173403132102173a07275a1537143717031 1 10 (127608652450449) box27686_21_gram1532 box27686_21_gram1535
private theorem box27686_21_gram1531_checked : box27686_21_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1530_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1531_run box27686_21_gram1531_left_eq box27686_21_gram1531_right_eq box27686_21_gram1532_checked box27686_21_gram1535_checked

private def box27686_21_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1530_right.bind (run row27686Orientation.signs 26 0x321076212130321061752130321076212130321061a52173a6537653635240312130321043a75273217375a15471a37153714371))).map Grid.toRows)
private def box27686_21_gram1538_run0 : Option (Grid 12) := box27686_21_gram1538_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1538_run0_eq : (box27686_21_gram1530_right.bind (run row27686Orientation.signs 26 0x321076212130321061752130321076212130321061a52173a6537653635240312130321043a75273217375a15471a37153714371)) = box27686_21_gram1538_run0 := by decide +kernel

private theorem box27686_21_gram1538_run : box27686_21_gram1530_right.bind (run row27686Orientation.signs 26 0x321076212130321061752130321076212130321061a52173a6537653635240312130321043a75273217375a15471a37153714371) = box27686_21_gram1538_run0 :=
  box27686_21_gram1538_run0_eq

private def box27686_21_gram1538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1538_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1538_left : Option (Grid 12) := box27686_21_gram1538_leftRows.map Grid.ofRows
private theorem box27686_21_gram1538_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1538_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1538_left := by decide +kernel

private def box27686_21_gram1538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1538_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1538_right : Option (Grid 12) := box27686_21_gram1538_rightRows.map Grid.ofRows
private theorem box27686_21_gram1538_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1538_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1538_right := by decide +kernel

private def box27686_21_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1538_left.bind (run row27686Orientation.signs 22 0x87a1964095408173605287a1503152738173507364a1a671647153719541617587a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1539_run0 : Option (Grid 12) := box27686_21_gram1539_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1539_run0_eq : (box27686_21_gram1538_left.bind (run row27686Orientation.signs 22 0x87a1964095408173605287a1503152738173507364a1a671647153719541617587a387a175a154a1a471a371)) = box27686_21_gram1539_run0 := by decide +kernel

private theorem box27686_21_gram1539_run : box27686_21_gram1538_left.bind (run row27686Orientation.signs 22 0x87a1964095408173605287a1503152738173507364a1a671647153719541617587a387a175a154a1a471a371) = box27686_21_gram1539_run0 :=
  box27686_21_gram1539_run0_eq

private def box27686_21_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1539_run0 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1539_left : Option (Grid 12) := box27686_21_gram1539_leftRows.map Grid.ofRows
private theorem box27686_21_gram1539_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1539_run0 0 0 3 7 (59533549310976) false = box27686_21_gram1539_left := by decide +kernel

private def box27686_21_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1539_run0 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1539_right : Option (Grid 12) := box27686_21_gram1539_rightRows.map Grid.ofRows
private theorem box27686_21_gram1539_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1539_run0 0 0 3 7 (59533549310976) true = box27686_21_gram1539_right := by decide +kernel

private def box27686_21_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1539_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6967186719731762198402130321096b898b696756175957481738073975395439143605287a184a1867150314031762198402130321084a743a7957487a3527381732173807350739753a37153717031))).map Grid.toRows)
private def box27686_21_gram1540_run0 : Option (Grid 12) := box27686_21_gram1540_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1540_run0_eq : (box27686_21_gram1539_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6967186719731762198402130321096b898b696756175957481738073975395439143605287a184a1867150314031762198402130321084a743a7957487a3527381732173807350739753a37153717031)) = box27686_21_gram1540_run0 := by decide +kernel

private def box27686_21_gram1540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1540_run0.bind (run row27686Orientation.signs 14 0x6431649063b996b8b39898b6967186719731762198402130321096b8))).map Grid.toRows)
private def box27686_21_gram1540_run32 : Option (Grid 12) := box27686_21_gram1540_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1540_run32_eq : (box27686_21_gram1540_run0.bind (run row27686Orientation.signs 14 0x6431649063b996b8b39898b6967186719731762198402130321096b8)) = box27686_21_gram1540_run32 := by decide +kernel

private theorem box27686_21_gram1540_run : box27686_21_gram1539_left.bind (run row27686Orientation.signs 46 0x6431649063b996b8b39898b6967186719731762198402130321096b898b696756175957481738073975395439143605287a184a1867150314031762198402130321084a743a7957487a3527381732173807350739753a37153717031) = box27686_21_gram1540_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x6431649063b996b8b39898b6967186719731762198402130321096b898b696756175957481738073975395439143605287a184a1867150314031762198402130321084a743a7957487a3527381732173807350739753a37153717031 box27686_21_gram1540_run0_eq (box27686_21_gram1540_run32_eq)

def box27686_21_gram1540 : Tree 12 := .close 46 0x6431649063b996b8b39898b6967186719731762198402130321096b898b696756175957481738073975395439143605287a184a1867150314031762198402130321084a743a7957487a3527381732173807350739753a37153717031
private theorem box27686_21_gram1540_checked : box27686_21_gram1540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1539_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1540_run (by decide +kernel)

private def box27686_21_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1539_right.bind (run row27686Orientation.signs 32 0x6490648086b996b898b664a5967595749753605284a18671954197317621984096b898b6967561759574527381732173807397539543914387a184a18671847197314031a62176219840321084a743a787a381732173807350739143a37143717031))).map Grid.toRows)
private def box27686_21_gram1541_run0 : Option (Grid 12) := box27686_21_gram1541_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1541_run0_eq : (box27686_21_gram1539_right.bind (run row27686Orientation.signs 32 0x6490648086b996b898b664a5967595749753605284a18671954197317621984096b898b6967561759574527381732173807397539543914387a184a18671847197314031a62176219840321084a743a787a381732173807350739143a37143717031)) = box27686_21_gram1541_run0 := by decide +kernel

private def box27686_21_gram1541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1541_run0.bind (run row27686Orientation.signs 17 0x6490648086b996b898b664a5967595749753605284a18671954197317621984096b8))).map Grid.toRows)
private def box27686_21_gram1541_run32 : Option (Grid 12) := box27686_21_gram1541_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1541_run32_eq : (box27686_21_gram1541_run0.bind (run row27686Orientation.signs 17 0x6490648086b996b898b664a5967595749753605284a18671954197317621984096b8)) = box27686_21_gram1541_run32 := by decide +kernel

private theorem box27686_21_gram1541_run : box27686_21_gram1539_right.bind (run row27686Orientation.signs 49 0x6490648086b996b898b664a5967595749753605284a18671954197317621984096b898b6967561759574527381732173807397539543914387a184a18671847197314031a62176219840321084a743a787a381732173807350739143a37143717031) = box27686_21_gram1541_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x6490648086b996b898b664a5967595749753605284a18671954197317621984096b898b6967561759574527381732173807397539543914387a184a18671847197314031a62176219840321084a743a787a381732173807350739143a37143717031 box27686_21_gram1541_run0_eq (box27686_21_gram1541_run32_eq)

def box27686_21_gram1541 : Tree 12 := .close 49 0x6490648086b996b898b664a5967595749753605284a18671954197317621984096b898b6967561759574527381732173807397539543914387a184a18671847197314031a62176219840321084a743a787a381732173807350739143a37143717031
private theorem box27686_21_gram1541_checked : box27686_21_gram1541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1539_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1541_run (by decide +kernel)

def box27686_21_gram1539 : Tree 12 := .split 22 0x87a1964095408173605287a1503152738173507364a1a671647153719541617587a387a175a154a1a471a371 3 7 (59533549310976) box27686_21_gram1540 box27686_21_gram1541
private theorem box27686_21_gram1539_checked : box27686_21_gram1539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1538_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1539_run box27686_21_gram1539_left_eq box27686_21_gram1539_right_eq box27686_21_gram1540_checked box27686_21_gram1541_checked

private def box27686_21_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1538_right.bind (run row27686Orientation.signs 5 0x5371534187a175a154a1))).map Grid.toRows)
private def box27686_21_gram1542_run0 : Option (Grid 12) := box27686_21_gram1542_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1542_run0_eq : (box27686_21_gram1538_right.bind (run row27686Orientation.signs 5 0x5371534187a175a154a1)) = box27686_21_gram1542_run0 := by decide +kernel

private theorem box27686_21_gram1542_run : box27686_21_gram1538_right.bind (run row27686Orientation.signs 5 0x5371534187a175a154a1) = box27686_21_gram1542_run0 :=
  box27686_21_gram1542_run0_eq

private def box27686_21_gram1542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1542_run0 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1542_left : Option (Grid 12) := box27686_21_gram1542_leftRows.map Grid.ofRows
private theorem box27686_21_gram1542_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1542_run0 0 0 3 7 (59533549310976) false = box27686_21_gram1542_left := by decide +kernel

private def box27686_21_gram1542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1542_run0 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1542_right : Option (Grid 12) := box27686_21_gram1542_rightRows.map Grid.ofRows
private theorem box27686_21_gram1542_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1542_run0 0 0 3 7 (59533549310976) true = box27686_21_gram1542_right := by decide +kernel

private def box27686_21_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1542_left.bind (run row27686Orientation.signs 25 0x617585732173b1629541762132a06175a27381732173a072762132a02130321043a787a3a2732173a073a072a37153717031))).map Grid.toRows)
private def box27686_21_gram1543_run0 : Option (Grid 12) := box27686_21_gram1543_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1543_run0_eq : (box27686_21_gram1542_left.bind (run row27686Orientation.signs 25 0x617585732173b1629541762132a06175a27381732173a072762132a02130321043a787a3a2732173a073a072a37153717031)) = box27686_21_gram1543_run0 := by decide +kernel

private theorem box27686_21_gram1543_run : box27686_21_gram1542_left.bind (run row27686Orientation.signs 25 0x617585732173b1629541762132a06175a27381732173a072762132a02130321043a787a3a2732173a073a072a37153717031) = box27686_21_gram1543_run0 :=
  box27686_21_gram1543_run0_eq

private def box27686_21_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1543_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1543_left : Option (Grid 12) := box27686_21_gram1543_leftRows.map Grid.ofRows
private theorem box27686_21_gram1543_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1543_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1543_left := by decide +kernel

private def box27686_21_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1543_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1543_right : Option (Grid 12) := box27686_21_gram1543_rightRows.map Grid.ofRows
private theorem box27686_21_gram1543_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1543_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1543_right := by decide +kernel

private def box27686_21_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1543_left.bind (run row27686Orientation.signs 21 0x96b898b6967186719731762198a0a9406175a97487a32173a073807391439043a07275a1a37143717031))).map Grid.toRows)
private def box27686_21_gram1544_run0 : Option (Grid 12) := box27686_21_gram1544_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1544_run0_eq : (box27686_21_gram1543_left.bind (run row27686Orientation.signs 21 0x96b898b6967186719731762198a0a9406175a97487a32173a073807391439043a07275a1a37143717031)) = box27686_21_gram1544_run0 := by decide +kernel

private theorem box27686_21_gram1544_run : box27686_21_gram1543_left.bind (run row27686Orientation.signs 21 0x96b898b6967186719731762198a0a9406175a97487a32173a073807391439043a07275a1a37143717031) = box27686_21_gram1544_run0 :=
  box27686_21_gram1544_run0_eq

def box27686_21_gram1544 : Tree 12 := .close 21 0x96b898b6967186719731762198a0a9406175a97487a32173a073807391439043a07275a1a37143717031
private theorem box27686_21_gram1544_checked : box27686_21_gram1544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1543_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1544_run (by decide +kernel)

private def box27686_21_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1543_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527375a1b381b571537182619541534132a086b998b6b17696756175b7949574a17487a382a3b193a27381732173a0739853975395439143a07287a175a1b7818671a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_21_gram1545_run0 : Option (Grid 12) := box27686_21_gram1545_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1545_run0_eq : (box27686_21_gram1543_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527375a1b381b571537182619541534132a086b998b6b17696756175b7949574a17487a382a3b193a27381732173a0739853975395439143a07287a175a1b7818671a4715471a3715371437170317621)) = box27686_21_gram1545_run0 := by decide +kernel

private def box27686_21_gram1545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1545_run0.bind (run row27686Orientation.signs 12 0xb265b593b2838273527375a1b381b5715371826195415341))).map Grid.toRows)
private def box27686_21_gram1545_run32 : Option (Grid 12) := box27686_21_gram1545_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1545_run32_eq : (box27686_21_gram1545_run0.bind (run row27686Orientation.signs 12 0xb265b593b2838273527375a1b381b5715371826195415341)) = box27686_21_gram1545_run32 := by decide +kernel

private theorem box27686_21_gram1545_run : box27686_21_gram1543_right.bind (run row27686Orientation.signs 44 0xb265b593b2838273527375a1b381b571537182619541534132a086b998b6b17696756175b7949574a17487a382a3b193a27381732173a0739853975395439143a07287a175a1b7818671a4715471a3715371437170317621) = box27686_21_gram1545_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb265b593b2838273527375a1b381b571537182619541534132a086b998b6b17696756175b7949574a17487a382a3b193a27381732173a0739853975395439143a07287a175a1b7818671a4715471a3715371437170317621 box27686_21_gram1545_run0_eq (box27686_21_gram1545_run32_eq)

def box27686_21_gram1545 : Tree 12 := .close 44 0xb265b593b2838273527375a1b381b571537182619541534132a086b998b6b17696756175b7949574a17487a382a3b193a27381732173a0739853975395439143a07287a175a1b7818671a4715471a3715371437170317621
private theorem box27686_21_gram1545_checked : box27686_21_gram1545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1543_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1545_run (by decide +kernel)

def box27686_21_gram1543 : Tree 12 := .split 25 0x617585732173b1629541762132a06175a27381732173a072762132a02130321043a787a3a2732173a073a072a37153717031 1 7 (-30666260814936) box27686_21_gram1544 box27686_21_gram1545
private theorem box27686_21_gram1543_checked : box27686_21_gram1543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1542_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1543_run box27686_21_gram1543_left_eq box27686_21_gram1543_right_eq box27686_21_gram1544_checked box27686_21_gram1545_checked

private def box27686_21_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1542_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582a3a27381732173a37287a1967197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a195414031762132a043a787a3a2732173a073a072a37143717031))).map Grid.toRows)
private def box27686_21_gram1546_run0 : Option (Grid 12) := box27686_21_gram1546_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1546_run0_eq : (box27686_21_gram1542_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582a3a27381732173a37287a1967197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a195414031762132a043a787a3a2732173a073a072a37143717031)) = box27686_21_gram1546_run0 := by decide +kernel

private def box27686_21_gram1546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1546_run0.bind (run row27686Orientation.signs 14 0x826186b996b898b6617582a3a27381732173a37287a1967197318621))).map Grid.toRows)
private def box27686_21_gram1546_run32 : Option (Grid 12) := box27686_21_gram1546_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1546_run32_eq : (box27686_21_gram1546_run0.bind (run row27686Orientation.signs 14 0x826186b996b898b6617582a3a27381732173a37287a1967197318621)) = box27686_21_gram1546_run32 := by decide +kernel

private theorem box27686_21_gram1546_run : box27686_21_gram1542_right.bind (run row27686Orientation.signs 46 0x826186b996b898b6617582a3a27381732173a37287a1967197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a195414031762132a043a787a3a2732173a073a072a37143717031) = box27686_21_gram1546_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x826186b996b898b6617582a3a27381732173a37287a1967197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a195414031762132a043a787a3a2732173a073a072a37143717031 box27686_21_gram1546_run0_eq (box27686_21_gram1546_run32_eq)

def box27686_21_gram1546 : Tree 12 := .close 46 0x826186b996b898b6617582a3a27381732173a37287a1967197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a195414031762132a043a787a3a2732173a073a072a37143717031
private theorem box27686_21_gram1546_checked : box27686_21_gram1546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1542_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1546_run (by decide +kernel)

def box27686_21_gram1542 : Tree 12 := .split 5 0x5371534187a175a154a1 3 7 (59533549310976) box27686_21_gram1543 box27686_21_gram1546
private theorem box27686_21_gram1542_checked : box27686_21_gram1542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1538_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1542_run box27686_21_gram1542_left_eq box27686_21_gram1542_right_eq box27686_21_gram1543_checked box27686_21_gram1546_checked

def box27686_21_gram1538 : Tree 12 := .split 26 0x321076212130321061752130321076212130321061a52173a6537653635240312130321043a75273217375a15471a37153714371 1 10 (127608652450449) box27686_21_gram1539 box27686_21_gram1542
private theorem box27686_21_gram1538_checked : box27686_21_gram1538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1530_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1538_run box27686_21_gram1538_left_eq box27686_21_gram1538_right_eq box27686_21_gram1539_checked box27686_21_gram1542_checked

def box27686_21_gram1530 : Tree 12 := .split 6 0x6372321043a721737653a371 1 7 (-36381919437511) box27686_21_gram1531 box27686_21_gram1538
theorem box27686_21_gram1530_checked : box27686_21_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1514_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1530_run box27686_21_gram1530_left_eq box27686_21_gram1530_right_eq box27686_21_gram1531_checked box27686_21_gram1538_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
