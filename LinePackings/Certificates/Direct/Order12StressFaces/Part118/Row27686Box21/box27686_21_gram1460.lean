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
private theorem box27686_21_gram1460_run : box27686_21_gram1459_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1459_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1459_left

private def box27686_21_gram1460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1459_left 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1460_left : Option (Grid 12) := box27686_21_gram1460_leftRows.map Grid.ofRows
private theorem box27686_21_gram1460_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1459_left 0 0 1 7 (-59244553927813) false = box27686_21_gram1460_left := by decide +kernel

private def box27686_21_gram1460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1459_left 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1460_right : Option (Grid 12) := box27686_21_gram1460_rightRows.map Grid.ofRows
private theorem box27686_21_gram1460_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1459_left 0 0 1 7 (-59244553927813) true = box27686_21_gram1460_right := by decide +kernel

private def box27686_21_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1460_left.bind (run row27686Orientation.signs 21 0x84935041973150319840914084308493217380736372547153714031327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_21_gram1461_run0 : Option (Grid 12) := box27686_21_gram1461_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1461_run0_eq : (box27686_21_gram1460_left.bind (run row27686Orientation.signs 21 0x84935041973150319840914084308493217380736372547153714031327087a3914375a1a37143717031)) = box27686_21_gram1461_run0 := by decide +kernel

private theorem box27686_21_gram1461_run : box27686_21_gram1460_left.bind (run row27686Orientation.signs 21 0x84935041973150319840914084308493217380736372547153714031327087a3914375a1a37143717031) = box27686_21_gram1461_run0 :=
  box27686_21_gram1461_run0_eq

private def box27686_21_gram1461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1461_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1461_left : Option (Grid 12) := box27686_21_gram1461_leftRows.map Grid.ofRows
private theorem box27686_21_gram1461_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1461_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1461_left := by decide +kernel

private def box27686_21_gram1461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1461_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1461_right : Option (Grid 12) := box27686_21_gram1461_rightRows.map Grid.ofRows
private theorem box27686_21_gram1461_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1461_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1461_right := by decide +kernel

private def box27686_21_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1461_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581938273769287a1967186217621984086b996b861a59174819397838273769287a1967184718741a6218621984061a591748193978382738073769287a184a18741a62196b861a598a392a381939783a2732173a653635287a18471862192a03270a940974061a598a38193827352732173a073a6536352a0517051874150313270a940984087a38493a98352738173a0738073847153717051a341984084a787a380a3a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_21_gram1462_run0 : Option (Grid 12) := box27686_21_gram1462_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1462_run0_eq : (box27686_21_gram1461_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581938273769287a1967186217621984086b996b861a59174819397838273769287a1967184718741a6218621984061a591748193978382738073769287a184a18741a62196b861a598a392a381939783a2732173a653635287a18471862192a03270a940974061a598a38193827352732173a073a6536352a0517051874150313270a940984087a38493a98352738173a0738073847153717051a341984084a787a380a3a073807387a175a1a471a371a051)) = box27686_21_gram1462_run0 := by decide +kernel

private def box27686_21_gram1462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1462_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581938273769287a1967186217621984086b996b861a59174819397838273769287a1967184718741a6218621984061a591748193978382738073769287a184a18741a62196b861a598a392a381939783a2732173a653635287a18471862192a03270a940974061a598a38193827352732173))).map Grid.toRows)
private def box27686_21_gram1462_run32 : Option (Grid 12) := box27686_21_gram1462_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1462_run32_eq : (box27686_21_gram1462_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581938273769287a1967186217621984086b996b861a59174819397838273769287a1967184718741a6218621984061a591748193978382738073769287a184a18741a62196b861a598a392a381939783a2732173a653635287a18471862192a03270a940974061a598a38193827352732173)) = box27686_21_gram1462_run32 := by decide +kernel

private def box27686_21_gram1462_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1462_run32.bind (run row27686Orientation.signs 30 0x826186b996b898b6617581938273769287a1967186217621984086b996b861a59174819397838273769287a1967184718741a6218621984061a59174))).map Grid.toRows)
private def box27686_21_gram1462_run64 : Option (Grid 12) := box27686_21_gram1462_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1462_run64_eq : (box27686_21_gram1462_run32.bind (run row27686Orientation.signs 30 0x826186b996b898b6617581938273769287a1967186217621984086b996b861a59174819397838273769287a1967184718741a6218621984061a59174)) = box27686_21_gram1462_run64 := by decide +kernel

private theorem box27686_21_gram1462_run : box27686_21_gram1461_left.bind (run row27686Orientation.signs 94 0x826186b996b898b6617581938273769287a1967186217621984086b996b861a59174819397838273769287a1967184718741a6218621984061a591748193978382738073769287a184a18741a62196b861a598a392a381939783a2732173a653635287a18471862192a03270a940974061a598a38193827352732173a073a6536352a0517051874150313270a940984087a38493a98352738173a0738073847153717051a341984084a787a380a3a073807387a175a1a471a371a051) = box27686_21_gram1462_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x826186b996b898b6617581938273769287a1967186217621984086b996b861a59174819397838273769287a1967184718741a6218621984061a591748193978382738073769287a184a18741a62196b861a598a392a381939783a2732173a653635287a18471862192a03270a940974061a598a38193827352732173a073a6536352a0517051874150313270a940984087a38493a98352738173a0738073847153717051a341984084a787a380a3a073807387a175a1a471a371a051 box27686_21_gram1462_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x826186b996b898b6617581938273769287a1967186217621984086b996b861a59174819397838273769287a1967184718741a6218621984061a591748193978382738073769287a184a18741a62196b861a598a392a381939783a2732173a653635287a18471862192a03270a940974061a598a38193827352732173 box27686_21_gram1462_run32_eq (box27686_21_gram1462_run64_eq))

def box27686_21_gram1462 : Tree 12 := .close 94 0x826186b996b898b6617581938273769287a1967186217621984086b996b861a59174819397838273769287a1967184718741a6218621984061a591748193978382738073769287a184a18741a62196b861a598a392a381939783a2732173a653635287a18471862192a03270a940974061a598a38193827352732173a073a6536352a0517051874150313270a940984087a38493a98352738173a0738073847153717051a341984084a787a380a3a073807387a175a1a471a371a051
private theorem box27686_21_gram1462_checked : box27686_21_gram1462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1461_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1462_run (by decide +kernel)

private def box27686_21_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1461_right.bind (run row27686Orientation.signs 32 0x61a58193a621984061a58471a62161a58193a621984061a58471a62161a58193a621984061a5a62161a5a62161a580738471a62161a5a621a94061a58493a6536352a0515031984084a787a38493a27352735371a341984084a787a175a1a471))).map Grid.toRows)
private def box27686_21_gram1463_run0 : Option (Grid 12) := box27686_21_gram1463_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1463_run0_eq : (box27686_21_gram1461_right.bind (run row27686Orientation.signs 32 0x61a58193a621984061a58471a62161a58193a621984061a58471a62161a58193a621984061a5a62161a5a62161a580738471a62161a5a621a94061a58493a6536352a0515031984084a787a38493a27352735371a341984084a787a175a1a471)) = box27686_21_gram1463_run0 := by decide +kernel

private def box27686_21_gram1463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1463_run0.bind (run row27686Orientation.signs 16 0x61a58193a621984061a58471a62161a58193a621984061a58471a62161a58193))).map Grid.toRows)
private def box27686_21_gram1463_run32 : Option (Grid 12) := box27686_21_gram1463_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1463_run32_eq : (box27686_21_gram1463_run0.bind (run row27686Orientation.signs 16 0x61a58193a621984061a58471a62161a58193a621984061a58471a62161a58193)) = box27686_21_gram1463_run32 := by decide +kernel

private theorem box27686_21_gram1463_run : box27686_21_gram1461_right.bind (run row27686Orientation.signs 48 0x61a58193a621984061a58471a62161a58193a621984061a58471a62161a58193a621984061a5a62161a5a62161a580738471a62161a5a621a94061a58493a6536352a0515031984084a787a38493a27352735371a341984084a787a175a1a471) = box27686_21_gram1463_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61a58193a621984061a58471a62161a58193a621984061a58471a62161a58193a621984061a5a62161a5a62161a580738471a62161a5a621a94061a58493a6536352a0515031984084a787a38493a27352735371a341984084a787a175a1a471 box27686_21_gram1463_run0_eq (box27686_21_gram1463_run32_eq)

private def box27686_21_gram1463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1463_run32 0 0 3 7 (47668099006672) false).map Grid.toRows)
private def box27686_21_gram1463_left : Option (Grid 12) := box27686_21_gram1463_leftRows.map Grid.ofRows
private theorem box27686_21_gram1463_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1463_run32 0 0 3 7 (47668099006672) false = box27686_21_gram1463_left := by decide +kernel

private def box27686_21_gram1463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1463_run32 0 0 3 7 (47668099006672) true).map Grid.toRows)
private def box27686_21_gram1463_right : Option (Grid 12) := box27686_21_gram1463_rightRows.map Grid.ofRows
private theorem box27686_21_gram1463_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1463_run32 0 0 3 7 (47668099006672) true = box27686_21_gram1463_right := by decide +kernel

private def box27686_21_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1463_left.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b861a59873827396719731a6218621762132709740914061a587a382a3a2738273817321739143904376a2a37143717031a6213270))).map Grid.toRows)
private def box27686_21_gram1464_run0 : Option (Grid 12) := box27686_21_gram1464_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1464_run0_eq : (box27686_21_gram1463_left.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b861a59873827396719731a6218621762132709740914061a587a382a3a2738273817321739143904376a2a37143717031a6213270)) = box27686_21_gram1464_run0 := by decide +kernel

private def box27686_21_gram1464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1464_run0.bind (run row27686Orientation.signs 2 0x10838173))).map Grid.toRows)
private def box27686_21_gram1464_run32 : Option (Grid 12) := box27686_21_gram1464_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1464_run32_eq : (box27686_21_gram1464_run0.bind (run row27686Orientation.signs 2 0x10838173)) = box27686_21_gram1464_run32 := by decide +kernel

private theorem box27686_21_gram1464_run : box27686_21_gram1463_left.bind (run row27686Orientation.signs 34 0x10838173807281628732826186b996b861a59873827396719731a6218621762132709740914061a587a382a3a2738273817321739143904376a2a37143717031a6213270) = box27686_21_gram1464_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x10838173807281628732826186b996b861a59873827396719731a6218621762132709740914061a587a382a3a2738273817321739143904376a2a37143717031a6213270 box27686_21_gram1464_run0_eq (box27686_21_gram1464_run32_eq)

def box27686_21_gram1464 : Tree 12 := .close 34 0x10838173807281628732826186b996b861a59873827396719731a6218621762132709740914061a587a382a3a2738273817321739143904376a2a37143717031a6213270
private theorem box27686_21_gram1464_checked : box27686_21_gram1464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1463_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1464_run (by decide +kernel)

private def box27686_21_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1463_right.bind (run row27686Orientation.signs 32 0x216552a3a273a38261828132826186b996b861a5a273827352738173217396719731a6218621762132709840914061a597a387a382a38493a983a2738273217380739143904376a287a1a371537143717031a6213270))).map Grid.toRows)
private def box27686_21_gram1465_run0 : Option (Grid 12) := box27686_21_gram1465_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1465_run0_eq : (box27686_21_gram1463_right.bind (run row27686Orientation.signs 32 0x216552a3a273a38261828132826186b996b861a5a273827352738173217396719731a6218621762132709840914061a597a387a382a38493a983a2738273217380739143904376a287a1a371537143717031a6213270)) = box27686_21_gram1465_run0 := by decide +kernel

private def box27686_21_gram1465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1465_run0.bind (run row27686Orientation.signs 11 0x216552a3a273a38261828132826186b996b861a5a273))).map Grid.toRows)
private def box27686_21_gram1465_run32 : Option (Grid 12) := box27686_21_gram1465_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1465_run32_eq : (box27686_21_gram1465_run0.bind (run row27686Orientation.signs 11 0x216552a3a273a38261828132826186b996b861a5a273)) = box27686_21_gram1465_run32 := by decide +kernel

private theorem box27686_21_gram1465_run : box27686_21_gram1463_right.bind (run row27686Orientation.signs 43 0x216552a3a273a38261828132826186b996b861a5a273827352738173217396719731a6218621762132709840914061a597a387a382a38493a983a2738273217380739143904376a287a1a371537143717031a6213270) = box27686_21_gram1465_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x216552a3a273a38261828132826186b996b861a5a273827352738173217396719731a6218621762132709840914061a597a387a382a38493a983a2738273217380739143904376a287a1a371537143717031a6213270 box27686_21_gram1465_run0_eq (box27686_21_gram1465_run32_eq)

def box27686_21_gram1465 : Tree 12 := .close 43 0x216552a3a273a38261828132826186b996b861a5a273827352738173217396719731a6218621762132709840914061a597a387a382a38493a983a2738273217380739143904376a287a1a371537143717031a6213270
private theorem box27686_21_gram1465_checked : box27686_21_gram1465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1463_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1465_run (by decide +kernel)

def box27686_21_gram1463 : Tree 12 := .split 48 0x61a58193a621984061a58471a62161a58193a621984061a58471a62161a58193a621984061a5a62161a5a62161a580738471a62161a5a621a94061a58493a6536352a0515031984084a787a38493a27352735371a341984084a787a175a1a471 3 7 (47668099006672) box27686_21_gram1464 box27686_21_gram1465
private theorem box27686_21_gram1463_checked : box27686_21_gram1463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1461_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1463_run box27686_21_gram1463_left_eq box27686_21_gram1463_right_eq box27686_21_gram1464_checked box27686_21_gram1465_checked

def box27686_21_gram1461 : Tree 12 := .split 21 0x84935041973150319840914084308493217380736372547153714031327087a3914375a1a37143717031 1 10 (127608652450449) box27686_21_gram1462 box27686_21_gram1463
private theorem box27686_21_gram1461_checked : box27686_21_gram1461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1460_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1461_run box27686_21_gram1461_left_eq box27686_21_gram1461_right_eq box27686_21_gram1462_checked box27686_21_gram1463_checked

private def box27686_21_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1460_right.bind (run row27686Orientation.signs 7 0x637253714031327075a143717031))).map Grid.toRows)
private def box27686_21_gram1466_run0 : Option (Grid 12) := box27686_21_gram1466_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1466_run0_eq : (box27686_21_gram1460_right.bind (run row27686Orientation.signs 7 0x637253714031327075a143717031)) = box27686_21_gram1466_run0 := by decide +kernel

private theorem box27686_21_gram1466_run : box27686_21_gram1460_right.bind (run row27686Orientation.signs 7 0x637253714031327075a143717031) = box27686_21_gram1466_run0 :=
  box27686_21_gram1466_run0_eq

private def box27686_21_gram1466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1466_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1466_left : Option (Grid 12) := box27686_21_gram1466_leftRows.map Grid.ofRows
private theorem box27686_21_gram1466_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1466_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1466_left := by decide +kernel

private def box27686_21_gram1466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1466_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1466_right : Option (Grid 12) := box27686_21_gram1466_rightRows.map Grid.ofRows
private theorem box27686_21_gram1466_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1466_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1466_right := by decide +kernel

private def box27686_21_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1466_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a57051a621984061a5807350737051a62161a550737051a62161a5827321738471a62161a5a273a621321061a5a2738173217387a1a621321061a58493a273817321735073a65363529840321084a787a380a352732173a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_21_gram1467_run0 : Option (Grid 12) := box27686_21_gram1467_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1467_run0_eq : (box27686_21_gram1466_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a57051a621984061a5807350737051a62161a550737051a62161a5827321738471a62161a5a273a621321061a5a2738173217387a1a621321061a58493a273817321735073a65363529840321084a787a380a352732173a073807387a175a1a471a371)) = box27686_21_gram1467_run0 := by decide +kernel

private def box27686_21_gram1467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1467_run0.bind (run row27686Orientation.signs 22 0x61a5a62161a5a62161a57051a621984061a5807350737051a62161a550737051a62161a5827321738471a621))).map Grid.toRows)
private def box27686_21_gram1467_run32 : Option (Grid 12) := box27686_21_gram1467_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1467_run32_eq : (box27686_21_gram1467_run0.bind (run row27686Orientation.signs 22 0x61a5a62161a5a62161a57051a621984061a5807350737051a62161a550737051a62161a5827321738471a621)) = box27686_21_gram1467_run32 := by decide +kernel

private theorem box27686_21_gram1467_run : box27686_21_gram1466_left.bind (run row27686Orientation.signs 54 0x61a5a62161a5a62161a57051a621984061a5807350737051a62161a550737051a62161a5827321738471a62161a5a273a621321061a5a2738173217387a1a621321061a58493a273817321735073a65363529840321084a787a380a352732173a073807387a175a1a471a371) = box27686_21_gram1467_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x61a5a62161a5a62161a57051a621984061a5807350737051a62161a550737051a62161a5827321738471a62161a5a273a621321061a5a2738173217387a1a621321061a58493a273817321735073a65363529840321084a787a380a352732173a073807387a175a1a471a371 box27686_21_gram1467_run0_eq (box27686_21_gram1467_run32_eq)

private def box27686_21_gram1467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1467_run32 0 0 3 7 (47668099006672) false).map Grid.toRows)
private def box27686_21_gram1467_left : Option (Grid 12) := box27686_21_gram1467_leftRows.map Grid.ofRows
private theorem box27686_21_gram1467_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1467_run32 0 0 3 7 (47668099006672) false = box27686_21_gram1467_left := by decide +kernel

private def box27686_21_gram1467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1467_run32 0 0 3 7 (47668099006672) true).map Grid.toRows)
private def box27686_21_gram1467_right : Option (Grid 12) := box27686_21_gram1467_rightRows.map Grid.ofRows
private theorem box27686_21_gram1467_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1467_run32 0 0 3 7 (47668099006672) true = box27686_21_gram1467_right := by decide +kernel

private def box27686_21_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1467_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582738173217387a196719731a6218621762198409140321096b861a587a382a38493a2738273817321738073765391439043a371537143717031a62186213270))).map Grid.toRows)
private def box27686_21_gram1468_run0 : Option (Grid 12) := box27686_21_gram1468_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1468_run0_eq : (box27686_21_gram1467_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582738173217387a196719731a6218621762198409140321096b861a587a382a38493a2738273817321738073765391439043a371537143717031a62186213270)) = box27686_21_gram1468_run0 := by decide +kernel

private def box27686_21_gram1468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1468_run0.bind (run row27686Orientation.signs 5 0x826186b996b898b661a5))).map Grid.toRows)
private def box27686_21_gram1468_run32 : Option (Grid 12) := box27686_21_gram1468_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1468_run32_eq : (box27686_21_gram1468_run0.bind (run row27686Orientation.signs 5 0x826186b996b898b661a5)) = box27686_21_gram1468_run32 := by decide +kernel

private theorem box27686_21_gram1468_run : box27686_21_gram1467_left.bind (run row27686Orientation.signs 37 0x826186b996b898b661a582738173217387a196719731a6218621762198409140321096b861a587a382a38493a2738273817321738073765391439043a371537143717031a62186213270) = box27686_21_gram1468_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b898b661a582738173217387a196719731a6218621762198409140321096b861a587a382a38493a2738273817321738073765391439043a371537143717031a62186213270 box27686_21_gram1468_run0_eq (box27686_21_gram1468_run32_eq)

def box27686_21_gram1468 : Tree 12 := .close 37 0x826186b996b898b661a582738173217387a196719731a6218621762198409140321096b861a587a382a38493a2738273817321738073765391439043a371537143717031a62186213270
private theorem box27686_21_gram1468_checked : box27686_21_gram1468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1467_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1468_run (by decide +kernel)

private def box27686_21_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1467_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617598a382738173217396719731862176213270a940984096b861a587a382a3a9839783a27381732173a073807376539143a37143717031a62186213270))).map Grid.toRows)
private def box27686_21_gram1469_run0 : Option (Grid 12) := box27686_21_gram1469_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1469_run0_eq : (box27686_21_gram1467_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617598a382738173217396719731862176213270a940984096b861a587a382a3a9839783a27381732173a073807376539143a37143717031a62186213270)) = box27686_21_gram1469_run0 := by decide +kernel

private def box27686_21_gram1469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1469_run0.bind (run row27686Orientation.signs 3 0x862186b996b8))).map Grid.toRows)
private def box27686_21_gram1469_run32 : Option (Grid 12) := box27686_21_gram1469_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1469_run32_eq : (box27686_21_gram1469_run0.bind (run row27686Orientation.signs 3 0x862186b996b8)) = box27686_21_gram1469_run32 := by decide +kernel

private theorem box27686_21_gram1469_run : box27686_21_gram1467_right.bind (run row27686Orientation.signs 35 0x862186b996b898b6617598a382738173217396719731862176213270a940984096b861a587a382a3a9839783a27381732173a073807376539143a37143717031a62186213270) = box27686_21_gram1469_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x862186b996b898b6617598a382738173217396719731862176213270a940984096b861a587a382a3a9839783a27381732173a073807376539143a37143717031a62186213270 box27686_21_gram1469_run0_eq (box27686_21_gram1469_run32_eq)

def box27686_21_gram1469 : Tree 12 := .close 35 0x862186b996b898b6617598a382738173217396719731862176213270a940984096b861a587a382a3a9839783a27381732173a073807376539143a37143717031a62186213270
private theorem box27686_21_gram1469_checked : box27686_21_gram1469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1467_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1469_run (by decide +kernel)

def box27686_21_gram1467 : Tree 12 := .split 54 0x61a5a62161a5a62161a57051a621984061a5807350737051a62161a550737051a62161a5827321738471a62161a5a273a621321061a5a2738173217387a1a621321061a58493a273817321735073a65363529840321084a787a380a352732173a073807387a175a1a471a371 3 7 (47668099006672) box27686_21_gram1468 box27686_21_gram1469
private theorem box27686_21_gram1467_checked : box27686_21_gram1467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1466_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1467_run box27686_21_gram1467_left_eq box27686_21_gram1467_right_eq box27686_21_gram1468_checked box27686_21_gram1469_checked

private def box27686_21_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1466_right.bind (run row27686Orientation.signs 32 0x617582a176216175217376213270984061a57051a62184a761a5217380735073765387a15031a621327061a5a273a653635253717051403143a787a352732173507375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1470_run0 : Option (Grid 12) := box27686_21_gram1470_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1470_run0_eq : (box27686_21_gram1466_right.bind (run row27686Orientation.signs 32 0x617582a176216175217376213270984061a57051a62184a761a5217380735073765387a15031a621327061a5a273a653635253717051403143a787a352732173507375a1a471a371)) = box27686_21_gram1470_run0 := by decide +kernel

private def box27686_21_gram1470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1470_run0.bind (run row27686Orientation.signs 4 0x617582a176216175))).map Grid.toRows)
private def box27686_21_gram1470_run32 : Option (Grid 12) := box27686_21_gram1470_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1470_run32_eq : (box27686_21_gram1470_run0.bind (run row27686Orientation.signs 4 0x617582a176216175)) = box27686_21_gram1470_run32 := by decide +kernel

private theorem box27686_21_gram1470_run : box27686_21_gram1466_right.bind (run row27686Orientation.signs 36 0x617582a176216175217376213270984061a57051a62184a761a5217380735073765387a15031a621327061a5a273a653635253717051403143a787a352732173507375a1a471a371) = box27686_21_gram1470_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x617582a176216175217376213270984061a57051a62184a761a5217380735073765387a15031a621327061a5a273a653635253717051403143a787a352732173507375a1a471a371 box27686_21_gram1470_run0_eq (box27686_21_gram1470_run32_eq)

private def box27686_21_gram1470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1470_run32 0 0 3 7 (47668099006672) false).map Grid.toRows)
private def box27686_21_gram1470_left : Option (Grid 12) := box27686_21_gram1470_leftRows.map Grid.ofRows
private theorem box27686_21_gram1470_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1470_run32 0 0 3 7 (47668099006672) false = box27686_21_gram1470_left := by decide +kernel

private def box27686_21_gram1470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1470_run32 0 0 3 7 (47668099006672) true).map Grid.toRows)
private def box27686_21_gram1470_right : Option (Grid 12) := box27686_21_gram1470_rightRows.map Grid.ofRows
private theorem box27686_21_gram1470_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1470_run32 0 0 3 7 (47668099006672) true = box27686_21_gram1470_right := by decide +kernel

private def box27686_21_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1470_left.bind (run row27686Orientation.signs 32 0x96b898b696719731862176219840914086b961a5827381732173807391439671705197314031a621762198409140321084a743a787a38493a27321738073507391439043a3714371))).map Grid.toRows)
private def box27686_21_gram1471_run0 : Option (Grid 12) := box27686_21_gram1471_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1471_run0_eq : (box27686_21_gram1470_left.bind (run row27686Orientation.signs 32 0x96b898b696719731862176219840914086b961a5827381732173807391439671705197314031a621762198409140321084a743a787a38493a27321738073507391439043a3714371)) = box27686_21_gram1471_run0 := by decide +kernel

private def box27686_21_gram1471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1471_run0.bind (run row27686Orientation.signs 4 0x96b898b696719731))).map Grid.toRows)
private def box27686_21_gram1471_run32 : Option (Grid 12) := box27686_21_gram1471_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1471_run32_eq : (box27686_21_gram1471_run0.bind (run row27686Orientation.signs 4 0x96b898b696719731)) = box27686_21_gram1471_run32 := by decide +kernel

private theorem box27686_21_gram1471_run : box27686_21_gram1470_left.bind (run row27686Orientation.signs 36 0x96b898b696719731862176219840914086b961a5827381732173807391439671705197314031a621762198409140321084a743a787a38493a27321738073507391439043a3714371) = box27686_21_gram1471_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b696719731862176219840914086b961a5827381732173807391439671705197314031a621762198409140321084a743a787a38493a27321738073507391439043a3714371 box27686_21_gram1471_run0_eq (box27686_21_gram1471_run32_eq)

def box27686_21_gram1471 : Tree 12 := .close 36 0x96b898b696719731862176219840914086b961a5827381732173807391439671705197314031a621762198409140321084a743a787a38493a27321738073507391439043a3714371
private theorem box27686_21_gram1471_checked : box27686_21_gram1471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1470_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1471_run (by decide +kernel)

private def box27686_21_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1470_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a582738173217396719731a6218621762132709840914084a787a382a38493a273827381732173807391439043a371437170313270))).map Grid.toRows)
private def box27686_21_gram1472_run0 : Option (Grid 12) := box27686_21_gram1472_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1472_run0_eq : (box27686_21_gram1470_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a582738173217396719731a6218621762132709840914084a787a382a38493a273827381732173807391439043a371437170313270)) = box27686_21_gram1472_run0 := by decide +kernel

private def box27686_21_gram1472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1472_run0.bind (run row27686Orientation.signs 1 0x8162))).map Grid.toRows)
private def box27686_21_gram1472_run32 : Option (Grid 12) := box27686_21_gram1472_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1472_run32_eq : (box27686_21_gram1472_run0.bind (run row27686Orientation.signs 1 0x8162)) = box27686_21_gram1472_run32 := by decide +kernel

private theorem box27686_21_gram1472_run : box27686_21_gram1470_right.bind (run row27686Orientation.signs 33 0x81628132826186b996b898b661a582738173217396719731a6218621762132709840914084a787a382a38493a273827381732173807391439043a371437170313270) = box27686_21_gram1472_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x81628132826186b996b898b661a582738173217396719731a6218621762132709840914084a787a382a38493a273827381732173807391439043a371437170313270 box27686_21_gram1472_run0_eq (box27686_21_gram1472_run32_eq)

def box27686_21_gram1472 : Tree 12 := .close 33 0x81628132826186b996b898b661a582738173217396719731a6218621762132709840914084a787a382a38493a273827381732173807391439043a371437170313270
private theorem box27686_21_gram1472_checked : box27686_21_gram1472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1470_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1472_run (by decide +kernel)

def box27686_21_gram1470 : Tree 12 := .split 36 0x617582a176216175217376213270984061a57051a62184a761a5217380735073765387a15031a621327061a5a273a653635253717051403143a787a352732173507375a1a471a371 3 7 (47668099006672) box27686_21_gram1471 box27686_21_gram1472
private theorem box27686_21_gram1470_checked : box27686_21_gram1470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1466_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1470_run box27686_21_gram1470_left_eq box27686_21_gram1470_right_eq box27686_21_gram1471_checked box27686_21_gram1472_checked

def box27686_21_gram1466 : Tree 12 := .split 7 0x637253714031327075a143717031 1 10 (127608652450449) box27686_21_gram1467 box27686_21_gram1470
private theorem box27686_21_gram1466_checked : box27686_21_gram1466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1460_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1466_run box27686_21_gram1466_left_eq box27686_21_gram1466_right_eq box27686_21_gram1467_checked box27686_21_gram1470_checked

def box27686_21_gram1460 : Tree 12 := .split 0 0x0 1 7 (-59244553927813) box27686_21_gram1461 box27686_21_gram1466
theorem box27686_21_gram1460_checked : box27686_21_gram1460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1459_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1460_run box27686_21_gram1460_left_eq box27686_21_gram1460_right_eq box27686_21_gram1461_checked box27686_21_gram1466_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
