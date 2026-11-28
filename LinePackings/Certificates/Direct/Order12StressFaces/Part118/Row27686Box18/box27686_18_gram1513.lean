module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1489_right.bind (run row27686Orientation.signs 3 0x507361a575a1))).map Grid.toRows)
private def box27686_18_gram1513_run0 : Option (Grid 12) := box27686_18_gram1513_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1513_run0_eq : (box27686_18_gram1489_right.bind (run row27686Orientation.signs 3 0x507361a575a1)) = box27686_18_gram1513_run0 := by decide +kernel

private theorem box27686_18_gram1513_run : box27686_18_gram1489_right.bind (run row27686Orientation.signs 3 0x507361a575a1) = box27686_18_gram1513_run0 :=
  box27686_18_gram1513_run0_eq

private def box27686_18_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1513_run0 0 0 3 7 (100117796505132) false).map Grid.toRows)
private def box27686_18_gram1513_left : Option (Grid 12) := box27686_18_gram1513_leftRows.map Grid.ofRows
private theorem box27686_18_gram1513_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1513_run0 0 0 3 7 (100117796505132) false = box27686_18_gram1513_left := by decide +kernel

private def box27686_18_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1513_run0 0 0 3 7 (100117796505132) true).map Grid.toRows)
private def box27686_18_gram1513_right : Option (Grid 12) := box27686_18_gram1513_rightRows.map Grid.ofRows
private theorem box27686_18_gram1513_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1513_run0 0 0 3 7 (100117796505132) true = box27686_18_gram1513_right := by decide +kernel

private theorem box27686_18_gram1514_run : box27686_18_gram1513_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1513_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1513_left

private def box27686_18_gram1514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1513_left 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1514_left : Option (Grid 12) := box27686_18_gram1514_leftRows.map Grid.ofRows
private theorem box27686_18_gram1514_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1513_left 0 0 1 10 (149803737569230) false = box27686_18_gram1514_left := by decide +kernel

private def box27686_18_gram1514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1513_left 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1514_right : Option (Grid 12) := box27686_18_gram1514_rightRows.map Grid.ofRows
private theorem box27686_18_gram1514_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1513_left 0 0 1 10 (149803737569230) true = box27686_18_gram1514_right := by decide +kernel

private def box27686_18_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1514_left.bind (run row27686Orientation.signs 4 0x32705073705175a1))).map Grid.toRows)
private def box27686_18_gram1515_run0 : Option (Grid 12) := box27686_18_gram1515_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1515_run0_eq : (box27686_18_gram1514_left.bind (run row27686Orientation.signs 4 0x32705073705175a1)) = box27686_18_gram1515_run0 := by decide +kernel

private theorem box27686_18_gram1515_run : box27686_18_gram1514_left.bind (run row27686Orientation.signs 4 0x32705073705175a1) = box27686_18_gram1515_run0 :=
  box27686_18_gram1515_run0_eq

private def box27686_18_gram1515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1515_run0 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram1515_left : Option (Grid 12) := box27686_18_gram1515_leftRows.map Grid.ofRows
private theorem box27686_18_gram1515_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1515_run0 0 0 1 7 (-57813678873001) false = box27686_18_gram1515_left := by decide +kernel

private def box27686_18_gram1515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1515_run0 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram1515_right : Option (Grid 12) := box27686_18_gram1515_rightRows.map Grid.ofRows
private theorem box27686_18_gram1515_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1515_run0 0 0 1 7 (-57813678873001) true = box27686_18_gram1515_right := by decide +kernel

private def box27686_18_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1515_left.bind (run row27686Orientation.signs 32 0xa083a073a38270828072826186b996b898b661a596758193a6718621762182a0984086b9967561758493819391439571a271762198a084a0a940213043a782a732a761a587a3a653765391436352a3514351327097409540632052739753607254715371a0517051954154315031403160213270213084a743a732a787a3a273807375a1a471a3715371437170517031))).map Grid.toRows)
private def box27686_18_gram1516_run0 : Option (Grid 12) := box27686_18_gram1516_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1516_run0_eq : (box27686_18_gram1515_left.bind (run row27686Orientation.signs 32 0xa083a073a38270828072826186b996b898b661a596758193a6718621762182a0984086b9967561758493819391439571a271762198a084a0a940213043a782a732a761a587a3a653765391436352a3514351327097409540632052739753607254715371a0517051954154315031403160213270213084a743a732a787a3a273807375a1a471a3715371437170517031)) = box27686_18_gram1516_run0 := by decide +kernel

private def box27686_18_gram1516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1516_run0.bind (run row27686Orientation.signs 32 0xa083a073a38270828072826186b996b898b661a596758193a6718621762182a0984086b9967561758493819391439571a271762198a084a0a940213043a782a732a761a587a3a653765391436352a351))).map Grid.toRows)
private def box27686_18_gram1516_run32 : Option (Grid 12) := box27686_18_gram1516_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1516_run32_eq : (box27686_18_gram1516_run0.bind (run row27686Orientation.signs 32 0xa083a073a38270828072826186b996b898b661a596758193a6718621762182a0984086b9967561758493819391439571a271762198a084a0a940213043a782a732a761a587a3a653765391436352a351)) = box27686_18_gram1516_run32 := by decide +kernel

private def box27686_18_gram1516_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1516_run32.bind (run row27686Orientation.signs 8 0xa083a073a38270828072826186b996b8))).map Grid.toRows)
private def box27686_18_gram1516_run64 : Option (Grid 12) := box27686_18_gram1516_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1516_run64_eq : (box27686_18_gram1516_run32.bind (run row27686Orientation.signs 8 0xa083a073a38270828072826186b996b8)) = box27686_18_gram1516_run64 := by decide +kernel

private theorem box27686_18_gram1516_run : box27686_18_gram1515_left.bind (run row27686Orientation.signs 72 0xa083a073a38270828072826186b996b898b661a596758193a6718621762182a0984086b9967561758493819391439571a271762198a084a0a940213043a782a732a761a587a3a653765391436352a3514351327097409540632052739753607254715371a0517051954154315031403160213270213084a743a732a787a3a273807375a1a471a3715371437170517031) = box27686_18_gram1516_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xa083a073a38270828072826186b996b898b661a596758193a6718621762182a0984086b9967561758493819391439571a271762198a084a0a940213043a782a732a761a587a3a653765391436352a3514351327097409540632052739753607254715371a0517051954154315031403160213270213084a743a732a787a3a273807375a1a471a3715371437170517031 box27686_18_gram1516_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xa083a073a38270828072826186b996b898b661a596758193a6718621762182a0984086b9967561758493819391439571a271762198a084a0a940213043a782a732a761a587a3a653765391436352a351 box27686_18_gram1516_run32_eq (box27686_18_gram1516_run64_eq))

def box27686_18_gram1516 : Tree 12 := .close 72 0xa083a073a38270828072826186b996b898b661a596758193a6718621762182a0984086b9967561758493819391439571a271762198a084a0a940213043a782a732a761a587a3a653765391436352a3514351327097409540632052739753607254715371a0517051954154315031403160213270213084a743a732a787a3a273807375a1a471a3715371437170517031
private theorem box27686_18_gram1516_checked : box27686_18_gram1516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1515_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1516_run (by decide +kernel)

private def box27686_18_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1515_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a2712130321021a7a2733270213032a7a273a3717031))).map Grid.toRows)
private def box27686_18_gram1517_run0 : Option (Grid 12) := box27686_18_gram1517_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1517_run0_eq : (box27686_18_gram1515_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a2712130321021a7a2733270213032a7a273a3717031)) = box27686_18_gram1517_run0 := by decide +kernel

private theorem box27686_18_gram1517_run : box27686_18_gram1515_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a2712130321021a7a2733270213032a7a273a3717031) = box27686_18_gram1517_run0 :=
  box27686_18_gram1517_run0_eq

def box27686_18_gram1517 : Tree 12 := .close 20 0x312032a721a7a273a372a3212130321021a7a2712130321021a7a2733270213032a7a273a3717031
private theorem box27686_18_gram1517_checked : box27686_18_gram1517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1515_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1517_run (by decide +kernel)

def box27686_18_gram1515 : Tree 12 := .split 4 0x32705073705175a1 1 7 (-57813678873001) box27686_18_gram1516 box27686_18_gram1517
private theorem box27686_18_gram1515_checked : box27686_18_gram1515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1514_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1515_run box27686_18_gram1515_left_eq box27686_18_gram1515_right_eq box27686_18_gram1516_checked box27686_18_gram1517_checked

private def box27686_18_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1514_right.bind (run row27686Orientation.signs 32 0x6175a273a372762132a0213061a5a273a62132a02130632061a5a2734231a62132a0213032a7a273a351a051503132705371705143a732a761a5a675a27375a1a471a371))).map Grid.toRows)
private def box27686_18_gram1518_run0 : Option (Grid 12) := box27686_18_gram1518_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1518_run0_eq : (box27686_18_gram1514_right.bind (run row27686Orientation.signs 32 0x6175a273a372762132a0213061a5a273a62132a02130632061a5a2734231a62132a0213032a7a273a351a051503132705371705143a732a761a5a675a27375a1a471a371)) = box27686_18_gram1518_run0 := by decide +kernel

private def box27686_18_gram1518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1518_run0.bind (run row27686Orientation.signs 2 0x6175a273))).map Grid.toRows)
private def box27686_18_gram1518_run32 : Option (Grid 12) := box27686_18_gram1518_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1518_run32_eq : (box27686_18_gram1518_run0.bind (run row27686Orientation.signs 2 0x6175a273)) = box27686_18_gram1518_run32 := by decide +kernel

private theorem box27686_18_gram1518_run : box27686_18_gram1514_right.bind (run row27686Orientation.signs 34 0x6175a273a372762132a0213061a5a273a62132a02130632061a5a2734231a62132a0213032a7a273a351a051503132705371705143a732a761a5a675a27375a1a471a371) = box27686_18_gram1518_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x6175a273a372762132a0213061a5a273a62132a02130632061a5a2734231a62132a0213032a7a273a351a051503132705371705143a732a761a5a675a27375a1a471a371 box27686_18_gram1518_run0_eq (box27686_18_gram1518_run32_eq)

private def box27686_18_gram1518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1518_run32 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram1518_left : Option (Grid 12) := box27686_18_gram1518_leftRows.map Grid.ofRows
private theorem box27686_18_gram1518_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1518_run32 0 0 1 7 (-57813678873001) false = box27686_18_gram1518_left := by decide +kernel

private def box27686_18_gram1518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1518_run32 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram1518_right : Option (Grid 12) := box27686_18_gram1518_rightRows.map Grid.ofRows
private theorem box27686_18_gram1518_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1518_run32 0 0 1 7 (-57813678873001) true = box27686_18_gram1518_right := by decide +kernel

private def box27686_18_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1518_left.bind (run row27686Orientation.signs 32 0xa083a07380a2a382a372a0727032a2718271826170517541543143212130321086b942a732a721a798b661a587a38673a2738273a372a671a2714271a35196317621632198a032a0a940213032a721a761a56375a07380739143a37275a1a671a471a37153714371a27170314031a621762132a02130))).map Grid.toRows)
private def box27686_18_gram1519_run0 : Option (Grid 12) := box27686_18_gram1519_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1519_run0_eq : (box27686_18_gram1518_left.bind (run row27686Orientation.signs 32 0xa083a07380a2a382a372a0727032a2718271826170517541543143212130321086b942a732a721a798b661a587a38673a2738273a372a671a2714271a35196317621632198a032a0a940213032a721a761a56375a07380739143a37275a1a671a471a37153714371a27170314031a621762132a02130)) = box27686_18_gram1519_run0 := by decide +kernel

private def box27686_18_gram1519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1519_run0.bind (run row27686Orientation.signs 27 0xa083a07380a2a382a372a0727032a2718271826170517541543143212130321086b942a732a721a798b661a587a38673a2738273a372))).map Grid.toRows)
private def box27686_18_gram1519_run32 : Option (Grid 12) := box27686_18_gram1519_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1519_run32_eq : (box27686_18_gram1519_run0.bind (run row27686Orientation.signs 27 0xa083a07380a2a382a372a0727032a2718271826170517541543143212130321086b942a732a721a798b661a587a38673a2738273a372)) = box27686_18_gram1519_run32 := by decide +kernel

private theorem box27686_18_gram1519_run : box27686_18_gram1518_left.bind (run row27686Orientation.signs 59 0xa083a07380a2a382a372a0727032a2718271826170517541543143212130321086b942a732a721a798b661a587a38673a2738273a372a671a2714271a35196317621632198a032a0a940213032a721a761a56375a07380739143a37275a1a671a471a37153714371a27170314031a621762132a02130) = box27686_18_gram1519_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa083a07380a2a382a372a0727032a2718271826170517541543143212130321086b942a732a721a798b661a587a38673a2738273a372a671a2714271a35196317621632198a032a0a940213032a721a761a56375a07380739143a37275a1a671a471a37153714371a27170314031a621762132a02130 box27686_18_gram1519_run0_eq (box27686_18_gram1519_run32_eq)

def box27686_18_gram1519 : Tree 12 := .close 59 0xa083a07380a2a382a372a0727032a2718271826170517541543143212130321086b942a732a721a798b661a587a38673a2738273a372a671a2714271a35196317621632198a032a0a940213032a721a761a56375a07380739143a37275a1a671a471a37153714371a27170314031a621762132a02130
private theorem box27686_18_gram1519_checked : box27686_18_gram1519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1518_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1519_run (by decide +kernel)

private def box27686_18_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1518_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271))).map Grid.toRows)
private def box27686_18_gram1520_run0 : Option (Grid 12) := box27686_18_gram1520_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1520_run0_eq : (box27686_18_gram1518_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271)) = box27686_18_gram1520_run0 := by decide +kernel

private theorem box27686_18_gram1520_run : box27686_18_gram1518_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271) = box27686_18_gram1520_run0 :=
  box27686_18_gram1520_run0_eq

def box27686_18_gram1520 : Tree 12 := .close 5 0x321032a721a7a371a271
private theorem box27686_18_gram1520_checked : box27686_18_gram1520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1518_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1520_run (by decide +kernel)

def box27686_18_gram1518 : Tree 12 := .split 34 0x6175a273a372762132a0213061a5a273a62132a02130632061a5a2734231a62132a0213032a7a273a351a051503132705371705143a732a761a5a675a27375a1a471a371 1 7 (-57813678873001) box27686_18_gram1519 box27686_18_gram1520
private theorem box27686_18_gram1518_checked : box27686_18_gram1518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1514_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1518_run box27686_18_gram1518_left_eq box27686_18_gram1518_right_eq box27686_18_gram1519_checked box27686_18_gram1520_checked

def box27686_18_gram1514 : Tree 12 := .split 0 0x0 1 10 (149803737569230) box27686_18_gram1515 box27686_18_gram1518
private theorem box27686_18_gram1514_checked : box27686_18_gram1514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1513_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1514_run box27686_18_gram1514_left_eq box27686_18_gram1514_right_eq box27686_18_gram1515_checked box27686_18_gram1518_checked

private def box27686_18_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1513_right.bind (run row27686Orientation.signs 11 0x2130321021303210213032a7a3515031a273a3715371))).map Grid.toRows)
private def box27686_18_gram1521_run0 : Option (Grid 12) := box27686_18_gram1521_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1521_run0_eq : (box27686_18_gram1513_right.bind (run row27686Orientation.signs 11 0x2130321021303210213032a7a3515031a273a3715371)) = box27686_18_gram1521_run0 := by decide +kernel

private theorem box27686_18_gram1521_run : box27686_18_gram1513_right.bind (run row27686Orientation.signs 11 0x2130321021303210213032a7a3515031a273a3715371) = box27686_18_gram1521_run0 :=
  box27686_18_gram1521_run0_eq

private def box27686_18_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1521_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1521_left : Option (Grid 12) := box27686_18_gram1521_leftRows.map Grid.ofRows
private theorem box27686_18_gram1521_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1521_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1521_left := by decide +kernel

private def box27686_18_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1521_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1521_right : Option (Grid 12) := box27686_18_gram1521_rightRows.map Grid.ofRows
private theorem box27686_18_gram1521_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1521_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1521_right := by decide +kernel

private def box27686_18_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1521_left.bind (run row27686Orientation.signs 32 0x21a7a283826186b996b898b696318621632198a082a0a940213086b998b661a563758073a3727032a671a45196315431403186217621632198a082a032a0a940213043a761a5637587a380739143a3727032a671a2718261a45154314031762132a0213043a782a76175a372a271762132a0213061a576a2a271a62132a02130632032a761a587a3a271a351a0515031a6212130537132a075a1a471a271a051))).map Grid.toRows)
private def box27686_18_gram1522_run0 : Option (Grid 12) := box27686_18_gram1522_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1522_run0_eq : (box27686_18_gram1521_left.bind (run row27686Orientation.signs 32 0x21a7a283826186b996b898b696318621632198a082a0a940213086b998b661a563758073a3727032a671a45196315431403186217621632198a082a032a0a940213043a761a5637587a380739143a3727032a671a2718261a45154314031762132a0213043a782a76175a372a271762132a0213061a576a2a271a62132a02130632032a761a587a3a271a351a0515031a6212130537132a075a1a471a271a051)) = box27686_18_gram1522_run0 := by decide +kernel

private def box27686_18_gram1522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1522_run0.bind (run row27686Orientation.signs 32 0x21a7a283826186b996b898b696318621632198a082a0a940213086b998b661a563758073a3727032a671a45196315431403186217621632198a082a032a0a940213043a761a5637587a380739143a3727032a671a2718261a451543140317621))).map Grid.toRows)
private def box27686_18_gram1522_run32 : Option (Grid 12) := box27686_18_gram1522_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1522_run32_eq : (box27686_18_gram1522_run0.bind (run row27686Orientation.signs 32 0x21a7a283826186b996b898b696318621632198a082a0a940213086b998b661a563758073a3727032a671a45196315431403186217621632198a082a032a0a940213043a761a5637587a380739143a3727032a671a2718261a451543140317621)) = box27686_18_gram1522_run32 := by decide +kernel

private def box27686_18_gram1522_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1522_run32.bind (run row27686Orientation.signs 16 0x21a7a283826186b996b898b696318621632198a082a0a940213086b998b661a5))).map Grid.toRows)
private def box27686_18_gram1522_run64 : Option (Grid 12) := box27686_18_gram1522_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1522_run64_eq : (box27686_18_gram1522_run32.bind (run row27686Orientation.signs 16 0x21a7a283826186b996b898b696318621632198a082a0a940213086b998b661a5)) = box27686_18_gram1522_run64 := by decide +kernel

private theorem box27686_18_gram1522_run : box27686_18_gram1521_left.bind (run row27686Orientation.signs 80 0x21a7a283826186b996b898b696318621632198a082a0a940213086b998b661a563758073a3727032a671a45196315431403186217621632198a082a032a0a940213043a761a5637587a380739143a3727032a671a2718261a45154314031762132a0213043a782a76175a372a271762132a0213061a576a2a271a62132a02130632032a761a587a3a271a351a0515031a6212130537132a075a1a471a271a051) = box27686_18_gram1522_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x21a7a283826186b996b898b696318621632198a082a0a940213086b998b661a563758073a3727032a671a45196315431403186217621632198a082a032a0a940213043a761a5637587a380739143a3727032a671a2718261a45154314031762132a0213043a782a76175a372a271762132a0213061a576a2a271a62132a02130632032a761a587a3a271a351a0515031a6212130537132a075a1a471a271a051 box27686_18_gram1522_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x21a7a283826186b996b898b696318621632198a082a0a940213086b998b661a563758073a3727032a671a45196315431403186217621632198a082a032a0a940213043a761a5637587a380739143a3727032a671a2718261a451543140317621 box27686_18_gram1522_run32_eq (box27686_18_gram1522_run64_eq))

def box27686_18_gram1522 : Tree 12 := .close 80 0x21a7a283826186b996b898b696318621632198a082a0a940213086b998b661a563758073a3727032a671a45196315431403186217621632198a082a032a0a940213043a761a5637587a380739143a3727032a671a2718261a45154314031762132a0213043a782a76175a372a271762132a0213061a576a2a271a62132a02130632032a761a587a3a271a351a0515031a6212130537132a075a1a471a271a051
private theorem box27686_18_gram1522_checked : box27686_18_gram1522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1521_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1522_run (by decide +kernel)

private def box27686_18_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1521_right.bind (run row27686Orientation.signs 20 0xa372a351532132a0a230213032a7a2735273a372a351532132a0213032a7527375a1a271a351a051))).map Grid.toRows)
private def box27686_18_gram1523_run0 : Option (Grid 12) := box27686_18_gram1523_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1523_run0_eq : (box27686_18_gram1521_right.bind (run row27686Orientation.signs 20 0xa372a351532132a0a230213032a7a2735273a372a351532132a0213032a7527375a1a271a351a051)) = box27686_18_gram1523_run0 := by decide +kernel

private theorem box27686_18_gram1523_run : box27686_18_gram1521_right.bind (run row27686Orientation.signs 20 0xa372a351532132a0a230213032a7a2735273a372a351532132a0213032a7527375a1a271a351a051) = box27686_18_gram1523_run0 :=
  box27686_18_gram1523_run0_eq

def box27686_18_gram1523 : Tree 12 := .close 20 0xa372a351532132a0a230213032a7a2735273a372a351532132a0213032a7527375a1a271a351a051
private theorem box27686_18_gram1523_checked : box27686_18_gram1523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1521_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1523_run (by decide +kernel)

def box27686_18_gram1521 : Tree 12 := .split 11 0x2130321021303210213032a7a3515031a273a3715371 1 10 (149803737569230) box27686_18_gram1522 box27686_18_gram1523
private theorem box27686_18_gram1521_checked : box27686_18_gram1521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1513_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1521_run box27686_18_gram1521_left_eq box27686_18_gram1521_right_eq box27686_18_gram1522_checked box27686_18_gram1523_checked

def box27686_18_gram1513 : Tree 12 := .split 3 0x507361a575a1 3 7 (100117796505132) box27686_18_gram1514 box27686_18_gram1521
theorem box27686_18_gram1513_checked : box27686_18_gram1513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1489_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1513_run box27686_18_gram1513_left_eq box27686_18_gram1513_right_eq box27686_18_gram1514_checked box27686_18_gram1521_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
