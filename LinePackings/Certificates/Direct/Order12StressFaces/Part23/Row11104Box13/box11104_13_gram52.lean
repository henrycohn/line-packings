module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

/-! # Gram checks for row 11104 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_13_gram52_run : box11104_13_gram51_left.bind (run row11104Orientation.signs 0 0x0) = box11104_13_gram51_left :=
  run_from_zero row11104Orientation.signs 0 box11104_13_gram51_left

private def box11104_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram51_left 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11104_13_gram52_left : Option (Grid 12) := box11104_13_gram52_leftRows.map Grid.ofRows
private theorem box11104_13_gram52_left_eq : splitChild? row11104Orientation.signs box11104_13_gram51_left 0 0 3 4 (47036072955622) false = box11104_13_gram52_left := by decide +kernel

private def box11104_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram51_left 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11104_13_gram52_right : Option (Grid 12) := box11104_13_gram52_rightRows.map Grid.ofRows
private theorem box11104_13_gram52_right_eq : splitChild? row11104Orientation.signs box11104_13_gram51_left 0 0 3 4 (47036072955622) true = box11104_13_gram52_right := by decide +kernel

private def box11104_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram52_left.bind (run row11104Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11104_13_gram53_run0 : Option (Grid 12) := box11104_13_gram53_run0Rows.map Grid.ofRows
private theorem box11104_13_gram53_run0_eq : (box11104_13_gram52_left.bind (run row11104Orientation.signs 1 0x4031)) = box11104_13_gram53_run0 := by decide +kernel

private theorem box11104_13_gram53_run : box11104_13_gram52_left.bind (run row11104Orientation.signs 1 0x4031) = box11104_13_gram53_run0 :=
  box11104_13_gram53_run0_eq

private def box11104_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram53_run0 0 0 3 6 (80036237967893) false).map Grid.toRows)
private def box11104_13_gram53_left : Option (Grid 12) := box11104_13_gram53_leftRows.map Grid.ofRows
private theorem box11104_13_gram53_left_eq : splitChild? row11104Orientation.signs box11104_13_gram53_run0 0 0 3 6 (80036237967893) false = box11104_13_gram53_left := by decide +kernel

private def box11104_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram53_run0 0 0 3 6 (80036237967893) true).map Grid.toRows)
private def box11104_13_gram53_right : Option (Grid 12) := box11104_13_gram53_rightRows.map Grid.ofRows
private theorem box11104_13_gram53_right_eq : splitChild? row11104Orientation.signs box11104_13_gram53_run0 0 0 3 6 (80036237967893) true = box11104_13_gram53_right := by decide +kernel

private def box11104_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram53_left.bind (run row11104Orientation.signs 5 0xb3979364706360436031))).map Grid.toRows)
private def box11104_13_gram54_run0 : Option (Grid 12) := box11104_13_gram54_run0Rows.map Grid.ofRows
private theorem box11104_13_gram54_run0_eq : (box11104_13_gram53_left.bind (run row11104Orientation.signs 5 0xb3979364706360436031)) = box11104_13_gram54_run0 := by decide +kernel

private theorem box11104_13_gram54_run : box11104_13_gram53_left.bind (run row11104Orientation.signs 5 0xb3979364706360436031) = box11104_13_gram54_run0 :=
  box11104_13_gram54_run0_eq

private def box11104_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram54_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11104_13_gram54_left : Option (Grid 12) := box11104_13_gram54_leftRows.map Grid.ofRows
private theorem box11104_13_gram54_left_eq : splitChild? row11104Orientation.signs box11104_13_gram54_run0 0 0 3 4 (37359182528975) false = box11104_13_gram54_left := by decide +kernel

private def box11104_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram54_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11104_13_gram54_right : Option (Grid 12) := box11104_13_gram54_rightRows.map Grid.ofRows
private theorem box11104_13_gram54_right_eq : splitChild? row11104Orientation.signs box11104_13_gram54_run0 0 0 3 4 (37359182528975) true = box11104_13_gram54_right := by decide +kernel

private def box11104_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram54_left.bind (run row11104Orientation.signs 24 0xb48390317521849372635163754391439043653232602140a7b997649364b18374637163654381436143604340317430))).map Grid.toRows)
private def box11104_13_gram55_run0 : Option (Grid 12) := box11104_13_gram55_run0Rows.map Grid.ofRows
private theorem box11104_13_gram55_run0_eq : (box11104_13_gram54_left.bind (run row11104Orientation.signs 24 0xb48390317521849372635163754391439043653232602140a7b997649364b18374637163654381436143604340317430)) = box11104_13_gram55_run0 := by decide +kernel

private theorem box11104_13_gram55_run : box11104_13_gram54_left.bind (run row11104Orientation.signs 24 0xb48390317521849372635163754391439043653232602140a7b997649364b18374637163654381436143604340317430) = box11104_13_gram55_run0 :=
  box11104_13_gram55_run0_eq

private def box11104_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram55_run0 0 0 3 6 (74800843381336) false).map Grid.toRows)
private def box11104_13_gram55_left : Option (Grid 12) := box11104_13_gram55_leftRows.map Grid.ofRows
private theorem box11104_13_gram55_left_eq : splitChild? row11104Orientation.signs box11104_13_gram55_run0 0 0 3 6 (74800843381336) false = box11104_13_gram55_left := by decide +kernel

private def box11104_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram55_run0 0 0 3 6 (74800843381336) true).map Grid.toRows)
private def box11104_13_gram55_right : Option (Grid 12) := box11104_13_gram55_rightRows.map Grid.ofRows
private theorem box11104_13_gram55_right_eq : splitChild? row11104Orientation.signs box11104_13_gram55_run0 0 0 3 6 (74800843381336) true = box11104_13_gram55_right := by decide +kernel

private def box11104_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram55_left.bind (run row11104Orientation.signs 32 0x534254ba5376b4a542a575a4b57354636543a2436532326054baa37575a4b573b563756354634263653260313260a7b9b497b397a376a394b674a674976493647463614360436031))).map Grid.toRows)
private def box11104_13_gram56_run0 : Option (Grid 12) := box11104_13_gram56_run0Rows.map Grid.ofRows
private theorem box11104_13_gram56_run0_eq : (box11104_13_gram55_left.bind (run row11104Orientation.signs 32 0x534254ba5376b4a542a575a4b57354636543a2436532326054baa37575a4b573b563756354634263653260313260a7b9b497b397a376a394b674a674976493647463614360436031)) = box11104_13_gram56_run0 := by decide +kernel

private def box11104_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram56_run0.bind (run row11104Orientation.signs 4 0x534254ba5376b4a5))).map Grid.toRows)
private def box11104_13_gram56_run32 : Option (Grid 12) := box11104_13_gram56_run32Rows.map Grid.ofRows
private theorem box11104_13_gram56_run32_eq : (box11104_13_gram56_run0.bind (run row11104Orientation.signs 4 0x534254ba5376b4a5)) = box11104_13_gram56_run32 := by decide +kernel

private theorem box11104_13_gram56_run : box11104_13_gram55_left.bind (run row11104Orientation.signs 36 0x534254ba5376b4a542a575a4b57354636543a2436532326054baa37575a4b573b563756354634263653260313260a7b9b497b397a376a394b674a674976493647463614360436031) = box11104_13_gram56_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0x534254ba5376b4a542a575a4b57354636543a2436532326054baa37575a4b573b563756354634263653260313260a7b9b497b397a376a394b674a674976493647463614360436031 box11104_13_gram56_run0_eq (box11104_13_gram56_run32_eq)

def box11104_13_gram56 : Tree 12 := .close 36 0x534254ba5376b4a542a575a4b57354636543a2436532326054baa37575a4b573b563756354634263653260313260a7b9b497b397a376a394b674a674976493647463614360436031
private theorem box11104_13_gram56_checked : box11104_13_gram56.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram56_run (by decide +kernel)

private def box11104_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram55_right.bind (run row11104Orientation.signs 32 0x217575a4546372635163653251703260213054ba3254b483b5734263706350626052b342b2858254325465438243504354bab57375636532326075b8b5738763b563756342636532b671603187903260a7b9b497b397b197976474637163706340638643614360436031))).map Grid.toRows)
private def box11104_13_gram57_run0 : Option (Grid 12) := box11104_13_gram57_run0Rows.map Grid.ofRows
private theorem box11104_13_gram57_run0_eq : (box11104_13_gram55_right.bind (run row11104Orientation.signs 32 0x217575a4546372635163653251703260213054ba3254b483b5734263706350626052b342b2858254325465438243504354bab57375636532326075b8b5738763b563756342636532b671603187903260a7b9b497b397b197976474637163706340638643614360436031)) = box11104_13_gram57_run0 := by decide +kernel

private def box11104_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram57_run0.bind (run row11104Orientation.signs 21 0x217575a4546372635163653251703260213054ba3254b483b5734263706350626052b342b28582543254))).map Grid.toRows)
private def box11104_13_gram57_run32 : Option (Grid 12) := box11104_13_gram57_run32Rows.map Grid.ofRows
private theorem box11104_13_gram57_run32_eq : (box11104_13_gram57_run0.bind (run row11104Orientation.signs 21 0x217575a4546372635163653251703260213054ba3254b483b5734263706350626052b342b28582543254)) = box11104_13_gram57_run32 := by decide +kernel

private theorem box11104_13_gram57_run : box11104_13_gram55_right.bind (run row11104Orientation.signs 53 0x217575a4546372635163653251703260213054ba3254b483b5734263706350626052b342b2858254325465438243504354bab57375636532326075b8b5738763b563756342636532b671603187903260a7b9b497b397b197976474637163706340638643614360436031) = box11104_13_gram57_run32 :=
  run_from_eq row11104Orientation.signs 32 21 0x217575a4546372635163653251703260213054ba3254b483b5734263706350626052b342b2858254325465438243504354bab57375636532326075b8b5738763b563756342636532b671603187903260a7b9b497b397b197976474637163706340638643614360436031 box11104_13_gram57_run0_eq (box11104_13_gram57_run32_eq)

def box11104_13_gram57 : Tree 12 := .close 53 0x217575a4546372635163653251703260213054ba3254b483b5734263706350626052b342b2858254325465438243504354bab57375636532326075b8b5738763b563756342636532b671603187903260a7b9b497b397b197976474637163706340638643614360436031
private theorem box11104_13_gram57_checked : box11104_13_gram57.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram57_run (by decide +kernel)

def box11104_13_gram55 : Tree 12 := .split 24 0xb48390317521849372635163754391439043653232602140a7b997649364b18374637163654381436143604340317430 3 6 (74800843381336) box11104_13_gram56 box11104_13_gram57
private theorem box11104_13_gram55_checked : box11104_13_gram55.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram55_run box11104_13_gram55_left_eq box11104_13_gram55_right_eq box11104_13_gram56_checked box11104_13_gram57_checked

private def box11104_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram54_right.bind (run row11104Orientation.signs 32 0x75a4756354ba54765376b4a575a454a3b573756354636532a341752132402140b497a197a37675a4b584a67472634263516375435432b4903240a7b9b397b09797649364b073746354637163706390436043904140317430))).map Grid.toRows)
private def box11104_13_gram58_run0 : Option (Grid 12) := box11104_13_gram58_run0Rows.map Grid.ofRows
private theorem box11104_13_gram58_run0_eq : (box11104_13_gram54_right.bind (run row11104Orientation.signs 32 0x75a4756354ba54765376b4a575a454a3b573756354636532a341752132402140b497a197a37675a4b584a67472634263516375435432b4903240a7b9b397b09797649364b073746354637163706390436043904140317430)) = box11104_13_gram58_run0 := by decide +kernel

private def box11104_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram58_run0.bind (run row11104Orientation.signs 12 0x75a4756354ba54765376b4a575a454a3b573756354636532))).map Grid.toRows)
private def box11104_13_gram58_run32 : Option (Grid 12) := box11104_13_gram58_run32Rows.map Grid.ofRows
private theorem box11104_13_gram58_run32_eq : (box11104_13_gram58_run0.bind (run row11104Orientation.signs 12 0x75a4756354ba54765376b4a575a454a3b573756354636532)) = box11104_13_gram58_run32 := by decide +kernel

private theorem box11104_13_gram58_run : box11104_13_gram54_right.bind (run row11104Orientation.signs 44 0x75a4756354ba54765376b4a575a454a3b573756354636532a341752132402140b497a197a37675a4b584a67472634263516375435432b4903240a7b9b397b09797649364b073746354637163706390436043904140317430) = box11104_13_gram58_run32 :=
  run_from_eq row11104Orientation.signs 32 12 0x75a4756354ba54765376b4a575a454a3b573756354636532a341752132402140b497a197a37675a4b584a67472634263516375435432b4903240a7b9b397b09797649364b073746354637163706390436043904140317430 box11104_13_gram58_run0_eq (box11104_13_gram58_run32_eq)

def box11104_13_gram58 : Tree 12 := .close 44 0x75a4756354ba54765376b4a575a454a3b573756354636532a341752132402140b497a197a37675a4b584a67472634263516375435432b4903240a7b9b397b09797649364b073746354637163706390436043904140317430
private theorem box11104_13_gram58_checked : box11104_13_gram58.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram58_run (by decide +kernel)

def box11104_13_gram54 : Tree 12 := .split 5 0xb3979364706360436031 3 4 (37359182528975) box11104_13_gram55 box11104_13_gram58
private theorem box11104_13_gram54_checked : box11104_13_gram54.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram54_run box11104_13_gram54_left_eq box11104_13_gram54_right_eq box11104_13_gram55_checked box11104_13_gram58_checked

private def box11104_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram53_right.bind (run row11104Orientation.signs 3 0x936454637163))).map Grid.toRows)
private def box11104_13_gram59_run0 : Option (Grid 12) := box11104_13_gram59_run0Rows.map Grid.ofRows
private theorem box11104_13_gram59_run0_eq : (box11104_13_gram53_right.bind (run row11104Orientation.signs 3 0x936454637163)) = box11104_13_gram59_run0 := by decide +kernel

private theorem box11104_13_gram59_run : box11104_13_gram53_right.bind (run row11104Orientation.signs 3 0x936454637163) = box11104_13_gram59_run0 :=
  box11104_13_gram59_run0_eq

private def box11104_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram59_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11104_13_gram59_left : Option (Grid 12) := box11104_13_gram59_leftRows.map Grid.ofRows
private theorem box11104_13_gram59_left_eq : splitChild? row11104Orientation.signs box11104_13_gram59_run0 0 0 3 4 (37359182528975) false = box11104_13_gram59_left := by decide +kernel

private def box11104_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram59_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11104_13_gram59_right : Option (Grid 12) := box11104_13_gram59_rightRows.map Grid.ofRows
private theorem box11104_13_gram59_right_eq : splitChild? row11104Orientation.signs box11104_13_gram59_run0 0 0 3 4 (37359182528975) true = box11104_13_gram59_right := by decide +kernel

private def box11104_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram59_left.bind (run row11104Orientation.signs 10 0x8493754391433240214093647463654374314031))).map Grid.toRows)
private def box11104_13_gram60_run0 : Option (Grid 12) := box11104_13_gram60_run0Rows.map Grid.ofRows
private theorem box11104_13_gram60_run0_eq : (box11104_13_gram59_left.bind (run row11104Orientation.signs 10 0x8493754391433240214093647463654374314031)) = box11104_13_gram60_run0 := by decide +kernel

private theorem box11104_13_gram60_run : box11104_13_gram59_left.bind (run row11104Orientation.signs 10 0x8493754391433240214093647463654374314031) = box11104_13_gram60_run0 :=
  box11104_13_gram60_run0_eq

private def box11104_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram60_run0 0 0 3 6 (85271632554449) false).map Grid.toRows)
private def box11104_13_gram60_left : Option (Grid 12) := box11104_13_gram60_leftRows.map Grid.ofRows
private theorem box11104_13_gram60_left_eq : splitChild? row11104Orientation.signs box11104_13_gram60_run0 0 0 3 6 (85271632554449) false = box11104_13_gram60_left := by decide +kernel

private def box11104_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram60_run0 0 0 3 6 (85271632554449) true).map Grid.toRows)
private def box11104_13_gram60_right : Option (Grid 12) := box11104_13_gram60_rightRows.map Grid.ofRows
private theorem box11104_13_gram60_right_eq : splitChild? row11104Orientation.signs box11104_13_gram60_run0 0 0 3 6 (85271632554449) true = box11104_13_gram60_right := by decide +kernel

private def box11104_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram60_left.bind (run row11104Orientation.signs 32 0x54bab573657375b8b573876375638643653287903260b49775a4b5938493b483706395439043903160317521a7b9b39797649364746372637163516361436043))).map Grid.toRows)
private def box11104_13_gram61_run0 : Option (Grid 12) := box11104_13_gram61_run0Rows.map Grid.ofRows
private theorem box11104_13_gram61_run0_eq : (box11104_13_gram60_left.bind (run row11104Orientation.signs 32 0x54bab573657375b8b573876375638643653287903260b49775a4b5938493b483706395439043903160317521a7b9b39797649364746372637163516361436043)) = box11104_13_gram61_run0 := by decide +kernel

private theorem box11104_13_gram61_run : box11104_13_gram60_left.bind (run row11104Orientation.signs 32 0x54bab573657375b8b573876375638643653287903260b49775a4b5938493b483706395439043903160317521a7b9b39797649364746372637163516361436043) = box11104_13_gram61_run0 :=
  box11104_13_gram61_run0_eq

private def box11104_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram61_run0 0 0 3 4 (32520737315651) false).map Grid.toRows)
private def box11104_13_gram61_left : Option (Grid 12) := box11104_13_gram61_leftRows.map Grid.ofRows
private theorem box11104_13_gram61_left_eq : splitChild? row11104Orientation.signs box11104_13_gram61_run0 0 0 3 4 (32520737315651) false = box11104_13_gram61_left := by decide +kernel

private def box11104_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram61_run0 0 0 3 4 (32520737315651) true).map Grid.toRows)
private def box11104_13_gram61_right : Option (Grid 12) := box11104_13_gram61_rightRows.map Grid.ofRows
private theorem box11104_13_gram61_right_eq : splitChild? row11104Orientation.signs box11104_13_gram61_run0 0 0 3 4 (32520737315651) true = box11104_13_gram61_right := by decide +kernel

private def box11104_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram61_left.bind (run row11104Orientation.signs 32 0x21b7b1a6b685b285a6748254a1548493b57375637263426382436532b6716571517021703260324054baa7b975b853b8b497b397b197a197a764976493649164b183876374637263426371637063864381436143604350624031))).map Grid.toRows)
private def box11104_13_gram62_run0 : Option (Grid 12) := box11104_13_gram62_run0Rows.map Grid.ofRows
private theorem box11104_13_gram62_run0_eq : (box11104_13_gram61_left.bind (run row11104Orientation.signs 32 0x21b7b1a6b685b285a6748254a1548493b57375637263426382436532b6716571517021703260324054baa7b975b853b8b497b397b197a197a764976493649164b183876374637263426371637063864381436143604350624031)) = box11104_13_gram62_run0 := by decide +kernel

private def box11104_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram62_run0.bind (run row11104Orientation.signs 13 0x21b7b1a6b685b285a6748254a1548493b5737563726342638243))).map Grid.toRows)
private def box11104_13_gram62_run32 : Option (Grid 12) := box11104_13_gram62_run32Rows.map Grid.ofRows
private theorem box11104_13_gram62_run32_eq : (box11104_13_gram62_run0.bind (run row11104Orientation.signs 13 0x21b7b1a6b685b285a6748254a1548493b5737563726342638243)) = box11104_13_gram62_run32 := by decide +kernel

private theorem box11104_13_gram62_run : box11104_13_gram61_left.bind (run row11104Orientation.signs 45 0x21b7b1a6b685b285a6748254a1548493b57375637263426382436532b6716571517021703260324054baa7b975b853b8b497b397b197a197a764976493649164b183876374637263426371637063864381436143604350624031) = box11104_13_gram62_run32 :=
  run_from_eq row11104Orientation.signs 32 13 0x21b7b1a6b685b285a6748254a1548493b57375637263426382436532b6716571517021703260324054baa7b975b853b8b497b397b197a197a764976493649164b183876374637263426371637063864381436143604350624031 box11104_13_gram62_run0_eq (box11104_13_gram62_run32_eq)

def box11104_13_gram62 : Tree 12 := .close 45 0x21b7b1a6b685b285a6748254a1548493b57375637263426382436532b6716571517021703260324054baa7b975b853b8b497b397b197a197a764976493649164b183876374637263426371637063864381436143604350624031
private theorem box11104_13_gram62_checked : box11104_13_gram62.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram62_run (by decide +kernel)

private def box11104_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram61_right.bind (run row11104Orientation.signs 21 0x50a4a0545463504350626532324054ba53b8b597b497b397a09797649364746342637063954360434031))).map Grid.toRows)
private def box11104_13_gram63_run0 : Option (Grid 12) := box11104_13_gram63_run0Rows.map Grid.ofRows
private theorem box11104_13_gram63_run0_eq : (box11104_13_gram61_right.bind (run row11104Orientation.signs 21 0x50a4a0545463504350626532324054ba53b8b597b497b397a09797649364746342637063954360434031)) = box11104_13_gram63_run0 := by decide +kernel

private theorem box11104_13_gram63_run : box11104_13_gram61_right.bind (run row11104Orientation.signs 21 0x50a4a0545463504350626532324054ba53b8b597b497b397a09797649364746342637063954360434031) = box11104_13_gram63_run0 :=
  box11104_13_gram63_run0_eq

def box11104_13_gram63 : Tree 12 := .close 21 0x50a4a0545463504350626532324054ba53b8b597b497b397a09797649364746342637063954360434031
private theorem box11104_13_gram63_checked : box11104_13_gram63.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram63_run (by decide +kernel)

def box11104_13_gram61 : Tree 12 := .split 32 0x54bab573657375b8b573876375638643653287903260b49775a4b5938493b483706395439043903160317521a7b9b39797649364746372637163516361436043 3 4 (32520737315651) box11104_13_gram62 box11104_13_gram63
private theorem box11104_13_gram61_checked : box11104_13_gram61.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram61_run box11104_13_gram61_left_eq box11104_13_gram61_right_eq box11104_13_gram62_checked box11104_13_gram63_checked

private def box11104_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram60_right.bind (run row11104Orientation.signs 30 0x506254ba657375b8b59775b8b497b483876386438790b59384937563706395439043903160317521b397976493647463726371635163654361436043))).map Grid.toRows)
private def box11104_13_gram64_run0 : Option (Grid 12) := box11104_13_gram64_run0Rows.map Grid.ofRows
private theorem box11104_13_gram64_run0_eq : (box11104_13_gram60_right.bind (run row11104Orientation.signs 30 0x506254ba657375b8b59775b8b497b483876386438790b59384937563706395439043903160317521b397976493647463726371635163654361436043)) = box11104_13_gram64_run0 := by decide +kernel

private theorem box11104_13_gram64_run : box11104_13_gram60_right.bind (run row11104Orientation.signs 30 0x506254ba657375b8b59775b8b497b483876386438790b59384937563706395439043903160317521b397976493647463726371635163654361436043) = box11104_13_gram64_run0 :=
  box11104_13_gram64_run0_eq

private def box11104_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram64_run0 0 0 3 4 (32520737315651) false).map Grid.toRows)
private def box11104_13_gram64_left : Option (Grid 12) := box11104_13_gram64_leftRows.map Grid.ofRows
private theorem box11104_13_gram64_left_eq : splitChild? row11104Orientation.signs box11104_13_gram64_run0 0 0 3 4 (32520737315651) false = box11104_13_gram64_left := by decide +kernel

private def box11104_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram64_run0 0 0 3 4 (32520737315651) true).map Grid.toRows)
private def box11104_13_gram64_right : Option (Grid 12) := box11104_13_gram64_rightRows.map Grid.ofRows
private theorem box11104_13_gram64_right_eq : splitChild? row11104Orientation.signs box11104_13_gram64_run0 0 0 3 4 (32520737315651) true = box11104_13_gram64_right := by decide +kernel

private def box11104_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram64_left.bind (run row11104Orientation.signs 32 0x40854053804350435362506265715170326054ba75b853b8b57487938493b483876375637063864350626532657160315170326054ba75b8b597b497b3979764936484938763746371635163706386439543614360434031))).map Grid.toRows)
private def box11104_13_gram65_run0 : Option (Grid 12) := box11104_13_gram65_run0Rows.map Grid.ofRows
private theorem box11104_13_gram65_run0_eq : (box11104_13_gram64_left.bind (run row11104Orientation.signs 32 0x40854053804350435362506265715170326054ba75b853b8b57487938493b483876375637063864350626532657160315170326054ba75b8b597b497b3979764936484938763746371635163706386439543614360434031)) = box11104_13_gram65_run0 := by decide +kernel

private def box11104_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram65_run0.bind (run row11104Orientation.signs 12 0x40854053804350435362506265715170326054ba75b853b8))).map Grid.toRows)
private def box11104_13_gram65_run32 : Option (Grid 12) := box11104_13_gram65_run32Rows.map Grid.ofRows
private theorem box11104_13_gram65_run32_eq : (box11104_13_gram65_run0.bind (run row11104Orientation.signs 12 0x40854053804350435362506265715170326054ba75b853b8)) = box11104_13_gram65_run32 := by decide +kernel

private theorem box11104_13_gram65_run : box11104_13_gram64_left.bind (run row11104Orientation.signs 44 0x40854053804350435362506265715170326054ba75b853b8b57487938493b483876375637063864350626532657160315170326054ba75b8b597b497b3979764936484938763746371635163706386439543614360434031) = box11104_13_gram65_run32 :=
  run_from_eq row11104Orientation.signs 32 12 0x40854053804350435362506265715170326054ba75b853b8b57487938493b483876375637063864350626532657160315170326054ba75b8b597b497b3979764936484938763746371635163706386439543614360434031 box11104_13_gram65_run0_eq (box11104_13_gram65_run32_eq)

def box11104_13_gram65 : Tree 12 := .close 44 0x40854053804350435362506265715170326054ba75b853b8b57487938493b483876375637063864350626532657160315170326054ba75b8b597b497b3979764936484938763746371635163706386439543614360434031
private theorem box11104_13_gram65_checked : box11104_13_gram65.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram65_run (by decide +kernel)

private def box11104_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram64_right.bind (run row11104Orientation.signs 16 0x75a475635463536265325340324054baa7b9b597b49797647463954350434031))).map Grid.toRows)
private def box11104_13_gram66_run0 : Option (Grid 12) := box11104_13_gram66_run0Rows.map Grid.ofRows
private theorem box11104_13_gram66_run0_eq : (box11104_13_gram64_right.bind (run row11104Orientation.signs 16 0x75a475635463536265325340324054baa7b9b597b49797647463954350434031)) = box11104_13_gram66_run0 := by decide +kernel

private theorem box11104_13_gram66_run : box11104_13_gram64_right.bind (run row11104Orientation.signs 16 0x75a475635463536265325340324054baa7b9b597b49797647463954350434031) = box11104_13_gram66_run0 :=
  box11104_13_gram66_run0_eq

def box11104_13_gram66 : Tree 12 := .close 16 0x75a475635463536265325340324054baa7b9b597b49797647463954350434031
private theorem box11104_13_gram66_checked : box11104_13_gram66.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram66_run (by decide +kernel)

def box11104_13_gram64 : Tree 12 := .split 30 0x506254ba657375b8b59775b8b497b483876386438790b59384937563706395439043903160317521b397976493647463726371635163654361436043 3 4 (32520737315651) box11104_13_gram65 box11104_13_gram66
private theorem box11104_13_gram64_checked : box11104_13_gram64.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram60_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram64_run box11104_13_gram64_left_eq box11104_13_gram64_right_eq box11104_13_gram65_checked box11104_13_gram66_checked

def box11104_13_gram60 : Tree 12 := .split 10 0x8493754391433240214093647463654374314031 3 6 (85271632554449) box11104_13_gram61 box11104_13_gram64
private theorem box11104_13_gram60_checked : box11104_13_gram60.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram60_run box11104_13_gram60_left_eq box11104_13_gram60_right_eq box11104_13_gram61_checked box11104_13_gram64_checked

private def box11104_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram59_right.bind (run row11104Orientation.signs 32 0x74b2b472b48072b942b7b4a5b2a5a254b573b342b04254bab2a5a254b483b342b49054ba72b9b483b342b042b2a5a254a243b08254bab285a375b57375b8b57387638790b497b297a37675a4a674b5938643924382438043b490a7b9b097b27497648493b483b273756374637263426395439043653254327521b4903240214074307520b397b0979364b073546372635163706365436143904360435043a341904140313240))).map Grid.toRows)
private def box11104_13_gram67_run0 : Option (Grid 12) := box11104_13_gram67_run0Rows.map Grid.ofRows
private theorem box11104_13_gram67_run0_eq : (box11104_13_gram59_right.bind (run row11104Orientation.signs 32 0x74b2b472b48072b942b7b4a5b2a5a254b573b342b04254bab2a5a254b483b342b49054ba72b9b483b342b042b2a5a254a243b08254bab285a375b57375b8b57387638790b497b297a37675a4a674b5938643924382438043b490a7b9b097b27497648493b483b273756374637263426395439043653254327521b4903240214074307520b397b0979364b073546372635163706365436143904360435043a341904140313240)) = box11104_13_gram67_run0 := by decide +kernel

private def box11104_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram67_run0.bind (run row11104Orientation.signs 32 0x74b2b472b48072b942b7b4a5b2a5a254b573b342b04254bab2a5a254b483b342b49054ba72b9b483b342b042b2a5a254a243b08254bab285a375b57375b8b57387638790b497b297a37675a4a674b5938643924382438043b490a7b9b097b27497648493b483))).map Grid.toRows)
private def box11104_13_gram67_run32 : Option (Grid 12) := box11104_13_gram67_run32Rows.map Grid.ofRows
private theorem box11104_13_gram67_run32_eq : (box11104_13_gram67_run0.bind (run row11104Orientation.signs 32 0x74b2b472b48072b942b7b4a5b2a5a254b573b342b04254bab2a5a254b483b342b49054ba72b9b483b342b042b2a5a254a243b08254bab285a375b57375b8b57387638790b497b297a37675a4a674b5938643924382438043b490a7b9b097b27497648493b483)) = box11104_13_gram67_run32 := by decide +kernel

private def box11104_13_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram67_run32.bind (run row11104Orientation.signs 19 0x74b2b472b48072b942b7b4a5b2a5a254b573b342b04254bab2a5a254b483b342b49054ba72b9))).map Grid.toRows)
private def box11104_13_gram67_run64 : Option (Grid 12) := box11104_13_gram67_run64Rows.map Grid.ofRows
private theorem box11104_13_gram67_run64_eq : (box11104_13_gram67_run32.bind (run row11104Orientation.signs 19 0x74b2b472b48072b942b7b4a5b2a5a254b573b342b04254bab2a5a254b483b342b49054ba72b9)) = box11104_13_gram67_run64 := by decide +kernel

private theorem box11104_13_gram67_run : box11104_13_gram59_right.bind (run row11104Orientation.signs 83 0x74b2b472b48072b942b7b4a5b2a5a254b573b342b04254bab2a5a254b483b342b49054ba72b9b483b342b042b2a5a254a243b08254bab285a375b57375b8b57387638790b497b297a37675a4a674b5938643924382438043b490a7b9b097b27497648493b483b273756374637263426395439043653254327521b4903240214074307520b397b0979364b073546372635163706365436143904360435043a341904140313240) = box11104_13_gram67_run64 :=
  run_from_eq row11104Orientation.signs 32 51 0x74b2b472b48072b942b7b4a5b2a5a254b573b342b04254bab2a5a254b483b342b49054ba72b9b483b342b042b2a5a254a243b08254bab285a375b57375b8b57387638790b497b297a37675a4a674b5938643924382438043b490a7b9b097b27497648493b483b273756374637263426395439043653254327521b4903240214074307520b397b0979364b073546372635163706365436143904360435043a341904140313240 box11104_13_gram67_run0_eq (run_from_eq row11104Orientation.signs 32 19 0x74b2b472b48072b942b7b4a5b2a5a254b573b342b04254bab2a5a254b483b342b49054ba72b9b483b342b042b2a5a254a243b08254bab285a375b57375b8b57387638790b497b297a37675a4a674b5938643924382438043b490a7b9b097b27497648493b483 box11104_13_gram67_run32_eq (box11104_13_gram67_run64_eq))

def box11104_13_gram67 : Tree 12 := .close 83 0x74b2b472b48072b942b7b4a5b2a5a254b573b342b04254bab2a5a254b483b342b49054ba72b9b483b342b042b2a5a254a243b08254bab285a375b57375b8b57387638790b497b297a37675a4a674b5938643924382438043b490a7b9b097b27497648493b483b273756374637263426395439043653254327521b4903240214074307520b397b0979364b073546372635163706365436143904360435043a341904140313240
private theorem box11104_13_gram67_checked : box11104_13_gram67.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram67_run (by decide +kernel)

def box11104_13_gram59 : Tree 12 := .split 3 0x936454637163 3 4 (37359182528975) box11104_13_gram60 box11104_13_gram67
private theorem box11104_13_gram59_checked : box11104_13_gram59.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram59_run box11104_13_gram59_left_eq box11104_13_gram59_right_eq box11104_13_gram60_checked box11104_13_gram67_checked

def box11104_13_gram53 : Tree 12 := .split 1 0x4031 3 6 (80036237967893) box11104_13_gram54 box11104_13_gram59
private theorem box11104_13_gram53_checked : box11104_13_gram53.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram53_run box11104_13_gram53_left_eq box11104_13_gram53_right_eq box11104_13_gram54_checked box11104_13_gram59_checked

private def box11104_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram52_right.bind (run row11104Orientation.signs 7 0x7562653274327263324065434031))).map Grid.toRows)
private def box11104_13_gram68_run0 : Option (Grid 12) := box11104_13_gram68_run0Rows.map Grid.ofRows
private theorem box11104_13_gram68_run0_eq : (box11104_13_gram52_right.bind (run row11104Orientation.signs 7 0x7562653274327263324065434031)) = box11104_13_gram68_run0 := by decide +kernel

private theorem box11104_13_gram68_run : box11104_13_gram52_right.bind (run row11104Orientation.signs 7 0x7562653274327263324065434031) = box11104_13_gram68_run0 :=
  box11104_13_gram68_run0_eq

private def box11104_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram68_run0 0 0 3 6 (80036237967893) false).map Grid.toRows)
private def box11104_13_gram68_left : Option (Grid 12) := box11104_13_gram68_leftRows.map Grid.ofRows
private theorem box11104_13_gram68_left_eq : splitChild? row11104Orientation.signs box11104_13_gram68_run0 0 0 3 6 (80036237967893) false = box11104_13_gram68_left := by decide +kernel

private def box11104_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram68_run0 0 0 3 6 (80036237967893) true).map Grid.toRows)
private def box11104_13_gram68_right : Option (Grid 12) := box11104_13_gram68_rightRows.map Grid.ofRows
private theorem box11104_13_gram68_right_eq : splitChild? row11104Orientation.signs box11104_13_gram68_run0 0 0 3 6 (80036237967893) true = box11104_13_gram68_right := by decide +kernel

private def box11104_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram68_left.bind (run row11104Orientation.signs 5 0xa7b99764a25474635463))).map Grid.toRows)
private def box11104_13_gram69_run0 : Option (Grid 12) := box11104_13_gram69_run0Rows.map Grid.ofRows
private theorem box11104_13_gram69_run0_eq : (box11104_13_gram68_left.bind (run row11104Orientation.signs 5 0xa7b99764a25474635463)) = box11104_13_gram69_run0 := by decide +kernel

private theorem box11104_13_gram69_run : box11104_13_gram68_left.bind (run row11104Orientation.signs 5 0xa7b99764a25474635463) = box11104_13_gram69_run0 :=
  box11104_13_gram69_run0_eq

private def box11104_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram69_run0 0 0 3 4 (56712963382269) false).map Grid.toRows)
private def box11104_13_gram69_left : Option (Grid 12) := box11104_13_gram69_leftRows.map Grid.ofRows
private theorem box11104_13_gram69_left_eq : splitChild? row11104Orientation.signs box11104_13_gram69_run0 0 0 3 4 (56712963382269) false = box11104_13_gram69_left := by decide +kernel

private def box11104_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram69_run0 0 0 3 4 (56712963382269) true).map Grid.toRows)
private def box11104_13_gram69_right : Option (Grid 12) := box11104_13_gram69_rightRows.map Grid.ofRows
private theorem box11104_13_gram69_right_eq : splitChild? row11104Orientation.signs box11104_13_gram69_run0 0 0 3 4 (56712963382269) true = box11104_13_gram69_right := by decide +kernel

private def box11104_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram69_left.bind (run row11104Orientation.signs 29 0xa253a243a352a3425376a275327575a4a274a76475637263a653a25365325432a3413240a7b9a197a376a6749764916474634263716361434031))).map Grid.toRows)
private def box11104_13_gram70_run0 : Option (Grid 12) := box11104_13_gram70_run0Rows.map Grid.ofRows
private theorem box11104_13_gram70_run0_eq : (box11104_13_gram69_left.bind (run row11104Orientation.signs 29 0xa253a243a352a3425376a275327575a4a274a76475637263a653a25365325432a3413240a7b9a197a376a6749764916474634263716361434031)) = box11104_13_gram70_run0 := by decide +kernel

private theorem box11104_13_gram70_run : box11104_13_gram69_left.bind (run row11104Orientation.signs 29 0xa253a243a352a3425376a275327575a4a274a76475637263a653a25365325432a3413240a7b9a197a376a6749764916474634263716361434031) = box11104_13_gram70_run0 :=
  box11104_13_gram70_run0_eq

def box11104_13_gram70 : Tree 12 := .close 29 0xa253a243a352a3425376a275327575a4a274a76475637263a653a25365325432a3413240a7b9a197a376a6749764916474634263716361434031
private theorem box11104_13_gram70_checked : box11104_13_gram70.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram70_run (by decide +kernel)

private def box11104_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram69_right.bind (run row11104Orientation.signs 20 0x327575a4a76475637263a65365325432a3413240a7b9a19797649164746354634263614340313240))).map Grid.toRows)
private def box11104_13_gram71_run0 : Option (Grid 12) := box11104_13_gram71_run0Rows.map Grid.ofRows
private theorem box11104_13_gram71_run0_eq : (box11104_13_gram69_right.bind (run row11104Orientation.signs 20 0x327575a4a76475637263a65365325432a3413240a7b9a19797649164746354634263614340313240)) = box11104_13_gram71_run0 := by decide +kernel

private theorem box11104_13_gram71_run : box11104_13_gram69_right.bind (run row11104Orientation.signs 20 0x327575a4a76475637263a65365325432a3413240a7b9a19797649164746354634263614340313240) = box11104_13_gram71_run0 :=
  box11104_13_gram71_run0_eq

def box11104_13_gram71 : Tree 12 := .close 20 0x327575a4a76475637263a65365325432a3413240a7b9a19797649164746354634263614340313240
private theorem box11104_13_gram71_checked : box11104_13_gram71.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram71_run (by decide +kernel)

def box11104_13_gram69 : Tree 12 := .split 5 0xa7b99764a25474635463 3 4 (56712963382269) box11104_13_gram70 box11104_13_gram71
private theorem box11104_13_gram69_checked : box11104_13_gram69.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram69_run box11104_13_gram69_left_eq box11104_13_gram69_right_eq box11104_13_gram70_checked box11104_13_gram71_checked

private def box11104_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram68_right.bind (run row11104Orientation.signs 11 0xa7b9a197a376a67497649164a2547463546371636143))).map Grid.toRows)
private def box11104_13_gram72_run0 : Option (Grid 12) := box11104_13_gram72_run0Rows.map Grid.ofRows
private theorem box11104_13_gram72_run0_eq : (box11104_13_gram68_right.bind (run row11104Orientation.signs 11 0xa7b9a197a376a67497649164a2547463546371636143)) = box11104_13_gram72_run0 := by decide +kernel

private theorem box11104_13_gram72_run : box11104_13_gram68_right.bind (run row11104Orientation.signs 11 0xa7b9a197a376a67497649164a2547463546371636143) = box11104_13_gram72_run0 :=
  box11104_13_gram72_run0_eq

private def box11104_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram72_run0 0 0 3 4 (56712963382269) false).map Grid.toRows)
private def box11104_13_gram72_left : Option (Grid 12) := box11104_13_gram72_leftRows.map Grid.ofRows
private theorem box11104_13_gram72_left_eq : splitChild? row11104Orientation.signs box11104_13_gram72_run0 0 0 3 4 (56712963382269) false = box11104_13_gram72_left := by decide +kernel

private def box11104_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram72_run0 0 0 3 4 (56712963382269) true).map Grid.toRows)
private def box11104_13_gram72_right : Option (Grid 12) := box11104_13_gram72_rightRows.map Grid.ofRows
private theorem box11104_13_gram72_right_eq : splitChild? row11104Orientation.signs box11104_13_gram72_run0 0 0 3 4 (56712963382269) true = box11104_13_gram72_right := by decide +kernel

private def box11104_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram72_left.bind (run row11104Orientation.signs 21 0x327575a454a375637263a372653254323240a7b9a376a674a274976474637263a253a643a34140313240))).map Grid.toRows)
private def box11104_13_gram73_run0 : Option (Grid 12) := box11104_13_gram73_run0Rows.map Grid.ofRows
private theorem box11104_13_gram73_run0_eq : (box11104_13_gram72_left.bind (run row11104Orientation.signs 21 0x327575a454a375637263a372653254323240a7b9a376a674a274976474637263a253a643a34140313240)) = box11104_13_gram73_run0 := by decide +kernel

private theorem box11104_13_gram73_run : box11104_13_gram72_left.bind (run row11104Orientation.signs 21 0x327575a454a375637263a372653254323240a7b9a376a674a274976474637263a253a643a34140313240) = box11104_13_gram73_run0 :=
  box11104_13_gram73_run0_eq

def box11104_13_gram73 : Tree 12 := .close 21 0x327575a454a375637263a372653254323240a7b9a376a674a274976474637263a253a643a34140313240
private theorem box11104_13_gram73_checked : box11104_13_gram73.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram73_run (by decide +kernel)

private def box11104_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram72_right.bind (run row11104Orientation.signs 19 0x75a454a37563a372a73265325432a3413240a7b9a1979764a364746372634263a253a3414031))).map Grid.toRows)
private def box11104_13_gram74_run0 : Option (Grid 12) := box11104_13_gram74_run0Rows.map Grid.ofRows
private theorem box11104_13_gram74_run0_eq : (box11104_13_gram72_right.bind (run row11104Orientation.signs 19 0x75a454a37563a372a73265325432a3413240a7b9a1979764a364746372634263a253a3414031)) = box11104_13_gram74_run0 := by decide +kernel

private theorem box11104_13_gram74_run : box11104_13_gram72_right.bind (run row11104Orientation.signs 19 0x75a454a37563a372a73265325432a3413240a7b9a1979764a364746372634263a253a3414031) = box11104_13_gram74_run0 :=
  box11104_13_gram74_run0_eq

def box11104_13_gram74 : Tree 12 := .close 19 0x75a454a37563a372a73265325432a3413240a7b9a1979764a364746372634263a253a3414031
private theorem box11104_13_gram74_checked : box11104_13_gram74.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram74_run (by decide +kernel)

def box11104_13_gram72 : Tree 12 := .split 11 0xa7b9a197a376a67497649164a2547463546371636143 3 4 (56712963382269) box11104_13_gram73 box11104_13_gram74
private theorem box11104_13_gram72_checked : box11104_13_gram72.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram72_run box11104_13_gram72_left_eq box11104_13_gram72_right_eq box11104_13_gram73_checked box11104_13_gram74_checked

def box11104_13_gram68 : Tree 12 := .split 7 0x7562653274327263324065434031 3 6 (80036237967893) box11104_13_gram69 box11104_13_gram72
private theorem box11104_13_gram68_checked : box11104_13_gram68.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram68_run box11104_13_gram68_left_eq box11104_13_gram68_right_eq box11104_13_gram69_checked box11104_13_gram72_checked

def box11104_13_gram52 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11104_13_gram53 box11104_13_gram68
theorem box11104_13_gram52_checked : box11104_13_gram52.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram52_run box11104_13_gram52_left_eq box11104_13_gram52_right_eq box11104_13_gram53_checked box11104_13_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
