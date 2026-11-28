module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14.Bounds

/-! # Gram checks for row 30343 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_14_gram13_run : box30343_14_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_14_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_14_gram1_right

private def box30343_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram1_right 0 0 4 7 (-73149055251517) false).map Grid.toRows)
private def box30343_14_gram13_left : Option (Grid 12) := box30343_14_gram13_leftRows.map Grid.ofRows
private theorem box30343_14_gram13_left_eq : splitChild? row30343Orientation.signs box30343_14_gram1_right 0 0 4 7 (-73149055251517) false = box30343_14_gram13_left := by decide +kernel

private def box30343_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram1_right 0 0 4 7 (-73149055251517) true).map Grid.toRows)
private def box30343_14_gram13_right : Option (Grid 12) := box30343_14_gram13_rightRows.map Grid.ofRows
private theorem box30343_14_gram13_right_eq : splitChild? row30343Orientation.signs box30343_14_gram1_right 0 0 4 7 (-73149055251517) true = box30343_14_gram13_right := by decide +kernel

private def box30343_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram13_left.bind (run row30343Orientation.signs 11 0x76a474ba64a9a9b4ba7474baba7474baa9b8a8b4ba74))).map Grid.toRows)
private def box30343_14_gram14_run0 : Option (Grid 12) := box30343_14_gram14_run0Rows.map Grid.ofRows
private theorem box30343_14_gram14_run0_eq : (box30343_14_gram13_left.bind (run row30343Orientation.signs 11 0x76a474ba64a9a9b4ba7474baba7474baa9b8a8b4ba74)) = box30343_14_gram14_run0 := by decide +kernel

private theorem box30343_14_gram14_run : box30343_14_gram13_left.bind (run row30343Orientation.signs 11 0x76a474ba64a9a9b4ba7474baba7474baa9b8a8b4ba74) = box30343_14_gram14_run0 :=
  box30343_14_gram14_run0_eq

private def box30343_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram14_run0 0 0 1 7 (-113326061162435) false).map Grid.toRows)
private def box30343_14_gram14_left : Option (Grid 12) := box30343_14_gram14_leftRows.map Grid.ofRows
private theorem box30343_14_gram14_left_eq : splitChild? row30343Orientation.signs box30343_14_gram14_run0 0 0 1 7 (-113326061162435) false = box30343_14_gram14_left := by decide +kernel

private def box30343_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram14_run0 0 0 1 7 (-113326061162435) true).map Grid.toRows)
private def box30343_14_gram14_right : Option (Grid 12) := box30343_14_gram14_rightRows.map Grid.ofRows
private theorem box30343_14_gram14_right_eq : splitChild? row30343Orientation.signs box30343_14_gram14_run0 0 0 1 7 (-113326061162435) true = box30343_14_gram14_right := by decide +kernel

private def box30343_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram14_left.bind (run row30343Orientation.signs 32 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b495a4b694547174ba64a9b6a864a892a6a9b4a5b475b4a894ba74547174baa9b4ba74))).map Grid.toRows)
private def box30343_14_gram15_run0 : Option (Grid 12) := box30343_14_gram15_run0Rows.map Grid.ofRows
private theorem box30343_14_gram15_run0_eq : (box30343_14_gram14_left.bind (run row30343Orientation.signs 32 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b495a4b694547174ba64a9b6a864a892a6a9b4a5b475b4a894ba74547174baa9b4ba74)) = box30343_14_gram15_run0 := by decide +kernel

private theorem box30343_14_gram15_run : box30343_14_gram14_left.bind (run row30343Orientation.signs 32 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b495a4b694547174ba64a9b6a864a892a6a9b4a5b475b4a894ba74547174baa9b4ba74) = box30343_14_gram15_run0 :=
  box30343_14_gram15_run0_eq

private def box30343_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram15_run0 0 0 4 7 (-86311399983385) false).map Grid.toRows)
private def box30343_14_gram15_left : Option (Grid 12) := box30343_14_gram15_leftRows.map Grid.ofRows
private theorem box30343_14_gram15_left_eq : splitChild? row30343Orientation.signs box30343_14_gram15_run0 0 0 4 7 (-86311399983385) false = box30343_14_gram15_left := by decide +kernel

private def box30343_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram15_run0 0 0 4 7 (-86311399983385) true).map Grid.toRows)
private def box30343_14_gram15_right : Option (Grid 12) := box30343_14_gram15_rightRows.map Grid.ofRows
private theorem box30343_14_gram15_right_eq : splitChild? row30343Orientation.signs box30343_14_gram15_run0 0 0 4 7 (-86311399983385) true = box30343_14_gram15_right := by decide +kernel

private def box30343_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram15_left.bind (run row30343Orientation.signs 32 0x706470939053904350439062506260529041504192314031321074ba64a993b843b876a865a864a853b73197b387608721b692a6a296b295a9b497b487b4a5b495b475b476a495a4b1a491a4a894b694ba74a1746174804354714071704185ba74ba86a964a993b843b8b6a876a8b38792a6a9b4a8b487b4a5b461a4ba74))).map Grid.toRows)
private def box30343_14_gram16_run0 : Option (Grid 12) := box30343_14_gram16_run0Rows.map Grid.ofRows
private theorem box30343_14_gram16_run0_eq : (box30343_14_gram15_left.bind (run row30343Orientation.signs 32 0x706470939053904350439062506260529041504192314031321074ba64a993b843b876a865a864a853b73197b387608721b692a6a296b295a9b497b487b4a5b495b475b476a495a4b1a491a4a894b694ba74a1746174804354714071704185ba74ba86a964a993b843b8b6a876a8b38792a6a9b4a8b487b4a5b461a4ba74)) = box30343_14_gram16_run0 := by decide +kernel

private def box30343_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram16_run0.bind (run row30343Orientation.signs 31 0x706470939053904350439062506260529041504192314031321074ba64a993b843b876a865a864a853b73197b387608721b692a6a296b295a9b497b487b4))).map Grid.toRows)
private def box30343_14_gram16_run32 : Option (Grid 12) := box30343_14_gram16_run32Rows.map Grid.ofRows
private theorem box30343_14_gram16_run32_eq : (box30343_14_gram16_run0.bind (run row30343Orientation.signs 31 0x706470939053904350439062506260529041504192314031321074ba64a993b843b876a865a864a853b73197b387608721b692a6a296b295a9b497b487b4)) = box30343_14_gram16_run32 := by decide +kernel

private theorem box30343_14_gram16_run : box30343_14_gram15_left.bind (run row30343Orientation.signs 63 0x706470939053904350439062506260529041504192314031321074ba64a993b843b876a865a864a853b73197b387608721b692a6a296b295a9b497b487b4a5b495b475b476a495a4b1a491a4a894b694ba74a1746174804354714071704185ba74ba86a964a993b843b8b6a876a8b38792a6a9b4a8b487b4a5b461a4ba74) = box30343_14_gram16_run32 :=
  run_from_eq row30343Orientation.signs 32 31 0x706470939053904350439062506260529041504192314031321074ba64a993b843b876a865a864a853b73197b387608721b692a6a296b295a9b497b487b4a5b495b475b476a495a4b1a491a4a894b694ba74a1746174804354714071704185ba74ba86a964a993b843b8b6a876a8b38792a6a9b4a8b487b4a5b461a4ba74 box30343_14_gram16_run0_eq (box30343_14_gram16_run32_eq)

def box30343_14_gram16 : Tree 12 := .close 63 0x706470939053904350439062506260529041504192314031321074ba64a993b843b876a865a864a853b73197b387608721b692a6a296b295a9b497b487b4a5b495b475b476a495a4b1a491a4a894b694ba74a1746174804354714071704185ba74ba86a964a993b843b8b6a876a8b38792a6a9b4a8b487b4a5b461a4ba74
private theorem box30343_14_gram16_checked : box30343_14_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram16_run (by decide +kernel)

private def box30343_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram15_right.bind (run row30343Orientation.signs 32 0x865265425471423182302130321082ba82b965a8319742b621b68076a5b475b491a461a4a894b694b2543254b154807360525471425170415041403185ba86a964a993b843b8b6a876a865a864a861a853b731b73197b38742b642a6a296b295a9b4a8b497b487b4a5b495b475b481b4b1a491a481a4ba74b174a1745471))).map Grid.toRows)
private def box30343_14_gram17_run0 : Option (Grid 12) := box30343_14_gram17_run0Rows.map Grid.ofRows
private theorem box30343_14_gram17_run0_eq : (box30343_14_gram15_right.bind (run row30343Orientation.signs 32 0x865265425471423182302130321082ba82b965a8319742b621b68076a5b475b491a461a4a894b694b2543254b154807360525471425170415041403185ba86a964a993b843b8b6a876a865a864a861a853b731b73197b38742b642a6a296b295a9b4a8b497b487b4a5b495b475b481b4b1a491a481a4ba74b174a1745471)) = box30343_14_gram17_run0 := by decide +kernel

private def box30343_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram17_run0.bind (run row30343Orientation.signs 31 0x865265425471423182302130321082ba82b965a8319742b621b68076a5b475b491a461a4a894b694b2543254b154807360525471425170415041403185ba))).map Grid.toRows)
private def box30343_14_gram17_run32 : Option (Grid 12) := box30343_14_gram17_run32Rows.map Grid.ofRows
private theorem box30343_14_gram17_run32_eq : (box30343_14_gram17_run0.bind (run row30343Orientation.signs 31 0x865265425471423182302130321082ba82b965a8319742b621b68076a5b475b491a461a4a894b694b2543254b154807360525471425170415041403185ba)) = box30343_14_gram17_run32 := by decide +kernel

private theorem box30343_14_gram17_run : box30343_14_gram15_right.bind (run row30343Orientation.signs 63 0x865265425471423182302130321082ba82b965a8319742b621b68076a5b475b491a461a4a894b694b2543254b154807360525471425170415041403185ba86a964a993b843b8b6a876a865a864a861a853b731b73197b38742b642a6a296b295a9b4a8b497b487b4a5b495b475b481b4b1a491a481a4ba74b174a1745471) = box30343_14_gram17_run32 :=
  run_from_eq row30343Orientation.signs 32 31 0x865265425471423182302130321082ba82b965a8319742b621b68076a5b475b491a461a4a894b694b2543254b154807360525471425170415041403185ba86a964a993b843b8b6a876a865a864a861a853b731b73197b38742b642a6a296b295a9b4a8b497b487b4a5b495b475b481b4b1a491a481a4ba74b174a1745471 box30343_14_gram17_run0_eq (box30343_14_gram17_run32_eq)

def box30343_14_gram17 : Tree 12 := .close 63 0x865265425471423182302130321082ba82b965a8319742b621b68076a5b475b491a461a4a894b694b2543254b154807360525471425170415041403185ba86a964a993b843b8b6a876a865a864a861a853b731b73197b38742b642a6a296b295a9b4a8b497b487b4a5b495b475b481b4b1a491a481a4ba74b174a1745471
private theorem box30343_14_gram17_checked : box30343_14_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram17_run (by decide +kernel)

def box30343_14_gram15 : Tree 12 := .split 32 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b495a4b694547174ba64a9b6a864a892a6a9b4a5b475b4a894ba74547174baa9b4ba74 4 7 (-86311399983385) box30343_14_gram16 box30343_14_gram17
private theorem box30343_14_gram15_checked : box30343_14_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram15_run box30343_14_gram15_left_eq box30343_14_gram15_right_eq box30343_14_gram16_checked box30343_14_gram17_checked

private def box30343_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram14_right.bind (run row30343Orientation.signs 14 0x74baa8949184ba7474baa9b481b4b1a481a4ba74a174b07354717041))).map Grid.toRows)
private def box30343_14_gram18_run0 : Option (Grid 12) := box30343_14_gram18_run0Rows.map Grid.ofRows
private theorem box30343_14_gram18_run0_eq : (box30343_14_gram14_right.bind (run row30343Orientation.signs 14 0x74baa8949184ba7474baa9b481b4b1a481a4ba74a174b07354717041)) = box30343_14_gram18_run0 := by decide +kernel

private theorem box30343_14_gram18_run : box30343_14_gram14_right.bind (run row30343Orientation.signs 14 0x74baa8949184ba7474baa9b481b4b1a481a4ba74a174b07354717041) = box30343_14_gram18_run0 :=
  box30343_14_gram18_run0_eq

private def box30343_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram18_run0 0 0 4 7 (-86311399983385) false).map Grid.toRows)
private def box30343_14_gram18_left : Option (Grid 12) := box30343_14_gram18_leftRows.map Grid.ofRows
private theorem box30343_14_gram18_left_eq : splitChild? row30343Orientation.signs box30343_14_gram18_run0 0 0 4 7 (-86311399983385) false = box30343_14_gram18_left := by decide +kernel

private def box30343_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram18_run0 0 0 4 7 (-86311399983385) true).map Grid.toRows)
private def box30343_14_gram18_right : Option (Grid 12) := box30343_14_gram18_rightRows.map Grid.ofRows
private theorem box30343_14_gram18_right_eq : splitChild? row30343Orientation.signs box30343_14_gram18_run0 0 0 4 7 (-86311399983385) true = box30343_14_gram18_right := by decide +kernel

private def box30343_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram18_left.bind (run row30343Orientation.signs 32 0x109790a6a09670969076a9b497b4ba74607470436052a0b150419031403174ba64a993b843b876a865a83197b38797b487b4a5b4a8949184ba74b174a174b04354b1a05190415041403185ba74ba86a993b843b83197a587b387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174))).map Grid.toRows)
private def box30343_14_gram19_run0 : Option (Grid 12) := box30343_14_gram19_run0Rows.map Grid.ofRows
private theorem box30343_14_gram19_run0_eq : (box30343_14_gram18_left.bind (run row30343Orientation.signs 32 0x109790a6a09670969076a9b497b4ba74607470436052a0b150419031403174ba64a993b843b876a865a83197b38797b487b4a5b4a8949184ba74b174a174b04354b1a05190415041403185ba74ba86a993b843b83197a587b387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174)) = box30343_14_gram19_run0 := by decide +kernel

private def box30343_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram19_run0.bind (run row30343Orientation.signs 23 0x109790a6a09670969076a9b497b4ba74607470436052a0b150419031403174ba64a993b843b876a865a83197b387))).map Grid.toRows)
private def box30343_14_gram19_run32 : Option (Grid 12) := box30343_14_gram19_run32Rows.map Grid.ofRows
private theorem box30343_14_gram19_run32_eq : (box30343_14_gram19_run0.bind (run row30343Orientation.signs 23 0x109790a6a09670969076a9b497b4ba74607470436052a0b150419031403174ba64a993b843b876a865a83197b387)) = box30343_14_gram19_run32 := by decide +kernel

private theorem box30343_14_gram19_run : box30343_14_gram18_left.bind (run row30343Orientation.signs 55 0x109790a6a09670969076a9b497b4ba74607470436052a0b150419031403174ba64a993b843b876a865a83197b38797b487b4a5b4a8949184ba74b174a174b04354b1a05190415041403185ba74ba86a993b843b83197a587b387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174) = box30343_14_gram19_run32 :=
  run_from_eq row30343Orientation.signs 32 23 0x109790a6a09670969076a9b497b4ba74607470436052a0b150419031403174ba64a993b843b876a865a83197b38797b487b4a5b4a8949184ba74b174a174b04354b1a05190415041403185ba74ba86a993b843b83197a587b387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174 box30343_14_gram19_run0_eq (box30343_14_gram19_run32_eq)

def box30343_14_gram19 : Tree 12 := .close 55 0x109790a6a09670969076a9b497b4ba74607470436052a0b150419031403174ba64a993b843b876a865a83197b38797b487b4a5b4a8949184ba74b174a174b04354b1a05190415041403185ba74ba86a993b843b83197a587b387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174
private theorem box30343_14_gram19_checked : box30343_14_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram19_run (by decide +kernel)

private def box30343_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram18_right.bind (run row30343Orientation.signs 32 0x7096907670b5b0a5a5b475b47093a063b043504350629052605254719031403163b8b6a876a865a83197a5b475b460b495a491a4a894b694a394b043504354719041403185ba86a964a993b843b853b731b763973197b387938792a6a9b497b487b4a5b475b4ba74b174a1745471))).map Grid.toRows)
private def box30343_14_gram20_run0 : Option (Grid 12) := box30343_14_gram20_run0Rows.map Grid.ofRows
private theorem box30343_14_gram20_run0_eq : (box30343_14_gram18_right.bind (run row30343Orientation.signs 32 0x7096907670b5b0a5a5b475b47093a063b043504350629052605254719031403163b8b6a876a865a83197a5b475b460b495a491a4a894b694a394b043504354719041403185ba86a964a993b843b853b731b763973197b387938792a6a9b497b487b4a5b475b4ba74b174a1745471)) = box30343_14_gram20_run0 := by decide +kernel

private def box30343_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram20_run0.bind (run row30343Orientation.signs 23 0x7096907670b5b0a5a5b475b47093a063b043504350629052605254719031403163b8b6a876a865a83197a5b475b4))).map Grid.toRows)
private def box30343_14_gram20_run32 : Option (Grid 12) := box30343_14_gram20_run32Rows.map Grid.ofRows
private theorem box30343_14_gram20_run32_eq : (box30343_14_gram20_run0.bind (run row30343Orientation.signs 23 0x7096907670b5b0a5a5b475b47093a063b043504350629052605254719031403163b8b6a876a865a83197a5b475b4)) = box30343_14_gram20_run32 := by decide +kernel

private theorem box30343_14_gram20_run : box30343_14_gram18_right.bind (run row30343Orientation.signs 55 0x7096907670b5b0a5a5b475b47093a063b043504350629052605254719031403163b8b6a876a865a83197a5b475b460b495a491a4a894b694a394b043504354719041403185ba86a964a993b843b853b731b763973197b387938792a6a9b497b487b4a5b475b4ba74b174a1745471) = box30343_14_gram20_run32 :=
  run_from_eq row30343Orientation.signs 32 23 0x7096907670b5b0a5a5b475b47093a063b043504350629052605254719031403163b8b6a876a865a83197a5b475b460b495a491a4a894b694a394b043504354719041403185ba86a964a993b843b853b731b763973197b387938792a6a9b497b487b4a5b475b4ba74b174a1745471 box30343_14_gram20_run0_eq (box30343_14_gram20_run32_eq)

def box30343_14_gram20 : Tree 12 := .close 55 0x7096907670b5b0a5a5b475b47093a063b043504350629052605254719031403163b8b6a876a865a83197a5b475b460b495a491a4a894b694a394b043504354719041403185ba86a964a993b843b853b731b763973197b387938792a6a9b497b487b4a5b475b4ba74b174a1745471
private theorem box30343_14_gram20_checked : box30343_14_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram20_run (by decide +kernel)

def box30343_14_gram18 : Tree 12 := .split 14 0x74baa8949184ba7474baa9b481b4b1a481a4ba74a174b07354717041 4 7 (-86311399983385) box30343_14_gram19 box30343_14_gram20
private theorem box30343_14_gram18_checked : box30343_14_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram18_run box30343_14_gram18_left_eq box30343_14_gram18_right_eq box30343_14_gram19_checked box30343_14_gram20_checked

def box30343_14_gram14 : Tree 12 := .split 11 0x76a474ba64a9a9b4ba7474baba7474baa9b8a8b4ba74 1 7 (-113326061162435) box30343_14_gram15 box30343_14_gram18
private theorem box30343_14_gram14_checked : box30343_14_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram14_run box30343_14_gram14_left_eq box30343_14_gram14_right_eq box30343_14_gram15_checked box30343_14_gram18_checked

private def box30343_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram13_right.bind (run row30343Orientation.signs 3 0xb38787b48794))).map Grid.toRows)
private def box30343_14_gram21_run0 : Option (Grid 12) := box30343_14_gram21_run0Rows.map Grid.ofRows
private theorem box30343_14_gram21_run0_eq : (box30343_14_gram13_right.bind (run row30343Orientation.signs 3 0xb38787b48794)) = box30343_14_gram21_run0 := by decide +kernel

private theorem box30343_14_gram21_run : box30343_14_gram13_right.bind (run row30343Orientation.signs 3 0xb38787b48794) = box30343_14_gram21_run0 :=
  box30343_14_gram21_run0_eq

private def box30343_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram21_run0 0 0 1 7 (-113326061162435) false).map Grid.toRows)
private def box30343_14_gram21_left : Option (Grid 12) := box30343_14_gram21_leftRows.map Grid.ofRows
private theorem box30343_14_gram21_left_eq : splitChild? row30343Orientation.signs box30343_14_gram21_run0 0 0 1 7 (-113326061162435) false = box30343_14_gram21_left := by decide +kernel

private def box30343_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram21_run0 0 0 1 7 (-113326061162435) true).map Grid.toRows)
private def box30343_14_gram21_right : Option (Grid 12) := box30343_14_gram21_rightRows.map Grid.ofRows
private theorem box30343_14_gram21_right_eq : splitChild? row30343Orientation.signs box30343_14_gram21_run0 0 0 1 7 (-113326061162435) true = box30343_14_gram21_right := by decide +kernel

private def box30343_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram21_left.bind (run row30343Orientation.signs 7 0x75b4547175b45471754175b45471))).map Grid.toRows)
private def box30343_14_gram22_run0 : Option (Grid 12) := box30343_14_gram22_run0Rows.map Grid.ofRows
private theorem box30343_14_gram22_run0_eq : (box30343_14_gram21_left.bind (run row30343Orientation.signs 7 0x75b4547175b45471754175b45471)) = box30343_14_gram22_run0 := by decide +kernel

private theorem box30343_14_gram22_run : box30343_14_gram21_left.bind (run row30343Orientation.signs 7 0x75b4547175b45471754175b45471) = box30343_14_gram22_run0 :=
  box30343_14_gram22_run0_eq

private def box30343_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram22_run0 0 0 4 7 (-50963708755114) false).map Grid.toRows)
private def box30343_14_gram22_left : Option (Grid 12) := box30343_14_gram22_leftRows.map Grid.ofRows
private theorem box30343_14_gram22_left_eq : splitChild? row30343Orientation.signs box30343_14_gram22_run0 0 0 4 7 (-50963708755114) false = box30343_14_gram22_left := by decide +kernel

private def box30343_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram22_run0 0 0 4 7 (-50963708755114) true).map Grid.toRows)
private def box30343_14_gram22_right : Option (Grid 12) := box30343_14_gram22_rightRows.map Grid.ofRows
private theorem box30343_14_gram22_right_eq : splitChild? row30343Orientation.signs box30343_14_gram22_run0 0 0 4 7 (-50963708755114) true = box30343_14_gram22_right := by decide +kernel

private def box30343_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram22_left.bind (run row30343Orientation.signs 32 0x9310908790a680a66052904165a85087a5b485b475b491a4a8947083a08140815471a0418031403131b73197a9b475b4a1b481b491a4a894a974b15480735471a9b893b843b881b7b38797b487b475b4ba74b174a174b1545471))).map Grid.toRows)
private def box30343_14_gram23_run0 : Option (Grid 12) := box30343_14_gram23_run0Rows.map Grid.ofRows
private theorem box30343_14_gram23_run0_eq : (box30343_14_gram22_left.bind (run row30343Orientation.signs 32 0x9310908790a680a66052904165a85087a5b485b475b491a4a8947083a08140815471a0418031403131b73197a9b475b4a1b481b491a4a894a974b15480735471a9b893b843b881b7b38797b487b475b4ba74b174a174b1545471)) = box30343_14_gram23_run0 := by decide +kernel

private def box30343_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram23_run0.bind (run row30343Orientation.signs 13 0x9310908790a680a66052904165a85087a5b485b475b491a4a894))).map Grid.toRows)
private def box30343_14_gram23_run32 : Option (Grid 12) := box30343_14_gram23_run32Rows.map Grid.ofRows
private theorem box30343_14_gram23_run32_eq : (box30343_14_gram23_run0.bind (run row30343Orientation.signs 13 0x9310908790a680a66052904165a85087a5b485b475b491a4a894)) = box30343_14_gram23_run32 := by decide +kernel

private theorem box30343_14_gram23_run : box30343_14_gram22_left.bind (run row30343Orientation.signs 45 0x9310908790a680a66052904165a85087a5b485b475b491a4a8947083a08140815471a0418031403131b73197a9b475b4a1b481b491a4a894a974b15480735471a9b893b843b881b7b38797b487b475b4ba74b174a174b1545471) = box30343_14_gram23_run32 :=
  run_from_eq row30343Orientation.signs 32 13 0x9310908790a680a66052904165a85087a5b485b475b491a4a8947083a08140815471a0418031403131b73197a9b475b4a1b481b491a4a894a974b15480735471a9b893b843b881b7b38797b487b475b4ba74b174a174b1545471 box30343_14_gram23_run0_eq (box30343_14_gram23_run32_eq)

def box30343_14_gram23 : Tree 12 := .close 45 0x9310908790a680a66052904165a85087a5b485b475b491a4a8947083a08140815471a0418031403131b73197a9b475b4a1b481b491a4a894a974b15480735471a9b893b843b881b7b38797b487b475b4ba74b174a174b1545471
private theorem box30343_14_gram23_checked : box30343_14_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram23_run (by decide +kernel)

private def box30343_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram22_right.bind (run row30343Orientation.signs 10 0x71b4b15454717451754175b471b4b15454717541))).map Grid.toRows)
private def box30343_14_gram24_run0 : Option (Grid 12) := box30343_14_gram24_run0Rows.map Grid.ofRows
private theorem box30343_14_gram24_run0_eq : (box30343_14_gram22_right.bind (run row30343Orientation.signs 10 0x71b4b15454717451754175b471b4b15454717541)) = box30343_14_gram24_run0 := by decide +kernel

private theorem box30343_14_gram24_run : box30343_14_gram22_right.bind (run row30343Orientation.signs 10 0x71b4b15454717451754175b471b4b15454717541) = box30343_14_gram24_run0 :=
  box30343_14_gram24_run0_eq

def box30343_14_gram24 : Tree 12 := .close 10 0x71b4b15454717451754175b471b4b15454717541
private theorem box30343_14_gram24_checked : box30343_14_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram24_run (by decide +kernel)

def box30343_14_gram22 : Tree 12 := .split 7 0x75b4547175b45471754175b45471 4 7 (-50963708755114) box30343_14_gram23 box30343_14_gram24
private theorem box30343_14_gram22_checked : box30343_14_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram22_run box30343_14_gram22_left_eq box30343_14_gram22_right_eq box30343_14_gram23_checked box30343_14_gram24_checked

private def box30343_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram21_right.bind (run row30343Orientation.signs 16 0x81b7b15475b4547172b5b29595b475b4547175b49584547153b775b4b1745471))).map Grid.toRows)
private def box30343_14_gram25_run0 : Option (Grid 12) := box30343_14_gram25_run0Rows.map Grid.ofRows
private theorem box30343_14_gram25_run0_eq : (box30343_14_gram21_right.bind (run row30343Orientation.signs 16 0x81b7b15475b4547172b5b29595b475b4547175b49584547153b775b4b1745471)) = box30343_14_gram25_run0 := by decide +kernel

private theorem box30343_14_gram25_run : box30343_14_gram21_right.bind (run row30343Orientation.signs 16 0x81b7b15475b4547172b5b29595b475b4547175b49584547153b775b4b1745471) = box30343_14_gram25_run0 :=
  box30343_14_gram25_run0_eq

private def box30343_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram25_run0 0 0 4 7 (-50963708755114) false).map Grid.toRows)
private def box30343_14_gram25_left : Option (Grid 12) := box30343_14_gram25_leftRows.map Grid.ofRows
private theorem box30343_14_gram25_left_eq : splitChild? row30343Orientation.signs box30343_14_gram25_run0 0 0 4 7 (-50963708755114) false = box30343_14_gram25_left := by decide +kernel

private def box30343_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram25_run0 0 0 4 7 (-50963708755114) true).map Grid.toRows)
private def box30343_14_gram25_right : Option (Grid 12) := box30343_14_gram25_rightRows.map Grid.ofRows
private theorem box30343_14_gram25_right_eq : splitChild? row30343Orientation.signs box30343_14_gram25_run0 0 0 4 7 (-50963708755114) true = box30343_14_gram25_right := by decide +kernel

private def box30343_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram25_left.bind (run row30343Orientation.signs 32 0x931090a691a490746052a0b1a081a041904170415041403165a83197a9b4a5b481b4a894a9749174b1548073a9b893b843b88197b38797b487b4ba74b174a1745471))).map Grid.toRows)
private def box30343_14_gram26_run0 : Option (Grid 12) := box30343_14_gram26_run0Rows.map Grid.ofRows
private theorem box30343_14_gram26_run0_eq : (box30343_14_gram25_left.bind (run row30343Orientation.signs 32 0x931090a691a490746052a0b1a081a041904170415041403165a83197a9b4a5b481b4a894a9749174b1548073a9b893b843b88197b38797b487b4ba74b174a1745471)) = box30343_14_gram26_run0 := by decide +kernel

private def box30343_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram26_run0.bind (run row30343Orientation.signs 1 0x9310))).map Grid.toRows)
private def box30343_14_gram26_run32 : Option (Grid 12) := box30343_14_gram26_run32Rows.map Grid.ofRows
private theorem box30343_14_gram26_run32_eq : (box30343_14_gram26_run0.bind (run row30343Orientation.signs 1 0x9310)) = box30343_14_gram26_run32 := by decide +kernel

private theorem box30343_14_gram26_run : box30343_14_gram25_left.bind (run row30343Orientation.signs 33 0x931090a691a490746052a0b1a081a041904170415041403165a83197a9b4a5b481b4a894a9749174b1548073a9b893b843b88197b38797b487b4ba74b174a1745471) = box30343_14_gram26_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x931090a691a490746052a0b1a081a041904170415041403165a83197a9b4a5b481b4a894a9749174b1548073a9b893b843b88197b38797b487b4ba74b174a1745471 box30343_14_gram26_run0_eq (box30343_14_gram26_run32_eq)

def box30343_14_gram26 : Tree 12 := .close 33 0x931090a691a490746052a0b1a081a041904170415041403165a83197a9b4a5b481b4a894a9749174b1548073a9b893b843b88197b38797b487b4ba74b174a1745471
private theorem box30343_14_gram26_checked : box30343_14_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram26_run (by decide +kernel)

private def box30343_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram25_right.bind (run row30343Orientation.signs 32 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251b051705190312130531093b865a8319742b5b29532954385a5b495b485b475b481b491849074b354b154b043504340815471a04190417041403153105397319795b475b481b49184b154807350435471b041403193b843b86198b39753973197b3875387a8b497b487b495b485b475b491b481b4ba74b174a174b15454714071))).map Grid.toRows)
private def box30343_14_gram27_run0 : Option (Grid 12) := box30343_14_gram27_run0Rows.map Grid.ofRows
private theorem box30343_14_gram27_run0_eq : (box30343_14_gram25_right.bind (run row30343Orientation.signs 32 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251b051705190312130531093b865a8319742b5b29532954385a5b495b485b475b481b491849074b354b154b043504340815471a04190417041403153105397319795b475b481b49184b154807350435471b041403193b843b86198b39753973197b3875387a8b497b487b495b485b475b491b481b4ba74b174a174b15454714071)) = box30343_14_gram27_run0 := by decide +kernel

private def box30343_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram27_run0.bind (run row30343Orientation.signs 32 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251b051705190312130531093b865a8319742b5b29532954385a5b495b485b475b481b491849074b354b154b043504340815471a041904170414031531053973197))).map Grid.toRows)
private def box30343_14_gram27_run32 : Option (Grid 12) := box30343_14_gram27_run32Rows.map Grid.ofRows
private theorem box30343_14_gram27_run32_eq : (box30343_14_gram27_run0.bind (run row30343Orientation.signs 32 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251b051705190312130531093b865a8319742b5b29532954385a5b495b485b475b481b491849074b354b154b043504340815471a041904170414031531053973197)) = box30343_14_gram27_run32 := by decide +kernel

private def box30343_14_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram27_run32.bind (run row30343Orientation.signs 32 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251))).map Grid.toRows)
private def box30343_14_gram27_run64 : Option (Grid 12) := box30343_14_gram27_run64Rows.map Grid.ofRows
private theorem box30343_14_gram27_run64_eq : (box30343_14_gram27_run32.bind (run row30343Orientation.signs 32 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251)) = box30343_14_gram27_run64 := by decide +kernel

private def box30343_14_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram27_run64.bind (run row30343Orientation.signs 16 0x4085407585b475b4507470937583807390625062605260814081547180717051))).map Grid.toRows)
private def box30343_14_gram27_run96 : Option (Grid 12) := box30343_14_gram27_run96Rows.map Grid.ofRows
private theorem box30343_14_gram27_run96_eq : (box30343_14_gram27_run64.bind (run row30343Orientation.signs 16 0x4085407585b475b4507470937583807390625062605260814081547180717051)) = box30343_14_gram27_run96 := by decide +kernel

private theorem box30343_14_gram27_run : box30343_14_gram25_right.bind (run row30343Orientation.signs 112 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251b051705190312130531093b865a8319742b5b29532954385a5b495b485b475b481b491849074b354b154b043504340815471a04190417041403153105397319795b475b481b49184b154807350435471b041403193b843b86198b39753973197b3875387a8b497b487b495b485b475b491b481b4ba74b174a174b15454714071) = box30343_14_gram27_run96 :=
  run_from_eq row30343Orientation.signs 32 80 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251b051705190312130531093b865a8319742b5b29532954385a5b495b485b475b481b491849074b354b154b043504340815471a04190417041403153105397319795b475b481b49184b154807350435471b041403193b843b86198b39753973197b3875387a8b497b487b495b485b475b491b481b4ba74b174a174b15454714071 box30343_14_gram27_run0_eq (run_from_eq row30343Orientation.signs 32 48 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251b051705190312130531093b865a8319742b5b29532954385a5b495b485b475b481b491849074b354b154b043504340815471a041904170414031531053973197 box30343_14_gram27_run32_eq (run_from_eq row30343Orientation.signs 32 16 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251 box30343_14_gram27_run64_eq (box30343_14_gram27_run96_eq)))

def box30343_14_gram27 : Tree 12 := .close 112 0x4085407585b475b4507470937583807390625062605260814081547180717051618092706520612093b865a861a860a850a8b387a08621b57295a5b485b475b481b4b3547254b154709375839073807387536052a0b190b15471807140714251b051705190312130531093b865a8319742b5b29532954385a5b495b485b475b481b491849074b354b154b043504340815471a04190417041403153105397319795b475b481b49184b154807350435471b041403193b843b86198b39753973197b3875387a8b497b487b495b485b475b491b481b4ba74b174a174b15454714071
private theorem box30343_14_gram27_checked : box30343_14_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram27_run (by decide +kernel)

def box30343_14_gram25 : Tree 12 := .split 16 0x81b7b15475b4547172b5b29595b475b4547175b49584547153b775b4b1745471 4 7 (-50963708755114) box30343_14_gram26 box30343_14_gram27
private theorem box30343_14_gram25_checked : box30343_14_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram25_run box30343_14_gram25_left_eq box30343_14_gram25_right_eq box30343_14_gram26_checked box30343_14_gram27_checked

def box30343_14_gram21 : Tree 12 := .split 3 0xb38787b48794 1 7 (-113326061162435) box30343_14_gram22 box30343_14_gram25
private theorem box30343_14_gram21_checked : box30343_14_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram21_run box30343_14_gram21_left_eq box30343_14_gram21_right_eq box30343_14_gram22_checked box30343_14_gram25_checked

def box30343_14_gram13 : Tree 12 := .split 0 0x0 4 7 (-73149055251517) box30343_14_gram14 box30343_14_gram21
theorem box30343_14_gram13_checked : box30343_14_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram13_run box30343_14_gram13_left_eq box30343_14_gram13_right_eq box30343_14_gram14_checked box30343_14_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
