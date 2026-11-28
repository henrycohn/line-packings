module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10.Bounds

/-! # Gram checks for row 30343 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_10_gram11_run : box30343_10_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_10_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_10_gram1_right

private def box30343_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram1_right 0 0 4 7 (-72139745292246) false).map Grid.toRows)
private def box30343_10_gram11_left : Option (Grid 12) := box30343_10_gram11_leftRows.map Grid.ofRows
private theorem box30343_10_gram11_left_eq : splitChild? row30343Orientation.signs box30343_10_gram1_right 0 0 4 7 (-72139745292246) false = box30343_10_gram11_left := by decide +kernel

private def box30343_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram1_right 0 0 4 7 (-72139745292246) true).map Grid.toRows)
private def box30343_10_gram11_right : Option (Grid 12) := box30343_10_gram11_rightRows.map Grid.ofRows
private theorem box30343_10_gram11_right_eq : splitChild? row30343Orientation.signs box30343_10_gram1_right 0 0 4 7 (-72139745292246) true = box30343_10_gram11_right := by decide +kernel

private def box30343_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram11_left.bind (run row30343Orientation.signs 18 0x74baba7474ba7694ba7474ba64a9a9b48794ba7474ba97b4ba7474baa9b8439761a4ba74))).map Grid.toRows)
private def box30343_10_gram12_run0 : Option (Grid 12) := box30343_10_gram12_run0Rows.map Grid.ofRows
private theorem box30343_10_gram12_run0_eq : (box30343_10_gram11_left.bind (run row30343Orientation.signs 18 0x74baba7474ba7694ba7474ba64a9a9b48794ba7474ba97b4ba7474baa9b8439761a4ba74)) = box30343_10_gram12_run0 := by decide +kernel

private theorem box30343_10_gram12_run : box30343_10_gram11_left.bind (run row30343Orientation.signs 18 0x74baba7474ba7694ba7474ba64a9a9b48794ba7474ba97b4ba7474baa9b8439761a4ba74) = box30343_10_gram12_run0 :=
  box30343_10_gram12_run0_eq

private def box30343_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram12_run0 0 0 1 7 (-109212985392761) false).map Grid.toRows)
private def box30343_10_gram12_left : Option (Grid 12) := box30343_10_gram12_leftRows.map Grid.ofRows
private theorem box30343_10_gram12_left_eq : splitChild? row30343Orientation.signs box30343_10_gram12_run0 0 0 1 7 (-109212985392761) false = box30343_10_gram12_left := by decide +kernel

private def box30343_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram12_run0 0 0 1 7 (-109212985392761) true).map Grid.toRows)
private def box30343_10_gram12_right : Option (Grid 12) := box30343_10_gram12_rightRows.map Grid.ofRows
private theorem box30343_10_gram12_right_eq : splitChild? row30343Orientation.signs box30343_10_gram12_run0 0 0 1 7 (-109212985392761) true = box30343_10_gram12_right := by decide +kernel

private def box30343_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram12_left.bind (run row30343Orientation.signs 32 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254b15454714251213082b95397319742b695b475b481b49184b2543254b15454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b4547175b4b694547174ba64a993b843b8b6a864a853b7b38792a687b475b4a894ba74807395715471704174baa9b497b487b475b491a481a4a894ba74b174a1745471))).map Grid.toRows)
private def box30343_10_gram13_run0 : Option (Grid 12) := box30343_10_gram13_run0Rows.map Grid.ofRows
private theorem box30343_10_gram13_run0_eq : (box30343_10_gram12_left.bind (run row30343Orientation.signs 32 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254b15454714251213082b95397319742b695b475b481b49184b2543254b15454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b4547175b4b694547174ba64a993b843b8b6a864a853b7b38792a687b475b4a894ba74807395715471704174baa9b497b487b475b491a481a4a894ba74b174a1745471)) = box30343_10_gram13_run0 := by decide +kernel

private def box30343_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram13_run0.bind (run row30343Orientation.signs 32 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254b15454714251213082b95397319742b695b475b481b49184b2543254b15454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b45471))).map Grid.toRows)
private def box30343_10_gram13_run32 : Option (Grid 12) := box30343_10_gram13_run32Rows.map Grid.ofRows
private theorem box30343_10_gram13_run32_eq : (box30343_10_gram13_run0.bind (run row30343Orientation.signs 32 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254b15454714251213082b95397319742b695b475b481b49184b2543254b15454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b45471)) = box30343_10_gram13_run32 := by decide +kernel

private def box30343_10_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram13_run32.bind (run row30343Orientation.signs 32 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254))).map Grid.toRows)
private def box30343_10_gram13_run64 : Option (Grid 12) := box30343_10_gram13_run64Rows.map Grid.ofRows
private theorem box30343_10_gram13_run64_eq : (box30343_10_gram13_run32.bind (run row30343Orientation.signs 32 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254)) = box30343_10_gram13_run64 := by decide +kernel

private def box30343_10_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram13_run64.bind (run row30343Orientation.signs 16 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba))).map Grid.toRows)
private def box30343_10_gram13_run96 : Option (Grid 12) := box30343_10_gram13_run96Rows.map Grid.ofRows
private theorem box30343_10_gram13_run96_eq : (box30343_10_gram13_run64.bind (run row30343Orientation.signs 16 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba)) = box30343_10_gram13_run96 := by decide +kernel

private theorem box30343_10_gram13_run : box30343_10_gram12_left.bind (run row30343Orientation.signs 112 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254b15454714251213082b95397319742b695b475b481b49184b2543254b15454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b4547175b4b694547174ba64a993b843b8b6a864a853b7b38792a687b475b4a894ba74807395715471704174baa9b497b487b475b491a481a4a894ba74b174a1745471) = box30343_10_gram13_run96 :=
  run_from_eq row30343Orientation.signs 32 80 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254b15454714251213082b95397319742b695b475b481b49184b2543254b15454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b4547175b4b694547174ba64a993b843b8b6a864a853b7b38792a687b475b4a894ba74807395715471704174baa9b497b487b475b491a481a4a894ba74b174a1745471 box30343_10_gram13_run0_eq (run_from_eq row30343Orientation.signs 32 48 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254b15454714251213082b95397319742b695b475b481b49184b2543254b15454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b45471 box30343_10_gram13_run32_eq (run_from_eq row30343Orientation.signs 32 16 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254 box30343_10_gram13_run64_eq (box30343_10_gram13_run96_eq)))

def box30343_10_gram13 : Tree 12 := .close 112 0x321021ba329792a6a296b25472547283a2b192314231823021303120321082ba21baa29692b4b25432545471425121305397319742b675b472b49184b2543254b154534254714251213032105397319742b621b595b475b481b49184b2543254b15454714251213082b95397319742b695b475b481b49184b2543254b15454714251539742b695b475b481b4b254b1545471425142b64296b29595b475b4547175b4b694547174ba64a993b843b8b6a864a853b7b38792a687b475b4a894ba74807395715471704174baa9b497b487b475b491a481a4a894ba74b174a1745471
private theorem box30343_10_gram13_checked : box30343_10_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram13_run (by decide +kernel)

private def box30343_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram12_right.bind (run row30343Orientation.signs 4 0xa894b04140313197))).map Grid.toRows)
private def box30343_10_gram14_run0 : Option (Grid 12) := box30343_10_gram14_run0Rows.map Grid.ofRows
private theorem box30343_10_gram14_run0_eq : (box30343_10_gram12_right.bind (run row30343Orientation.signs 4 0xa894b04140313197)) = box30343_10_gram14_run0 := by decide +kernel

private theorem box30343_10_gram14_run : box30343_10_gram12_right.bind (run row30343Orientation.signs 4 0xa894b04140313197) = box30343_10_gram14_run0 :=
  box30343_10_gram14_run0_eq

private def box30343_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram14_run0 0 0 4 7 (-87054152305698) false).map Grid.toRows)
private def box30343_10_gram14_left : Option (Grid 12) := box30343_10_gram14_leftRows.map Grid.ofRows
private theorem box30343_10_gram14_left_eq : splitChild? row30343Orientation.signs box30343_10_gram14_run0 0 0 4 7 (-87054152305698) false = box30343_10_gram14_left := by decide +kernel

private def box30343_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram14_run0 0 0 4 7 (-87054152305698) true).map Grid.toRows)
private def box30343_10_gram14_right : Option (Grid 12) := box30343_10_gram14_rightRows.map Grid.ofRows
private theorem box30343_10_gram14_right_eq : splitChild? row30343Orientation.signs box30343_10_gram14_run0 0 0 4 7 (-87054152305698) true = box30343_10_gram14_right := by decide +kernel

private def box30343_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram14_left.bind (run row30343Orientation.signs 32 0x405350435062403143b865a853b73197b38787b4a5b460b4a894b694ba74b04354b1403174ba86a964a993b843b864a83197b387a9b497b487b475b4ba74b174))).map Grid.toRows)
private def box30343_10_gram15_run0 : Option (Grid 12) := box30343_10_gram15_run0Rows.map Grid.ofRows
private theorem box30343_10_gram15_run0_eq : (box30343_10_gram14_left.bind (run row30343Orientation.signs 32 0x405350435062403143b865a853b73197b38787b4a5b460b4a894b694ba74b04354b1403174ba86a964a993b843b864a83197b387a9b497b487b475b4ba74b174)) = box30343_10_gram15_run0 := by decide +kernel

private theorem box30343_10_gram15_run : box30343_10_gram14_left.bind (run row30343Orientation.signs 32 0x405350435062403143b865a853b73197b38787b4a5b460b4a894b694ba74b04354b1403174ba86a964a993b843b864a83197b387a9b497b487b475b4ba74b174) = box30343_10_gram15_run0 :=
  box30343_10_gram15_run0_eq

def box30343_10_gram15 : Tree 12 := .close 32 0x405350435062403143b865a853b73197b38787b4a5b460b4a894b694ba74b04354b1403174ba86a964a993b843b864a83197b387a9b497b487b475b4ba74b174
private theorem box30343_10_gram15_checked : box30343_10_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram15_run (by decide +kernel)

private def box30343_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram14_right.bind (run row30343Orientation.signs 32 0x6130631063b8b6a83197a894b6946184917461746074704360525041403186a964a993b843b876a865a864a831b73197b3879387a9b4a8b497b487b4a5b481b4b1a4ba74b174a174917454717041))).map Grid.toRows)
private def box30343_10_gram16_run0 : Option (Grid 12) := box30343_10_gram16_run0Rows.map Grid.ofRows
private theorem box30343_10_gram16_run0_eq : (box30343_10_gram14_right.bind (run row30343Orientation.signs 32 0x6130631063b8b6a83197a894b6946184917461746074704360525041403186a964a993b843b876a865a864a831b73197b3879387a9b4a8b497b487b4a5b481b4b1a4ba74b174a174917454717041)) = box30343_10_gram16_run0 := by decide +kernel

private def box30343_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram16_run0.bind (run row30343Orientation.signs 7 0x6130631063b8b6a83197a894b694))).map Grid.toRows)
private def box30343_10_gram16_run32 : Option (Grid 12) := box30343_10_gram16_run32Rows.map Grid.ofRows
private theorem box30343_10_gram16_run32_eq : (box30343_10_gram16_run0.bind (run row30343Orientation.signs 7 0x6130631063b8b6a83197a894b694)) = box30343_10_gram16_run32 := by decide +kernel

private theorem box30343_10_gram16_run : box30343_10_gram14_right.bind (run row30343Orientation.signs 39 0x6130631063b8b6a83197a894b6946184917461746074704360525041403186a964a993b843b876a865a864a831b73197b3879387a9b4a8b497b487b4a5b481b4b1a4ba74b174a174917454717041) = box30343_10_gram16_run32 :=
  run_from_eq row30343Orientation.signs 32 7 0x6130631063b8b6a83197a894b6946184917461746074704360525041403186a964a993b843b876a865a864a831b73197b3879387a9b4a8b497b487b4a5b481b4b1a4ba74b174a174917454717041 box30343_10_gram16_run0_eq (box30343_10_gram16_run32_eq)

def box30343_10_gram16 : Tree 12 := .close 39 0x6130631063b8b6a83197a894b6946184917461746074704360525041403186a964a993b843b876a865a864a831b73197b3879387a9b4a8b497b487b4a5b481b4b1a4ba74b174a174917454717041
private theorem box30343_10_gram16_checked : box30343_10_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram16_run (by decide +kernel)

def box30343_10_gram14 : Tree 12 := .split 4 0xa894b04140313197 4 7 (-87054152305698) box30343_10_gram15 box30343_10_gram16
private theorem box30343_10_gram14_checked : box30343_10_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram14_run box30343_10_gram14_left_eq box30343_10_gram14_right_eq box30343_10_gram15_checked box30343_10_gram16_checked

def box30343_10_gram12 : Tree 12 := .split 18 0x74baba7474ba7694ba7474ba64a9a9b48794ba7474ba97b4ba7474baa9b8439761a4ba74 1 7 (-109212985392761) box30343_10_gram13 box30343_10_gram14
private theorem box30343_10_gram12_checked : box30343_10_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box30343_10_gram12_run box30343_10_gram12_left_eq box30343_10_gram12_right_eq box30343_10_gram13_checked box30343_10_gram14_checked

private def box30343_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram11_right.bind (run row30343Orientation.signs 12 0x75b4547175b4547175b4547175b48073547187b475b48794))).map Grid.toRows)
private def box30343_10_gram17_run0 : Option (Grid 12) := box30343_10_gram17_run0Rows.map Grid.ofRows
private theorem box30343_10_gram17_run0_eq : (box30343_10_gram11_right.bind (run row30343Orientation.signs 12 0x75b4547175b4547175b4547175b48073547187b475b48794)) = box30343_10_gram17_run0 := by decide +kernel

private theorem box30343_10_gram17_run : box30343_10_gram11_right.bind (run row30343Orientation.signs 12 0x75b4547175b4547175b4547175b48073547187b475b48794) = box30343_10_gram17_run0 :=
  box30343_10_gram17_run0_eq

private def box30343_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram17_run0 0 0 1 7 (-109212985392761) false).map Grid.toRows)
private def box30343_10_gram17_left : Option (Grid 12) := box30343_10_gram17_leftRows.map Grid.ofRows
private theorem box30343_10_gram17_left_eq : splitChild? row30343Orientation.signs box30343_10_gram17_run0 0 0 1 7 (-109212985392761) false = box30343_10_gram17_left := by decide +kernel

private def box30343_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram17_run0 0 0 1 7 (-109212985392761) true).map Grid.toRows)
private def box30343_10_gram17_right : Option (Grid 12) := box30343_10_gram17_rightRows.map Grid.ofRows
private theorem box30343_10_gram17_right_eq : splitChild? row30343Orientation.signs box30343_10_gram17_run0 0 0 1 7 (-109212985392761) true = box30343_10_gram17_right := by decide +kernel

private def box30343_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram17_left.bind (run row30343Orientation.signs 32 0x81b4b174b15454717451754131b73197b38787b475b454717451754175b4b15454717451754175b454717451754175b454717451754175b4547174517541b39797b475b45471754181b975b491b4b1545471754175b4b174547140717541))).map Grid.toRows)
private def box30343_10_gram18_run0 : Option (Grid 12) := box30343_10_gram18_run0Rows.map Grid.ofRows
private theorem box30343_10_gram18_run0_eq : (box30343_10_gram17_left.bind (run row30343Orientation.signs 32 0x81b4b174b15454717451754131b73197b38787b475b454717451754175b4b15454717451754175b454717451754175b454717451754175b4547174517541b39797b475b45471754181b975b491b4b1545471754175b4b174547140717541)) = box30343_10_gram18_run0 := by decide +kernel

private def box30343_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram18_run0.bind (run row30343Orientation.signs 15 0x81b4b174b15454717451754131b73197b38787b475b454717451754175b4))).map Grid.toRows)
private def box30343_10_gram18_run32 : Option (Grid 12) := box30343_10_gram18_run32Rows.map Grid.ofRows
private theorem box30343_10_gram18_run32_eq : (box30343_10_gram18_run0.bind (run row30343Orientation.signs 15 0x81b4b174b15454717451754131b73197b38787b475b454717451754175b4)) = box30343_10_gram18_run32 := by decide +kernel

private theorem box30343_10_gram18_run : box30343_10_gram17_left.bind (run row30343Orientation.signs 47 0x81b4b174b15454717451754131b73197b38787b475b454717451754175b4b15454717451754175b454717451754175b454717451754175b4547174517541b39797b475b45471754181b975b491b4b1545471754175b4b174547140717541) = box30343_10_gram18_run32 :=
  run_from_eq row30343Orientation.signs 32 15 0x81b4b174b15454717451754131b73197b38787b475b454717451754175b4b15454717451754175b454717451754175b454717451754175b4547174517541b39797b475b45471754181b975b491b4b1545471754175b4b174547140717541 box30343_10_gram18_run0_eq (box30343_10_gram18_run32_eq)

private def box30343_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram18_run32 0 0 4 7 (-49917853954602) false).map Grid.toRows)
private def box30343_10_gram18_left : Option (Grid 12) := box30343_10_gram18_leftRows.map Grid.ofRows
private theorem box30343_10_gram18_left_eq : splitChild? row30343Orientation.signs box30343_10_gram18_run32 0 0 4 7 (-49917853954602) false = box30343_10_gram18_left := by decide +kernel

private def box30343_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram18_run32 0 0 4 7 (-49917853954602) true).map Grid.toRows)
private def box30343_10_gram18_right : Option (Grid 12) := box30343_10_gram18_rightRows.map Grid.ofRows
private theorem box30343_10_gram18_right_eq : splitChild? row30343Orientation.signs box30343_10_gram18_run32 0 0 4 7 (-49917853954602) true = box30343_10_gram18_right := by decide +kernel

private def box30343_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram18_left.bind (run row30343Orientation.signs 32 0x40988097908790a680a6a9b49084708380736052a0b1a0814081a041803165a831b73197b3875087a985a8b497b487b4a5b495b485b475b4a1b491b481b4ba74b174a174b154b0738073547170418031))).map Grid.toRows)
private def box30343_10_gram19_run0 : Option (Grid 12) := box30343_10_gram19_run0Rows.map Grid.ofRows
private theorem box30343_10_gram19_run0_eq : (box30343_10_gram18_left.bind (run row30343Orientation.signs 32 0x40988097908790a680a6a9b49084708380736052a0b1a0814081a041803165a831b73197b3875087a985a8b497b487b4a5b495b485b475b4a1b491b481b4ba74b174a174b154b0738073547170418031)) = box30343_10_gram19_run0 := by decide +kernel

private def box30343_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram19_run0.bind (run row30343Orientation.signs 8 0x40988097908790a680a6a9b490847083))).map Grid.toRows)
private def box30343_10_gram19_run32 : Option (Grid 12) := box30343_10_gram19_run32Rows.map Grid.ofRows
private theorem box30343_10_gram19_run32_eq : (box30343_10_gram19_run0.bind (run row30343Orientation.signs 8 0x40988097908790a680a6a9b490847083)) = box30343_10_gram19_run32 := by decide +kernel

private theorem box30343_10_gram19_run : box30343_10_gram18_left.bind (run row30343Orientation.signs 40 0x40988097908790a680a6a9b49084708380736052a0b1a0814081a041803165a831b73197b3875087a985a8b497b487b4a5b495b485b475b4a1b491b481b4ba74b174a174b154b0738073547170418031) = box30343_10_gram19_run32 :=
  run_from_eq row30343Orientation.signs 32 8 0x40988097908790a680a6a9b49084708380736052a0b1a0814081a041803165a831b73197b3875087a985a8b497b487b4a5b495b485b475b4a1b491b481b4ba74b174a174b154b0738073547170418031 box30343_10_gram19_run0_eq (box30343_10_gram19_run32_eq)

def box30343_10_gram19 : Tree 12 := .close 40 0x40988097908790a680a6a9b49084708380736052a0b1a0814081a041803165a831b73197b3875087a985a8b497b487b4a5b495b485b475b4a1b491b481b4ba74b174a174b154b0738073547170418031
private theorem box30343_10_gram19_checked : box30343_10_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram19_run (by decide +kernel)

private def box30343_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram18_right.bind (run row30343Orientation.signs 17 0x534143b854b753b731b7b3973197b38774b5b17597b487b475b471b4918454717541))).map Grid.toRows)
private def box30343_10_gram20_run0 : Option (Grid 12) := box30343_10_gram20_run0Rows.map Grid.ofRows
private theorem box30343_10_gram20_run0_eq : (box30343_10_gram18_right.bind (run row30343Orientation.signs 17 0x534143b854b753b731b7b3973197b38774b5b17597b487b475b471b4918454717541)) = box30343_10_gram20_run0 := by decide +kernel

private theorem box30343_10_gram20_run : box30343_10_gram18_right.bind (run row30343Orientation.signs 17 0x534143b854b753b731b7b3973197b38774b5b17597b487b475b471b4918454717541) = box30343_10_gram20_run0 :=
  box30343_10_gram20_run0_eq

def box30343_10_gram20 : Tree 12 := .close 17 0x534143b854b753b731b7b3973197b38774b5b17597b487b475b471b4918454717541
private theorem box30343_10_gram20_checked : box30343_10_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram20_run (by decide +kernel)

def box30343_10_gram18 : Tree 12 := .split 47 0x81b4b174b15454717451754131b73197b38787b475b454717451754175b4b15454717451754175b454717451754175b454717451754175b4547174517541b39797b475b45471754181b975b491b4b1545471754175b4b174547140717541 4 7 (-49917853954602) box30343_10_gram19 box30343_10_gram20
private theorem box30343_10_gram18_checked : box30343_10_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box30343_10_gram18_run box30343_10_gram18_left_eq box30343_10_gram18_right_eq box30343_10_gram19_checked box30343_10_gram20_checked

private def box30343_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram17_right.bind (run row30343Orientation.signs 12 0x75b4547181b975b491b4b154547175b4547175b4b1745471))).map Grid.toRows)
private def box30343_10_gram21_run0 : Option (Grid 12) := box30343_10_gram21_run0Rows.map Grid.ofRows
private theorem box30343_10_gram21_run0_eq : (box30343_10_gram17_right.bind (run row30343Orientation.signs 12 0x75b4547181b975b491b4b154547175b4547175b4b1745471)) = box30343_10_gram21_run0 := by decide +kernel

private theorem box30343_10_gram21_run : box30343_10_gram17_right.bind (run row30343Orientation.signs 12 0x75b4547181b975b491b4b154547175b4547175b4b1745471) = box30343_10_gram21_run0 :=
  box30343_10_gram21_run0_eq

private def box30343_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram21_run0 0 0 4 7 (-48272732078248) false).map Grid.toRows)
private def box30343_10_gram21_left : Option (Grid 12) := box30343_10_gram21_leftRows.map Grid.ofRows
private theorem box30343_10_gram21_left_eq : splitChild? row30343Orientation.signs box30343_10_gram21_run0 0 0 4 7 (-48272732078248) false = box30343_10_gram21_left := by decide +kernel

private def box30343_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram21_run0 0 0 4 7 (-48272732078248) true).map Grid.toRows)
private def box30343_10_gram21_right : Option (Grid 12) := box30343_10_gram21_rightRows.map Grid.ofRows
private theorem box30343_10_gram21_right_eq : splitChild? row30343Orientation.signs box30343_10_gram21_run0 0 0 4 7 (-48272732078248) true = box30343_10_gram21_right := by decide +kernel

private def box30343_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram21_left.bind (run row30343Orientation.signs 32 0x4310409831978097409790a680a6a9b47093807390626052a0b1a081b041a0419041704150414031a9b893b843b865a83197b387a8b497b487b4a5b491b481b4ba74b174a174b1545471))).map Grid.toRows)
private def box30343_10_gram22_run0 : Option (Grid 12) := box30343_10_gram22_run0Rows.map Grid.ofRows
private theorem box30343_10_gram22_run0_eq : (box30343_10_gram21_left.bind (run row30343Orientation.signs 32 0x4310409831978097409790a680a6a9b47093807390626052a0b1a081b041a0419041704150414031a9b893b843b865a83197b387a8b497b487b4a5b491b481b4ba74b174a174b1545471)) = box30343_10_gram22_run0 := by decide +kernel

private def box30343_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram22_run0.bind (run row30343Orientation.signs 5 0x43104098319780974097))).map Grid.toRows)
private def box30343_10_gram22_run32 : Option (Grid 12) := box30343_10_gram22_run32Rows.map Grid.ofRows
private theorem box30343_10_gram22_run32_eq : (box30343_10_gram22_run0.bind (run row30343Orientation.signs 5 0x43104098319780974097)) = box30343_10_gram22_run32 := by decide +kernel

private theorem box30343_10_gram22_run : box30343_10_gram21_left.bind (run row30343Orientation.signs 37 0x4310409831978097409790a680a6a9b47093807390626052a0b1a081b041a0419041704150414031a9b893b843b865a83197b387a8b497b487b4a5b491b481b4ba74b174a174b1545471) = box30343_10_gram22_run32 :=
  run_from_eq row30343Orientation.signs 32 5 0x4310409831978097409790a680a6a9b47093807390626052a0b1a081b041a0419041704150414031a9b893b843b865a83197b387a8b497b487b4a5b491b481b4ba74b174a174b1545471 box30343_10_gram22_run0_eq (box30343_10_gram22_run32_eq)

def box30343_10_gram22 : Tree 12 := .close 37 0x4310409831978097409790a680a6a9b47093807390626052a0b1a081b041a0419041704150414031a9b893b843b865a83197b387a8b497b487b4a5b491b481b4ba74b174a174b1545471
private theorem box30343_10_gram22_checked : box30343_10_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram22_run (by decide +kernel)

private def box30343_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram21_right.bind (run row30343Orientation.signs 32 0x87535310319785b475b471b491845074b154709390b140b15471b051904170415041403193b843b8b3973197b38797b487b475b491b481b471b4b174b15454717541))).map Grid.toRows)
private def box30343_10_gram23_run0 : Option (Grid 12) := box30343_10_gram23_run0Rows.map Grid.ofRows
private theorem box30343_10_gram23_run0_eq : (box30343_10_gram21_right.bind (run row30343Orientation.signs 32 0x87535310319785b475b471b491845074b154709390b140b15471b051904170415041403193b843b8b3973197b38797b487b475b491b481b471b4b174b15454717541)) = box30343_10_gram23_run0 := by decide +kernel

private def box30343_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram23_run0.bind (run row30343Orientation.signs 1 0x8753))).map Grid.toRows)
private def box30343_10_gram23_run32 : Option (Grid 12) := box30343_10_gram23_run32Rows.map Grid.ofRows
private theorem box30343_10_gram23_run32_eq : (box30343_10_gram23_run0.bind (run row30343Orientation.signs 1 0x8753)) = box30343_10_gram23_run32 := by decide +kernel

private theorem box30343_10_gram23_run : box30343_10_gram21_right.bind (run row30343Orientation.signs 33 0x87535310319785b475b471b491845074b154709390b140b15471b051904170415041403193b843b8b3973197b38797b487b475b491b481b471b4b174b15454717541) = box30343_10_gram23_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x87535310319785b475b471b491845074b154709390b140b15471b051904170415041403193b843b8b3973197b38797b487b475b491b481b471b4b174b15454717541 box30343_10_gram23_run0_eq (box30343_10_gram23_run32_eq)

def box30343_10_gram23 : Tree 12 := .close 33 0x87535310319785b475b471b491845074b154709390b140b15471b051904170415041403193b843b8b3973197b38797b487b475b491b481b471b4b174b15454717541
private theorem box30343_10_gram23_checked : box30343_10_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram23_run (by decide +kernel)

def box30343_10_gram21 : Tree 12 := .split 12 0x75b4547181b975b491b4b154547175b4547175b4b1745471 4 7 (-48272732078248) box30343_10_gram22 box30343_10_gram23
private theorem box30343_10_gram21_checked : box30343_10_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram21_run box30343_10_gram21_left_eq box30343_10_gram21_right_eq box30343_10_gram22_checked box30343_10_gram23_checked

def box30343_10_gram17 : Tree 12 := .split 12 0x75b4547175b4547175b4547175b48073547187b475b48794 1 7 (-109212985392761) box30343_10_gram18 box30343_10_gram21
private theorem box30343_10_gram17_checked : box30343_10_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram17_run box30343_10_gram17_left_eq box30343_10_gram17_right_eq box30343_10_gram18_checked box30343_10_gram21_checked

def box30343_10_gram11 : Tree 12 := .split 0 0x0 4 7 (-72139745292246) box30343_10_gram12 box30343_10_gram17
theorem box30343_10_gram11_checked : box30343_10_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram11_run box30343_10_gram11_left_eq box30343_10_gram11_right_eq box30343_10_gram12_checked box30343_10_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
