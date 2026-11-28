module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box06.Bounds

/-! # Gram checks for row 30343 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_6_gram16_run : box30343_6_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_6_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_6_gram0_right

private def box30343_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram0_right 0 0 1 7 (-16009381780060) false).map Grid.toRows)
private def box30343_6_gram16_left : Option (Grid 12) := box30343_6_gram16_leftRows.map Grid.ofRows
private theorem box30343_6_gram16_left_eq : splitChild? row30343Orientation.signs box30343_6_gram0_right 0 0 1 7 (-16009381780060) false = box30343_6_gram16_left := by decide +kernel

private def box30343_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram0_right 0 0 1 7 (-16009381780060) true).map Grid.toRows)
private def box30343_6_gram16_right : Option (Grid 12) := box30343_6_gram16_rightRows.map Grid.ofRows
private theorem box30343_6_gram16_right_eq : splitChild? row30343Orientation.signs box30343_6_gram0_right 0 0 1 7 (-16009381780060) true = box30343_6_gram16_right := by decide +kernel

private theorem box30343_6_gram17_run : box30343_6_gram16_left.bind (run row30343Orientation.signs 0 0x0) = box30343_6_gram16_left :=
  run_from_zero row30343Orientation.signs 0 box30343_6_gram16_left

private def box30343_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram16_left 0 0 4 7 (-70972074643024) false).map Grid.toRows)
private def box30343_6_gram17_left : Option (Grid 12) := box30343_6_gram17_leftRows.map Grid.ofRows
private theorem box30343_6_gram17_left_eq : splitChild? row30343Orientation.signs box30343_6_gram16_left 0 0 4 7 (-70972074643024) false = box30343_6_gram17_left := by decide +kernel

private def box30343_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram16_left 0 0 4 7 (-70972074643024) true).map Grid.toRows)
private def box30343_6_gram17_right : Option (Grid 12) := box30343_6_gram17_rightRows.map Grid.ofRows
private theorem box30343_6_gram17_right_eq : splitChild? row30343Orientation.signs box30343_6_gram16_left 0 0 4 7 (-70972074643024) true = box30343_6_gram17_right := by decide +kernel

private def box30343_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram17_left.bind (run row30343Orientation.signs 32 0x74ba3197219792a6a9b49184ba74b1747251213074ba93b831972197b38792a6a296a9b497b487b481b49184ba74b1747251213074ba63b875b481b476a4b694ba74b17474bab6a864a83197b38797b487b4a89487949184ba7474ba64a9a9b497b4ba74a97174ba81b471b481a4ba74b174a174))).map Grid.toRows)
private def box30343_6_gram18_run0 : Option (Grid 12) := box30343_6_gram18_run0Rows.map Grid.ofRows
private theorem box30343_6_gram18_run0_eq : (box30343_6_gram17_left.bind (run row30343Orientation.signs 32 0x74ba3197219792a6a9b49184ba74b1747251213074ba93b831972197b38792a6a296a9b497b487b481b49184ba74b1747251213074ba63b875b481b476a4b694ba74b17474bab6a864a83197b38797b487b4a89487949184ba7474ba64a9a9b497b4ba74a97174ba81b471b481a4ba74b174a174)) = box30343_6_gram18_run0 := by decide +kernel

private def box30343_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram18_run0.bind (run row30343Orientation.signs 26 0x74ba3197219792a6a9b49184ba74b1747251213074ba93b831972197b38792a6a296a9b497b487b481b49184ba74b17472512130))).map Grid.toRows)
private def box30343_6_gram18_run32 : Option (Grid 12) := box30343_6_gram18_run32Rows.map Grid.ofRows
private theorem box30343_6_gram18_run32_eq : (box30343_6_gram18_run0.bind (run row30343Orientation.signs 26 0x74ba3197219792a6a9b49184ba74b1747251213074ba93b831972197b38792a6a296a9b497b487b481b49184ba74b17472512130)) = box30343_6_gram18_run32 := by decide +kernel

private theorem box30343_6_gram18_run : box30343_6_gram17_left.bind (run row30343Orientation.signs 58 0x74ba3197219792a6a9b49184ba74b1747251213074ba93b831972197b38792a6a296a9b497b487b481b49184ba74b1747251213074ba63b875b481b476a4b694ba74b17474bab6a864a83197b38797b487b4a89487949184ba7474ba64a9a9b497b4ba74a97174ba81b471b481a4ba74b174a174) = box30343_6_gram18_run32 :=
  run_from_eq row30343Orientation.signs 32 26 0x74ba3197219792a6a9b49184ba74b1747251213074ba93b831972197b38792a6a296a9b497b487b481b49184ba74b1747251213074ba63b875b481b476a4b694ba74b17474bab6a864a83197b38797b487b4a89487949184ba7474ba64a9a9b497b4ba74a97174ba81b471b481a4ba74b174a174 box30343_6_gram18_run0_eq (box30343_6_gram18_run32_eq)

private def box30343_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram18_run32 0 0 1 7 (-46138153526313) false).map Grid.toRows)
private def box30343_6_gram18_left : Option (Grid 12) := box30343_6_gram18_leftRows.map Grid.ofRows
private theorem box30343_6_gram18_left_eq : splitChild? row30343Orientation.signs box30343_6_gram18_run32 0 0 1 7 (-46138153526313) false = box30343_6_gram18_left := by decide +kernel

private def box30343_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram18_run32 0 0 1 7 (-46138153526313) true).map Grid.toRows)
private def box30343_6_gram18_right : Option (Grid 12) := box30343_6_gram18_rightRows.map Grid.ofRows
private theorem box30343_6_gram18_right_eq : splitChild? row30343Orientation.signs box30343_6_gram18_run32 0 0 1 7 (-46138153526313) true = box30343_6_gram18_right := by decide +kernel

private def box30343_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram18_left.bind (run row30343Orientation.signs 32 0x973193213190913093103210219390626052603250419231903140312130321093b865a863973197b38792a6a9b487b4a5b4ba74219390414031321074ba93b843b876a831972197b38792a6a9b497b487b4a894ba7454b172512130))).map Grid.toRows)
private def box30343_6_gram19_run0 : Option (Grid 12) := box30343_6_gram19_run0Rows.map Grid.ofRows
private theorem box30343_6_gram19_run0_eq : (box30343_6_gram18_left.bind (run row30343Orientation.signs 32 0x973193213190913093103210219390626052603250419231903140312130321093b865a863973197b38792a6a9b487b4a5b4ba74219390414031321074ba93b843b876a831972197b38792a6a9b497b487b4a894ba7454b172512130)) = box30343_6_gram19_run0 := by decide +kernel

private def box30343_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram19_run0.bind (run row30343Orientation.signs 14 0x97319321319091309310321021939062605260325041923190314031))).map Grid.toRows)
private def box30343_6_gram19_run32 : Option (Grid 12) := box30343_6_gram19_run32Rows.map Grid.ofRows
private theorem box30343_6_gram19_run32_eq : (box30343_6_gram19_run0.bind (run row30343Orientation.signs 14 0x97319321319091309310321021939062605260325041923190314031)) = box30343_6_gram19_run32 := by decide +kernel

private theorem box30343_6_gram19_run : box30343_6_gram18_left.bind (run row30343Orientation.signs 46 0x973193213190913093103210219390626052603250419231903140312130321093b865a863973197b38792a6a9b487b4a5b4ba74219390414031321074ba93b843b876a831972197b38792a6a9b497b487b4a894ba7454b172512130) = box30343_6_gram19_run32 :=
  run_from_eq row30343Orientation.signs 32 14 0x973193213190913093103210219390626052603250419231903140312130321093b865a863973197b38792a6a9b487b4a5b4ba74219390414031321074ba93b843b876a831972197b38792a6a9b497b487b4a894ba7454b172512130 box30343_6_gram19_run0_eq (box30343_6_gram19_run32_eq)

def box30343_6_gram19 : Tree 12 := .close 46 0x973193213190913093103210219390626052603250419231903140312130321093b865a863973197b38792a6a9b487b4a5b4ba74219390414031321074ba93b843b876a831972197b38792a6a9b497b487b4a894ba7454b172512130
private theorem box30343_6_gram19_checked : box30343_6_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box30343_6_gram19_run (by decide +kernel)

private def box30343_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram18_right.bind (run row30343Orientation.signs 25 0x935295323291534192312130321093b843b853b731972197b38792a6a9b497b487b495b475b491b4ba74b17474b154b15471))).map Grid.toRows)
private def box30343_6_gram20_run0 : Option (Grid 12) := box30343_6_gram20_run0Rows.map Grid.ofRows
private theorem box30343_6_gram20_run0_eq : (box30343_6_gram18_right.bind (run row30343Orientation.signs 25 0x935295323291534192312130321093b843b853b731972197b38792a6a9b497b487b495b475b491b4ba74b17474b154b15471)) = box30343_6_gram20_run0 := by decide +kernel

private theorem box30343_6_gram20_run : box30343_6_gram18_right.bind (run row30343Orientation.signs 25 0x935295323291534192312130321093b843b853b731972197b38792a6a9b497b487b495b475b491b4ba74b17474b154b15471) = box30343_6_gram20_run0 :=
  box30343_6_gram20_run0_eq

def box30343_6_gram20 : Tree 12 := .close 25 0x935295323291534192312130321093b843b853b731972197b38792a6a9b497b487b495b475b491b4ba74b17474b154b15471
private theorem box30343_6_gram20_checked : box30343_6_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box30343_6_gram20_run (by decide +kernel)

def box30343_6_gram18 : Tree 12 := .split 58 0x74ba3197219792a6a9b49184ba74b1747251213074ba93b831972197b38792a6a296a9b497b487b481b49184ba74b1747251213074ba63b875b481b476a4b694ba74b17474bab6a864a83197b38797b487b4a89487949184ba7474ba64a9a9b497b4ba74a97174ba81b471b481a4ba74b174a174 1 7 (-46138153526313) box30343_6_gram19 box30343_6_gram20
private theorem box30343_6_gram18_checked : box30343_6_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box30343_6_gram18_run box30343_6_gram18_left_eq box30343_6_gram18_right_eq box30343_6_gram19_checked box30343_6_gram20_checked

private def box30343_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram17_right.bind (run row30343Orientation.signs 1 0x8794))).map Grid.toRows)
private def box30343_6_gram21_run0 : Option (Grid 12) := box30343_6_gram21_run0Rows.map Grid.ofRows
private theorem box30343_6_gram21_run0_eq : (box30343_6_gram17_right.bind (run row30343Orientation.signs 1 0x8794)) = box30343_6_gram21_run0 := by decide +kernel

private theorem box30343_6_gram21_run : box30343_6_gram17_right.bind (run row30343Orientation.signs 1 0x8794) = box30343_6_gram21_run0 :=
  box30343_6_gram21_run0_eq

private def box30343_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram21_run0 0 0 1 7 (-45798698614303) false).map Grid.toRows)
private def box30343_6_gram21_left : Option (Grid 12) := box30343_6_gram21_leftRows.map Grid.ofRows
private theorem box30343_6_gram21_left_eq : splitChild? row30343Orientation.signs box30343_6_gram21_run0 0 0 1 7 (-45798698614303) false = box30343_6_gram21_left := by decide +kernel

private def box30343_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram21_run0 0 0 1 7 (-45798698614303) true).map Grid.toRows)
private def box30343_6_gram21_right : Option (Grid 12) := box30343_6_gram21_rightRows.map Grid.ofRows
private theorem box30343_6_gram21_right_eq : splitChild? row30343Orientation.signs box30343_6_gram21_run0 0 0 1 7 (-45798698614303) true = box30343_6_gram21_right := by decide +kernel

private def box30343_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram21_left.bind (run row30343Orientation.signs 11 0x75b4547175b4547175b4547175b4547175b4547175b4))).map Grid.toRows)
private def box30343_6_gram22_run0 : Option (Grid 12) := box30343_6_gram22_run0Rows.map Grid.ofRows
private theorem box30343_6_gram22_run0_eq : (box30343_6_gram21_left.bind (run row30343Orientation.signs 11 0x75b4547175b4547175b4547175b4547175b4547175b4)) = box30343_6_gram22_run0 := by decide +kernel

private theorem box30343_6_gram22_run : box30343_6_gram21_left.bind (run row30343Orientation.signs 11 0x75b4547175b4547175b4547175b4547175b4547175b4) = box30343_6_gram22_run0 :=
  box30343_6_gram22_run0_eq

private def box30343_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram22_run0 0 0 4 7 (-45518091364501) false).map Grid.toRows)
private def box30343_6_gram22_left : Option (Grid 12) := box30343_6_gram22_leftRows.map Grid.ofRows
private theorem box30343_6_gram22_left_eq : splitChild? row30343Orientation.signs box30343_6_gram22_run0 0 0 4 7 (-45518091364501) false = box30343_6_gram22_left := by decide +kernel

private def box30343_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram22_run0 0 0 4 7 (-45518091364501) true).map Grid.toRows)
private def box30343_6_gram22_right : Option (Grid 12) := box30343_6_gram22_rightRows.map Grid.ofRows
private theorem box30343_6_gram22_right_eq : splitChild? row30343Orientation.signs box30343_6_gram22_run0 0 0 4 7 (-45518091364501) true = box30343_6_gram22_right := by decide +kernel

private def box30343_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram22_left.bind (run row30343Orientation.signs 31 0x4085407585b475b4508480547093708380739062506260525471705190415041403193b843b865a8b3973197b387a8b497b487b4a5b485b475b4ba745471))).map Grid.toRows)
private def box30343_6_gram23_run0 : Option (Grid 12) := box30343_6_gram23_run0Rows.map Grid.ofRows
private theorem box30343_6_gram23_run0_eq : (box30343_6_gram22_left.bind (run row30343Orientation.signs 31 0x4085407585b475b4508480547093708380739062506260525471705190415041403193b843b865a8b3973197b387a8b497b487b4a5b485b475b4ba745471)) = box30343_6_gram23_run0 := by decide +kernel

private theorem box30343_6_gram23_run : box30343_6_gram22_left.bind (run row30343Orientation.signs 31 0x4085407585b475b4508480547093708380739062506260525471705190415041403193b843b865a8b3973197b387a8b497b487b4a5b485b475b4ba745471) = box30343_6_gram23_run0 :=
  box30343_6_gram23_run0_eq

def box30343_6_gram23 : Tree 12 := .close 31 0x4085407585b475b4508480547093708380739062506260525471705190415041403193b843b865a8b3973197b387a8b497b487b4a5b485b475b4ba745471
private theorem box30343_6_gram23_checked : box30343_6_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box30343_6_gram23_run (by decide +kernel)

private def box30343_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram22_right.bind (run row30343Orientation.signs 19 0x80544083807354714071705170415041403143b8b3973197b38797b487b485b475b491745471))).map Grid.toRows)
private def box30343_6_gram24_run0 : Option (Grid 12) := box30343_6_gram24_run0Rows.map Grid.ofRows
private theorem box30343_6_gram24_run0_eq : (box30343_6_gram22_right.bind (run row30343Orientation.signs 19 0x80544083807354714071705170415041403143b8b3973197b38797b487b485b475b491745471)) = box30343_6_gram24_run0 := by decide +kernel

private theorem box30343_6_gram24_run : box30343_6_gram22_right.bind (run row30343Orientation.signs 19 0x80544083807354714071705170415041403143b8b3973197b38797b487b485b475b491745471) = box30343_6_gram24_run0 :=
  box30343_6_gram24_run0_eq

def box30343_6_gram24 : Tree 12 := .close 19 0x80544083807354714071705170415041403143b8b3973197b38797b487b485b475b491745471
private theorem box30343_6_gram24_checked : box30343_6_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box30343_6_gram24_run (by decide +kernel)

def box30343_6_gram22 : Tree 12 := .split 11 0x75b4547175b4547175b4547175b4547175b4547175b4 4 7 (-45518091364501) box30343_6_gram23 box30343_6_gram24
private theorem box30343_6_gram22_checked : box30343_6_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box30343_6_gram22_run box30343_6_gram22_left_eq box30343_6_gram22_right_eq box30343_6_gram23_checked box30343_6_gram24_checked

private theorem box30343_6_gram25_run : box30343_6_gram21_right.bind (run row30343Orientation.signs 0 0x0) = box30343_6_gram21_right :=
  run_from_zero row30343Orientation.signs 0 box30343_6_gram21_right

private def box30343_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram21_right 0 0 4 7 (-45518091364501) false).map Grid.toRows)
private def box30343_6_gram25_left : Option (Grid 12) := box30343_6_gram25_leftRows.map Grid.ofRows
private theorem box30343_6_gram25_left_eq : splitChild? row30343Orientation.signs box30343_6_gram21_right 0 0 4 7 (-45518091364501) false = box30343_6_gram25_left := by decide +kernel

private def box30343_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram21_right 0 0 4 7 (-45518091364501) true).map Grid.toRows)
private def box30343_6_gram25_right : Option (Grid 12) := box30343_6_gram25_rightRows.map Grid.ofRows
private theorem box30343_6_gram25_right_eq : splitChild? row30343Orientation.signs box30343_6_gram21_right 0 0 4 7 (-45518091364501) true = box30343_6_gram25_right := by decide +kernel

private def box30343_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram25_left.bind (run row30343Orientation.signs 32 0x935295323291923121305320321021a953b7319792a6a296a9b495b491849271725121303210a9b893b83197b38797b487b475b491b481b481a4ba74b174a174))).map Grid.toRows)
private def box30343_6_gram26_run0 : Option (Grid 12) := box30343_6_gram26_run0Rows.map Grid.ofRows
private theorem box30343_6_gram26_run0_eq : (box30343_6_gram25_left.bind (run row30343Orientation.signs 32 0x935295323291923121305320321021a953b7319792a6a296a9b495b491849271725121303210a9b893b83197b38797b487b475b491b481b481a4ba74b174a174)) = box30343_6_gram26_run0 := by decide +kernel

private theorem box30343_6_gram26_run : box30343_6_gram25_left.bind (run row30343Orientation.signs 32 0x935295323291923121305320321021a953b7319792a6a296a9b495b491849271725121303210a9b893b83197b38797b487b475b491b481b481a4ba74b174a174) = box30343_6_gram26_run0 :=
  box30343_6_gram26_run0_eq

def box30343_6_gram26 : Tree 12 := .close 32 0x935295323291923121305320321021a953b7319792a6a296a9b495b491849271725121303210a9b893b83197b38797b487b475b491b481b481a4ba74b174a174
private theorem box30343_6_gram26_checked : box30343_6_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box30343_6_gram26_run (by decide +kernel)

private def box30343_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram25_right.bind (run row30343Orientation.signs 23 0xb084b074b05440838073b051705175b45074704354714031319775b47083807354b143b8b397b38797b487b4b174))).map Grid.toRows)
private def box30343_6_gram27_run0 : Option (Grid 12) := box30343_6_gram27_run0Rows.map Grid.ofRows
private theorem box30343_6_gram27_run0_eq : (box30343_6_gram25_right.bind (run row30343Orientation.signs 23 0xb084b074b05440838073b051705175b45074704354714031319775b47083807354b143b8b397b38797b487b4b174)) = box30343_6_gram27_run0 := by decide +kernel

private theorem box30343_6_gram27_run : box30343_6_gram25_right.bind (run row30343Orientation.signs 23 0xb084b074b05440838073b051705175b45074704354714031319775b47083807354b143b8b397b38797b487b4b174) = box30343_6_gram27_run0 :=
  box30343_6_gram27_run0_eq

def box30343_6_gram27 : Tree 12 := .close 23 0xb084b074b05440838073b051705175b45074704354714031319775b47083807354b143b8b397b38797b487b4b174
private theorem box30343_6_gram27_checked : box30343_6_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box30343_6_gram27_run (by decide +kernel)

def box30343_6_gram25 : Tree 12 := .split 0 0x0 4 7 (-45518091364501) box30343_6_gram26 box30343_6_gram27
private theorem box30343_6_gram25_checked : box30343_6_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box30343_6_gram25_run box30343_6_gram25_left_eq box30343_6_gram25_right_eq box30343_6_gram26_checked box30343_6_gram27_checked

def box30343_6_gram21 : Tree 12 := .split 1 0x8794 1 7 (-45798698614303) box30343_6_gram22 box30343_6_gram25
private theorem box30343_6_gram21_checked : box30343_6_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box30343_6_gram21_run box30343_6_gram21_left_eq box30343_6_gram21_right_eq box30343_6_gram22_checked box30343_6_gram25_checked

def box30343_6_gram17 : Tree 12 := .split 0 0x0 4 7 (-70972074643024) box30343_6_gram18 box30343_6_gram21
private theorem box30343_6_gram17_checked : box30343_6_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box30343_6_gram17_run box30343_6_gram17_left_eq box30343_6_gram17_right_eq box30343_6_gram18_checked box30343_6_gram21_checked

private def box30343_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram16_right.bind (run row30343Orientation.signs 26 0x74b154b1213032105021213032103197918490844081803121303210319791b481b4b17474b1213081b9319761a4b174a17474b1))).map Grid.toRows)
private def box30343_6_gram28_run0 : Option (Grid 12) := box30343_6_gram28_run0Rows.map Grid.ofRows
private theorem box30343_6_gram28_run0_eq : (box30343_6_gram16_right.bind (run row30343Orientation.signs 26 0x74b154b1213032105021213032103197918490844081803121303210319791b481b4b17474b1213081b9319761a4b174a17474b1)) = box30343_6_gram28_run0 := by decide +kernel

private theorem box30343_6_gram28_run : box30343_6_gram16_right.bind (run row30343Orientation.signs 26 0x74b154b1213032105021213032103197918490844081803121303210319791b481b4b17474b1213081b9319761a4b174a17474b1) = box30343_6_gram28_run0 :=
  box30343_6_gram28_run0_eq

private def box30343_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram28_run0 0 0 1 7 (13279714130779) false).map Grid.toRows)
private def box30343_6_gram28_left : Option (Grid 12) := box30343_6_gram28_leftRows.map Grid.ofRows
private theorem box30343_6_gram28_left_eq : splitChild? row30343Orientation.signs box30343_6_gram28_run0 0 0 1 7 (13279714130779) false = box30343_6_gram28_left := by decide +kernel

private def box30343_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram28_run0 0 0 1 7 (13279714130779) true).map Grid.toRows)
private def box30343_6_gram28_right : Option (Grid 12) := box30343_6_gram28_rightRows.map Grid.ofRows
private theorem box30343_6_gram28_right_eq : splitChild? row30343Orientation.signs box30343_6_gram28_run0 0 0 1 7 (13279714130779) true = box30343_6_gram28_right := by decide +kernel

private def box30343_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram28_left.bind (run row30343Orientation.signs 6 0x725175b4547175b4547175b4))).map Grid.toRows)
private def box30343_6_gram29_run0 : Option (Grid 12) := box30343_6_gram29_run0Rows.map Grid.ofRows
private theorem box30343_6_gram29_run0_eq : (box30343_6_gram28_left.bind (run row30343Orientation.signs 6 0x725175b4547175b4547175b4)) = box30343_6_gram29_run0 := by decide +kernel

private theorem box30343_6_gram29_run : box30343_6_gram28_left.bind (run row30343Orientation.signs 6 0x725175b4547175b4547175b4) = box30343_6_gram29_run0 :=
  box30343_6_gram29_run0_eq

private def box30343_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram29_run0 0 0 4 7 (-48149406667314) false).map Grid.toRows)
private def box30343_6_gram29_left : Option (Grid 12) := box30343_6_gram29_leftRows.map Grid.ofRows
private theorem box30343_6_gram29_left_eq : splitChild? row30343Orientation.signs box30343_6_gram29_run0 0 0 4 7 (-48149406667314) false = box30343_6_gram29_left := by decide +kernel

private def box30343_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram29_run0 0 0 4 7 (-48149406667314) true).map Grid.toRows)
private def box30343_6_gram29_right : Option (Grid 12) := box30343_6_gram29_rightRows.map Grid.ofRows
private theorem box30343_6_gram29_right_eq : splitChild? row30343Orientation.signs box30343_6_gram29_run0 0 0 4 7 (-48149406667314) true = box30343_6_gram29_right := by decide +kernel

private def box30343_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram29_left.bind (run row30343Orientation.signs 32 0x921021ba92a690a6a296a9b4a0b4ba74b043605274b1a0b140b1b091ba71a9719271b051a041903193b843b865a8b3973197b387a8b497b487b4a5b4ba74b174a1748741))).map Grid.toRows)
private def box30343_6_gram30_run0 : Option (Grid 12) := box30343_6_gram30_run0Rows.map Grid.ofRows
private theorem box30343_6_gram30_run0_eq : (box30343_6_gram29_left.bind (run row30343Orientation.signs 32 0x921021ba92a690a6a296a9b4a0b4ba74b043605274b1a0b140b1b091ba71a9719271b051a041903193b843b865a8b3973197b387a8b497b487b4a5b4ba74b174a1748741)) = box30343_6_gram30_run0 := by decide +kernel

private def box30343_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram30_run0.bind (run row30343Orientation.signs 2 0x921021ba))).map Grid.toRows)
private def box30343_6_gram30_run32 : Option (Grid 12) := box30343_6_gram30_run32Rows.map Grid.ofRows
private theorem box30343_6_gram30_run32_eq : (box30343_6_gram30_run0.bind (run row30343Orientation.signs 2 0x921021ba)) = box30343_6_gram30_run32 := by decide +kernel

private theorem box30343_6_gram30_run : box30343_6_gram29_left.bind (run row30343Orientation.signs 34 0x921021ba92a690a6a296a9b4a0b4ba74b043605274b1a0b140b1b091ba71a9719271b051a041903193b843b865a8b3973197b387a8b497b487b4a5b4ba74b174a1748741) = box30343_6_gram30_run32 :=
  run_from_eq row30343Orientation.signs 32 2 0x921021ba92a690a6a296a9b4a0b4ba74b043605274b1a0b140b1b091ba71a9719271b051a041903193b843b865a8b3973197b387a8b497b487b4a5b4ba74b174a1748741 box30343_6_gram30_run0_eq (box30343_6_gram30_run32_eq)

def box30343_6_gram30 : Tree 12 := .close 34 0x921021ba92a690a6a296a9b4a0b4ba74b043605274b1a0b140b1b091ba71a9719271b051a041903193b843b865a8b3973197b387a8b497b487b4a5b4ba74b174a1748741
private theorem box30343_6_gram30_checked : box30343_6_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box30343_6_gram30_run (by decide +kernel)

private def box30343_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram29_right.bind (run row30343Orientation.signs 32 0x50b440717093905250b45074b04340717043927172a695b475b49184708354b1b0919571b051a0419031403193b843b876a8b3973197b38797b487b475b4a1b481b48794ba74b174))).map Grid.toRows)
private def box30343_6_gram31_run0 : Option (Grid 12) := box30343_6_gram31_run0Rows.map Grid.ofRows
private theorem box30343_6_gram31_run0_eq : (box30343_6_gram29_right.bind (run row30343Orientation.signs 32 0x50b440717093905250b45074b04340717043927172a695b475b49184708354b1b0919571b051a0419031403193b843b876a8b3973197b38797b487b475b4a1b481b48794ba74b174)) = box30343_6_gram31_run0 := by decide +kernel

private def box30343_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram31_run0.bind (run row30343Orientation.signs 4 0x50b4407170939052))).map Grid.toRows)
private def box30343_6_gram31_run32 : Option (Grid 12) := box30343_6_gram31_run32Rows.map Grid.ofRows
private theorem box30343_6_gram31_run32_eq : (box30343_6_gram31_run0.bind (run row30343Orientation.signs 4 0x50b4407170939052)) = box30343_6_gram31_run32 := by decide +kernel

private theorem box30343_6_gram31_run : box30343_6_gram29_right.bind (run row30343Orientation.signs 36 0x50b440717093905250b45074b04340717043927172a695b475b49184708354b1b0919571b051a0419031403193b843b876a8b3973197b38797b487b475b4a1b481b48794ba74b174) = box30343_6_gram31_run32 :=
  run_from_eq row30343Orientation.signs 32 4 0x50b440717093905250b45074b04340717043927172a695b475b49184708354b1b0919571b051a0419031403193b843b876a8b3973197b38797b487b475b4a1b481b48794ba74b174 box30343_6_gram31_run0_eq (box30343_6_gram31_run32_eq)

private def box30343_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram31_run32 0 0 1 7 (-1364833824641) false).map Grid.toRows)
private def box30343_6_gram31_left : Option (Grid 12) := box30343_6_gram31_leftRows.map Grid.ofRows
private theorem box30343_6_gram31_left_eq : splitChild? row30343Orientation.signs box30343_6_gram31_run32 0 0 1 7 (-1364833824641) false = box30343_6_gram31_left := by decide +kernel

private def box30343_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_6_gram31_run32 0 0 1 7 (-1364833824641) true).map Grid.toRows)
private def box30343_6_gram31_right : Option (Grid 12) := box30343_6_gram31_rightRows.map Grid.ofRows
private theorem box30343_6_gram31_right_eq : splitChild? row30343Orientation.signs box30343_6_gram31_run32 0 0 1 7 (-1364833824641) true = box30343_6_gram31_right := by decide +kernel

private def box30343_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram31_left.bind (run row30343Orientation.signs 30 0x908480739062605260b1b07150714071b0517051612021a9b6a861a860a892a6a296a9b475b4a0b4b174b074709380739052a9715471927172517051))).map Grid.toRows)
private def box30343_6_gram32_run0 : Option (Grid 12) := box30343_6_gram32_run0Rows.map Grid.ofRows
private theorem box30343_6_gram32_run0_eq : (box30343_6_gram31_left.bind (run row30343Orientation.signs 30 0x908480739062605260b1b07150714071b0517051612021a9b6a861a860a892a6a296a9b475b4a0b4b174b074709380739052a9715471927172517051)) = box30343_6_gram32_run0 := by decide +kernel

private theorem box30343_6_gram32_run : box30343_6_gram31_left.bind (run row30343Orientation.signs 30 0x908480739062605260b1b07150714071b0517051612021a9b6a861a860a892a6a296a9b475b4a0b4b174b074709380739052a9715471927172517051) = box30343_6_gram32_run0 :=
  box30343_6_gram32_run0_eq

def box30343_6_gram32 : Tree 12 := .close 30 0x908480739062605260b1b07150714071b0517051612021a9b6a861a860a892a6a296a9b475b4a0b4b174b074709380739052a9715471927172517051
private theorem box30343_6_gram32_checked : box30343_6_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box30343_6_gram32_run (by decide +kernel)

private def box30343_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram31_right.bind (run row30343Orientation.signs 25 0x90848073906260527091927150714071725160a8a8b475b4a0b4b07470938073905297b17091ba7154719271407172517051))).map Grid.toRows)
private def box30343_6_gram33_run0 : Option (Grid 12) := box30343_6_gram33_run0Rows.map Grid.ofRows
private theorem box30343_6_gram33_run0_eq : (box30343_6_gram31_right.bind (run row30343Orientation.signs 25 0x90848073906260527091927150714071725160a8a8b475b4a0b4b07470938073905297b17091ba7154719271407172517051)) = box30343_6_gram33_run0 := by decide +kernel

private theorem box30343_6_gram33_run : box30343_6_gram31_right.bind (run row30343Orientation.signs 25 0x90848073906260527091927150714071725160a8a8b475b4a0b4b07470938073905297b17091ba7154719271407172517051) = box30343_6_gram33_run0 :=
  box30343_6_gram33_run0_eq

def box30343_6_gram33 : Tree 12 := .close 25 0x90848073906260527091927150714071725160a8a8b475b4a0b4b07470938073905297b17091ba7154719271407172517051
private theorem box30343_6_gram33_checked : box30343_6_gram33.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box30343_6_gram33_run (by decide +kernel)

def box30343_6_gram31 : Tree 12 := .split 36 0x50b440717093905250b45074b04340717043927172a695b475b49184708354b1b0919571b051a0419031403193b843b876a8b3973197b38797b487b475b4a1b481b48794ba74b174 1 7 (-1364833824641) box30343_6_gram32 box30343_6_gram33
private theorem box30343_6_gram31_checked : box30343_6_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box30343_6_gram31_run box30343_6_gram31_left_eq box30343_6_gram31_right_eq box30343_6_gram32_checked box30343_6_gram33_checked

def box30343_6_gram29 : Tree 12 := .split 6 0x725175b4547175b4547175b4 4 7 (-48149406667314) box30343_6_gram30 box30343_6_gram31
private theorem box30343_6_gram29_checked : box30343_6_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box30343_6_gram29_run box30343_6_gram29_left_eq box30343_6_gram29_right_eq box30343_6_gram30_checked box30343_6_gram31_checked

private def box30343_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram28_right.bind (run row30343Orientation.signs 32 0x109797b471937093906297b174b170b1927193b860a8b397b38772b5a8b4a0b49184b084a0b1b0914081ba71b2517251b051a04190318031319797b487b475b481b48794ba74b174a17497b175b174b1))).map Grid.toRows)
private def box30343_6_gram34_run0 : Option (Grid 12) := box30343_6_gram34_run0Rows.map Grid.ofRows
private theorem box30343_6_gram34_run0_eq : (box30343_6_gram28_right.bind (run row30343Orientation.signs 32 0x109797b471937093906297b174b170b1927193b860a8b397b38772b5a8b4a0b49184b084a0b1b0914081ba71b2517251b051a04190318031319797b487b475b481b48794ba74b174a17497b175b174b1)) = box30343_6_gram34_run0 := by decide +kernel

private def box30343_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_6_gram34_run0.bind (run row30343Orientation.signs 8 0x109797b471937093906297b174b170b1))).map Grid.toRows)
private def box30343_6_gram34_run32 : Option (Grid 12) := box30343_6_gram34_run32Rows.map Grid.ofRows
private theorem box30343_6_gram34_run32_eq : (box30343_6_gram34_run0.bind (run row30343Orientation.signs 8 0x109797b471937093906297b174b170b1)) = box30343_6_gram34_run32 := by decide +kernel

private theorem box30343_6_gram34_run : box30343_6_gram28_right.bind (run row30343Orientation.signs 40 0x109797b471937093906297b174b170b1927193b860a8b397b38772b5a8b4a0b49184b084a0b1b0914081ba71b2517251b051a04190318031319797b487b475b481b48794ba74b174a17497b175b174b1) = box30343_6_gram34_run32 :=
  run_from_eq row30343Orientation.signs 32 8 0x109797b471937093906297b174b170b1927193b860a8b397b38772b5a8b4a0b49184b084a0b1b0914081ba71b2517251b051a04190318031319797b487b475b481b48794ba74b174a17497b175b174b1 box30343_6_gram34_run0_eq (box30343_6_gram34_run32_eq)

def box30343_6_gram34 : Tree 12 := .close 40 0x109797b471937093906297b174b170b1927193b860a8b397b38772b5a8b4a0b49184b084a0b1b0914081ba71b2517251b051a04190318031319797b487b475b481b48794ba74b174a17497b175b174b1
private theorem box30343_6_gram34_checked : box30343_6_gram34.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box30343_6_gram34_run (by decide +kernel)

def box30343_6_gram28 : Tree 12 := .split 26 0x74b154b1213032105021213032103197918490844081803121303210319791b481b4b17474b1213081b9319761a4b174a17474b1 1 7 (13279714130779) box30343_6_gram29 box30343_6_gram34
private theorem box30343_6_gram28_checked : box30343_6_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box30343_6_gram28_run box30343_6_gram28_left_eq box30343_6_gram28_right_eq box30343_6_gram29_checked box30343_6_gram34_checked

def box30343_6_gram16 : Tree 12 := .split 0 0x0 1 7 (-16009381780060) box30343_6_gram17 box30343_6_gram28
theorem box30343_6_gram16_checked : box30343_6_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_6_gram16_run box30343_6_gram16_left_eq box30343_6_gram16_right_eq box30343_6_gram17_checked box30343_6_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
