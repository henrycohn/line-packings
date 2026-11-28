module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box07.Bounds

/-! # Gram checks for row 30343 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_7_gram18_run : box30343_7_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_7_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_7_gram0_right

private def box30343_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram0_right 0 0 1 7 (-18892784900574) false).map Grid.toRows)
private def box30343_7_gram18_left : Option (Grid 12) := box30343_7_gram18_leftRows.map Grid.ofRows
private theorem box30343_7_gram18_left_eq : splitChild? row30343Orientation.signs box30343_7_gram0_right 0 0 1 7 (-18892784900574) false = box30343_7_gram18_left := by decide +kernel

private def box30343_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram0_right 0 0 1 7 (-18892784900574) true).map Grid.toRows)
private def box30343_7_gram18_right : Option (Grid 12) := box30343_7_gram18_rightRows.map Grid.ofRows
private theorem box30343_7_gram18_right_eq : splitChild? row30343Orientation.signs box30343_7_gram0_right 0 0 1 7 (-18892784900574) true = box30343_7_gram18_right := by decide +kernel

private theorem box30343_7_gram19_run : box30343_7_gram18_left.bind (run row30343Orientation.signs 0 0x0) = box30343_7_gram18_left :=
  run_from_zero row30343Orientation.signs 0 box30343_7_gram18_left

private def box30343_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram18_left 0 0 4 7 (-71278144098616) false).map Grid.toRows)
private def box30343_7_gram19_left : Option (Grid 12) := box30343_7_gram19_leftRows.map Grid.ofRows
private theorem box30343_7_gram19_left_eq : splitChild? row30343Orientation.signs box30343_7_gram18_left 0 0 4 7 (-71278144098616) false = box30343_7_gram19_left := by decide +kernel

private def box30343_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram18_left 0 0 4 7 (-71278144098616) true).map Grid.toRows)
private def box30343_7_gram19_right : Option (Grid 12) := box30343_7_gram19_rightRows.map Grid.ofRows
private theorem box30343_7_gram19_right_eq : splitChild? row30343Orientation.signs box30343_7_gram18_left 0 0 4 7 (-71278144098616) true = box30343_7_gram19_right := by decide +kernel

private def box30343_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram19_left.bind (run row30343Orientation.signs 32 0x74ba93b831972197b38792a6a9b497b487b481b49184ba74b1747251213074baba7474ba319797b481b49184ba74b174879174ba81b4ba74a97174ba75b491b481a4ba74b174a174))).map Grid.toRows)
private def box30343_7_gram20_run0 : Option (Grid 12) := box30343_7_gram20_run0Rows.map Grid.ofRows
private theorem box30343_7_gram20_run0_eq : (box30343_7_gram19_left.bind (run row30343Orientation.signs 32 0x74ba93b831972197b38792a6a9b497b487b481b49184ba74b1747251213074baba7474ba319797b481b49184ba74b174879174ba81b4ba74a97174ba75b491b481a4ba74b174a174)) = box30343_7_gram20_run0 := by decide +kernel

private def box30343_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram20_run0.bind (run row30343Orientation.signs 4 0x74ba93b831972197))).map Grid.toRows)
private def box30343_7_gram20_run32 : Option (Grid 12) := box30343_7_gram20_run32Rows.map Grid.ofRows
private theorem box30343_7_gram20_run32_eq : (box30343_7_gram20_run0.bind (run row30343Orientation.signs 4 0x74ba93b831972197)) = box30343_7_gram20_run32 := by decide +kernel

private theorem box30343_7_gram20_run : box30343_7_gram19_left.bind (run row30343Orientation.signs 36 0x74ba93b831972197b38792a6a9b497b487b481b49184ba74b1747251213074baba7474ba319797b481b49184ba74b174879174ba81b4ba74a97174ba75b491b481a4ba74b174a174) = box30343_7_gram20_run32 :=
  run_from_eq row30343Orientation.signs 32 4 0x74ba93b831972197b38792a6a9b497b487b481b49184ba74b1747251213074baba7474ba319797b481b49184ba74b174879174ba81b4ba74a97174ba75b491b481a4ba74b174a174 box30343_7_gram20_run0_eq (box30343_7_gram20_run32_eq)

private def box30343_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram20_run32 0 0 1 7 (-48854986437957) false).map Grid.toRows)
private def box30343_7_gram20_left : Option (Grid 12) := box30343_7_gram20_leftRows.map Grid.ofRows
private theorem box30343_7_gram20_left_eq : splitChild? row30343Orientation.signs box30343_7_gram20_run32 0 0 1 7 (-48854986437957) false = box30343_7_gram20_left := by decide +kernel

private def box30343_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram20_run32 0 0 1 7 (-48854986437957) true).map Grid.toRows)
private def box30343_7_gram20_right : Option (Grid 12) := box30343_7_gram20_rightRows.map Grid.ofRows
private theorem box30343_7_gram20_right_eq : splitChild? row30343Orientation.signs box30343_7_gram20_run32 0 0 1 7 (-48854986437957) true = box30343_7_gram20_right := by decide +kernel

private def box30343_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram20_left.bind (run row30343Orientation.signs 32 0x72547293429375834253534254324271725172303210429321937093906260527091425150419231321065a853b7319742a660b4b6942193b043b041904140312130321064a993b843b864a831972197b38792a6a296a9b497b487b4a5b4a8949184ba7454b172512130))).map Grid.toRows)
private def box30343_7_gram21_run0 : Option (Grid 12) := box30343_7_gram21_run0Rows.map Grid.ofRows
private theorem box30343_7_gram21_run0_eq : (box30343_7_gram20_left.bind (run row30343Orientation.signs 32 0x72547293429375834253534254324271725172303210429321937093906260527091425150419231321065a853b7319742a660b4b6942193b043b041904140312130321064a993b843b864a831972197b38792a6a296a9b497b487b4a5b4a8949184ba7454b172512130)) = box30343_7_gram21_run0 := by decide +kernel

private def box30343_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram21_run0.bind (run row30343Orientation.signs 21 0x725472934293758342535342543242717251723032104293219370939062605270914251504192313210))).map Grid.toRows)
private def box30343_7_gram21_run32 : Option (Grid 12) := box30343_7_gram21_run32Rows.map Grid.ofRows
private theorem box30343_7_gram21_run32_eq : (box30343_7_gram21_run0.bind (run row30343Orientation.signs 21 0x725472934293758342535342543242717251723032104293219370939062605270914251504192313210)) = box30343_7_gram21_run32 := by decide +kernel

private theorem box30343_7_gram21_run : box30343_7_gram20_left.bind (run row30343Orientation.signs 53 0x72547293429375834253534254324271725172303210429321937093906260527091425150419231321065a853b7319742a660b4b6942193b043b041904140312130321064a993b843b864a831972197b38792a6a296a9b497b487b4a5b4a8949184ba7454b172512130) = box30343_7_gram21_run32 :=
  run_from_eq row30343Orientation.signs 32 21 0x72547293429375834253534254324271725172303210429321937093906260527091425150419231321065a853b7319742a660b4b6942193b043b041904140312130321064a993b843b864a831972197b38792a6a296a9b497b487b4a5b4a8949184ba7454b172512130 box30343_7_gram21_run0_eq (box30343_7_gram21_run32_eq)

def box30343_7_gram21 : Tree 12 := .close 53 0x72547293429375834253534254324271725172303210429321937093906260527091425150419231321065a853b7319742a660b4b6942193b043b041904140312130321064a993b843b864a831972197b38792a6a296a9b497b487b4a5b4a8949184ba7454b172512130
private theorem box30343_7_gram21_checked : box30343_7_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box30343_7_gram21_run (by decide +kernel)

private def box30343_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram20_right.bind (run row30343Orientation.signs 23 0x935295323291534192312130321093b843b853b7319721979587b38797b487b495b475b474b154b1547172512130))).map Grid.toRows)
private def box30343_7_gram22_run0 : Option (Grid 12) := box30343_7_gram22_run0Rows.map Grid.ofRows
private theorem box30343_7_gram22_run0_eq : (box30343_7_gram20_right.bind (run row30343Orientation.signs 23 0x935295323291534192312130321093b843b853b7319721979587b38797b487b495b475b474b154b1547172512130)) = box30343_7_gram22_run0 := by decide +kernel

private theorem box30343_7_gram22_run : box30343_7_gram20_right.bind (run row30343Orientation.signs 23 0x935295323291534192312130321093b843b853b7319721979587b38797b487b495b475b474b154b1547172512130) = box30343_7_gram22_run0 :=
  box30343_7_gram22_run0_eq

def box30343_7_gram22 : Tree 12 := .close 23 0x935295323291534192312130321093b843b853b7319721979587b38797b487b495b475b474b154b1547172512130
private theorem box30343_7_gram22_checked : box30343_7_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box30343_7_gram22_run (by decide +kernel)

def box30343_7_gram20 : Tree 12 := .split 36 0x74ba93b831972197b38792a6a9b497b487b481b49184ba74b1747251213074baba7474ba319797b481b49184ba74b174879174ba81b4ba74a97174ba75b491b481a4ba74b174a174 1 7 (-48854986437957) box30343_7_gram21 box30343_7_gram22
private theorem box30343_7_gram20_checked : box30343_7_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box30343_7_gram20_run box30343_7_gram20_left_eq box30343_7_gram20_right_eq box30343_7_gram21_checked box30343_7_gram22_checked

private def box30343_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram19_right.bind (run row30343Orientation.signs 4 0x54b197b48794b174))).map Grid.toRows)
private def box30343_7_gram23_run0 : Option (Grid 12) := box30343_7_gram23_run0Rows.map Grid.ofRows
private theorem box30343_7_gram23_run0_eq : (box30343_7_gram19_right.bind (run row30343Orientation.signs 4 0x54b197b48794b174)) = box30343_7_gram23_run0 := by decide +kernel

private theorem box30343_7_gram23_run : box30343_7_gram19_right.bind (run row30343Orientation.signs 4 0x54b197b48794b174) = box30343_7_gram23_run0 :=
  box30343_7_gram23_run0_eq

private def box30343_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram23_run0 0 0 1 7 (-48032407678065) false).map Grid.toRows)
private def box30343_7_gram23_left : Option (Grid 12) := box30343_7_gram23_leftRows.map Grid.ofRows
private theorem box30343_7_gram23_left_eq : splitChild? row30343Orientation.signs box30343_7_gram23_run0 0 0 1 7 (-48032407678065) false = box30343_7_gram23_left := by decide +kernel

private def box30343_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram23_run0 0 0 1 7 (-48032407678065) true).map Grid.toRows)
private def box30343_7_gram23_right : Option (Grid 12) := box30343_7_gram23_rightRows.map Grid.ofRows
private theorem box30343_7_gram23_right_eq : splitChild? row30343Orientation.signs box30343_7_gram23_run0 0 0 1 7 (-48032407678065) true = box30343_7_gram23_right := by decide +kernel

private def box30343_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram23_left.bind (run row30343Orientation.signs 21 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4))).map Grid.toRows)
private def box30343_7_gram24_run0 : Option (Grid 12) := box30343_7_gram24_run0Rows.map Grid.ofRows
private theorem box30343_7_gram24_run0_eq : (box30343_7_gram23_left.bind (run row30343Orientation.signs 21 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4)) = box30343_7_gram24_run0 := by decide +kernel

private theorem box30343_7_gram24_run : box30343_7_gram23_left.bind (run row30343Orientation.signs 21 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4) = box30343_7_gram24_run0 :=
  box30343_7_gram24_run0_eq

private def box30343_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram24_run0 0 0 4 7 (-46212372785698) false).map Grid.toRows)
private def box30343_7_gram24_left : Option (Grid 12) := box30343_7_gram24_leftRows.map Grid.ofRows
private theorem box30343_7_gram24_left_eq : splitChild? row30343Orientation.signs box30343_7_gram24_run0 0 0 4 7 (-46212372785698) false = box30343_7_gram24_left := by decide +kernel

private def box30343_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram24_run0 0 0 4 7 (-46212372785698) true).map Grid.toRows)
private def box30343_7_gram24_right : Option (Grid 12) := box30343_7_gram24_rightRows.map Grid.ofRows
private theorem box30343_7_gram24_right_eq : splitChild? row30343Orientation.signs box30343_7_gram24_run0 0 0 4 7 (-46212372785698) true = box30343_7_gram24_right := by decide +kernel

private def box30343_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram24_left.bind (run row30343Orientation.signs 32 0xa09690866085a9b4a0b480b4b0849084b05480548073b04350626052b051a0517051b04150414031a9b843b865a8b3973197b387a8b497b487b4a5b485b4ba74b174a17491745471))).map Grid.toRows)
private def box30343_7_gram25_run0 : Option (Grid 12) := box30343_7_gram25_run0Rows.map Grid.ofRows
private theorem box30343_7_gram25_run0_eq : (box30343_7_gram24_left.bind (run row30343Orientation.signs 32 0xa09690866085a9b4a0b480b4b0849084b05480548073b04350626052b051a0517051b04150414031a9b843b865a8b3973197b387a8b497b487b4a5b485b4ba74b174a17491745471)) = box30343_7_gram25_run0 := by decide +kernel

private def box30343_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram25_run0.bind (run row30343Orientation.signs 4 0xa09690866085a9b4))).map Grid.toRows)
private def box30343_7_gram25_run32 : Option (Grid 12) := box30343_7_gram25_run32Rows.map Grid.ofRows
private theorem box30343_7_gram25_run32_eq : (box30343_7_gram25_run0.bind (run row30343Orientation.signs 4 0xa09690866085a9b4)) = box30343_7_gram25_run32 := by decide +kernel

private theorem box30343_7_gram25_run : box30343_7_gram24_left.bind (run row30343Orientation.signs 36 0xa09690866085a9b4a0b480b4b0849084b05480548073b04350626052b051a0517051b04150414031a9b843b865a8b3973197b387a8b497b487b4a5b485b4ba74b174a17491745471) = box30343_7_gram25_run32 :=
  run_from_eq row30343Orientation.signs 32 4 0xa09690866085a9b4a0b480b4b0849084b05480548073b04350626052b051a0517051b04150414031a9b843b865a8b3973197b387a8b497b487b4a5b485b4ba74b174a17491745471 box30343_7_gram25_run0_eq (box30343_7_gram25_run32_eq)

def box30343_7_gram25 : Tree 12 := .close 36 0xa09690866085a9b4a0b480b4b0849084b05480548073b04350626052b051a0517051b04150414031a9b843b865a8b3973197b387a8b497b487b4a5b485b4ba74b174a17491745471
private theorem box30343_7_gram25_checked : box30343_7_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box30343_7_gram25_run (by decide +kernel)

private def box30343_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram24_right.bind (run row30343Orientation.signs 19 0x80544083807354714071705170415041403143b8b3973197b38797b487b485b475b491745471))).map Grid.toRows)
private def box30343_7_gram26_run0 : Option (Grid 12) := box30343_7_gram26_run0Rows.map Grid.ofRows
private theorem box30343_7_gram26_run0_eq : (box30343_7_gram24_right.bind (run row30343Orientation.signs 19 0x80544083807354714071705170415041403143b8b3973197b38797b487b485b475b491745471)) = box30343_7_gram26_run0 := by decide +kernel

private theorem box30343_7_gram26_run : box30343_7_gram24_right.bind (run row30343Orientation.signs 19 0x80544083807354714071705170415041403143b8b3973197b38797b487b485b475b491745471) = box30343_7_gram26_run0 :=
  box30343_7_gram26_run0_eq

def box30343_7_gram26 : Tree 12 := .close 19 0x80544083807354714071705170415041403143b8b3973197b38797b487b485b475b491745471
private theorem box30343_7_gram26_checked : box30343_7_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box30343_7_gram26_run (by decide +kernel)

def box30343_7_gram24 : Tree 12 := .split 21 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4 4 7 (-46212372785698) box30343_7_gram25 box30343_7_gram26
private theorem box30343_7_gram24_checked : box30343_7_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box30343_7_gram24_run box30343_7_gram24_left_eq box30343_7_gram24_right_eq box30343_7_gram25_checked box30343_7_gram26_checked

private theorem box30343_7_gram27_run : box30343_7_gram23_right.bind (run row30343Orientation.signs 0 0x0) = box30343_7_gram23_right :=
  run_from_zero row30343Orientation.signs 0 box30343_7_gram23_right

private def box30343_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram23_right 0 0 4 7 (-46212372785698) false).map Grid.toRows)
private def box30343_7_gram27_left : Option (Grid 12) := box30343_7_gram27_leftRows.map Grid.ofRows
private theorem box30343_7_gram27_left_eq : splitChild? row30343Orientation.signs box30343_7_gram23_right 0 0 4 7 (-46212372785698) false = box30343_7_gram27_left := by decide +kernel

private def box30343_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram23_right 0 0 4 7 (-46212372785698) true).map Grid.toRows)
private def box30343_7_gram27_right : Option (Grid 12) := box30343_7_gram27_rightRows.map Grid.ofRows
private theorem box30343_7_gram27_right_eq : splitChild? row30343Orientation.signs box30343_7_gram23_right 0 0 4 7 (-46212372785698) true = box30343_7_gram27_right := by decide +kernel

private def box30343_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram27_left.bind (run row30343Orientation.signs 32 0x109770939062605260325041923140312130321063b8b6a865a83197219792a6a9b4a5b4a89491849084a97454b17251803140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174))).map Grid.toRows)
private def box30343_7_gram28_run0 : Option (Grid 12) := box30343_7_gram28_run0Rows.map Grid.ofRows
private theorem box30343_7_gram28_run0_eq : (box30343_7_gram27_left.bind (run row30343Orientation.signs 32 0x109770939062605260325041923140312130321063b8b6a865a83197219792a6a9b4a5b4a89491849084a97454b17251803140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174)) = box30343_7_gram28_run0 := by decide +kernel

private def box30343_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram28_run0.bind (run row30343Orientation.signs 9 0x109770939062605260325041923140312130))).map Grid.toRows)
private def box30343_7_gram28_run32 : Option (Grid 12) := box30343_7_gram28_run32Rows.map Grid.ofRows
private theorem box30343_7_gram28_run32_eq : (box30343_7_gram28_run0.bind (run row30343Orientation.signs 9 0x109770939062605260325041923140312130)) = box30343_7_gram28_run32 := by decide +kernel

private theorem box30343_7_gram28_run : box30343_7_gram27_left.bind (run row30343Orientation.signs 41 0x109770939062605260325041923140312130321063b8b6a865a83197219792a6a9b4a5b4a89491849084a97454b17251803140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174) = box30343_7_gram28_run32 :=
  run_from_eq row30343Orientation.signs 32 9 0x109770939062605260325041923140312130321063b8b6a865a83197219792a6a9b4a5b4a89491849084a97454b17251803140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174 box30343_7_gram28_run0_eq (box30343_7_gram28_run32_eq)

def box30343_7_gram28 : Tree 12 := .close 41 0x109770939062605260325041923140312130321063b8b6a865a83197219792a6a9b4a5b4a89491849084a97454b17251803140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174
private theorem box30343_7_gram28_checked : box30343_7_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box30343_7_gram28_run (by decide +kernel)

private def box30343_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram27_right.bind (run row30343Orientation.signs 27 0x10b550b4b084b054b08340838073705175b4507470435471b051504175b47083807354b1403143b8b3973197b38797b487b4b1749174))).map Grid.toRows)
private def box30343_7_gram29_run0 : Option (Grid 12) := box30343_7_gram29_run0Rows.map Grid.ofRows
private theorem box30343_7_gram29_run0_eq : (box30343_7_gram27_right.bind (run row30343Orientation.signs 27 0x10b550b4b084b054b08340838073705175b4507470435471b051504175b47083807354b1403143b8b3973197b38797b487b4b1749174)) = box30343_7_gram29_run0 := by decide +kernel

private theorem box30343_7_gram29_run : box30343_7_gram27_right.bind (run row30343Orientation.signs 27 0x10b550b4b084b054b08340838073705175b4507470435471b051504175b47083807354b1403143b8b3973197b38797b487b4b1749174) = box30343_7_gram29_run0 :=
  box30343_7_gram29_run0_eq

def box30343_7_gram29 : Tree 12 := .close 27 0x10b550b4b084b054b08340838073705175b4507470435471b051504175b47083807354b1403143b8b3973197b38797b487b4b1749174
private theorem box30343_7_gram29_checked : box30343_7_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box30343_7_gram29_run (by decide +kernel)

def box30343_7_gram27 : Tree 12 := .split 0 0x0 4 7 (-46212372785698) box30343_7_gram28 box30343_7_gram29
private theorem box30343_7_gram27_checked : box30343_7_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box30343_7_gram27_run box30343_7_gram27_left_eq box30343_7_gram27_right_eq box30343_7_gram28_checked box30343_7_gram29_checked

def box30343_7_gram23 : Tree 12 := .split 4 0x54b197b48794b174 1 7 (-48032407678065) box30343_7_gram24 box30343_7_gram27
private theorem box30343_7_gram23_checked : box30343_7_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box30343_7_gram23_run box30343_7_gram23_left_eq box30343_7_gram23_right_eq box30343_7_gram24_checked box30343_7_gram27_checked

def box30343_7_gram19 : Tree 12 := .split 0 0x0 4 7 (-71278144098616) box30343_7_gram20 box30343_7_gram23
private theorem box30343_7_gram19_checked : box30343_7_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box30343_7_gram19_run box30343_7_gram19_left_eq box30343_7_gram19_right_eq box30343_7_gram20_checked box30343_7_gram23_checked

private def box30343_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram18_right.bind (run row30343Orientation.signs 16 0x918474b154b181b4b17474b1b17474b12130321081b9319761a4b174a17474b1))).map Grid.toRows)
private def box30343_7_gram30_run0 : Option (Grid 12) := box30343_7_gram30_run0Rows.map Grid.ofRows
private theorem box30343_7_gram30_run0_eq : (box30343_7_gram18_right.bind (run row30343Orientation.signs 16 0x918474b154b181b4b17474b1b17474b12130321081b9319761a4b174a17474b1)) = box30343_7_gram30_run0 := by decide +kernel

private theorem box30343_7_gram30_run : box30343_7_gram18_right.bind (run row30343Orientation.signs 16 0x918474b154b181b4b17474b1b17474b12130321081b9319761a4b174a17474b1) = box30343_7_gram30_run0 :=
  box30343_7_gram30_run0_eq

private def box30343_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram30_run0 0 0 1 7 (10246837876917) false).map Grid.toRows)
private def box30343_7_gram30_left : Option (Grid 12) := box30343_7_gram30_leftRows.map Grid.ofRows
private theorem box30343_7_gram30_left_eq : splitChild? row30343Orientation.signs box30343_7_gram30_run0 0 0 1 7 (10246837876917) false = box30343_7_gram30_left := by decide +kernel

private def box30343_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram30_run0 0 0 1 7 (10246837876917) true).map Grid.toRows)
private def box30343_7_gram30_right : Option (Grid 12) := box30343_7_gram30_rightRows.map Grid.ofRows
private theorem box30343_7_gram30_right_eq : splitChild? row30343Orientation.signs box30343_7_gram30_run0 0 0 1 7 (10246837876917) true = box30343_7_gram30_right := by decide +kernel

private def box30343_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram30_left.bind (run row30343Orientation.signs 8 0x547175b4908440818031213032103197))).map Grid.toRows)
private def box30343_7_gram31_run0 : Option (Grid 12) := box30343_7_gram31_run0Rows.map Grid.ofRows
private theorem box30343_7_gram31_run0_eq : (box30343_7_gram30_left.bind (run row30343Orientation.signs 8 0x547175b4908440818031213032103197)) = box30343_7_gram31_run0 := by decide +kernel

private theorem box30343_7_gram31_run : box30343_7_gram30_left.bind (run row30343Orientation.signs 8 0x547175b4908440818031213032103197) = box30343_7_gram31_run0 :=
  box30343_7_gram31_run0_eq

private def box30343_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram31_run0 0 0 4 7 (-48442190923725) false).map Grid.toRows)
private def box30343_7_gram31_left : Option (Grid 12) := box30343_7_gram31_leftRows.map Grid.ofRows
private theorem box30343_7_gram31_left_eq : splitChild? row30343Orientation.signs box30343_7_gram31_run0 0 0 4 7 (-48442190923725) false = box30343_7_gram31_left := by decide +kernel

private def box30343_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram31_run0 0 0 4 7 (-48442190923725) true).map Grid.toRows)
private def box30343_7_gram31_right : Option (Grid 12) := box30343_7_gram31_rightRows.map Grid.ofRows
private theorem box30343_7_gram31_right_eq : splitChild? row30343Orientation.signs box30343_7_gram31_run0 0 0 4 7 (-48442190923725) true = box30343_7_gram31_right := by decide +kernel

private def box30343_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram31_left.bind (run row30343Orientation.signs 32 0x9021213091209210321021ba319792a690a6a296a9b497b4a1b4a0b49184ba74a174b043605274b1a0b1b091408192717251b051a04190318031502121303210a9b893b843b865a8b3973197b387a8b497b487b4a5b475b491b481b4ba74b174a17454718741))).map Grid.toRows)
private def box30343_7_gram32_run0 : Option (Grid 12) := box30343_7_gram32_run0Rows.map Grid.ofRows
private theorem box30343_7_gram32_run0_eq : (box30343_7_gram31_left.bind (run row30343Orientation.signs 32 0x9021213091209210321021ba319792a690a6a296a9b497b4a1b4a0b49184ba74a174b043605274b1a0b1b091408192717251b051a04190318031502121303210a9b893b843b865a8b3973197b387a8b497b487b4a5b475b491b481b4ba74b174a17454718741)) = box30343_7_gram32_run0 := by decide +kernel

private def box30343_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram32_run0.bind (run row30343Orientation.signs 19 0x9021213091209210321021ba319792a690a6a296a9b497b4a1b4a0b49184ba74a174b0436052))).map Grid.toRows)
private def box30343_7_gram32_run32 : Option (Grid 12) := box30343_7_gram32_run32Rows.map Grid.ofRows
private theorem box30343_7_gram32_run32_eq : (box30343_7_gram32_run0.bind (run row30343Orientation.signs 19 0x9021213091209210321021ba319792a690a6a296a9b497b4a1b4a0b49184ba74a174b0436052)) = box30343_7_gram32_run32 := by decide +kernel

private theorem box30343_7_gram32_run : box30343_7_gram31_left.bind (run row30343Orientation.signs 51 0x9021213091209210321021ba319792a690a6a296a9b497b4a1b4a0b49184ba74a174b043605274b1a0b1b091408192717251b051a04190318031502121303210a9b893b843b865a8b3973197b387a8b497b487b4a5b475b491b481b4ba74b174a17454718741) = box30343_7_gram32_run32 :=
  run_from_eq row30343Orientation.signs 32 19 0x9021213091209210321021ba319792a690a6a296a9b497b4a1b4a0b49184ba74a174b043605274b1a0b1b091408192717251b051a04190318031502121303210a9b893b843b865a8b3973197b387a8b497b487b4a5b475b491b481b4ba74b174a17454718741 box30343_7_gram32_run0_eq (box30343_7_gram32_run32_eq)

def box30343_7_gram32 : Tree 12 := .close 51 0x9021213091209210321021ba319792a690a6a296a9b497b4a1b4a0b49184ba74a174b043605274b1a0b1b091408192717251b051a04190318031502121303210a9b893b843b865a8b3973197b387a8b497b487b4a5b475b491b481b4ba74b174a17454718741
private theorem box30343_7_gram32_checked : box30343_7_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box30343_7_gram32_run (by decide +kernel)

private def box30343_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram31_right.bind (run row30343Orientation.signs 27 0x50744071704340712130321072a695b475b49184708354b12130321093b843b876a8b3973197b38797b487b4a1b481b48794ba74b174))).map Grid.toRows)
private def box30343_7_gram33_run0 : Option (Grid 12) := box30343_7_gram33_run0Rows.map Grid.ofRows
private theorem box30343_7_gram33_run0_eq : (box30343_7_gram31_right.bind (run row30343Orientation.signs 27 0x50744071704340712130321072a695b475b49184708354b12130321093b843b876a8b3973197b38797b487b4a1b481b48794ba74b174)) = box30343_7_gram33_run0 := by decide +kernel

private theorem box30343_7_gram33_run : box30343_7_gram31_right.bind (run row30343Orientation.signs 27 0x50744071704340712130321072a695b475b49184708354b12130321093b843b876a8b3973197b38797b487b4a1b481b48794ba74b174) = box30343_7_gram33_run0 :=
  box30343_7_gram33_run0_eq

private def box30343_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram33_run0 0 0 1 7 (-4322973511829) false).map Grid.toRows)
private def box30343_7_gram33_left : Option (Grid 12) := box30343_7_gram33_leftRows.map Grid.ofRows
private theorem box30343_7_gram33_left_eq : splitChild? row30343Orientation.signs box30343_7_gram33_run0 0 0 1 7 (-4322973511829) false = box30343_7_gram33_left := by decide +kernel

private def box30343_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram33_run0 0 0 1 7 (-4322973511829) true).map Grid.toRows)
private def box30343_7_gram33_right : Option (Grid 12) := box30343_7_gram33_rightRows.map Grid.ofRows
private theorem box30343_7_gram33_right_eq : splitChild? row30343Orientation.signs box30343_7_gram33_run0 0 0 1 7 (-4322973511829) true = box30343_7_gram33_right := by decide +kernel

private def box30343_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram33_left.bind (run row30343Orientation.signs 32 0x605260b1b6916591507161b0b69095206520b6a861a860a895b475b4a0b450b4a8949184b0849084a074b054709380739052605254719271507140717251b05170512130321021a9319792a6a296a9b495b475b481b4b174a174507470939052a9719571547192717251))).map Grid.toRows)
private def box30343_7_gram34_run0 : Option (Grid 12) := box30343_7_gram34_run0Rows.map Grid.ofRows
private theorem box30343_7_gram34_run0_eq : (box30343_7_gram33_left.bind (run row30343Orientation.signs 32 0x605260b1b6916591507161b0b69095206520b6a861a860a895b475b4a0b450b4a8949184b0849084a074b054709380739052605254719271507140717251b05170512130321021a9319792a6a296a9b495b475b481b4b174a174507470939052a9719571547192717251)) = box30343_7_gram34_run0 := by decide +kernel

private def box30343_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram34_run0.bind (run row30343Orientation.signs 21 0x605260b1b6916591507161b0b69095206520b6a861a860a895b475b4a0b450b4a8949184b0849084a074))).map Grid.toRows)
private def box30343_7_gram34_run32 : Option (Grid 12) := box30343_7_gram34_run32Rows.map Grid.ofRows
private theorem box30343_7_gram34_run32_eq : (box30343_7_gram34_run0.bind (run row30343Orientation.signs 21 0x605260b1b6916591507161b0b69095206520b6a861a860a895b475b4a0b450b4a8949184b0849084a074)) = box30343_7_gram34_run32 := by decide +kernel

private theorem box30343_7_gram34_run : box30343_7_gram33_left.bind (run row30343Orientation.signs 53 0x605260b1b6916591507161b0b69095206520b6a861a860a895b475b4a0b450b4a8949184b0849084a074b054709380739052605254719271507140717251b05170512130321021a9319792a6a296a9b495b475b481b4b174a174507470939052a9719571547192717251) = box30343_7_gram34_run32 :=
  run_from_eq row30343Orientation.signs 32 21 0x605260b1b6916591507161b0b69095206520b6a861a860a895b475b4a0b450b4a8949184b0849084a074b054709380739052605254719271507140717251b05170512130321021a9319792a6a296a9b495b475b481b4b174a174507470939052a9719571547192717251 box30343_7_gram34_run0_eq (box30343_7_gram34_run32_eq)

def box30343_7_gram34 : Tree 12 := .close 53 0x605260b1b6916591507161b0b69095206520b6a861a860a895b475b4a0b450b4a8949184b0849084a074b054709380739052605254719271507140717251b05170512130321021a9319792a6a296a9b495b475b481b4b174a174507470939052a9719571547192717251
private theorem box30343_7_gram34_checked : box30343_7_gram34.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box30343_7_gram34_run (by decide +kernel)

private def box30343_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram33_right.bind (run row30343Orientation.signs 32 0xa940a910a096a9b4a1b4a0b460b4b094b0849084b074a0748073905260527091ba71a9719271507140717251b05164b9b6a8a8b495b475b4b174a17450747093905297b1ba719571547192717251))).map Grid.toRows)
private def box30343_7_gram35_run0 : Option (Grid 12) := box30343_7_gram35_run0Rows.map Grid.ofRows
private theorem box30343_7_gram35_run0_eq : (box30343_7_gram33_right.bind (run row30343Orientation.signs 32 0xa940a910a096a9b4a1b4a0b460b4b094b0849084b074a0748073905260527091ba71a9719271507140717251b05164b9b6a8a8b495b475b4b174a17450747093905297b1ba719571547192717251)) = box30343_7_gram35_run0 := by decide +kernel

private def box30343_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram35_run0.bind (run row30343Orientation.signs 7 0xa940a910a096a9b4a1b4a0b460b4))).map Grid.toRows)
private def box30343_7_gram35_run32 : Option (Grid 12) := box30343_7_gram35_run32Rows.map Grid.ofRows
private theorem box30343_7_gram35_run32_eq : (box30343_7_gram35_run0.bind (run row30343Orientation.signs 7 0xa940a910a096a9b4a1b4a0b460b4)) = box30343_7_gram35_run32 := by decide +kernel

private theorem box30343_7_gram35_run : box30343_7_gram33_right.bind (run row30343Orientation.signs 39 0xa940a910a096a9b4a1b4a0b460b4b094b0849084b074a0748073905260527091ba71a9719271507140717251b05164b9b6a8a8b495b475b4b174a17450747093905297b1ba719571547192717251) = box30343_7_gram35_run32 :=
  run_from_eq row30343Orientation.signs 32 7 0xa940a910a096a9b4a1b4a0b460b4b094b0849084b074a0748073905260527091ba71a9719271507140717251b05164b9b6a8a8b495b475b4b174a17450747093905297b1ba719571547192717251 box30343_7_gram35_run0_eq (box30343_7_gram35_run32_eq)

def box30343_7_gram35 : Tree 12 := .close 39 0xa940a910a096a9b4a1b4a0b460b4b094b0849084b074a0748073905260527091ba71a9719271507140717251b05164b9b6a8a8b495b475b4b174a17450747093905297b1ba719571547192717251
private theorem box30343_7_gram35_checked : box30343_7_gram35.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box30343_7_gram35_run (by decide +kernel)

def box30343_7_gram33 : Tree 12 := .split 27 0x50744071704340712130321072a695b475b49184708354b12130321093b843b876a8b3973197b38797b487b4a1b481b48794ba74b174 1 7 (-4322973511829) box30343_7_gram34 box30343_7_gram35
private theorem box30343_7_gram33_checked : box30343_7_gram33.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box30343_7_gram33_run box30343_7_gram33_left_eq box30343_7_gram33_right_eq box30343_7_gram34_checked box30343_7_gram35_checked

def box30343_7_gram31 : Tree 12 := .split 8 0x547175b4908440818031213032103197 4 7 (-48442190923725) box30343_7_gram32 box30343_7_gram33
private theorem box30343_7_gram31_checked : box30343_7_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box30343_7_gram31_run box30343_7_gram31_left_eq box30343_7_gram31_right_eq box30343_7_gram32_checked box30343_7_gram33_checked

private def box30343_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram30_right.bind (run row30343Orientation.signs 32 0x10979184719370939062927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b4b04375b174b1a0b1b081ba715471b251b051a041803140312130321043b8b3973197b38797b487b475b4a1b481b48794ba74b174a17497b174b1))).map Grid.toRows)
private def box30343_7_gram36_run0 : Option (Grid 12) := box30343_7_gram36_run0Rows.map Grid.ofRows
private theorem box30343_7_gram36_run0_eq : (box30343_7_gram30_right.bind (run row30343Orientation.signs 32 0x10979184719370939062927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b4b04375b174b1a0b1b081ba715471b251b051a041803140312130321043b8b3973197b38797b487b475b4a1b481b48794ba74b174a17497b174b1)) = box30343_7_gram36_run0 := by decide +kernel

private def box30343_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram36_run0.bind (run row30343Orientation.signs 16 0x10979184719370939062927172512130321093b860a8b397b38772b5a8b497b4))).map Grid.toRows)
private def box30343_7_gram36_run32 : Option (Grid 12) := box30343_7_gram36_run32Rows.map Grid.ofRows
private theorem box30343_7_gram36_run32_eq : (box30343_7_gram36_run0.bind (run row30343Orientation.signs 16 0x10979184719370939062927172512130321093b860a8b397b38772b5a8b497b4)) = box30343_7_gram36_run32 := by decide +kernel

private theorem box30343_7_gram36_run : box30343_7_gram30_right.bind (run row30343Orientation.signs 48 0x10979184719370939062927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b4b04375b174b1a0b1b081ba715471b251b051a041803140312130321043b8b3973197b38797b487b475b4a1b481b48794ba74b174a17497b174b1) = box30343_7_gram36_run32 :=
  run_from_eq row30343Orientation.signs 32 16 0x10979184719370939062927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b4b04375b174b1a0b1b081ba715471b251b051a041803140312130321043b8b3973197b38797b487b475b4a1b481b48794ba74b174a17497b174b1 box30343_7_gram36_run0_eq (box30343_7_gram36_run32_eq)

def box30343_7_gram36 : Tree 12 := .close 48 0x10979184719370939062927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b4b04375b174b1a0b1b081ba715471b251b051a041803140312130321043b8b3973197b38797b487b475b4a1b481b48794ba74b174a17497b174b1
private theorem box30343_7_gram36_checked : box30343_7_gram36.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box30343_7_gram36_run (by decide +kernel)

def box30343_7_gram30 : Tree 12 := .split 16 0x918474b154b181b4b17474b1b17474b12130321081b9319761a4b174a17474b1 1 7 (10246837876917) box30343_7_gram31 box30343_7_gram36
private theorem box30343_7_gram30_checked : box30343_7_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box30343_7_gram30_run box30343_7_gram30_left_eq box30343_7_gram30_right_eq box30343_7_gram31_checked box30343_7_gram36_checked

def box30343_7_gram18 : Tree 12 := .split 0 0x0 1 7 (-18892784900574) box30343_7_gram19 box30343_7_gram30
theorem box30343_7_gram18_checked : box30343_7_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_7_gram18_run box30343_7_gram18_left_eq box30343_7_gram18_right_eq box30343_7_gram19_checked box30343_7_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
