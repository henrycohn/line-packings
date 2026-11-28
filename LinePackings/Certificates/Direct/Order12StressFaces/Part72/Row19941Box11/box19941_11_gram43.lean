module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram17_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box19941_11_gram43_run0 : Option (Grid 12) := box19941_11_gram43_run0Rows.map Grid.ofRows
private theorem box19941_11_gram43_run0_eq : (box19941_11_gram17_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_11_gram43_run0 := by decide +kernel

private theorem box19941_11_gram43_run : box19941_11_gram17_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_11_gram43_run0 :=
  box19941_11_gram43_run0_eq

private def box19941_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram43_run0 0 0 1 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram43_left : Option (Grid 12) := box19941_11_gram43_leftRows.map Grid.ofRows
private theorem box19941_11_gram43_left_eq : splitChild? row19941Orientation.signs box19941_11_gram43_run0 0 0 1 11 (42833702452090) false = box19941_11_gram43_left := by decide +kernel

private def box19941_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram43_run0 0 0 1 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram43_right : Option (Grid 12) := box19941_11_gram43_rightRows.map Grid.ofRows
private theorem box19941_11_gram43_right_eq : splitChild? row19941Orientation.signs box19941_11_gram43_run0 0 0 1 11 (42833702452090) true = box19941_11_gram43_right := by decide +kernel

private def box19941_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram43_left.bind (run row19941Orientation.signs 7 0x81b04371b031b652b05274b1b251))).map Grid.toRows)
private def box19941_11_gram44_run0 : Option (Grid 12) := box19941_11_gram44_run0Rows.map Grid.ofRows
private theorem box19941_11_gram44_run0_eq : (box19941_11_gram43_left.bind (run row19941Orientation.signs 7 0x81b04371b031b652b05274b1b251)) = box19941_11_gram44_run0 := by decide +kernel

private theorem box19941_11_gram44_run : box19941_11_gram43_left.bind (run row19941Orientation.signs 7 0x81b04371b031b652b05274b1b251) = box19941_11_gram44_run0 :=
  box19941_11_gram44_run0_eq

private def box19941_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram44_run0 0 0 4 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram44_left : Option (Grid 12) := box19941_11_gram44_leftRows.map Grid.ofRows
private theorem box19941_11_gram44_left_eq : splitChild? row19941Orientation.signs box19941_11_gram44_run0 0 0 4 11 (42833702452090) false = box19941_11_gram44_left := by decide +kernel

private def box19941_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram44_run0 0 0 4 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram44_right : Option (Grid 12) := box19941_11_gram44_rightRows.map Grid.ofRows
private theorem box19941_11_gram44_right_eq : splitChild? row19941Orientation.signs box19941_11_gram44_run0 0 0 4 11 (42833702452090) true = box19941_11_gram44_right := by decide +kernel

private def box19941_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram44_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_11_gram45_run0 : Option (Grid 12) := box19941_11_gram45_run0Rows.map Grid.ofRows
private theorem box19941_11_gram45_run0_eq : (box19941_11_gram44_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_11_gram45_run0 := by decide +kernel

private theorem box19941_11_gram45_run : box19941_11_gram44_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_11_gram45_run0 :=
  box19941_11_gram45_run0_eq

private def box19941_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram45_run0 0 0 3 11 (-124419100516101) false).map Grid.toRows)
private def box19941_11_gram45_left : Option (Grid 12) := box19941_11_gram45_leftRows.map Grid.ofRows
private theorem box19941_11_gram45_left_eq : splitChild? row19941Orientation.signs box19941_11_gram45_run0 0 0 3 11 (-124419100516101) false = box19941_11_gram45_left := by decide +kernel

private def box19941_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram45_run0 0 0 3 11 (-124419100516101) true).map Grid.toRows)
private def box19941_11_gram45_right : Option (Grid 12) := box19941_11_gram45_rightRows.map Grid.ofRows
private theorem box19941_11_gram45_right_eq : splitChild? row19941Orientation.signs box19941_11_gram45_run0 0 0 3 11 (-124419100516101) true = box19941_11_gram45_right := by decide +kernel

private def box19941_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram45_left.bind (run row19941Orientation.signs 32 0x90626052609450939253954390439062953260323240642093b842939083b9439543924393b84296b943924393b8b94393b8b94342b164b093b8425343b140b1b671b731b031))).map Grid.toRows)
private def box19941_11_gram46_run0 : Option (Grid 12) := box19941_11_gram46_run0Rows.map Grid.ofRows
private theorem box19941_11_gram46_run0_eq : (box19941_11_gram45_left.bind (run row19941Orientation.signs 32 0x90626052609450939253954390439062953260323240642093b842939083b9439543924393b84296b943924393b8b94393b8b94342b164b093b8425343b140b1b671b731b031)) = box19941_11_gram46_run0 := by decide +kernel

private def box19941_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram46_run0.bind (run row19941Orientation.signs 3 0x906260526094))).map Grid.toRows)
private def box19941_11_gram46_run32 : Option (Grid 12) := box19941_11_gram46_run32Rows.map Grid.ofRows
private theorem box19941_11_gram46_run32_eq : (box19941_11_gram46_run0.bind (run row19941Orientation.signs 3 0x906260526094)) = box19941_11_gram46_run32 := by decide +kernel

private theorem box19941_11_gram46_run : box19941_11_gram45_left.bind (run row19941Orientation.signs 35 0x90626052609450939253954390439062953260323240642093b842939083b9439543924393b84296b943924393b8b94393b8b94342b164b093b8425343b140b1b671b731b031) = box19941_11_gram46_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x90626052609450939253954390439062953260323240642093b842939083b9439543924393b84296b943924393b8b94393b8b94342b164b093b8425343b140b1b671b731b031 box19941_11_gram46_run0_eq (box19941_11_gram46_run32_eq)

def box19941_11_gram46 : Tree 12 := .close 35 0x90626052609450939253954390439062953260323240642093b842939083b9439543924393b84296b943924393b8b94393b8b94342b164b093b8425343b140b1b671b731b031
private theorem box19941_11_gram46_checked : box19941_11_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram46_run (by decide +kernel)

private def box19941_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram45_right.bind (run row19941Orientation.signs 11 0x6120b652b052605250b4b253b052b210b052b231b031))).map Grid.toRows)
private def box19941_11_gram47_run0 : Option (Grid 12) := box19941_11_gram47_run0Rows.map Grid.ofRows
private theorem box19941_11_gram47_run0_eq : (box19941_11_gram45_right.bind (run row19941Orientation.signs 11 0x6120b652b052605250b4b253b052b210b052b231b031)) = box19941_11_gram47_run0 := by decide +kernel

private theorem box19941_11_gram47_run : box19941_11_gram45_right.bind (run row19941Orientation.signs 11 0x6120b652b052605250b4b253b052b210b052b231b031) = box19941_11_gram47_run0 :=
  box19941_11_gram47_run0_eq

private def box19941_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram47_run0 0 0 1 11 (31178645585803) false).map Grid.toRows)
private def box19941_11_gram47_left : Option (Grid 12) := box19941_11_gram47_leftRows.map Grid.ofRows
private theorem box19941_11_gram47_left_eq : splitChild? row19941Orientation.signs box19941_11_gram47_run0 0 0 1 11 (31178645585803) false = box19941_11_gram47_left := by decide +kernel

private def box19941_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram47_run0 0 0 1 11 (31178645585803) true).map Grid.toRows)
private def box19941_11_gram47_right : Option (Grid 12) := box19941_11_gram47_rightRows.map Grid.ofRows
private theorem box19941_11_gram47_right_eq : splitChild? row19941Orientation.signs box19941_11_gram47_run0 0 0 1 11 (31178645585803) true = box19941_11_gram47_right := by decide +kernel

private def box19941_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram47_left.bind (run row19941Orientation.signs 32 0x6480846086406430632032106498869521539543865260526532603285b163b1325195415341543182318031502161b021b0321093b8918484b381b3b9436052653254b163b143b150b140b1b671b731b03121b0))).map Grid.toRows)
private def box19941_11_gram48_run0 : Option (Grid 12) := box19941_11_gram48_run0Rows.map Grid.ofRows
private theorem box19941_11_gram48_run0_eq : (box19941_11_gram47_left.bind (run row19941Orientation.signs 32 0x6480846086406430632032106498869521539543865260526532603285b163b1325195415341543182318031502161b021b0321093b8918484b381b3b9436052653254b163b143b150b140b1b671b731b03121b0)) = box19941_11_gram48_run0 := by decide +kernel

private def box19941_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram48_run0.bind (run row19941Orientation.signs 10 0x6480846086406430632032106498869521539543))).map Grid.toRows)
private def box19941_11_gram48_run32 : Option (Grid 12) := box19941_11_gram48_run32Rows.map Grid.ofRows
private theorem box19941_11_gram48_run32_eq : (box19941_11_gram48_run0.bind (run row19941Orientation.signs 10 0x6480846086406430632032106498869521539543)) = box19941_11_gram48_run32 := by decide +kernel

private theorem box19941_11_gram48_run : box19941_11_gram47_left.bind (run row19941Orientation.signs 42 0x6480846086406430632032106498869521539543865260526532603285b163b1325195415341543182318031502161b021b0321093b8918484b381b3b9436052653254b163b143b150b140b1b671b731b03121b0) = box19941_11_gram48_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x6480846086406430632032106498869521539543865260526532603285b163b1325195415341543182318031502161b021b0321093b8918484b381b3b9436052653254b163b143b150b140b1b671b731b03121b0 box19941_11_gram48_run0_eq (box19941_11_gram48_run32_eq)

def box19941_11_gram48 : Tree 12 := .close 42 0x6480846086406430632032106498869521539543865260526532603285b163b1325195415341543182318031502161b021b0321093b8918484b381b3b9436052653254b163b143b150b140b1b671b731b03121b0
private theorem box19941_11_gram48_checked : box19941_11_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram48_run (by decide +kernel)

private def box19941_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram47_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_11_gram49_run0 : Option (Grid 12) := box19941_11_gram49_run0Rows.map Grid.ofRows
private theorem box19941_11_gram49_run0_eq : (box19941_11_gram47_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_11_gram49_run0 := by decide +kernel

private theorem box19941_11_gram49_run : box19941_11_gram47_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_11_gram49_run0 :=
  box19941_11_gram49_run0_eq

def box19941_11_gram49 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_11_gram49_checked : box19941_11_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram49_run (by decide +kernel)

def box19941_11_gram47 : Tree 12 := .split 11 0x6120b652b052605250b4b253b052b210b052b231b031 1 11 (31178645585803) box19941_11_gram48 box19941_11_gram49
private theorem box19941_11_gram47_checked : box19941_11_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram47_run box19941_11_gram47_left_eq box19941_11_gram47_right_eq box19941_11_gram48_checked box19941_11_gram49_checked

def box19941_11_gram45 : Tree 12 := .split 1 0x54b1 3 11 (-124419100516101) box19941_11_gram46 box19941_11_gram47
private theorem box19941_11_gram45_checked : box19941_11_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram45_run box19941_11_gram45_left_eq box19941_11_gram45_right_eq box19941_11_gram46_checked box19941_11_gram47_checked

private def box19941_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram44_right.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_11_gram50_run0 : Option (Grid 12) := box19941_11_gram50_run0Rows.map Grid.ofRows
private theorem box19941_11_gram50_run0_eq : (box19941_11_gram44_right.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_11_gram50_run0 := by decide +kernel

private theorem box19941_11_gram50_run : box19941_11_gram44_right.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_11_gram50_run0 :=
  box19941_11_gram50_run0_eq

private def box19941_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram50_run0 0 0 3 11 (-124419100516101) false).map Grid.toRows)
private def box19941_11_gram50_left : Option (Grid 12) := box19941_11_gram50_leftRows.map Grid.ofRows
private theorem box19941_11_gram50_left_eq : splitChild? row19941Orientation.signs box19941_11_gram50_run0 0 0 3 11 (-124419100516101) false = box19941_11_gram50_left := by decide +kernel

private def box19941_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram50_run0 0 0 3 11 (-124419100516101) true).map Grid.toRows)
private def box19941_11_gram50_right : Option (Grid 12) := box19941_11_gram50_rightRows.map Grid.ofRows
private theorem box19941_11_gram50_right_eq : splitChild? row19941Orientation.signs box19941_11_gram50_run0 0 0 3 11 (-124419100516101) true = box19941_11_gram50_right := by decide +kernel

private theorem box19941_11_gram51_run : box19941_11_gram50_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram50_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram50_left

private def box19941_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram50_left 0 0 1 11 (31178645585803) false).map Grid.toRows)
private def box19941_11_gram51_left : Option (Grid 12) := box19941_11_gram51_leftRows.map Grid.ofRows
private theorem box19941_11_gram51_left_eq : splitChild? row19941Orientation.signs box19941_11_gram50_left 0 0 1 11 (31178645585803) false = box19941_11_gram51_left := by decide +kernel

private def box19941_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram50_left 0 0 1 11 (31178645585803) true).map Grid.toRows)
private def box19941_11_gram51_right : Option (Grid 12) := box19941_11_gram51_rightRows.map Grid.ofRows
private theorem box19941_11_gram51_right_eq : splitChild? row19941Orientation.signs box19941_11_gram50_left 0 0 1 11 (31178645585803) true = box19941_11_gram51_right := by decide +kernel

private def box19941_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram51_left.bind (run row19941Orientation.signs 32 0x43b88496867586946453653263b1b641324064988496867586944263645361526532649886756375869464536153653264988675637586946453653275ba637587b3653263756532b7a1637571b3653263b161b075bab6526052a5b185b142b1b7a1b67161b0b210a1b450b484b381b3b65254b143b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_11_gram52_run0 : Option (Grid 12) := box19941_11_gram52_run0Rows.map Grid.ofRows
private theorem box19941_11_gram52_run0_eq : (box19941_11_gram51_left.bind (run row19941Orientation.signs 32 0x43b88496867586946453653263b1b641324064988496867586944263645361526532649886756375869464536153653264988675637586946453653275ba637587b3653263756532b7a1637571b3653263b161b075bab6526052a5b185b142b1b7a1b67161b0b210a1b450b484b381b3b65254b143b140b1b671b251b731b031)) = box19941_11_gram52_run0 := by decide +kernel

private def box19941_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram52_run0.bind (run row19941Orientation.signs 32 0x43b88496867586946453653263b1b641324064988496867586944263645361526532649886756375869464536153653264988675637586946453653275ba6375))).map Grid.toRows)
private def box19941_11_gram52_run32 : Option (Grid 12) := box19941_11_gram52_run32Rows.map Grid.ofRows
private theorem box19941_11_gram52_run32_eq : (box19941_11_gram52_run0.bind (run row19941Orientation.signs 32 0x43b88496867586946453653263b1b641324064988496867586944263645361526532649886756375869464536153653264988675637586946453653275ba6375)) = box19941_11_gram52_run32 := by decide +kernel

private theorem box19941_11_gram52_run : box19941_11_gram51_left.bind (run row19941Orientation.signs 64 0x43b88496867586946453653263b1b641324064988496867586944263645361526532649886756375869464536153653264988675637586946453653275ba637587b3653263756532b7a1637571b3653263b161b075bab6526052a5b185b142b1b7a1b67161b0b210a1b450b484b381b3b65254b143b140b1b671b251b731b031) = box19941_11_gram52_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x43b88496867586946453653263b1b641324064988496867586944263645361526532649886756375869464536153653264988675637586946453653275ba637587b3653263756532b7a1637571b3653263b161b075bab6526052a5b185b142b1b7a1b67161b0b210a1b450b484b381b3b65254b143b140b1b671b251b731b031 box19941_11_gram52_run0_eq (box19941_11_gram52_run32_eq)

def box19941_11_gram52 : Tree 12 := .close 64 0x43b88496867586946453653263b1b641324064988496867586944263645361526532649886756375869464536153653264988675637586946453653275ba637587b3653263756532b7a1637571b3653263b161b075bab6526052a5b185b142b1b7a1b67161b0b210a1b450b484b381b3b65254b143b140b1b671b251b731b031
private theorem box19941_11_gram52_checked : box19941_11_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram52_run (by decide +kernel)

private def box19941_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram51_right.bind (run row19941Orientation.signs 32 0xb0868694645360436052653263b1b67186b084b061b0b640643063205310b6526052653250b1b671635143515341803161b050b481b354b143b140b1b671b051b731b031b210))).map Grid.toRows)
private def box19941_11_gram53_run0 : Option (Grid 12) := box19941_11_gram53_run0Rows.map Grid.ofRows
private theorem box19941_11_gram53_run0_eq : (box19941_11_gram51_right.bind (run row19941Orientation.signs 32 0xb0868694645360436052653263b1b67186b084b061b0b640643063205310b6526052653250b1b671635143515341803161b050b481b354b143b140b1b671b051b731b031b210)) = box19941_11_gram53_run0 := by decide +kernel

private def box19941_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram53_run0.bind (run row19941Orientation.signs 3 0xb08686946453))).map Grid.toRows)
private def box19941_11_gram53_run32 : Option (Grid 12) := box19941_11_gram53_run32Rows.map Grid.ofRows
private theorem box19941_11_gram53_run32_eq : (box19941_11_gram53_run0.bind (run row19941Orientation.signs 3 0xb08686946453)) = box19941_11_gram53_run32 := by decide +kernel

private theorem box19941_11_gram53_run : box19941_11_gram51_right.bind (run row19941Orientation.signs 35 0xb0868694645360436052653263b1b67186b084b061b0b640643063205310b6526052653250b1b671635143515341803161b050b481b354b143b140b1b671b051b731b031b210) = box19941_11_gram53_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb0868694645360436052653263b1b67186b084b061b0b640643063205310b6526052653250b1b671635143515341803161b050b481b354b143b140b1b671b051b731b031b210 box19941_11_gram53_run0_eq (box19941_11_gram53_run32_eq)

def box19941_11_gram53 : Tree 12 := .close 35 0xb0868694645360436052653263b1b67186b084b061b0b640643063205310b6526052653250b1b671635143515341803161b050b481b354b143b140b1b671b051b731b031b210
private theorem box19941_11_gram53_checked : box19941_11_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram53_run (by decide +kernel)

def box19941_11_gram51 : Tree 12 := .split 0 0x0 1 11 (31178645585803) box19941_11_gram52 box19941_11_gram53
private theorem box19941_11_gram51_checked : box19941_11_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram51_run box19941_11_gram51_left_eq box19941_11_gram51_right_eq box19941_11_gram52_checked box19941_11_gram53_checked

private def box19941_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram50_right.bind (run row19941Orientation.signs 6 0xb052b253b210b052b231b031))).map Grid.toRows)
private def box19941_11_gram54_run0 : Option (Grid 12) := box19941_11_gram54_run0Rows.map Grid.ofRows
private theorem box19941_11_gram54_run0_eq : (box19941_11_gram50_right.bind (run row19941Orientation.signs 6 0xb052b253b210b052b231b031)) = box19941_11_gram54_run0 := by decide +kernel

private theorem box19941_11_gram54_run : box19941_11_gram50_right.bind (run row19941Orientation.signs 6 0xb052b253b210b052b231b031) = box19941_11_gram54_run0 :=
  box19941_11_gram54_run0_eq

private def box19941_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram54_run0 0 0 1 11 (31178645585803) false).map Grid.toRows)
private def box19941_11_gram54_left : Option (Grid 12) := box19941_11_gram54_leftRows.map Grid.ofRows
private theorem box19941_11_gram54_left_eq : splitChild? row19941Orientation.signs box19941_11_gram54_run0 0 0 1 11 (31178645585803) false = box19941_11_gram54_left := by decide +kernel

private def box19941_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram54_run0 0 0 1 11 (31178645585803) true).map Grid.toRows)
private def box19941_11_gram54_right : Option (Grid 12) := box19941_11_gram54_rightRows.map Grid.ofRows
private theorem box19941_11_gram54_right_eq : splitChild? row19941Orientation.signs box19941_11_gram54_run0 0 0 1 11 (31178645585803) true = box19941_11_gram54_right := by decide +kernel

private def box19941_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram54_left.bind (run row19941Orientation.signs 32 0x4098908686956085869485b3908395435362906286526052653260328231532121b064306320321093b8b2532153b943924360526532603285b132519541543180315321502142b021b063203210938484b381b342539143605254b143b150b140b1b03121b0))).map Grid.toRows)
private def box19941_11_gram55_run0 : Option (Grid 12) := box19941_11_gram55_run0Rows.map Grid.ofRows
private theorem box19941_11_gram55_run0_eq : (box19941_11_gram54_left.bind (run row19941Orientation.signs 32 0x4098908686956085869485b3908395435362906286526052653260328231532121b064306320321093b8b2532153b943924360526532603285b132519541543180315321502142b021b063203210938484b381b342539143605254b143b150b140b1b03121b0)) = box19941_11_gram55_run0 := by decide +kernel

private def box19941_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram55_run0.bind (run row19941Orientation.signs 19 0x4098908686956085869485b3908395435362906286526052653260328231532121b064306320))).map Grid.toRows)
private def box19941_11_gram55_run32 : Option (Grid 12) := box19941_11_gram55_run32Rows.map Grid.ofRows
private theorem box19941_11_gram55_run32_eq : (box19941_11_gram55_run0.bind (run row19941Orientation.signs 19 0x4098908686956085869485b3908395435362906286526052653260328231532121b064306320)) = box19941_11_gram55_run32 := by decide +kernel

private theorem box19941_11_gram55_run : box19941_11_gram54_left.bind (run row19941Orientation.signs 51 0x4098908686956085869485b3908395435362906286526052653260328231532121b064306320321093b8b2532153b943924360526532603285b132519541543180315321502142b021b063203210938484b381b342539143605254b143b150b140b1b03121b0) = box19941_11_gram55_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x4098908686956085869485b3908395435362906286526052653260328231532121b064306320321093b8b2532153b943924360526532603285b132519541543180315321502142b021b063203210938484b381b342539143605254b143b150b140b1b03121b0 box19941_11_gram55_run0_eq (box19941_11_gram55_run32_eq)

def box19941_11_gram55 : Tree 12 := .close 51 0x4098908686956085869485b3908395435362906286526052653260328231532121b064306320321093b8b2532153b943924360526532603285b132519541543180315321502142b021b063203210938484b381b342539143605254b143b150b140b1b03121b0
private theorem box19941_11_gram55_checked : box19941_11_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram55_run (by decide +kernel)

private def box19941_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram54_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_11_gram56_run0 : Option (Grid 12) := box19941_11_gram56_run0Rows.map Grid.ofRows
private theorem box19941_11_gram56_run0_eq : (box19941_11_gram54_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_11_gram56_run0 := by decide +kernel

private theorem box19941_11_gram56_run : box19941_11_gram54_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_11_gram56_run0 :=
  box19941_11_gram56_run0_eq

def box19941_11_gram56 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_11_gram56_checked : box19941_11_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram56_run (by decide +kernel)

def box19941_11_gram54 : Tree 12 := .split 6 0xb052b253b210b052b231b031 1 11 (31178645585803) box19941_11_gram55 box19941_11_gram56
private theorem box19941_11_gram54_checked : box19941_11_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram54_run box19941_11_gram54_left_eq box19941_11_gram54_right_eq box19941_11_gram55_checked box19941_11_gram56_checked

def box19941_11_gram50 : Tree 12 := .split 2 0x437174b1 3 11 (-124419100516101) box19941_11_gram51 box19941_11_gram54
private theorem box19941_11_gram50_checked : box19941_11_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram50_run box19941_11_gram50_left_eq box19941_11_gram50_right_eq box19941_11_gram51_checked box19941_11_gram54_checked

def box19941_11_gram44 : Tree 12 := .split 7 0x81b04371b031b652b05274b1b251 4 11 (42833702452090) box19941_11_gram45 box19941_11_gram50
private theorem box19941_11_gram44_checked : box19941_11_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram44_run box19941_11_gram44_left_eq box19941_11_gram44_right_eq box19941_11_gram45_checked box19941_11_gram50_checked

private def box19941_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram43_right.bind (run row19941Orientation.signs 5 0xb652b671b251b051b731))).map Grid.toRows)
private def box19941_11_gram57_run0 : Option (Grid 12) := box19941_11_gram57_run0Rows.map Grid.ofRows
private theorem box19941_11_gram57_run0_eq : (box19941_11_gram43_right.bind (run row19941Orientation.signs 5 0xb652b671b251b051b731)) = box19941_11_gram57_run0 := by decide +kernel

private theorem box19941_11_gram57_run : box19941_11_gram43_right.bind (run row19941Orientation.signs 5 0xb652b671b251b051b731) = box19941_11_gram57_run0 :=
  box19941_11_gram57_run0_eq

private def box19941_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram57_run0 0 0 4 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram57_left : Option (Grid 12) := box19941_11_gram57_leftRows.map Grid.ofRows
private theorem box19941_11_gram57_left_eq : splitChild? row19941Orientation.signs box19941_11_gram57_run0 0 0 4 11 (42833702452090) false = box19941_11_gram57_left := by decide +kernel

private def box19941_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram57_run0 0 0 4 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram57_right : Option (Grid 12) := box19941_11_gram57_rightRows.map Grid.ofRows
private theorem box19941_11_gram57_right_eq : splitChild? row19941Orientation.signs box19941_11_gram57_run0 0 0 4 11 (42833702452090) true = box19941_11_gram57_right := by decide +kernel

private def box19941_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram57_left.bind (run row19941Orientation.signs 2 0x435154b1))).map Grid.toRows)
private def box19941_11_gram58_run0 : Option (Grid 12) := box19941_11_gram58_run0Rows.map Grid.ofRows
private theorem box19941_11_gram58_run0_eq : (box19941_11_gram57_left.bind (run row19941Orientation.signs 2 0x435154b1)) = box19941_11_gram58_run0 := by decide +kernel

private theorem box19941_11_gram58_run : box19941_11_gram57_left.bind (run row19941Orientation.signs 2 0x435154b1) = box19941_11_gram58_run0 :=
  box19941_11_gram58_run0_eq

private def box19941_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram58_run0 0 0 3 11 (-124419100516101) false).map Grid.toRows)
private def box19941_11_gram58_left : Option (Grid 12) := box19941_11_gram58_leftRows.map Grid.ofRows
private theorem box19941_11_gram58_left_eq : splitChild? row19941Orientation.signs box19941_11_gram58_run0 0 0 3 11 (-124419100516101) false = box19941_11_gram58_left := by decide +kernel

private def box19941_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram58_run0 0 0 3 11 (-124419100516101) true).map Grid.toRows)
private def box19941_11_gram58_right : Option (Grid 12) := box19941_11_gram58_rightRows.map Grid.ofRows
private theorem box19941_11_gram58_right_eq : splitChild? row19941Orientation.signs box19941_11_gram58_run0 0 0 3 11 (-124419100516101) true = box19941_11_gram58_right := by decide +kernel

private def box19941_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram58_left.bind (run row19941Orientation.signs 5 0xb073708193b887b381b3))).map Grid.toRows)
private def box19941_11_gram59_run0 : Option (Grid 12) := box19941_11_gram59_run0Rows.map Grid.ofRows
private theorem box19941_11_gram59_run0_eq : (box19941_11_gram58_left.bind (run row19941Orientation.signs 5 0xb073708193b887b381b3)) = box19941_11_gram59_run0 := by decide +kernel

private theorem box19941_11_gram59_run : box19941_11_gram58_left.bind (run row19941Orientation.signs 5 0xb073708193b887b381b3) = box19941_11_gram59_run0 :=
  box19941_11_gram59_run0_eq

private def box19941_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram59_run0 0 0 1 11 (54488759318377) false).map Grid.toRows)
private def box19941_11_gram59_left : Option (Grid 12) := box19941_11_gram59_leftRows.map Grid.ofRows
private theorem box19941_11_gram59_left_eq : splitChild? row19941Orientation.signs box19941_11_gram59_run0 0 0 1 11 (54488759318377) false = box19941_11_gram59_left := by decide +kernel

private def box19941_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram59_run0 0 0 1 11 (54488759318377) true).map Grid.toRows)
private def box19941_11_gram59_right : Option (Grid 12) := box19941_11_gram59_rightRows.map Grid.ofRows
private theorem box19941_11_gram59_right_eq : splitChild? row19941Orientation.signs box19941_11_gram59_run0 0 0 1 11 (54488759318377) true = box19941_11_gram59_right := by decide +kernel

private def box19941_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram59_left.bind (run row19941Orientation.signs 21 0xb680b6408694b65260526532b671635184b064b061b0b210b652605250b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_11_gram60_run0 : Option (Grid 12) := box19941_11_gram60_run0Rows.map Grid.ofRows
private theorem box19941_11_gram60_run0_eq : (box19941_11_gram59_left.bind (run row19941Orientation.signs 21 0xb680b6408694b65260526532b671635184b064b061b0b210b652605250b140b1b671b251b051b731b031)) = box19941_11_gram60_run0 := by decide +kernel

private theorem box19941_11_gram60_run : box19941_11_gram59_left.bind (run row19941Orientation.signs 21 0xb680b6408694b65260526532b671635184b064b061b0b210b652605250b140b1b671b251b051b731b031) = box19941_11_gram60_run0 :=
  box19941_11_gram60_run0_eq

def box19941_11_gram60 : Tree 12 := .close 21 0xb680b6408694b65260526532b671635184b064b061b0b210b652605250b140b1b671b251b051b731b031
private theorem box19941_11_gram60_checked : box19941_11_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram60_run (by decide +kernel)

private def box19941_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram59_right.bind (run row19941Orientation.signs 32 0x90649062605265b192b164b061b0b980b960b640b26560b4908490626052653263519041923164b061b0b68060b486949184215384b064b081b0531080b36052653250b140b1b671b031632081b3b073b652605270b150b1b251b051b731))).map Grid.toRows)
private def box19941_11_gram61_run0 : Option (Grid 12) := box19941_11_gram61_run0Rows.map Grid.ofRows
private theorem box19941_11_gram61_run0_eq : (box19941_11_gram59_right.bind (run row19941Orientation.signs 32 0x90649062605265b192b164b061b0b980b960b640b26560b4908490626052653263519041923164b061b0b68060b486949184215384b064b081b0531080b36052653250b140b1b671b031632081b3b073b652605270b150b1b251b051b731)) = box19941_11_gram61_run0 := by decide +kernel

private def box19941_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram61_run0.bind (run row19941Orientation.signs 15 0x90649062605265b192b164b061b0b980b960b640b26560b4908490626052))).map Grid.toRows)
private def box19941_11_gram61_run32 : Option (Grid 12) := box19941_11_gram61_run32Rows.map Grid.ofRows
private theorem box19941_11_gram61_run32_eq : (box19941_11_gram61_run0.bind (run row19941Orientation.signs 15 0x90649062605265b192b164b061b0b980b960b640b26560b4908490626052)) = box19941_11_gram61_run32 := by decide +kernel

private theorem box19941_11_gram61_run : box19941_11_gram59_right.bind (run row19941Orientation.signs 47 0x90649062605265b192b164b061b0b980b960b640b26560b4908490626052653263519041923164b061b0b68060b486949184215384b064b081b0531080b36052653250b140b1b671b031632081b3b073b652605270b150b1b251b051b731) = box19941_11_gram61_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x90649062605265b192b164b061b0b980b960b640b26560b4908490626052653263519041923164b061b0b68060b486949184215384b064b081b0531080b36052653250b140b1b671b031632081b3b073b652605270b150b1b251b051b731 box19941_11_gram61_run0_eq (box19941_11_gram61_run32_eq)

def box19941_11_gram61 : Tree 12 := .close 47 0x90649062605265b192b164b061b0b980b960b640b26560b4908490626052653263519041923164b061b0b68060b486949184215384b064b081b0531080b36052653250b140b1b671b031632081b3b073b652605270b150b1b251b051b731
private theorem box19941_11_gram61_checked : box19941_11_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram61_run (by decide +kernel)

def box19941_11_gram59 : Tree 12 := .split 5 0xb073708193b887b381b3 1 11 (54488759318377) box19941_11_gram60 box19941_11_gram61
private theorem box19941_11_gram59_checked : box19941_11_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram59_run box19941_11_gram59_left_eq box19941_11_gram59_right_eq box19941_11_gram60_checked box19941_11_gram61_checked

private def box19941_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram58_right.bind (run row19941Orientation.signs 23 0x86b0b680b6408694b05454b3b6526052653243b184b064b0632053104310b210605250b140b1b031b073708387b3))).map Grid.toRows)
private def box19941_11_gram62_run0 : Option (Grid 12) := box19941_11_gram62_run0Rows.map Grid.ofRows
private theorem box19941_11_gram62_run0_eq : (box19941_11_gram58_right.bind (run row19941Orientation.signs 23 0x86b0b680b6408694b05454b3b6526052653243b184b064b0632053104310b210605250b140b1b031b073708387b3)) = box19941_11_gram62_run0 := by decide +kernel

private theorem box19941_11_gram62_run : box19941_11_gram58_right.bind (run row19941Orientation.signs 23 0x86b0b680b6408694b05454b3b6526052653243b184b064b0632053104310b210605250b140b1b031b073708387b3) = box19941_11_gram62_run0 :=
  box19941_11_gram62_run0_eq

def box19941_11_gram62 : Tree 12 := .close 23 0x86b0b680b6408694b05454b3b6526052653243b184b064b0632053104310b210605250b140b1b031b073708387b3
private theorem box19941_11_gram62_checked : box19941_11_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram62_run (by decide +kernel)

def box19941_11_gram58 : Tree 12 := .split 2 0x435154b1 3 11 (-124419100516101) box19941_11_gram59 box19941_11_gram62
private theorem box19941_11_gram58_checked : box19941_11_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram58_run box19941_11_gram58_left_eq box19941_11_gram58_right_eq box19941_11_gram59_checked box19941_11_gram62_checked

private def box19941_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram57_right.bind (run row19941Orientation.signs 2 0xa1b454b1))).map Grid.toRows)
private def box19941_11_gram63_run0 : Option (Grid 12) := box19941_11_gram63_run0Rows.map Grid.ofRows
private theorem box19941_11_gram63_run0_eq : (box19941_11_gram57_right.bind (run row19941Orientation.signs 2 0xa1b454b1)) = box19941_11_gram63_run0 := by decide +kernel

private theorem box19941_11_gram63_run : box19941_11_gram57_right.bind (run row19941Orientation.signs 2 0xa1b454b1) = box19941_11_gram63_run0 :=
  box19941_11_gram63_run0_eq

private def box19941_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram63_run0 0 0 3 11 (-124419100516101) false).map Grid.toRows)
private def box19941_11_gram63_left : Option (Grid 12) := box19941_11_gram63_leftRows.map Grid.ofRows
private theorem box19941_11_gram63_left_eq : splitChild? row19941Orientation.signs box19941_11_gram63_run0 0 0 3 11 (-124419100516101) false = box19941_11_gram63_left := by decide +kernel

private def box19941_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram63_run0 0 0 3 11 (-124419100516101) true).map Grid.toRows)
private def box19941_11_gram63_right : Option (Grid 12) := box19941_11_gram63_rightRows.map Grid.ofRows
private theorem box19941_11_gram63_right_eq : splitChild? row19941Orientation.signs box19941_11_gram63_run0 0 0 3 11 (-124419100516101) true = box19941_11_gram63_right := by decide +kernel

private def box19941_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram63_left.bind (run row19941Orientation.signs 10 0xb07370b1b07370b1b073708171ba87b381b3b731))).map Grid.toRows)
private def box19941_11_gram64_run0 : Option (Grid 12) := box19941_11_gram64_run0Rows.map Grid.ofRows
private theorem box19941_11_gram64_run0_eq : (box19941_11_gram63_left.bind (run row19941Orientation.signs 10 0xb07370b1b07370b1b073708171ba87b381b3b731)) = box19941_11_gram64_run0 := by decide +kernel

private theorem box19941_11_gram64_run : box19941_11_gram63_left.bind (run row19941Orientation.signs 10 0xb07370b1b07370b1b073708171ba87b381b3b731) = box19941_11_gram64_run0 :=
  box19941_11_gram64_run0_eq

private def box19941_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram64_run0 0 0 1 11 (54488759318377) false).map Grid.toRows)
private def box19941_11_gram64_left : Option (Grid 12) := box19941_11_gram64_leftRows.map Grid.ofRows
private theorem box19941_11_gram64_left_eq : splitChild? row19941Orientation.signs box19941_11_gram64_run0 0 0 1 11 (54488759318377) false = box19941_11_gram64_left := by decide +kernel

private def box19941_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram64_run0 0 0 1 11 (54488759318377) true).map Grid.toRows)
private def box19941_11_gram64_right : Option (Grid 12) := box19941_11_gram64_rightRows.map Grid.ofRows
private theorem box19941_11_gram64_right_eq : splitChild? row19941Orientation.signs box19941_11_gram64_run0 0 0 1 11 (54488759318377) true = box19941_11_gram64_right := by decide +kernel

private def box19941_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram64_left.bind (run row19941Orientation.signs 22 0xb680b6408694b65260526532b671635184b064b061b0b730b210b652605270b150b140b1b671b251b051b031))).map Grid.toRows)
private def box19941_11_gram65_run0 : Option (Grid 12) := box19941_11_gram65_run0Rows.map Grid.ofRows
private theorem box19941_11_gram65_run0_eq : (box19941_11_gram64_left.bind (run row19941Orientation.signs 22 0xb680b6408694b65260526532b671635184b064b061b0b730b210b652605270b150b140b1b671b251b051b031)) = box19941_11_gram65_run0 := by decide +kernel

private theorem box19941_11_gram65_run : box19941_11_gram64_left.bind (run row19941Orientation.signs 22 0xb680b6408694b65260526532b671635184b064b061b0b730b210b652605270b150b140b1b671b251b051b031) = box19941_11_gram65_run0 :=
  box19941_11_gram65_run0_eq

def box19941_11_gram65 : Tree 12 := .close 22 0xb680b6408694b65260526532b671635184b064b061b0b730b210b652605270b150b140b1b671b251b051b031
private theorem box19941_11_gram65_checked : box19941_11_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram65_run (by decide +kernel)

private def box19941_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram64_right.bind (run row19941Orientation.signs 32 0x9064906264b160b1b6a19271976161b0b68061b4869490849764a6b1904164b061b0b6808694918460526532b67184b064b081b0632074ba71ba80b3b652605274b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_11_gram66_run0 : Option (Grid 12) := box19941_11_gram66_run0Rows.map Grid.ofRows
private theorem box19941_11_gram66_run0_eq : (box19941_11_gram64_right.bind (run row19941Orientation.signs 32 0x9064906264b160b1b6a19271976161b0b68061b4869490849764a6b1904164b061b0b6808694918460526532b67184b064b081b0632074ba71ba80b3b652605274b150b140b1b671b251b051b731b031)) = box19941_11_gram66_run0 := by decide +kernel

private def box19941_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram66_run0.bind (run row19941Orientation.signs 8 0x9064906264b160b1b6a19271976161b0))).map Grid.toRows)
private def box19941_11_gram66_run32 : Option (Grid 12) := box19941_11_gram66_run32Rows.map Grid.ofRows
private theorem box19941_11_gram66_run32_eq : (box19941_11_gram66_run0.bind (run row19941Orientation.signs 8 0x9064906264b160b1b6a19271976161b0)) = box19941_11_gram66_run32 := by decide +kernel

private theorem box19941_11_gram66_run : box19941_11_gram64_right.bind (run row19941Orientation.signs 40 0x9064906264b160b1b6a19271976161b0b68061b4869490849764a6b1904164b061b0b6808694918460526532b67184b064b081b0632074ba71ba80b3b652605274b150b140b1b671b251b051b731b031) = box19941_11_gram66_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x9064906264b160b1b6a19271976161b0b68061b4869490849764a6b1904164b061b0b6808694918460526532b67184b064b081b0632074ba71ba80b3b652605274b150b140b1b671b251b051b731b031 box19941_11_gram66_run0_eq (box19941_11_gram66_run32_eq)

def box19941_11_gram66 : Tree 12 := .close 40 0x9064906264b160b1b6a19271976161b0b68061b4869490849764a6b1904164b061b0b6808694918460526532b67184b064b081b0632074ba71ba80b3b652605274b150b140b1b671b251b051b731b031
private theorem box19941_11_gram66_checked : box19941_11_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram66_run (by decide +kernel)

def box19941_11_gram64 : Tree 12 := .split 10 0xb07370b1b07370b1b073708171ba87b381b3b731 1 11 (54488759318377) box19941_11_gram65 box19941_11_gram66
private theorem box19941_11_gram64_checked : box19941_11_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram64_run box19941_11_gram64_left_eq box19941_11_gram64_right_eq box19941_11_gram65_checked box19941_11_gram66_checked

private def box19941_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram63_right.bind (run row19941Orientation.signs 13 0xb031b130b05454b343b143b0531050b140b1b031b073708387b3))).map Grid.toRows)
private def box19941_11_gram67_run0 : Option (Grid 12) := box19941_11_gram67_run0Rows.map Grid.ofRows
private theorem box19941_11_gram67_run0_eq : (box19941_11_gram63_right.bind (run row19941Orientation.signs 13 0xb031b130b05454b343b143b0531050b140b1b031b073708387b3)) = box19941_11_gram67_run0 := by decide +kernel

private theorem box19941_11_gram67_run : box19941_11_gram63_right.bind (run row19941Orientation.signs 13 0xb031b130b05454b343b143b0531050b140b1b031b073708387b3) = box19941_11_gram67_run0 :=
  box19941_11_gram67_run0_eq

def box19941_11_gram67 : Tree 12 := .close 13 0xb031b130b05454b343b143b0531050b140b1b031b073708387b3
private theorem box19941_11_gram67_checked : box19941_11_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram67_run (by decide +kernel)

def box19941_11_gram63 : Tree 12 := .split 2 0xa1b454b1 3 11 (-124419100516101) box19941_11_gram64 box19941_11_gram67
private theorem box19941_11_gram63_checked : box19941_11_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram63_run box19941_11_gram63_left_eq box19941_11_gram63_right_eq box19941_11_gram64_checked box19941_11_gram67_checked

def box19941_11_gram57 : Tree 12 := .split 5 0xb652b671b251b051b731 4 11 (42833702452090) box19941_11_gram58 box19941_11_gram63
private theorem box19941_11_gram57_checked : box19941_11_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram57_run box19941_11_gram57_left_eq box19941_11_gram57_right_eq box19941_11_gram58_checked box19941_11_gram63_checked

def box19941_11_gram43 : Tree 12 := .split 2 0x817387b3 1 11 (42833702452090) box19941_11_gram44 box19941_11_gram57
theorem box19941_11_gram43_checked : box19941_11_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram43_run box19941_11_gram43_left_eq box19941_11_gram43_right_eq box19941_11_gram44_checked box19941_11_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
