module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.Bounds

/-! # Gram checks for row 30312 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram9_right.bind (run row30312Orientation.signs 2 0x65716175))).map Grid.toRows)
private def box30312_13_gram35_run0 : Option (Grid 12) := box30312_13_gram35_run0Rows.map Grid.ofRows
private theorem box30312_13_gram35_run0_eq : (box30312_13_gram9_right.bind (run row30312Orientation.signs 2 0x65716175)) = box30312_13_gram35_run0 := by decide +kernel

private theorem box30312_13_gram35_run : box30312_13_gram9_right.bind (run row30312Orientation.signs 2 0x65716175) = box30312_13_gram35_run0 :=
  box30312_13_gram35_run0_eq

private def box30312_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram35_run0 0 0 5 11 (-70811856537166) false).map Grid.toRows)
private def box30312_13_gram35_left : Option (Grid 12) := box30312_13_gram35_leftRows.map Grid.ofRows
private theorem box30312_13_gram35_left_eq : splitChild? row30312Orientation.signs box30312_13_gram35_run0 0 0 5 11 (-70811856537166) false = box30312_13_gram35_left := by decide +kernel

private def box30312_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram35_run0 0 0 5 11 (-70811856537166) true).map Grid.toRows)
private def box30312_13_gram35_right : Option (Grid 12) := box30312_13_gram35_rightRows.map Grid.ofRows
private theorem box30312_13_gram35_right_eq : splitChild? row30312Orientation.signs box30312_13_gram35_run0 0 0 5 11 (-70811856537166) true = box30312_13_gram35_right := by decide +kernel

private def box30312_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram35_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_13_gram36_run0 : Option (Grid 12) := box30312_13_gram36_run0Rows.map Grid.ofRows
private theorem box30312_13_gram36_run0_eq : (box30312_13_gram35_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_13_gram36_run0 := by decide +kernel

private theorem box30312_13_gram36_run : box30312_13_gram35_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_13_gram36_run0 :=
  box30312_13_gram36_run0_eq

private def box30312_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram36_run0 0 0 5 6 (109087490570732) false).map Grid.toRows)
private def box30312_13_gram36_left : Option (Grid 12) := box30312_13_gram36_leftRows.map Grid.ofRows
private theorem box30312_13_gram36_left_eq : splitChild? row30312Orientation.signs box30312_13_gram36_run0 0 0 5 6 (109087490570732) false = box30312_13_gram36_left := by decide +kernel

private def box30312_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram36_run0 0 0 5 6 (109087490570732) true).map Grid.toRows)
private def box30312_13_gram36_right : Option (Grid 12) := box30312_13_gram36_rightRows.map Grid.ofRows
private theorem box30312_13_gram36_right_eq : splitChild? row30312Orientation.signs box30312_13_gram36_run0 0 0 5 6 (109087490570732) true = box30312_13_gram36_right := by decide +kernel

private def box30312_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram36_left.bind (run row30312Orientation.signs 5 0x64a9a265b16571656152))).map Grid.toRows)
private def box30312_13_gram37_run0 : Option (Grid 12) := box30312_13_gram37_run0Rows.map Grid.ofRows
private theorem box30312_13_gram37_run0_eq : (box30312_13_gram36_left.bind (run row30312Orientation.signs 5 0x64a9a265b16571656152)) = box30312_13_gram37_run0 := by decide +kernel

private theorem box30312_13_gram37_run : box30312_13_gram36_left.bind (run row30312Orientation.signs 5 0x64a9a265b16571656152) = box30312_13_gram37_run0 :=
  box30312_13_gram37_run0_eq

private def box30312_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram37_run0 0 0 1 6 (18983612085708) false).map Grid.toRows)
private def box30312_13_gram37_left : Option (Grid 12) := box30312_13_gram37_leftRows.map Grid.ofRows
private theorem box30312_13_gram37_left_eq : splitChild? row30312Orientation.signs box30312_13_gram37_run0 0 0 1 6 (18983612085708) false = box30312_13_gram37_left := by decide +kernel

private def box30312_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram37_run0 0 0 1 6 (18983612085708) true).map Grid.toRows)
private def box30312_13_gram37_right : Option (Grid 12) := box30312_13_gram37_rightRows.map Grid.ofRows
private theorem box30312_13_gram37_right_eq : splitChild? row30312Orientation.signs box30312_13_gram37_run0 0 0 1 6 (18983612085708) true = box30312_13_gram37_right := by decide +kernel

private def box30312_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram37_left.bind (run row30312Orientation.signs 28 0x31203210317691756372657132703120321093b7317672a57165216570626052a7615061425160725491657172a59175b1657165a7617651))).map Grid.toRows)
private def box30312_13_gram38_run0 : Option (Grid 12) := box30312_13_gram38_run0Rows.map Grid.ofRows
private theorem box30312_13_gram38_run0_eq : (box30312_13_gram37_left.bind (run row30312Orientation.signs 28 0x31203210317691756372657132703120321093b7317672a57165216570626052a7615061425160725491657172a59175b1657165a7617651)) = box30312_13_gram38_run0 := by decide +kernel

private theorem box30312_13_gram38_run : box30312_13_gram37_left.bind (run row30312Orientation.signs 28 0x31203210317691756372657132703120321093b7317672a57165216570626052a7615061425160725491657172a59175b1657165a7617651) = box30312_13_gram38_run0 :=
  box30312_13_gram38_run0_eq

private def box30312_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram38_run0 0 0 5 11 (-91361957287342) false).map Grid.toRows)
private def box30312_13_gram38_left : Option (Grid 12) := box30312_13_gram38_leftRows.map Grid.ofRows
private theorem box30312_13_gram38_left_eq : splitChild? row30312Orientation.signs box30312_13_gram38_run0 0 0 5 11 (-91361957287342) false = box30312_13_gram38_left := by decide +kernel

private def box30312_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram38_run0 0 0 5 11 (-91361957287342) true).map Grid.toRows)
private def box30312_13_gram38_right : Option (Grid 12) := box30312_13_gram38_rightRows.map Grid.ofRows
private theorem box30312_13_gram38_right_eq : splitChild? row30312Orientation.signs box30312_13_gram38_run0 0 0 5 11 (-91361957287342) true = box30312_13_gram38_right := by decide +kernel

private def box30312_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram38_left.bind (run row30312Orientation.signs 3 0x51b991b5b165))).map Grid.toRows)
private def box30312_13_gram39_run0 : Option (Grid 12) := box30312_13_gram39_run0Rows.map Grid.ofRows
private theorem box30312_13_gram39_run0_eq : (box30312_13_gram38_left.bind (run row30312Orientation.signs 3 0x51b991b5b165)) = box30312_13_gram39_run0 := by decide +kernel

private theorem box30312_13_gram39_run : box30312_13_gram38_left.bind (run row30312Orientation.signs 3 0x51b991b5b165) = box30312_13_gram39_run0 :=
  box30312_13_gram39_run0_eq

def box30312_13_gram39 : Tree 12 := .close 3 0x51b991b5b165
private theorem box30312_13_gram39_checked : box30312_13_gram39.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box30312_13_gram39_run (by decide +kernel)

private def box30312_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram38_right.bind (run row30312Orientation.signs 32 0x74927432427174324271749274324271439274324271863143a898a481947492a392439293726372321031203210a498317698a46372a4913210317672a5a975637276b14271ba61a76197b5a1b5b1957492))).map Grid.toRows)
private def box30312_13_gram40_run0 : Option (Grid 12) := box30312_13_gram40_run0Rows.map Grid.ofRows
private theorem box30312_13_gram40_run0_eq : (box30312_13_gram38_right.bind (run row30312Orientation.signs 32 0x74927432427174324271749274324271439274324271863143a898a481947492a392439293726372321031203210a498317698a46372a4913210317672a5a975637276b14271ba61a76197b5a1b5b1957492)) = box30312_13_gram40_run0 := by decide +kernel

private def box30312_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram40_run0.bind (run row30312Orientation.signs 9 0x749274324271743242717492743242714392))).map Grid.toRows)
private def box30312_13_gram40_run32 : Option (Grid 12) := box30312_13_gram40_run32Rows.map Grid.ofRows
private theorem box30312_13_gram40_run32_eq : (box30312_13_gram40_run0.bind (run row30312Orientation.signs 9 0x749274324271743242717492743242714392)) = box30312_13_gram40_run32 := by decide +kernel

private theorem box30312_13_gram40_run : box30312_13_gram38_right.bind (run row30312Orientation.signs 41 0x74927432427174324271749274324271439274324271863143a898a481947492a392439293726372321031203210a498317698a46372a4913210317672a5a975637276b14271ba61a76197b5a1b5b1957492) = box30312_13_gram40_run32 :=
  run_from_eq row30312Orientation.signs 32 9 0x74927432427174324271749274324271439274324271863143a898a481947492a392439293726372321031203210a498317698a46372a4913210317672a5a975637276b14271ba61a76197b5a1b5b1957492 box30312_13_gram40_run0_eq (box30312_13_gram40_run32_eq)

private def box30312_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram40_run32 0 0 5 6 (95464380619774) false).map Grid.toRows)
private def box30312_13_gram40_left : Option (Grid 12) := box30312_13_gram40_leftRows.map Grid.ofRows
private theorem box30312_13_gram40_left_eq : splitChild? row30312Orientation.signs box30312_13_gram40_run32 0 0 5 6 (95464380619774) false = box30312_13_gram40_left := by decide +kernel

private def box30312_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram40_run32 0 0 5 6 (95464380619774) true).map Grid.toRows)
private def box30312_13_gram40_right : Option (Grid 12) := box30312_13_gram40_rightRows.map Grid.ofRows
private theorem box30312_13_gram40_right_eq : splitChild? row30312Orientation.signs box30312_13_gram40_run32 0 0 5 6 (95464380619774) true = box30312_13_gram40_right := by decide +kernel

private def box30312_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram40_left.bind (run row30312Orientation.signs 32 0x92739243937293424271321043a83176a475a3844293a3926372437274323120321043a87492a392937276b1a49154914271317672a5a975a1759175a765a265b165a16571652165))).map Grid.toRows)
private def box30312_13_gram41_run0 : Option (Grid 12) := box30312_13_gram41_run0Rows.map Grid.ofRows
private theorem box30312_13_gram41_run0_eq : (box30312_13_gram40_left.bind (run row30312Orientation.signs 32 0x92739243937293424271321043a83176a475a3844293a3926372437274323120321043a87492a392937276b1a49154914271317672a5a975a1759175a765a265b165a16571652165)) = box30312_13_gram41_run0 := by decide +kernel

private def box30312_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram41_run0.bind (run row30312Orientation.signs 4 0x9273924393729342))).map Grid.toRows)
private def box30312_13_gram41_run32 : Option (Grid 12) := box30312_13_gram41_run32Rows.map Grid.ofRows
private theorem box30312_13_gram41_run32_eq : (box30312_13_gram41_run0.bind (run row30312Orientation.signs 4 0x9273924393729342)) = box30312_13_gram41_run32 := by decide +kernel

private theorem box30312_13_gram41_run : box30312_13_gram40_left.bind (run row30312Orientation.signs 36 0x92739243937293424271321043a83176a475a3844293a3926372437274323120321043a87492a392937276b1a49154914271317672a5a975a1759175a765a265b165a16571652165) = box30312_13_gram41_run32 :=
  run_from_eq row30312Orientation.signs 32 4 0x92739243937293424271321043a83176a475a3844293a3926372437274323120321043a87492a392937276b1a49154914271317672a5a975a1759175a765a265b165a16571652165 box30312_13_gram41_run0_eq (box30312_13_gram41_run32_eq)

def box30312_13_gram41 : Tree 12 := .close 36 0x92739243937293424271321043a83176a475a3844293a3926372437274323120321043a87492a392937276b1a49154914271317672a5a975a1759175a765a265b165a16571652165
private theorem box30312_13_gram41_checked : box30312_13_gram41.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box30312_13_gram41_run (by decide +kernel)

private def box30312_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram40_right.bind (run row30312Orientation.signs 24 0x76434382637243727491647142717651321082bab8a982a6b2763176217672a5a97591756175a765a265716563727651))).map Grid.toRows)
private def box30312_13_gram42_run0 : Option (Grid 12) := box30312_13_gram42_run0Rows.map Grid.ofRows
private theorem box30312_13_gram42_run0_eq : (box30312_13_gram40_right.bind (run row30312Orientation.signs 24 0x76434382637243727491647142717651321082bab8a982a6b2763176217672a5a97591756175a765a265716563727651)) = box30312_13_gram42_run0 := by decide +kernel

private theorem box30312_13_gram42_run : box30312_13_gram40_right.bind (run row30312Orientation.signs 24 0x76434382637243727491647142717651321082bab8a982a6b2763176217672a5a97591756175a765a265716563727651) = box30312_13_gram42_run0 :=
  box30312_13_gram42_run0_eq

def box30312_13_gram42 : Tree 12 := .close 24 0x76434382637243727491647142717651321082bab8a982a6b2763176217672a5a97591756175a765a265716563727651
private theorem box30312_13_gram42_checked : box30312_13_gram42.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box30312_13_gram42_run (by decide +kernel)

def box30312_13_gram40 : Tree 12 := .split 41 0x74927432427174324271749274324271439274324271863143a898a481947492a392439293726372321031203210a498317698a46372a4913210317672a5a975637276b14271ba61a76197b5a1b5b1957492 5 6 (95464380619774) box30312_13_gram41 box30312_13_gram42
private theorem box30312_13_gram40_checked : box30312_13_gram40.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box30312_13_gram40_run box30312_13_gram40_left_eq box30312_13_gram40_right_eq box30312_13_gram41_checked box30312_13_gram42_checked

def box30312_13_gram38 : Tree 12 := .split 28 0x31203210317691756372657132703120321093b7317672a57165216570626052a7615061425160725491657172a59175b1657165a7617651 5 11 (-91361957287342) box30312_13_gram39 box30312_13_gram40
private theorem box30312_13_gram38_checked : box30312_13_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box30312_13_gram38_run box30312_13_gram38_left_eq box30312_13_gram38_right_eq box30312_13_gram39_checked box30312_13_gram40_checked

private def box30312_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram37_right.bind (run row30312Orientation.signs 12 0x31203270b372425174b9b4a9b2a972a5a9752165ba61a761))).map Grid.toRows)
private def box30312_13_gram43_run0 : Option (Grid 12) := box30312_13_gram43_run0Rows.map Grid.ofRows
private theorem box30312_13_gram43_run0_eq : (box30312_13_gram37_right.bind (run row30312Orientation.signs 12 0x31203270b372425174b9b4a9b2a972a5a9752165ba61a761)) = box30312_13_gram43_run0 := by decide +kernel

private theorem box30312_13_gram43_run : box30312_13_gram37_right.bind (run row30312Orientation.signs 12 0x31203270b372425174b9b4a9b2a972a5a9752165ba61a761) = box30312_13_gram43_run0 :=
  box30312_13_gram43_run0_eq

private def box30312_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram43_run0 0 0 5 11 (-92376638754585) false).map Grid.toRows)
private def box30312_13_gram43_left : Option (Grid 12) := box30312_13_gram43_leftRows.map Grid.ofRows
private theorem box30312_13_gram43_left_eq : splitChild? row30312Orientation.signs box30312_13_gram43_run0 0 0 5 11 (-92376638754585) false = box30312_13_gram43_left := by decide +kernel

private def box30312_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram43_run0 0 0 5 11 (-92376638754585) true).map Grid.toRows)
private def box30312_13_gram43_right : Option (Grid 12) := box30312_13_gram43_rightRows.map Grid.ofRows
private theorem box30312_13_gram43_right_eq : splitChild? row30312Orientation.signs box30312_13_gram43_run0 0 0 5 11 (-92376638754585) true = box30312_13_gram43_right := by decide +kernel

private def box30312_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram43_left.bind (run row30312Orientation.signs 32 0x8743749243728732743242718741321074b9b4a982a931a943a8a498a398a39293729842974293427432b471a4714271321082bab8a943a882937492a39293727432a4914271984193413120321082ba81bab8a943a8b276317672a5a295a97581947492a39243929372637276b1a4914271a76198413120321081bab8a9317672a5a2957195a97598a48194637276b174b1a491ba61a7613120321093b731b797b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_13_gram44_run0 : Option (Grid 12) := box30312_13_gram44_run0Rows.map Grid.ofRows
private theorem box30312_13_gram44_run0_eq : (box30312_13_gram43_left.bind (run row30312Orientation.signs 32 0x8743749243728732743242718741321074b9b4a982a931a943a8a498a398a39293729842974293427432b471a4714271321082bab8a943a882937492a39293727432a4914271984193413120321082ba81bab8a943a8b276317672a5a295a97581947492a39243929372637276b1a4914271a76198413120321081bab8a9317672a5a2957195a97598a48194637276b174b1a491ba61a7613120321093b731b797b5a1b591b5b195b165)) = box30312_13_gram44_run0 := by decide +kernel

private def box30312_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram44_run0.bind (run row30312Orientation.signs 32 0x8743749243728732743242718741321074b9b4a982a931a943a8a498a398a39293729842974293427432b471a4714271321082bab8a943a882937492a39293727432a4914271984193413120321082ba81bab8a943a8b276317672a5a295a97581947492a39243929372))).map Grid.toRows)
private def box30312_13_gram44_run32 : Option (Grid 12) := box30312_13_gram44_run32Rows.map Grid.ofRows
private theorem box30312_13_gram44_run32_eq : (box30312_13_gram44_run0.bind (run row30312Orientation.signs 32 0x8743749243728732743242718741321074b9b4a982a931a943a8a498a398a39293729842974293427432b471a4714271321082bab8a943a882937492a39293727432a4914271984193413120321082ba81bab8a943a8b276317672a5a295a97581947492a39243929372)) = box30312_13_gram44_run32 := by decide +kernel

private def box30312_13_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram44_run32.bind (run row30312Orientation.signs 21 0x8743749243728732743242718741321074b9b4a982a931a943a8a498a398a39293729842974293427432))).map Grid.toRows)
private def box30312_13_gram44_run64 : Option (Grid 12) := box30312_13_gram44_run64Rows.map Grid.ofRows
private theorem box30312_13_gram44_run64_eq : (box30312_13_gram44_run32.bind (run row30312Orientation.signs 21 0x8743749243728732743242718741321074b9b4a982a931a943a8a498a398a39293729842974293427432)) = box30312_13_gram44_run64 := by decide +kernel

private theorem box30312_13_gram44_run : box30312_13_gram43_left.bind (run row30312Orientation.signs 85 0x8743749243728732743242718741321074b9b4a982a931a943a8a498a398a39293729842974293427432b471a4714271321082bab8a943a882937492a39293727432a4914271984193413120321082ba81bab8a943a8b276317672a5a295a97581947492a39243929372637276b1a4914271a76198413120321081bab8a9317672a5a2957195a97598a48194637276b174b1a491ba61a7613120321093b731b797b5a1b591b5b195b165) = box30312_13_gram44_run64 :=
  run_from_eq row30312Orientation.signs 32 53 0x8743749243728732743242718741321074b9b4a982a931a943a8a498a398a39293729842974293427432b471a4714271321082bab8a943a882937492a39293727432a4914271984193413120321082ba81bab8a943a8b276317672a5a295a97581947492a39243929372637276b1a4914271a76198413120321081bab8a9317672a5a2957195a97598a48194637276b174b1a491ba61a7613120321093b731b797b5a1b591b5b195b165 box30312_13_gram44_run0_eq (run_from_eq row30312Orientation.signs 32 21 0x8743749243728732743242718741321074b9b4a982a931a943a8a498a398a39293729842974293427432b471a4714271321082bab8a943a882937492a39293727432a4914271984193413120321082ba81bab8a943a8b276317672a5a295a97581947492a39243929372 box30312_13_gram44_run32_eq (box30312_13_gram44_run64_eq))

def box30312_13_gram44 : Tree 12 := .close 85 0x8743749243728732743242718741321074b9b4a982a931a943a8a498a398a39293729842974293427432b471a4714271321082bab8a943a882937492a39293727432a4914271984193413120321082ba81bab8a943a8b276317672a5a295a97581947492a39243929372637276b1a4914271a76198413120321081bab8a9317672a5a2957195a97598a48194637276b174b1a491ba61a7613120321093b731b797b5a1b591b5b195b165
private theorem box30312_13_gram44_checked : box30312_13_gram44.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box30312_13_gram44_run (by decide +kernel)

private def box30312_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram43_right.bind (run row30312Orientation.signs 19 0x749242717492327070323270703232707032327070323270b37270327021b2a9ba6197b5b195))).map Grid.toRows)
private def box30312_13_gram45_run0 : Option (Grid 12) := box30312_13_gram45_run0Rows.map Grid.ofRows
private theorem box30312_13_gram45_run0_eq : (box30312_13_gram43_right.bind (run row30312Orientation.signs 19 0x749242717492327070323270703232707032327070323270b37270327021b2a9ba6197b5b195)) = box30312_13_gram45_run0 := by decide +kernel

private theorem box30312_13_gram45_run : box30312_13_gram43_right.bind (run row30312Orientation.signs 19 0x749242717492327070323270703232707032327070323270b37270327021b2a9ba6197b5b195) = box30312_13_gram45_run0 :=
  box30312_13_gram45_run0_eq

private def box30312_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram45_run0 0 0 5 6 (95954674735523) false).map Grid.toRows)
private def box30312_13_gram45_left : Option (Grid 12) := box30312_13_gram45_leftRows.map Grid.ofRows
private theorem box30312_13_gram45_left_eq : splitChild? row30312Orientation.signs box30312_13_gram45_run0 0 0 5 6 (95954674735523) false = box30312_13_gram45_left := by decide +kernel

private def box30312_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_13_gram45_run0 0 0 5 6 (95954674735523) true).map Grid.toRows)
private def box30312_13_gram45_right : Option (Grid 12) := box30312_13_gram45_rightRows.map Grid.ofRows
private theorem box30312_13_gram45_right_eq : splitChild? row30312Orientation.signs box30312_13_gram45_run0 0 0 5 6 (95954674735523) true = box30312_13_gram45_right := by decide +kernel

private def box30312_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram45_left.bind (run row30312Orientation.signs 32 0xa9839843a3929372437298429742934274324271321082bab8a943a8a38482437492a3929372437231727432a47142713120321082a943a898a4a3929372317274323120321043a87492a392937243723172a47142713120321031767492637242713120321093b782a6b27631767492637276b14271ba61312086a972a5a975a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_13_gram46_run0 : Option (Grid 12) := box30312_13_gram46_run0Rows.map Grid.ofRows
private theorem box30312_13_gram46_run0_eq : (box30312_13_gram45_left.bind (run row30312Orientation.signs 32 0xa9839843a3929372437298429742934274324271321082bab8a943a8a38482437492a3929372437231727432a47142713120321082a943a898a4a3929372317274323120321043a87492a392937243723172a47142713120321031767492637242713120321093b782a6b27631767492637276b14271ba61312086a972a5a975a765a265b165a165716521656152)) = box30312_13_gram46_run0 := by decide +kernel

private def box30312_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram46_run0.bind (run row30312Orientation.signs 32 0xa9839843a3929372437298429742934274324271321082bab8a943a8a38482437492a3929372437231727432a47142713120321082a943a898a4a3929372317274323120321043a87492a3929372))).map Grid.toRows)
private def box30312_13_gram46_run32 : Option (Grid 12) := box30312_13_gram46_run32Rows.map Grid.ofRows
private theorem box30312_13_gram46_run32_eq : (box30312_13_gram46_run0.bind (run row30312Orientation.signs 32 0xa9839843a3929372437298429742934274324271321082bab8a943a8a38482437492a3929372437231727432a47142713120321082a943a898a4a3929372317274323120321043a87492a3929372)) = box30312_13_gram46_run32 := by decide +kernel

private def box30312_13_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram46_run32.bind (run row30312Orientation.signs 7 0xa9839843a3929372437298429742))).map Grid.toRows)
private def box30312_13_gram46_run64 : Option (Grid 12) := box30312_13_gram46_run64Rows.map Grid.ofRows
private theorem box30312_13_gram46_run64_eq : (box30312_13_gram46_run32.bind (run row30312Orientation.signs 7 0xa9839843a3929372437298429742)) = box30312_13_gram46_run64 := by decide +kernel

private theorem box30312_13_gram46_run : box30312_13_gram45_left.bind (run row30312Orientation.signs 71 0xa9839843a3929372437298429742934274324271321082bab8a943a8a38482437492a3929372437231727432a47142713120321082a943a898a4a3929372317274323120321043a87492a392937243723172a47142713120321031767492637242713120321093b782a6b27631767492637276b14271ba61312086a972a5a975a765a265b165a165716521656152) = box30312_13_gram46_run64 :=
  run_from_eq row30312Orientation.signs 32 39 0xa9839843a3929372437298429742934274324271321082bab8a943a8a38482437492a3929372437231727432a47142713120321082a943a898a4a3929372317274323120321043a87492a392937243723172a47142713120321031767492637242713120321093b782a6b27631767492637276b14271ba61312086a972a5a975a765a265b165a165716521656152 box30312_13_gram46_run0_eq (run_from_eq row30312Orientation.signs 32 7 0xa9839843a3929372437298429742934274324271321082bab8a943a8a38482437492a3929372437231727432a47142713120321082a943a898a4a3929372317274323120321043a87492a3929372 box30312_13_gram46_run32_eq (box30312_13_gram46_run64_eq))

def box30312_13_gram46 : Tree 12 := .close 71 0xa9839843a3929372437298429742934274324271321082bab8a943a8a38482437492a3929372437231727432a47142713120321082a943a898a4a3929372317274323120321043a87492a392937243723172a47142713120321031767492637242713120321093b782a6b27631767492637276b14271ba61312086a972a5a975a765a265b165a165716521656152
private theorem box30312_13_gram46_checked : box30312_13_gram46.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box30312_13_gram46_run (by decide +kernel)

private def box30312_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram45_right.bind (run row30312Orientation.signs 32 0x847287428732427182313120321082ba81bab8a982a6b276317698a48194749263727652a4914271ba61975176513120321086a931b792a572a5a975a1759175a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_13_gram47_run0 : Option (Grid 12) := box30312_13_gram47_run0Rows.map Grid.ofRows
private theorem box30312_13_gram47_run0_eq : (box30312_13_gram45_right.bind (run row30312Orientation.signs 32 0x847287428732427182313120321082ba81bab8a982a6b276317698a48194749263727652a4914271ba61975176513120321086a931b792a572a5a975a1759175a765a265b165a165716521656152)) = box30312_13_gram47_run0 := by decide +kernel

private def box30312_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram47_run0.bind (run row30312Orientation.signs 7 0x8472874287324271823131203210))).map Grid.toRows)
private def box30312_13_gram47_run32 : Option (Grid 12) := box30312_13_gram47_run32Rows.map Grid.ofRows
private theorem box30312_13_gram47_run32_eq : (box30312_13_gram47_run0.bind (run row30312Orientation.signs 7 0x8472874287324271823131203210)) = box30312_13_gram47_run32 := by decide +kernel

private theorem box30312_13_gram47_run : box30312_13_gram45_right.bind (run row30312Orientation.signs 39 0x847287428732427182313120321082ba81bab8a982a6b276317698a48194749263727652a4914271ba61975176513120321086a931b792a572a5a975a1759175a765a265b165a165716521656152) = box30312_13_gram47_run32 :=
  run_from_eq row30312Orientation.signs 32 7 0x847287428732427182313120321082ba81bab8a982a6b276317698a48194749263727652a4914271ba61975176513120321086a931b792a572a5a975a1759175a765a265b165a165716521656152 box30312_13_gram47_run0_eq (box30312_13_gram47_run32_eq)

def box30312_13_gram47 : Tree 12 := .close 39 0x847287428732427182313120321082ba81bab8a982a6b276317698a48194749263727652a4914271ba61975176513120321086a931b792a572a5a975a1759175a765a265b165a165716521656152
private theorem box30312_13_gram47_checked : box30312_13_gram47.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box30312_13_gram47_run (by decide +kernel)

def box30312_13_gram45 : Tree 12 := .split 19 0x749242717492327070323270703232707032327070323270b37270327021b2a9ba6197b5b195 5 6 (95954674735523) box30312_13_gram46 box30312_13_gram47
private theorem box30312_13_gram45_checked : box30312_13_gram45.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box30312_13_gram45_run box30312_13_gram45_left_eq box30312_13_gram45_right_eq box30312_13_gram46_checked box30312_13_gram47_checked

def box30312_13_gram43 : Tree 12 := .split 12 0x31203270b372425174b9b4a9b2a972a5a9752165ba61a761 5 11 (-92376638754585) box30312_13_gram44 box30312_13_gram45
private theorem box30312_13_gram43_checked : box30312_13_gram43.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box30312_13_gram43_run box30312_13_gram43_left_eq box30312_13_gram43_right_eq box30312_13_gram44_checked box30312_13_gram45_checked

def box30312_13_gram37 : Tree 12 := .split 5 0x64a9a265b16571656152 1 6 (18983612085708) box30312_13_gram38 box30312_13_gram43
private theorem box30312_13_gram37_checked : box30312_13_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box30312_13_gram37_run box30312_13_gram37_left_eq box30312_13_gram37_right_eq box30312_13_gram38_checked box30312_13_gram43_checked

private def box30312_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram36_right.bind (run row30312Orientation.signs 2 0x61756152))).map Grid.toRows)
private def box30312_13_gram48_run0 : Option (Grid 12) := box30312_13_gram48_run0Rows.map Grid.ofRows
private theorem box30312_13_gram48_run0_eq : (box30312_13_gram36_right.bind (run row30312Orientation.signs 2 0x61756152)) = box30312_13_gram48_run0 := by decide +kernel

private theorem box30312_13_gram48_run : box30312_13_gram36_right.bind (run row30312Orientation.signs 2 0x61756152) = box30312_13_gram48_run0 :=
  box30312_13_gram48_run0_eq

def box30312_13_gram48 : Tree 12 := .close 2 0x61756152
private theorem box30312_13_gram48_checked : box30312_13_gram48.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box30312_13_gram48_run (by decide +kernel)

def box30312_13_gram36 : Tree 12 := .split 1 0xb195 5 6 (109087490570732) box30312_13_gram37 box30312_13_gram48
private theorem box30312_13_gram36_checked : box30312_13_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box30312_13_gram36_run box30312_13_gram36_left_eq box30312_13_gram36_right_eq box30312_13_gram37_checked box30312_13_gram48_checked

private def box30312_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_13_gram35_right.bind (run row30312Orientation.signs 2 0x95b797b5))).map Grid.toRows)
private def box30312_13_gram49_run0 : Option (Grid 12) := box30312_13_gram49_run0Rows.map Grid.ofRows
private theorem box30312_13_gram49_run0_eq : (box30312_13_gram35_right.bind (run row30312Orientation.signs 2 0x95b797b5)) = box30312_13_gram49_run0 := by decide +kernel

private theorem box30312_13_gram49_run : box30312_13_gram35_right.bind (run row30312Orientation.signs 2 0x95b797b5) = box30312_13_gram49_run0 :=
  box30312_13_gram49_run0_eq

def box30312_13_gram49 : Tree 12 := .close 2 0x95b797b5
private theorem box30312_13_gram49_checked : box30312_13_gram49.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box30312_13_gram49_run (by decide +kernel)

def box30312_13_gram35 : Tree 12 := .split 2 0x65716175 5 11 (-70811856537166) box30312_13_gram36 box30312_13_gram49
theorem box30312_13_gram35_checked : box30312_13_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box30312_13_gram35_run box30312_13_gram35_left_eq box30312_13_gram35_right_eq box30312_13_gram36_checked box30312_13_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
