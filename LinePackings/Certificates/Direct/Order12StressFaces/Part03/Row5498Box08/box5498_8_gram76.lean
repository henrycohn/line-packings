module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box08.Bounds

/-! # Gram checks for row 5498 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram0_right.bind (run row5498Orientation.signs 8 0x213032106032213032107263326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5498_8_gram76_run0 : Option (Grid 12) := box5498_8_gram76_run0Rows.map Grid.ofRows
private theorem box5498_8_gram76_run0_eq : (box5498_8_gram0_right.bind (run row5498Orientation.signs 8 0x213032106032213032107263326121303210326121303210326121303210326121303210)) = box5498_8_gram76_run0 := by decide +kernel

private def box5498_8_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram76_run0.bind (run row5498Orientation.signs 8 0x2130321060322130321072633261213032103261))).map Grid.toRows)
private def box5498_8_gram76_run8 : Option (Grid 12) := box5498_8_gram76_run8Rows.map Grid.ofRows
private theorem box5498_8_gram76_run8_eq : (box5498_8_gram76_run0.bind (run row5498Orientation.signs 8 0x2130321060322130321072633261213032103261)) = box5498_8_gram76_run8 := by decide +kernel

private def box5498_8_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram76_run8.bind (run row5498Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box5498_8_gram76_run16 : Option (Grid 12) := box5498_8_gram76_run16Rows.map Grid.ofRows
private theorem box5498_8_gram76_run16_eq : (box5498_8_gram76_run8.bind (run row5498Orientation.signs 2 0x21303210)) = box5498_8_gram76_run16 := by decide +kernel

private theorem box5498_8_gram76_run : box5498_8_gram0_right.bind (run row5498Orientation.signs 18 0x213032106032213032107263326121303210326121303210326121303210326121303210) = box5498_8_gram76_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x213032106032213032107263326121303210326121303210326121303210326121303210 box5498_8_gram76_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x2130321060322130321072633261213032103261 box5498_8_gram76_run8_eq (box5498_8_gram76_run16_eq))

private def box5498_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram76_run16 0 0 3 8 (114671920349500) false).map Grid.toRows)
private def box5498_8_gram76_left : Option (Grid 12) := box5498_8_gram76_leftRows.map Grid.ofRows
private theorem box5498_8_gram76_left_eq : splitChild? row5498Orientation.signs box5498_8_gram76_run16 0 0 3 8 (114671920349500) false = box5498_8_gram76_left := by decide +kernel

private def box5498_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram76_run16 0 0 3 8 (114671920349500) true).map Grid.toRows)
private def box5498_8_gram76_right : Option (Grid 12) := box5498_8_gram76_rightRows.map Grid.ofRows
private theorem box5498_8_gram76_right_eq : splitChild? row5498Orientation.signs box5498_8_gram76_run16 0 0 3 8 (114671920349500) true = box5498_8_gram76_right := by decide +kernel

private theorem box5498_8_gram77_run : box5498_8_gram76_left.bind (run row5498Orientation.signs 0 0x0) = box5498_8_gram76_left :=
  run_from_zero row5498Orientation.signs 0 box5498_8_gram76_left

private def box5498_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram76_left 0 0 2 8 (-68451477373796) false).map Grid.toRows)
private def box5498_8_gram77_left : Option (Grid 12) := box5498_8_gram77_leftRows.map Grid.ofRows
private theorem box5498_8_gram77_left_eq : splitChild? row5498Orientation.signs box5498_8_gram76_left 0 0 2 8 (-68451477373796) false = box5498_8_gram77_left := by decide +kernel

private def box5498_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram76_left 0 0 2 8 (-68451477373796) true).map Grid.toRows)
private def box5498_8_gram77_right : Option (Grid 12) := box5498_8_gram77_rightRows.map Grid.ofRows
private theorem box5498_8_gram77_right_eq : splitChild? row5498Orientation.signs box5498_8_gram76_left 0 0 2 8 (-68451477373796) true = box5498_8_gram77_right := by decide +kernel

private def box5498_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram77_left.bind (run row5498Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5498_8_gram78_run0 : Option (Grid 12) := box5498_8_gram78_run0Rows.map Grid.ofRows
private theorem box5498_8_gram78_run0_eq : (box5498_8_gram77_left.bind (run row5498Orientation.signs 1 0x8062)) = box5498_8_gram78_run0 := by decide +kernel

private theorem box5498_8_gram78_run : box5498_8_gram77_left.bind (run row5498Orientation.signs 1 0x8062) = box5498_8_gram78_run0 :=
  box5498_8_gram78_run0_eq

private def box5498_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram78_run0 0 0 3 8 (68451477373796) false).map Grid.toRows)
private def box5498_8_gram78_left : Option (Grid 12) := box5498_8_gram78_leftRows.map Grid.ofRows
private theorem box5498_8_gram78_left_eq : splitChild? row5498Orientation.signs box5498_8_gram78_run0 0 0 3 8 (68451477373796) false = box5498_8_gram78_left := by decide +kernel

private def box5498_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram78_run0 0 0 3 8 (68451477373796) true).map Grid.toRows)
private def box5498_8_gram78_right : Option (Grid 12) := box5498_8_gram78_rightRows.map Grid.ofRows
private theorem box5498_8_gram78_right_eq : splitChild? row5498Orientation.signs box5498_8_gram78_run0 0 0 3 8 (68451477373796) true = box5498_8_gram78_right := by decide +kernel

private def box5498_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram78_left.bind (run row5498Orientation.signs 8 0x32102173326132802130728575a4748371838062863281324381328080738132))).map Grid.toRows)
private def box5498_8_gram79_run0 : Option (Grid 12) := box5498_8_gram79_run0Rows.map Grid.ofRows
private theorem box5498_8_gram79_run0_eq : (box5498_8_gram78_left.bind (run row5498Orientation.signs 8 0x32102173326132802130728575a4748371838062863281324381328080738132)) = box5498_8_gram79_run0 := by decide +kernel

private def box5498_8_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram79_run0.bind (run row5498Orientation.signs 8 0x32102173326132802130728575a47483))).map Grid.toRows)
private def box5498_8_gram79_run8 : Option (Grid 12) := box5498_8_gram79_run8Rows.map Grid.ofRows
private theorem box5498_8_gram79_run8_eq : (box5498_8_gram79_run0.bind (run row5498Orientation.signs 8 0x32102173326132802130728575a47483)) = box5498_8_gram79_run8 := by decide +kernel

private theorem box5498_8_gram79_run : box5498_8_gram78_left.bind (run row5498Orientation.signs 16 0x32102173326132802130728575a4748371838062863281324381328080738132) = box5498_8_gram79_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x32102173326132802130728575a4748371838062863281324381328080738132 box5498_8_gram79_run0_eq (box5498_8_gram79_run8_eq)

def box5498_8_gram79 : Tree 12 := .close 16 0x32102173326132802130728575a4748371838062863281324381328080738132
private theorem box5498_8_gram79_checked : box5498_8_gram79.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram78_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram79_run (by decide +kernel)

private theorem box5498_8_gram80_run : box5498_8_gram78_right.bind (run row5498Orientation.signs 0 0x0) = box5498_8_gram78_right :=
  run_from_zero row5498Orientation.signs 0 box5498_8_gram78_right

private def box5498_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram78_right 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5498_8_gram80_left : Option (Grid 12) := box5498_8_gram80_leftRows.map Grid.ofRows
private theorem box5498_8_gram80_left_eq : splitChild? row5498Orientation.signs box5498_8_gram78_right 0 0 2 3 (82735117254352) false = box5498_8_gram80_left := by decide +kernel

private def box5498_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram78_right 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5498_8_gram80_right : Option (Grid 12) := box5498_8_gram80_rightRows.map Grid.ofRows
private theorem box5498_8_gram80_right_eq : splitChild? row5498Orientation.signs box5498_8_gram78_right 0 0 2 3 (82735117254352) true = box5498_8_gram80_right := by decide +kernel

private def box5498_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram80_left.bind (run row5498Orientation.signs 6 0x603232818231832121638132))).map Grid.toRows)
private def box5498_8_gram81_run0 : Option (Grid 12) := box5498_8_gram81_run0Rows.map Grid.ofRows
private theorem box5498_8_gram81_run0_eq : (box5498_8_gram80_left.bind (run row5498Orientation.signs 6 0x603232818231832121638132)) = box5498_8_gram81_run0 := by decide +kernel

private theorem box5498_8_gram81_run : box5498_8_gram80_left.bind (run row5498Orientation.signs 6 0x603232818231832121638132) = box5498_8_gram81_run0 :=
  box5498_8_gram81_run0_eq

def box5498_8_gram81 : Tree 12 := .close 6 0x603232818231832121638132
private theorem box5498_8_gram81_checked : box5498_8_gram81.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram81_run (by decide +kernel)

private def box5498_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram80_right.bind (run row5498Orientation.signs 4 0x8321321081322130))).map Grid.toRows)
private def box5498_8_gram82_run0 : Option (Grid 12) := box5498_8_gram82_run0Rows.map Grid.ofRows
private theorem box5498_8_gram82_run0_eq : (box5498_8_gram80_right.bind (run row5498Orientation.signs 4 0x8321321081322130)) = box5498_8_gram82_run0 := by decide +kernel

private theorem box5498_8_gram82_run : box5498_8_gram80_right.bind (run row5498Orientation.signs 4 0x8321321081322130) = box5498_8_gram82_run0 :=
  box5498_8_gram82_run0_eq

def box5498_8_gram82 : Tree 12 := .close 4 0x8321321081322130
private theorem box5498_8_gram82_checked : box5498_8_gram82.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram80_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram82_run (by decide +kernel)

def box5498_8_gram80 : Tree 12 := .split 0 0x0 2 3 (82735117254352) box5498_8_gram81 box5498_8_gram82
private theorem box5498_8_gram80_checked : box5498_8_gram80.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram78_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram80_run box5498_8_gram80_left_eq box5498_8_gram80_right_eq box5498_8_gram81_checked box5498_8_gram82_checked

def box5498_8_gram78 : Tree 12 := .split 1 0x8062 3 8 (68451477373796) box5498_8_gram79 box5498_8_gram80
private theorem box5498_8_gram78_checked : box5498_8_gram78.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram78_run box5498_8_gram78_left_eq box5498_8_gram78_right_eq box5498_8_gram79_checked box5498_8_gram80_checked

private def box5498_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram77_right.bind (run row5498Orientation.signs 8 0x87308320805280735062832165828132))).map Grid.toRows)
private def box5498_8_gram83_run0 : Option (Grid 12) := box5498_8_gram83_run0Rows.map Grid.ofRows
private theorem box5498_8_gram83_run0_eq : (box5498_8_gram77_right.bind (run row5498Orientation.signs 8 0x87308320805280735062832165828132)) = box5498_8_gram83_run0 := by decide +kernel

private theorem box5498_8_gram83_run : box5498_8_gram77_right.bind (run row5498Orientation.signs 8 0x87308320805280735062832165828132) = box5498_8_gram83_run0 :=
  box5498_8_gram83_run0_eq

def box5498_8_gram83 : Tree 12 := .close 8 0x87308320805280735062832165828132
private theorem box5498_8_gram83_checked : box5498_8_gram83.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram77_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram83_run (by decide +kernel)

def box5498_8_gram77 : Tree 12 := .split 0 0x0 2 8 (-68451477373796) box5498_8_gram78 box5498_8_gram83
private theorem box5498_8_gram77_checked : box5498_8_gram77.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram76_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram77_run box5498_8_gram77_left_eq box5498_8_gram77_right_eq box5498_8_gram78_checked box5498_8_gram83_checked

private def box5498_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram76_right.bind (run row5498Orientation.signs 2 0x86738173))).map Grid.toRows)
private def box5498_8_gram84_run0 : Option (Grid 12) := box5498_8_gram84_run0Rows.map Grid.ofRows
private theorem box5498_8_gram84_run0_eq : (box5498_8_gram76_right.bind (run row5498Orientation.signs 2 0x86738173)) = box5498_8_gram84_run0 := by decide +kernel

private theorem box5498_8_gram84_run : box5498_8_gram76_right.bind (run row5498Orientation.signs 2 0x86738173) = box5498_8_gram84_run0 :=
  box5498_8_gram84_run0_eq

private def box5498_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram84_run0 0 0 2 8 (-68451477373796) false).map Grid.toRows)
private def box5498_8_gram84_left : Option (Grid 12) := box5498_8_gram84_leftRows.map Grid.ofRows
private theorem box5498_8_gram84_left_eq : splitChild? row5498Orientation.signs box5498_8_gram84_run0 0 0 2 8 (-68451477373796) false = box5498_8_gram84_left := by decide +kernel

private def box5498_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram84_run0 0 0 2 8 (-68451477373796) true).map Grid.toRows)
private def box5498_8_gram84_right : Option (Grid 12) := box5498_8_gram84_rightRows.map Grid.ofRows
private theorem box5498_8_gram84_right_eq : splitChild? row5498Orientation.signs box5498_8_gram84_run0 0 0 2 8 (-68451477373796) true = box5498_8_gram84_right := by decide +kernel

private def box5498_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram84_left.bind (run row5498Orientation.signs 2 0x72858162))).map Grid.toRows)
private def box5498_8_gram85_run0 : Option (Grid 12) := box5498_8_gram85_run0Rows.map Grid.ofRows
private theorem box5498_8_gram85_run0_eq : (box5498_8_gram84_left.bind (run row5498Orientation.signs 2 0x72858162)) = box5498_8_gram85_run0 := by decide +kernel

private theorem box5498_8_gram85_run : box5498_8_gram84_left.bind (run row5498Orientation.signs 2 0x72858162) = box5498_8_gram85_run0 :=
  box5498_8_gram85_run0_eq

private def box5498_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram85_run0 0 0 3 8 (160892363325204) false).map Grid.toRows)
private def box5498_8_gram85_left : Option (Grid 12) := box5498_8_gram85_leftRows.map Grid.ofRows
private theorem box5498_8_gram85_left_eq : splitChild? row5498Orientation.signs box5498_8_gram85_run0 0 0 3 8 (160892363325204) false = box5498_8_gram85_left := by decide +kernel

private def box5498_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram85_run0 0 0 3 8 (160892363325204) true).map Grid.toRows)
private def box5498_8_gram85_right : Option (Grid 12) := box5498_8_gram85_rightRows.map Grid.ofRows
private theorem box5498_8_gram85_right_eq : splitChild? row5498Orientation.signs box5498_8_gram85_run0 0 0 3 8 (160892363325204) true = box5498_8_gram85_right := by decide +kernel

private theorem box5498_8_gram86_run : box5498_8_gram85_left.bind (run row5498Orientation.signs 0 0x0) = box5498_8_gram85_left :=
  run_from_zero row5498Orientation.signs 0 box5498_8_gram85_left

private def box5498_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram85_left 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5498_8_gram86_left : Option (Grid 12) := box5498_8_gram86_leftRows.map Grid.ofRows
private theorem box5498_8_gram86_left_eq : splitChild? row5498Orientation.signs box5498_8_gram85_left 0 0 2 3 (82735117254352) false = box5498_8_gram86_left := by decide +kernel

private def box5498_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram85_left 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5498_8_gram86_right : Option (Grid 12) := box5498_8_gram86_rightRows.map Grid.ofRows
private theorem box5498_8_gram86_right_eq : splitChild? row5498Orientation.signs box5498_8_gram85_left 0 0 2 3 (82735117254352) true = box5498_8_gram86_right := by decide +kernel

private def box5498_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram86_left.bind (run row5498Orientation.signs 6 0x832121303287813272312130))).map Grid.toRows)
private def box5498_8_gram87_run0 : Option (Grid 12) := box5498_8_gram87_run0Rows.map Grid.ofRows
private theorem box5498_8_gram87_run0_eq : (box5498_8_gram86_left.bind (run row5498Orientation.signs 6 0x832121303287813272312130)) = box5498_8_gram87_run0 := by decide +kernel

private theorem box5498_8_gram87_run : box5498_8_gram86_left.bind (run row5498Orientation.signs 6 0x832121303287813272312130) = box5498_8_gram87_run0 :=
  box5498_8_gram87_run0_eq

def box5498_8_gram87 : Tree 12 := .close 6 0x832121303287813272312130
private theorem box5498_8_gram87_checked : box5498_8_gram87.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram86_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram87_run (by decide +kernel)

private def box5498_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram86_right.bind (run row5498Orientation.signs 8 0x80628632823180318321213032108162863286212130))).map Grid.toRows)
private def box5498_8_gram88_run0 : Option (Grid 12) := box5498_8_gram88_run0Rows.map Grid.ofRows
private theorem box5498_8_gram88_run0_eq : (box5498_8_gram86_right.bind (run row5498Orientation.signs 8 0x80628632823180318321213032108162863286212130)) = box5498_8_gram88_run0 := by decide +kernel

private def box5498_8_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram88_run0.bind (run row5498Orientation.signs 3 0x806286328231))).map Grid.toRows)
private def box5498_8_gram88_run8 : Option (Grid 12) := box5498_8_gram88_run8Rows.map Grid.ofRows
private theorem box5498_8_gram88_run8_eq : (box5498_8_gram88_run0.bind (run row5498Orientation.signs 3 0x806286328231)) = box5498_8_gram88_run8 := by decide +kernel

private theorem box5498_8_gram88_run : box5498_8_gram86_right.bind (run row5498Orientation.signs 11 0x80628632823180318321213032108162863286212130) = box5498_8_gram88_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x80628632823180318321213032108162863286212130 box5498_8_gram88_run0_eq (box5498_8_gram88_run8_eq)

def box5498_8_gram88 : Tree 12 := .close 11 0x80628632823180318321213032108162863286212130
private theorem box5498_8_gram88_checked : box5498_8_gram88.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram86_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram88_run (by decide +kernel)

def box5498_8_gram86 : Tree 12 := .split 0 0x0 2 3 (82735117254352) box5498_8_gram87 box5498_8_gram88
private theorem box5498_8_gram86_checked : box5498_8_gram86.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram85_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram86_run box5498_8_gram86_left_eq box5498_8_gram86_right_eq box5498_8_gram87_checked box5498_8_gram88_checked

private def box5498_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram85_right.bind (run row5498Orientation.signs 8 0x4320421042b832b743877285758440317480b4704387b286b0638062748143817261863180314031b3874387718381628631))).map Grid.toRows)
private def box5498_8_gram89_run0 : Option (Grid 12) := box5498_8_gram89_run0Rows.map Grid.ofRows
private theorem box5498_8_gram89_run0_eq : (box5498_8_gram85_right.bind (run row5498Orientation.signs 8 0x4320421042b832b743877285758440317480b4704387b286b0638062748143817261863180314031b3874387718381628631)) = box5498_8_gram89_run0 := by decide +kernel

private def box5498_8_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram89_run0.bind (run row5498Orientation.signs 8 0x4320421042b832b743877285758440317480b4704387b286b0638062748143817261))).map Grid.toRows)
private def box5498_8_gram89_run8 : Option (Grid 12) := box5498_8_gram89_run8Rows.map Grid.ofRows
private theorem box5498_8_gram89_run8_eq : (box5498_8_gram89_run0.bind (run row5498Orientation.signs 8 0x4320421042b832b743877285758440317480b4704387b286b0638062748143817261)) = box5498_8_gram89_run8 := by decide +kernel

private def box5498_8_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram89_run8.bind (run row5498Orientation.signs 8 0x4320421042b832b743877285758440317480))).map Grid.toRows)
private def box5498_8_gram89_run16 : Option (Grid 12) := box5498_8_gram89_run16Rows.map Grid.ofRows
private theorem box5498_8_gram89_run16_eq : (box5498_8_gram89_run8.bind (run row5498Orientation.signs 8 0x4320421042b832b743877285758440317480)) = box5498_8_gram89_run16 := by decide +kernel

private def box5498_8_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram89_run16.bind (run row5498Orientation.signs 1 0x4320))).map Grid.toRows)
private def box5498_8_gram89_run24 : Option (Grid 12) := box5498_8_gram89_run24Rows.map Grid.ofRows
private theorem box5498_8_gram89_run24_eq : (box5498_8_gram89_run16.bind (run row5498Orientation.signs 1 0x4320)) = box5498_8_gram89_run24 := by decide +kernel

private theorem box5498_8_gram89_run : box5498_8_gram85_right.bind (run row5498Orientation.signs 25 0x4320421042b832b743877285758440317480b4704387b286b0638062748143817261863180314031b3874387718381628631) = box5498_8_gram89_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0x4320421042b832b743877285758440317480b4704387b286b0638062748143817261863180314031b3874387718381628631 box5498_8_gram89_run0_eq (run_from_eq row5498Orientation.signs 8 9 0x4320421042b832b743877285758440317480b4704387b286b0638062748143817261 box5498_8_gram89_run8_eq (run_from_eq row5498Orientation.signs 8 1 0x4320421042b832b743877285758440317480 box5498_8_gram89_run16_eq (box5498_8_gram89_run24_eq)))

def box5498_8_gram89 : Tree 12 := .close 25 0x4320421042b832b743877285758440317480b4704387b286b0638062748143817261863180314031b3874387718381628631
private theorem box5498_8_gram89_checked : box5498_8_gram89.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram85_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram89_run (by decide +kernel)

def box5498_8_gram85 : Tree 12 := .split 2 0x72858162 3 8 (160892363325204) box5498_8_gram86 box5498_8_gram89
private theorem box5498_8_gram85_checked : box5498_8_gram85.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram85_run box5498_8_gram85_left_eq box5498_8_gram85_right_eq box5498_8_gram86_checked box5498_8_gram89_checked

private def box5498_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram84_right.bind (run row5498Orientation.signs 8 0x3210328621838362863232818231862183218362813286218362816286328621))).map Grid.toRows)
private def box5498_8_gram90_run0 : Option (Grid 12) := box5498_8_gram90_run0Rows.map Grid.ofRows
private theorem box5498_8_gram90_run0_eq : (box5498_8_gram84_right.bind (run row5498Orientation.signs 8 0x3210328621838362863232818231862183218362813286218362816286328621)) = box5498_8_gram90_run0 := by decide +kernel

private def box5498_8_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram90_run0.bind (run row5498Orientation.signs 8 0x32103286218383628632328182318621))).map Grid.toRows)
private def box5498_8_gram90_run8 : Option (Grid 12) := box5498_8_gram90_run8Rows.map Grid.ofRows
private theorem box5498_8_gram90_run8_eq : (box5498_8_gram90_run0.bind (run row5498Orientation.signs 8 0x32103286218383628632328182318621)) = box5498_8_gram90_run8 := by decide +kernel

private theorem box5498_8_gram90_run : box5498_8_gram84_right.bind (run row5498Orientation.signs 16 0x3210328621838362863232818231862183218362813286218362816286328621) = box5498_8_gram90_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x3210328621838362863232818231862183218362813286218362816286328621 box5498_8_gram90_run0_eq (box5498_8_gram90_run8_eq)

def box5498_8_gram90 : Tree 12 := .close 16 0x3210328621838362863232818231862183218362813286218362816286328621
private theorem box5498_8_gram90_checked : box5498_8_gram90.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram90_run (by decide +kernel)

def box5498_8_gram84 : Tree 12 := .split 2 0x86738173 2 8 (-68451477373796) box5498_8_gram85 box5498_8_gram90
private theorem box5498_8_gram84_checked : box5498_8_gram84.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram76_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram84_run box5498_8_gram84_left_eq box5498_8_gram84_right_eq box5498_8_gram85_checked box5498_8_gram90_checked

def box5498_8_gram76 : Tree 12 := .split 18 0x213032106032213032107263326121303210326121303210326121303210326121303210 3 8 (114671920349500) box5498_8_gram77 box5498_8_gram84
theorem box5498_8_gram76_checked : box5498_8_gram76.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram76_run box5498_8_gram76_left_eq box5498_8_gram76_right_eq box5498_8_gram77_checked box5498_8_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
