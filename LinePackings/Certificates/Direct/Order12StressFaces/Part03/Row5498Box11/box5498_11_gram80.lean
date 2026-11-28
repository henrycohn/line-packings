module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box11.Bounds

/-! # Gram checks for row 5498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram0_right.bind (run row5498Orientation.signs 8 0x32107263603221303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5498_11_gram80_run0 : Option (Grid 12) := box5498_11_gram80_run0Rows.map Grid.ofRows
private theorem box5498_11_gram80_run0_eq : (box5498_11_gram0_right.bind (run row5498Orientation.signs 8 0x32107263603221303210326121303210326121303210326121303210326121303210326121303210)) = box5498_11_gram80_run0 := by decide +kernel

private def box5498_11_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram80_run0.bind (run row5498Orientation.signs 8 0x321072636032213032103261213032103261213032103261))).map Grid.toRows)
private def box5498_11_gram80_run8 : Option (Grid 12) := box5498_11_gram80_run8Rows.map Grid.ofRows
private theorem box5498_11_gram80_run8_eq : (box5498_11_gram80_run0.bind (run row5498Orientation.signs 8 0x321072636032213032103261213032103261213032103261)) = box5498_11_gram80_run8 := by decide +kernel

private def box5498_11_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram80_run8.bind (run row5498Orientation.signs 4 0x3210726360322130))).map Grid.toRows)
private def box5498_11_gram80_run16 : Option (Grid 12) := box5498_11_gram80_run16Rows.map Grid.ofRows
private theorem box5498_11_gram80_run16_eq : (box5498_11_gram80_run8.bind (run row5498Orientation.signs 4 0x3210726360322130)) = box5498_11_gram80_run16 := by decide +kernel

private theorem box5498_11_gram80_run : box5498_11_gram0_right.bind (run row5498Orientation.signs 20 0x32107263603221303210326121303210326121303210326121303210326121303210326121303210) = box5498_11_gram80_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x32107263603221303210326121303210326121303210326121303210326121303210326121303210 box5498_11_gram80_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x321072636032213032103261213032103261213032103261 box5498_11_gram80_run8_eq (box5498_11_gram80_run16_eq))

private def box5498_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram80_run16 0 0 3 8 (115052523533644) false).map Grid.toRows)
private def box5498_11_gram80_left : Option (Grid 12) := box5498_11_gram80_leftRows.map Grid.ofRows
private theorem box5498_11_gram80_left_eq : splitChild? row5498Orientation.signs box5498_11_gram80_run16 0 0 3 8 (115052523533644) false = box5498_11_gram80_left := by decide +kernel

private def box5498_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram80_run16 0 0 3 8 (115052523533644) true).map Grid.toRows)
private def box5498_11_gram80_right : Option (Grid 12) := box5498_11_gram80_rightRows.map Grid.ofRows
private theorem box5498_11_gram80_right_eq : splitChild? row5498Orientation.signs box5498_11_gram80_run16 0 0 3 8 (115052523533644) true = box5498_11_gram80_right := by decide +kernel

private def box5498_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram80_left.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_11_gram81_run0 : Option (Grid 12) := box5498_11_gram81_run0Rows.map Grid.ofRows
private theorem box5498_11_gram81_run0_eq : (box5498_11_gram80_left.bind (run row5498Orientation.signs 1 0x8073)) = box5498_11_gram81_run0 := by decide +kernel

private theorem box5498_11_gram81_run : box5498_11_gram80_left.bind (run row5498Orientation.signs 1 0x8073) = box5498_11_gram81_run0 :=
  box5498_11_gram81_run0_eq

private def box5498_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram81_run0 0 0 2 8 (-71177256309251) false).map Grid.toRows)
private def box5498_11_gram81_left : Option (Grid 12) := box5498_11_gram81_leftRows.map Grid.ofRows
private theorem box5498_11_gram81_left_eq : splitChild? row5498Orientation.signs box5498_11_gram81_run0 0 0 2 8 (-71177256309251) false = box5498_11_gram81_left := by decide +kernel

private def box5498_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram81_run0 0 0 2 8 (-71177256309251) true).map Grid.toRows)
private def box5498_11_gram81_right : Option (Grid 12) := box5498_11_gram81_rightRows.map Grid.ofRows
private theorem box5498_11_gram81_right_eq : splitChild? row5498Orientation.signs box5498_11_gram81_run0 0 0 2 8 (-71177256309251) true = box5498_11_gram81_right := by decide +kernel

private def box5498_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram81_left.bind (run row5498Orientation.signs 2 0x72858062))).map Grid.toRows)
private def box5498_11_gram82_run0 : Option (Grid 12) := box5498_11_gram82_run0Rows.map Grid.ofRows
private theorem box5498_11_gram82_run0_eq : (box5498_11_gram81_left.bind (run row5498Orientation.signs 2 0x72858062)) = box5498_11_gram82_run0 := by decide +kernel

private theorem box5498_11_gram82_run : box5498_11_gram81_left.bind (run row5498Orientation.signs 2 0x72858062) = box5498_11_gram82_run0 :=
  box5498_11_gram82_run0_eq

private def box5498_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram82_run0 0 0 3 8 (70274246969371) false).map Grid.toRows)
private def box5498_11_gram82_left : Option (Grid 12) := box5498_11_gram82_leftRows.map Grid.ofRows
private theorem box5498_11_gram82_left_eq : splitChild? row5498Orientation.signs box5498_11_gram82_run0 0 0 3 8 (70274246969371) false = box5498_11_gram82_left := by decide +kernel

private def box5498_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram82_run0 0 0 3 8 (70274246969371) true).map Grid.toRows)
private def box5498_11_gram82_right : Option (Grid 12) := box5498_11_gram82_rightRows.map Grid.ofRows
private theorem box5498_11_gram82_right_eq : splitChild? row5498Orientation.signs box5498_11_gram82_run0 0 0 3 8 (70274246969371) true = box5498_11_gram82_right := by decide +kernel

private def box5498_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram82_left.bind (run row5498Orientation.signs 8 0x3120217332613280728575a4748371838062813221308672438172313280718380738132))).map Grid.toRows)
private def box5498_11_gram83_run0 : Option (Grid 12) := box5498_11_gram83_run0Rows.map Grid.ofRows
private theorem box5498_11_gram83_run0_eq : (box5498_11_gram82_left.bind (run row5498Orientation.signs 8 0x3120217332613280728575a4748371838062813221308672438172313280718380738132)) = box5498_11_gram83_run0 := by decide +kernel

private def box5498_11_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram83_run0.bind (run row5498Orientation.signs 8 0x3120217332613280728575a47483718380628132))).map Grid.toRows)
private def box5498_11_gram83_run8 : Option (Grid 12) := box5498_11_gram83_run8Rows.map Grid.ofRows
private theorem box5498_11_gram83_run8_eq : (box5498_11_gram83_run0.bind (run row5498Orientation.signs 8 0x3120217332613280728575a47483718380628132)) = box5498_11_gram83_run8 := by decide +kernel

private def box5498_11_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram83_run8.bind (run row5498Orientation.signs 2 0x31202173))).map Grid.toRows)
private def box5498_11_gram83_run16 : Option (Grid 12) := box5498_11_gram83_run16Rows.map Grid.ofRows
private theorem box5498_11_gram83_run16_eq : (box5498_11_gram83_run8.bind (run row5498Orientation.signs 2 0x31202173)) = box5498_11_gram83_run16 := by decide +kernel

private theorem box5498_11_gram83_run : box5498_11_gram82_left.bind (run row5498Orientation.signs 18 0x3120217332613280728575a4748371838062813221308672438172313280718380738132) = box5498_11_gram83_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x3120217332613280728575a4748371838062813221308672438172313280718380738132 box5498_11_gram83_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x3120217332613280728575a47483718380628132 box5498_11_gram83_run8_eq (box5498_11_gram83_run16_eq))

def box5498_11_gram83 : Tree 12 := .close 18 0x3120217332613280728575a4748371838062813221308672438172313280718380738132
private theorem box5498_11_gram83_checked : box5498_11_gram83.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram82_left = true :=
  Tree.checkToFrom_close_eq box5498_11_gram83_run (by decide +kernel)

private theorem box5498_11_gram84_run : box5498_11_gram82_right.bind (run row5498Orientation.signs 0 0x0) = box5498_11_gram82_right :=
  run_from_zero row5498Orientation.signs 0 box5498_11_gram82_right

private def box5498_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram82_right 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5498_11_gram84_left : Option (Grid 12) := box5498_11_gram84_leftRows.map Grid.ofRows
private theorem box5498_11_gram84_left_eq : splitChild? row5498Orientation.signs box5498_11_gram82_right 0 0 2 3 (85062988375065) false = box5498_11_gram84_left := by decide +kernel

private def box5498_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram82_right 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5498_11_gram84_right : Option (Grid 12) := box5498_11_gram84_rightRows.map Grid.ofRows
private theorem box5498_11_gram84_right_eq : splitChild? row5498Orientation.signs box5498_11_gram82_right 0 0 2 3 (85062988375065) true = box5498_11_gram84_right := by decide +kernel

private def box5498_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram84_left.bind (run row5498Orientation.signs 8 0x2087728572838273708280628632326182317231803183217183216381322130))).map Grid.toRows)
private def box5498_11_gram85_run0 : Option (Grid 12) := box5498_11_gram85_run0Rows.map Grid.ofRows
private theorem box5498_11_gram85_run0_eq : (box5498_11_gram84_left.bind (run row5498Orientation.signs 8 0x2087728572838273708280628632326182317231803183217183216381322130)) = box5498_11_gram85_run0 := by decide +kernel

private def box5498_11_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram85_run0.bind (run row5498Orientation.signs 8 0x20877285728382737082806286323261))).map Grid.toRows)
private def box5498_11_gram85_run8 : Option (Grid 12) := box5498_11_gram85_run8Rows.map Grid.ofRows
private theorem box5498_11_gram85_run8_eq : (box5498_11_gram85_run0.bind (run row5498Orientation.signs 8 0x20877285728382737082806286323261)) = box5498_11_gram85_run8 := by decide +kernel

private theorem box5498_11_gram85_run : box5498_11_gram84_left.bind (run row5498Orientation.signs 16 0x2087728572838273708280628632326182317231803183217183216381322130) = box5498_11_gram85_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x2087728572838273708280628632326182317231803183217183216381322130 box5498_11_gram85_run0_eq (box5498_11_gram85_run8_eq)

def box5498_11_gram85 : Tree 12 := .close 16 0x2087728572838273708280628632326182317231803183217183216381322130
private theorem box5498_11_gram85_checked : box5498_11_gram85.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram84_left = true :=
  Tree.checkToFrom_close_eq box5498_11_gram85_run (by decide +kernel)

private def box5498_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram84_right.bind (run row5498Orientation.signs 8 0x32102183832121303210816286322130))).map Grid.toRows)
private def box5498_11_gram86_run0 : Option (Grid 12) := box5498_11_gram86_run0Rows.map Grid.ofRows
private theorem box5498_11_gram86_run0_eq : (box5498_11_gram84_right.bind (run row5498Orientation.signs 8 0x32102183832121303210816286322130)) = box5498_11_gram86_run0 := by decide +kernel

private theorem box5498_11_gram86_run : box5498_11_gram84_right.bind (run row5498Orientation.signs 8 0x32102183832121303210816286322130) = box5498_11_gram86_run0 :=
  box5498_11_gram86_run0_eq

def box5498_11_gram86 : Tree 12 := .close 8 0x32102183832121303210816286322130
private theorem box5498_11_gram86_checked : box5498_11_gram86.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram86_run (by decide +kernel)

def box5498_11_gram84 : Tree 12 := .split 0 0x0 2 3 (85062988375065) box5498_11_gram85 box5498_11_gram86
private theorem box5498_11_gram84_checked : box5498_11_gram84.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram82_right = true :=
  Tree.checkToFrom_split_eq box5498_11_gram84_run box5498_11_gram84_left_eq box5498_11_gram84_right_eq box5498_11_gram85_checked box5498_11_gram86_checked

def box5498_11_gram82 : Tree 12 := .split 2 0x72858062 3 8 (70274246969371) box5498_11_gram83 box5498_11_gram84
private theorem box5498_11_gram82_checked : box5498_11_gram82.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram82_run box5498_11_gram82_left_eq box5498_11_gram82_right_eq box5498_11_gram83_checked box5498_11_gram84_checked

private def box5498_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram81_right.bind (run row5498Orientation.signs 8 0x83418130832080738321837081308052506265828621))).map Grid.toRows)
private def box5498_11_gram87_run0 : Option (Grid 12) := box5498_11_gram87_run0Rows.map Grid.ofRows
private theorem box5498_11_gram87_run0_eq : (box5498_11_gram81_right.bind (run row5498Orientation.signs 8 0x83418130832080738321837081308052506265828621)) = box5498_11_gram87_run0 := by decide +kernel

private def box5498_11_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram87_run0.bind (run row5498Orientation.signs 3 0x834181308320))).map Grid.toRows)
private def box5498_11_gram87_run8 : Option (Grid 12) := box5498_11_gram87_run8Rows.map Grid.ofRows
private theorem box5498_11_gram87_run8_eq : (box5498_11_gram87_run0.bind (run row5498Orientation.signs 3 0x834181308320)) = box5498_11_gram87_run8 := by decide +kernel

private theorem box5498_11_gram87_run : box5498_11_gram81_right.bind (run row5498Orientation.signs 11 0x83418130832080738321837081308052506265828621) = box5498_11_gram87_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x83418130832080738321837081308052506265828621 box5498_11_gram87_run0_eq (box5498_11_gram87_run8_eq)

def box5498_11_gram87 : Tree 12 := .close 11 0x83418130832080738321837081308052506265828621
private theorem box5498_11_gram87_checked : box5498_11_gram87.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram87_run (by decide +kernel)

def box5498_11_gram81 : Tree 12 := .split 1 0x8073 2 8 (-71177256309251) box5498_11_gram82 box5498_11_gram87
private theorem box5498_11_gram81_checked : box5498_11_gram81.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram81_run box5498_11_gram81_left_eq box5498_11_gram81_right_eq box5498_11_gram82_checked box5498_11_gram87_checked

private def box5498_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram80_right.bind (run row5498Orientation.signs 1 0x8173))).map Grid.toRows)
private def box5498_11_gram88_run0 : Option (Grid 12) := box5498_11_gram88_run0Rows.map Grid.ofRows
private theorem box5498_11_gram88_run0_eq : (box5498_11_gram80_right.bind (run row5498Orientation.signs 1 0x8173)) = box5498_11_gram88_run0 := by decide +kernel

private theorem box5498_11_gram88_run : box5498_11_gram80_right.bind (run row5498Orientation.signs 1 0x8173) = box5498_11_gram88_run0 :=
  box5498_11_gram88_run0_eq

private def box5498_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram88_run0 0 0 2 8 (-71177256309251) false).map Grid.toRows)
private def box5498_11_gram88_left : Option (Grid 12) := box5498_11_gram88_leftRows.map Grid.ofRows
private theorem box5498_11_gram88_left_eq : splitChild? row5498Orientation.signs box5498_11_gram88_run0 0 0 2 8 (-71177256309251) false = box5498_11_gram88_left := by decide +kernel

private def box5498_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram88_run0 0 0 2 8 (-71177256309251) true).map Grid.toRows)
private def box5498_11_gram88_right : Option (Grid 12) := box5498_11_gram88_rightRows.map Grid.ofRows
private theorem box5498_11_gram88_right_eq : splitChild? row5498Orientation.signs box5498_11_gram88_run0 0 0 2 8 (-71177256309251) true = box5498_11_gram88_right := by decide +kernel

private def box5498_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram88_left.bind (run row5498Orientation.signs 1 0x7285))).map Grid.toRows)
private def box5498_11_gram89_run0 : Option (Grid 12) := box5498_11_gram89_run0Rows.map Grid.ofRows
private theorem box5498_11_gram89_run0_eq : (box5498_11_gram88_left.bind (run row5498Orientation.signs 1 0x7285)) = box5498_11_gram89_run0 := by decide +kernel

private theorem box5498_11_gram89_run : box5498_11_gram88_left.bind (run row5498Orientation.signs 1 0x7285) = box5498_11_gram89_run0 :=
  box5498_11_gram89_run0_eq

private def box5498_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram89_run0 0 0 3 8 (159830800097917) false).map Grid.toRows)
private def box5498_11_gram89_left : Option (Grid 12) := box5498_11_gram89_leftRows.map Grid.ofRows
private theorem box5498_11_gram89_left_eq : splitChild? row5498Orientation.signs box5498_11_gram89_run0 0 0 3 8 (159830800097917) false = box5498_11_gram89_left := by decide +kernel

private def box5498_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram89_run0 0 0 3 8 (159830800097917) true).map Grid.toRows)
private def box5498_11_gram89_right : Option (Grid 12) := box5498_11_gram89_rightRows.map Grid.ofRows
private theorem box5498_11_gram89_right_eq : splitChild? row5498Orientation.signs box5498_11_gram89_run0 0 0 3 8 (159830800097917) true = box5498_11_gram89_right := by decide +kernel

private theorem box5498_11_gram90_run : box5498_11_gram89_left.bind (run row5498Orientation.signs 0 0x0) = box5498_11_gram89_left :=
  run_from_zero row5498Orientation.signs 0 box5498_11_gram89_left

private def box5498_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram89_left 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5498_11_gram90_left : Option (Grid 12) := box5498_11_gram90_leftRows.map Grid.ofRows
private theorem box5498_11_gram90_left_eq : splitChild? row5498Orientation.signs box5498_11_gram89_left 0 0 2 3 (85062988375065) false = box5498_11_gram90_left := by decide +kernel

private def box5498_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_11_gram89_left 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5498_11_gram90_right : Option (Grid 12) := box5498_11_gram90_rightRows.map Grid.ofRows
private theorem box5498_11_gram90_right_eq : splitChild? row5498Orientation.signs box5498_11_gram89_left 0 0 2 3 (85062988375065) true = box5498_11_gram90_right := by decide +kernel

private def box5498_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram90_left.bind (run row5498Orientation.signs 8 0x83212130328772838162863272312130))).map Grid.toRows)
private def box5498_11_gram91_run0 : Option (Grid 12) := box5498_11_gram91_run0Rows.map Grid.ofRows
private theorem box5498_11_gram91_run0_eq : (box5498_11_gram90_left.bind (run row5498Orientation.signs 8 0x83212130328772838162863272312130)) = box5498_11_gram91_run0 := by decide +kernel

private theorem box5498_11_gram91_run : box5498_11_gram90_left.bind (run row5498Orientation.signs 8 0x83212130328772838162863272312130) = box5498_11_gram91_run0 :=
  box5498_11_gram91_run0_eq

def box5498_11_gram91 : Tree 12 := .close 8 0x83212130328772838162863272312130
private theorem box5498_11_gram91_checked : box5498_11_gram91.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box5498_11_gram91_run (by decide +kernel)

private def box5498_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram90_right.bind (run row5498Orientation.signs 8 0x80638621832121303210816286322130))).map Grid.toRows)
private def box5498_11_gram92_run0 : Option (Grid 12) := box5498_11_gram92_run0Rows.map Grid.ofRows
private theorem box5498_11_gram92_run0_eq : (box5498_11_gram90_right.bind (run row5498Orientation.signs 8 0x80638621832121303210816286322130)) = box5498_11_gram92_run0 := by decide +kernel

private theorem box5498_11_gram92_run : box5498_11_gram90_right.bind (run row5498Orientation.signs 8 0x80638621832121303210816286322130) = box5498_11_gram92_run0 :=
  box5498_11_gram92_run0_eq

def box5498_11_gram92 : Tree 12 := .close 8 0x80638621832121303210816286322130
private theorem box5498_11_gram92_checked : box5498_11_gram92.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram92_run (by decide +kernel)

def box5498_11_gram90 : Tree 12 := .split 0 0x0 2 3 (85062988375065) box5498_11_gram91 box5498_11_gram92
private theorem box5498_11_gram90_checked : box5498_11_gram90.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram89_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram90_run box5498_11_gram90_left_eq box5498_11_gram90_right_eq box5498_11_gram91_checked box5498_11_gram92_checked

private def box5498_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram89_right.bind (run row5498Orientation.signs 8 0x7420421042b872857584b28340317480b470b06380627481438180314031b3874387718381628631))).map Grid.toRows)
private def box5498_11_gram93_run0 : Option (Grid 12) := box5498_11_gram93_run0Rows.map Grid.ofRows
private theorem box5498_11_gram93_run0_eq : (box5498_11_gram89_right.bind (run row5498Orientation.signs 8 0x7420421042b872857584b28340317480b470b06380627481438180314031b3874387718381628631)) = box5498_11_gram93_run0 := by decide +kernel

private def box5498_11_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram93_run0.bind (run row5498Orientation.signs 8 0x7420421042b872857584b28340317480b470b06380627481))).map Grid.toRows)
private def box5498_11_gram93_run8 : Option (Grid 12) := box5498_11_gram93_run8Rows.map Grid.ofRows
private theorem box5498_11_gram93_run8_eq : (box5498_11_gram93_run0.bind (run row5498Orientation.signs 8 0x7420421042b872857584b28340317480b470b06380627481)) = box5498_11_gram93_run8 := by decide +kernel

private def box5498_11_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram93_run8.bind (run row5498Orientation.signs 4 0x7420421042b87285))).map Grid.toRows)
private def box5498_11_gram93_run16 : Option (Grid 12) := box5498_11_gram93_run16Rows.map Grid.ofRows
private theorem box5498_11_gram93_run16_eq : (box5498_11_gram93_run8.bind (run row5498Orientation.signs 4 0x7420421042b87285)) = box5498_11_gram93_run16 := by decide +kernel

private theorem box5498_11_gram93_run : box5498_11_gram89_right.bind (run row5498Orientation.signs 20 0x7420421042b872857584b28340317480b470b06380627481438180314031b3874387718381628631) = box5498_11_gram93_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x7420421042b872857584b28340317480b470b06380627481438180314031b3874387718381628631 box5498_11_gram93_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x7420421042b872857584b28340317480b470b06380627481 box5498_11_gram93_run8_eq (box5498_11_gram93_run16_eq))

def box5498_11_gram93 : Tree 12 := .close 20 0x7420421042b872857584b28340317480b470b06380627481438180314031b3874387718381628631
private theorem box5498_11_gram93_checked : box5498_11_gram93.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram93_run (by decide +kernel)

def box5498_11_gram89 : Tree 12 := .split 1 0x7285 3 8 (159830800097917) box5498_11_gram90 box5498_11_gram93
private theorem box5498_11_gram89_checked : box5498_11_gram89.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram88_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram89_run box5498_11_gram89_left_eq box5498_11_gram89_right_eq box5498_11_gram90_checked box5498_11_gram93_checked

private def box5498_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram88_right.bind (run row5498Orientation.signs 8 0x832132808130213032868362806280318321863081308620806280318321863081306082836280628031862183218630608283628052863281328031862183218362506281328621832165828362813286218362816286328621))).map Grid.toRows)
private def box5498_11_gram94_run0 : Option (Grid 12) := box5498_11_gram94_run0Rows.map Grid.ofRows
private theorem box5498_11_gram94_run0_eq : (box5498_11_gram88_right.bind (run row5498Orientation.signs 8 0x832132808130213032868362806280318321863081308620806280318321863081306082836280628031862183218630608283628052863281328031862183218362506281328621832165828362813286218362816286328621)) = box5498_11_gram94_run0 := by decide +kernel

private def box5498_11_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram94_run0.bind (run row5498Orientation.signs 8 0x8321328081302130328683628062803183218630813086208062803183218630813060828362806280318621832186306082836280528632813280318621832183625062813286218321))).map Grid.toRows)
private def box5498_11_gram94_run8 : Option (Grid 12) := box5498_11_gram94_run8Rows.map Grid.ofRows
private theorem box5498_11_gram94_run8_eq : (box5498_11_gram94_run0.bind (run row5498Orientation.signs 8 0x8321328081302130328683628062803183218630813086208062803183218630813060828362806280318621832186306082836280528632813280318621832183625062813286218321)) = box5498_11_gram94_run8 := by decide +kernel

private def box5498_11_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram94_run8.bind (run row5498Orientation.signs 8 0x83213280813021303286836280628031832186308130862080628031832186308130608283628062803186218321863060828362805286328132))).map Grid.toRows)
private def box5498_11_gram94_run16 : Option (Grid 12) := box5498_11_gram94_run16Rows.map Grid.ofRows
private theorem box5498_11_gram94_run16_eq : (box5498_11_gram94_run8.bind (run row5498Orientation.signs 8 0x83213280813021303286836280628031832186308130862080628031832186308130608283628062803186218321863060828362805286328132)) = box5498_11_gram94_run16 := by decide +kernel

private def box5498_11_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram94_run16.bind (run row5498Orientation.signs 8 0x832132808130213032868362806280318321863081308620806280318321863081306082836280628031))).map Grid.toRows)
private def box5498_11_gram94_run24 : Option (Grid 12) := box5498_11_gram94_run24Rows.map Grid.ofRows
private theorem box5498_11_gram94_run24_eq : (box5498_11_gram94_run16.bind (run row5498Orientation.signs 8 0x832132808130213032868362806280318321863081308620806280318321863081306082836280628031)) = box5498_11_gram94_run24 := by decide +kernel

private def box5498_11_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram94_run24.bind (run row5498Orientation.signs 8 0x8321328081302130328683628062803183218630813086208062))).map Grid.toRows)
private def box5498_11_gram94_run32 : Option (Grid 12) := box5498_11_gram94_run32Rows.map Grid.ofRows
private theorem box5498_11_gram94_run32_eq : (box5498_11_gram94_run24.bind (run row5498Orientation.signs 8 0x8321328081302130328683628062803183218630813086208062)) = box5498_11_gram94_run32 := by decide +kernel

private def box5498_11_gram94_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_11_gram94_run32.bind (run row5498Orientation.signs 5 0x83213280813021303286))).map Grid.toRows)
private def box5498_11_gram94_run40 : Option (Grid 12) := box5498_11_gram94_run40Rows.map Grid.ofRows
private theorem box5498_11_gram94_run40_eq : (box5498_11_gram94_run32.bind (run row5498Orientation.signs 5 0x83213280813021303286)) = box5498_11_gram94_run40 := by decide +kernel

private theorem box5498_11_gram94_run : box5498_11_gram88_right.bind (run row5498Orientation.signs 45 0x832132808130213032868362806280318321863081308620806280318321863081306082836280628031862183218630608283628052863281328031862183218362506281328621832165828362813286218362816286328621) = box5498_11_gram94_run40 :=
  run_from_eq row5498Orientation.signs 8 37 0x832132808130213032868362806280318321863081308620806280318321863081306082836280628031862183218630608283628052863281328031862183218362506281328621832165828362813286218362816286328621 box5498_11_gram94_run0_eq (run_from_eq row5498Orientation.signs 8 29 0x8321328081302130328683628062803183218630813086208062803183218630813060828362806280318621832186306082836280528632813280318621832183625062813286218321 box5498_11_gram94_run8_eq (run_from_eq row5498Orientation.signs 8 21 0x83213280813021303286836280628031832186308130862080628031832186308130608283628062803186218321863060828362805286328132 box5498_11_gram94_run16_eq (run_from_eq row5498Orientation.signs 8 13 0x832132808130213032868362806280318321863081308620806280318321863081306082836280628031 box5498_11_gram94_run24_eq (run_from_eq row5498Orientation.signs 8 5 0x8321328081302130328683628062803183218630813086208062 box5498_11_gram94_run32_eq (box5498_11_gram94_run40_eq)))))

def box5498_11_gram94 : Tree 12 := .close 45 0x832132808130213032868362806280318321863081308620806280318321863081306082836280628031862183218630608283628052863281328031862183218362506281328621832165828362813286218362816286328621
private theorem box5498_11_gram94_checked : box5498_11_gram94.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram88_right = true :=
  Tree.checkToFrom_close_eq box5498_11_gram94_run (by decide +kernel)

def box5498_11_gram88 : Tree 12 := .split 1 0x8173 2 8 (-71177256309251) box5498_11_gram89 box5498_11_gram94
private theorem box5498_11_gram88_checked : box5498_11_gram88.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram80_right = true :=
  Tree.checkToFrom_split_eq box5498_11_gram88_run box5498_11_gram88_left_eq box5498_11_gram88_right_eq box5498_11_gram89_checked box5498_11_gram94_checked

def box5498_11_gram80 : Tree 12 := .split 20 0x32107263603221303210326121303210326121303210326121303210326121303210326121303210 3 8 (115052523533644) box5498_11_gram81 box5498_11_gram88
theorem box5498_11_gram80_checked : box5498_11_gram80.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_11_gram80_run box5498_11_gram80_left_eq box5498_11_gram80_right_eq box5498_11_gram81_checked box5498_11_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
