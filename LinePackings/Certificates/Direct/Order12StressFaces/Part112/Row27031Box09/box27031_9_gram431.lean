module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds

/-! # Gram checks for row 27031 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_9_gram431_run : box27031_9_gram357_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram357_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram357_right

private def box27031_9_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram357_right 0 0 0 7 (89857128353245) false).map Grid.toRows)
private def box27031_9_gram431_left : Option (Grid 12) := box27031_9_gram431_leftRows.map Grid.ofRows
private theorem box27031_9_gram431_left_eq : splitChild? row27031Orientation.signs box27031_9_gram357_right 0 0 0 7 (89857128353245) false = box27031_9_gram431_left := by decide +kernel

private def box27031_9_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram357_right 0 0 0 7 (89857128353245) true).map Grid.toRows)
private def box27031_9_gram431_right : Option (Grid 12) := box27031_9_gram431_rightRows.map Grid.ofRows
private theorem box27031_9_gram431_right_eq : splitChild? row27031Orientation.signs box27031_9_gram357_right 0 0 0 7 (89857128353245) true = box27031_9_gram431_right := by decide +kernel

private theorem box27031_9_gram432_run : box27031_9_gram431_left.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram431_left :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram431_left

private def box27031_9_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram431_left 0 0 0 10 (27491077719765) false).map Grid.toRows)
private def box27031_9_gram432_left : Option (Grid 12) := box27031_9_gram432_leftRows.map Grid.ofRows
private theorem box27031_9_gram432_left_eq : splitChild? row27031Orientation.signs box27031_9_gram431_left 0 0 0 10 (27491077719765) false = box27031_9_gram432_left := by decide +kernel

private def box27031_9_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram431_left 0 0 0 10 (27491077719765) true).map Grid.toRows)
private def box27031_9_gram432_right : Option (Grid 12) := box27031_9_gram432_rightRows.map Grid.ofRows
private theorem box27031_9_gram432_right_eq : splitChild? row27031Orientation.signs box27031_9_gram431_left 0 0 0 10 (27491077719765) true = box27031_9_gram432_right := by decide +kernel

private def box27031_9_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram432_left.bind (run row27031Orientation.signs 3 0x87a080a3a430))).map Grid.toRows)
private def box27031_9_gram433_run0 : Option (Grid 12) := box27031_9_gram433_run0Rows.map Grid.ofRows
private theorem box27031_9_gram433_run0_eq : (box27031_9_gram432_left.bind (run row27031Orientation.signs 3 0x87a080a3a430)) = box27031_9_gram433_run0 := by decide +kernel

private theorem box27031_9_gram433_run : box27031_9_gram432_left.bind (run row27031Orientation.signs 3 0x87a080a3a430) = box27031_9_gram433_run0 :=
  box27031_9_gram433_run0_eq

private def box27031_9_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram433_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box27031_9_gram433_left : Option (Grid 12) := box27031_9_gram433_leftRows.map Grid.ofRows
private theorem box27031_9_gram433_left_eq : splitChild? row27031Orientation.signs box27031_9_gram433_run0 0 0 4 7 (-69358615698396) false = box27031_9_gram433_left := by decide +kernel

private def box27031_9_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram433_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box27031_9_gram433_right : Option (Grid 12) := box27031_9_gram433_rightRows.map Grid.ofRows
private theorem box27031_9_gram433_right_eq : splitChild? row27031Orientation.signs box27031_9_gram433_run0 0 0 4 7 (-69358615698396) true = box27031_9_gram433_right := by decide +kernel

private def box27031_9_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram433_left.bind (run row27031Orientation.signs 32 0x7094907274a092a790a470a4a974a2744231a4802180a27082708740321090a770a4a9748273804387a084a074a0a480804384a0a480804384a0804384a0847073404210734187a071407130213080a373a032a0a340a49742a0a4707340))).map Grid.toRows)
private def box27031_9_gram434_run0 : Option (Grid 12) := box27031_9_gram434_run0Rows.map Grid.ofRows
private theorem box27031_9_gram434_run0_eq : (box27031_9_gram433_left.bind (run row27031Orientation.signs 32 0x7094907274a092a790a470a4a974a2744231a4802180a27082708740321090a770a4a9748273804387a084a074a0a480804384a0a480804384a0804384a0847073404210734187a071407130213080a373a032a0a340a49742a0a4707340)) = box27031_9_gram434_run0 := by decide +kernel

private def box27031_9_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram434_run0.bind (run row27031Orientation.signs 15 0x7094907274a092a790a470a4a974a2744231a4802180a270827087403210))).map Grid.toRows)
private def box27031_9_gram434_run32 : Option (Grid 12) := box27031_9_gram434_run32Rows.map Grid.ofRows
private theorem box27031_9_gram434_run32_eq : (box27031_9_gram434_run0.bind (run row27031Orientation.signs 15 0x7094907274a092a790a470a4a974a2744231a4802180a270827087403210)) = box27031_9_gram434_run32 := by decide +kernel

private theorem box27031_9_gram434_run : box27031_9_gram433_left.bind (run row27031Orientation.signs 47 0x7094907274a092a790a470a4a974a2744231a4802180a27082708740321090a770a4a9748273804387a084a074a0a480804384a0a480804384a0804384a0847073404210734187a071407130213080a373a032a0a340a49742a0a4707340) = box27031_9_gram434_run32 :=
  run_from_eq row27031Orientation.signs 32 15 0x7094907274a092a790a470a4a974a2744231a4802180a27082708740321090a770a4a9748273804387a084a074a0a480804384a0a480804384a0804384a0847073404210734187a071407130213080a373a032a0a340a49742a0a4707340 box27031_9_gram434_run0_eq (box27031_9_gram434_run32_eq)

def box27031_9_gram434 : Tree 12 := .close 47 0x7094907274a092a790a470a4a974a2744231a4802180a27082708740321090a770a4a9748273804387a084a074a0a480804384a0a480804384a0804384a0847073404210734187a071407130213080a373a032a0a340a49742a0a4707340
private theorem box27031_9_gram434_checked : box27031_9_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram433_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram434_run (by decide +kernel)

private def box27031_9_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram433_right.bind (run row27031Orientation.signs 16 0x40a880a4a483804384708740a340a310804387a08470a1408043a47084708740))).map Grid.toRows)
private def box27031_9_gram435_run0 : Option (Grid 12) := box27031_9_gram435_run0Rows.map Grid.ofRows
private theorem box27031_9_gram435_run0_eq : (box27031_9_gram433_right.bind (run row27031Orientation.signs 16 0x40a880a4a483804384708740a340a310804387a08470a1408043a47084708740)) = box27031_9_gram435_run0 := by decide +kernel

private theorem box27031_9_gram435_run : box27031_9_gram433_right.bind (run row27031Orientation.signs 16 0x40a880a4a483804384708740a340a310804387a08470a1408043a47084708740) = box27031_9_gram435_run0 :=
  box27031_9_gram435_run0_eq

def box27031_9_gram435 : Tree 12 := .close 16 0x40a880a4a483804384708740a340a310804387a08470a1408043a47084708740
private theorem box27031_9_gram435_checked : box27031_9_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram433_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram435_run (by decide +kernel)

def box27031_9_gram433 : Tree 12 := .split 3 0x87a080a3a430 4 7 (-69358615698396) box27031_9_gram434 box27031_9_gram435
private theorem box27031_9_gram433_checked : box27031_9_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram432_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram433_run box27031_9_gram433_left_eq box27031_9_gram433_right_eq box27031_9_gram434_checked box27031_9_gram435_checked

private def box27031_9_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram432_right.bind (run row27031Orientation.signs 7 0x3210712021303210213032a0a430))).map Grid.toRows)
private def box27031_9_gram436_run0 : Option (Grid 12) := box27031_9_gram436_run0Rows.map Grid.ofRows
private theorem box27031_9_gram436_run0_eq : (box27031_9_gram432_right.bind (run row27031Orientation.signs 7 0x3210712021303210213032a0a430)) = box27031_9_gram436_run0 := by decide +kernel

private theorem box27031_9_gram436_run : box27031_9_gram432_right.bind (run row27031Orientation.signs 7 0x3210712021303210213032a0a430) = box27031_9_gram436_run0 :=
  box27031_9_gram436_run0_eq

private def box27031_9_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram436_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box27031_9_gram436_left : Option (Grid 12) := box27031_9_gram436_leftRows.map Grid.ofRows
private theorem box27031_9_gram436_left_eq : splitChild? row27031Orientation.signs box27031_9_gram436_run0 0 0 4 7 (-69358615698396) false = box27031_9_gram436_left := by decide +kernel

private def box27031_9_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram436_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box27031_9_gram436_right : Option (Grid 12) := box27031_9_gram436_rightRows.map Grid.ofRows
private theorem box27031_9_gram436_right_eq : splitChild? row27031Orientation.signs box27031_9_gram436_run0 0 0 4 7 (-69358615698396) true = box27031_9_gram436_right := by decide +kernel

private def box27031_9_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram436_left.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_9_gram437_run0 : Option (Grid 12) := box27031_9_gram437_run0Rows.map Grid.ofRows
private theorem box27031_9_gram437_run0_eq : (box27031_9_gram436_left.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_9_gram437_run0 := by decide +kernel

private theorem box27031_9_gram437_run : box27031_9_gram436_left.bind (run row27031Orientation.signs 2 0x73417140) = box27031_9_gram437_run0 :=
  box27031_9_gram437_run0_eq

private def box27031_9_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram437_run0 0 0 0 7 (56587267607579) false).map Grid.toRows)
private def box27031_9_gram437_left : Option (Grid 12) := box27031_9_gram437_leftRows.map Grid.ofRows
private theorem box27031_9_gram437_left_eq : splitChild? row27031Orientation.signs box27031_9_gram437_run0 0 0 0 7 (56587267607579) false = box27031_9_gram437_left := by decide +kernel

private def box27031_9_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram437_run0 0 0 0 7 (56587267607579) true).map Grid.toRows)
private def box27031_9_gram437_right : Option (Grid 12) := box27031_9_gram437_rightRows.map Grid.ofRows
private theorem box27031_9_gram437_right_eq : splitChild? row27031Orientation.signs box27031_9_gram437_run0 0 0 0 7 (56587267607579) true = box27031_9_gram437_right := by decide +kernel

private def box27031_9_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram437_left.bind (run row27031Orientation.signs 32 0x3194917493729231734032402140423074207320712032104297917471427032934192314231324021307420429792749174934142313240714021307420321042979274917442317130213074207320321042979274423121303210213032102130327073407140))).map Grid.toRows)
private def box27031_9_gram438_run0 : Option (Grid 12) := box27031_9_gram438_run0Rows.map Grid.ofRows
private theorem box27031_9_gram438_run0_eq : (box27031_9_gram437_left.bind (run row27031Orientation.signs 32 0x3194917493729231734032402140423074207320712032104297917471427032934192314231324021307420429792749174934142313240714021307420321042979274917442317130213074207320321042979274423121303210213032102130327073407140)) = box27031_9_gram438_run0 := by decide +kernel

private def box27031_9_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram438_run0.bind (run row27031Orientation.signs 20 0x31949174937292317340324021404230742073207120321042979174714270329341923142313240))).map Grid.toRows)
private def box27031_9_gram438_run32 : Option (Grid 12) := box27031_9_gram438_run32Rows.map Grid.ofRows
private theorem box27031_9_gram438_run32_eq : (box27031_9_gram438_run0.bind (run row27031Orientation.signs 20 0x31949174937292317340324021404230742073207120321042979174714270329341923142313240)) = box27031_9_gram438_run32 := by decide +kernel

private theorem box27031_9_gram438_run : box27031_9_gram437_left.bind (run row27031Orientation.signs 52 0x3194917493729231734032402140423074207320712032104297917471427032934192314231324021307420429792749174934142313240714021307420321042979274917442317130213074207320321042979274423121303210213032102130327073407140) = box27031_9_gram438_run32 :=
  run_from_eq row27031Orientation.signs 32 20 0x3194917493729231734032402140423074207320712032104297917471427032934192314231324021307420429792749174934142313240714021307420321042979274917442317130213074207320321042979274423121303210213032102130327073407140 box27031_9_gram438_run0_eq (box27031_9_gram438_run32_eq)

def box27031_9_gram438 : Tree 12 := .close 52 0x3194917493729231734032402140423074207320712032104297917471427032934192314231324021307420429792749174934142313240714021307420321042979274917442317130213074207320321042979274423121303210213032102130327073407140
private theorem box27031_9_gram438_checked : box27031_9_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram437_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram438_run (by decide +kernel)

private def box27031_9_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram437_right.bind (run row27031Orientation.signs 8 0x32102130321021303210213032707340))).map Grid.toRows)
private def box27031_9_gram439_run0 : Option (Grid 12) := box27031_9_gram439_run0Rows.map Grid.ofRows
private theorem box27031_9_gram439_run0_eq : (box27031_9_gram437_right.bind (run row27031Orientation.signs 8 0x32102130321021303210213032707340)) = box27031_9_gram439_run0 := by decide +kernel

private theorem box27031_9_gram439_run : box27031_9_gram437_right.bind (run row27031Orientation.signs 8 0x32102130321021303210213032707340) = box27031_9_gram439_run0 :=
  box27031_9_gram439_run0_eq

private def box27031_9_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram439_run0 0 0 0 10 (50988409712526) false).map Grid.toRows)
private def box27031_9_gram439_left : Option (Grid 12) := box27031_9_gram439_leftRows.map Grid.ofRows
private theorem box27031_9_gram439_left_eq : splitChild? row27031Orientation.signs box27031_9_gram439_run0 0 0 0 10 (50988409712526) false = box27031_9_gram439_left := by decide +kernel

private def box27031_9_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram439_run0 0 0 0 10 (50988409712526) true).map Grid.toRows)
private def box27031_9_gram439_right : Option (Grid 12) := box27031_9_gram439_rightRows.map Grid.ofRows
private theorem box27031_9_gram439_right_eq : splitChild? row27031Orientation.signs box27031_9_gram439_run0 0 0 0 10 (50988409712526) true = box27031_9_gram439_right := by decide +kernel

private def box27031_9_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram439_left.bind (run row27031Orientation.signs 3 0x42a0a470a270))).map Grid.toRows)
private def box27031_9_gram440_run0 : Option (Grid 12) := box27031_9_gram440_run0Rows.map Grid.ofRows
private theorem box27031_9_gram440_run0_eq : (box27031_9_gram439_left.bind (run row27031Orientation.signs 3 0x42a0a470a270)) = box27031_9_gram440_run0 := by decide +kernel

private theorem box27031_9_gram440_run : box27031_9_gram439_left.bind (run row27031Orientation.signs 3 0x42a0a470a270) = box27031_9_gram440_run0 :=
  box27031_9_gram440_run0_eq

private def box27031_9_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram440_run0 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box27031_9_gram440_left : Option (Grid 12) := box27031_9_gram440_leftRows.map Grid.ofRows
private theorem box27031_9_gram440_left_eq : splitChild? row27031Orientation.signs box27031_9_gram440_run0 0 0 4 7 (-92379220116637) false = box27031_9_gram440_left := by decide +kernel

private def box27031_9_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram440_run0 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box27031_9_gram440_right : Option (Grid 12) := box27031_9_gram440_rightRows.map Grid.ofRows
private theorem box27031_9_gram440_right_eq : splitChild? row27031Orientation.signs box27031_9_gram440_run0 0 0 4 7 (-92379220116637) true = box27031_9_gram440_right := by decide +kernel

private def box27031_9_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram440_left.bind (run row27031Orientation.signs 10 0x709490749043907292a19341a140a97491747140))).map Grid.toRows)
private def box27031_9_gram441_run0 : Option (Grid 12) := box27031_9_gram441_run0Rows.map Grid.ofRows
private theorem box27031_9_gram441_run0_eq : (box27031_9_gram440_left.bind (run row27031Orientation.signs 10 0x709490749043907292a19341a140a97491747140)) = box27031_9_gram441_run0 := by decide +kernel

private theorem box27031_9_gram441_run : box27031_9_gram440_left.bind (run row27031Orientation.signs 10 0x709490749043907292a19341a140a97491747140) = box27031_9_gram441_run0 :=
  box27031_9_gram441_run0_eq

def box27031_9_gram441 : Tree 12 := .close 10 0x709490749043907292a19341a140a97491747140
private theorem box27031_9_gram441_checked : box27031_9_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram440_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram441_run (by decide +kernel)

private def box27031_9_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram440_right.bind (run row27031Orientation.signs 21 0x914393729172927193419241324071402140742092a74297a9749274917442a0a4704270327073407140))).map Grid.toRows)
private def box27031_9_gram442_run0 : Option (Grid 12) := box27031_9_gram442_run0Rows.map Grid.ofRows
private theorem box27031_9_gram442_run0_eq : (box27031_9_gram440_right.bind (run row27031Orientation.signs 21 0x914393729172927193419241324071402140742092a74297a9749274917442a0a4704270327073407140)) = box27031_9_gram442_run0 := by decide +kernel

private theorem box27031_9_gram442_run : box27031_9_gram440_right.bind (run row27031Orientation.signs 21 0x914393729172927193419241324071402140742092a74297a9749274917442a0a4704270327073407140) = box27031_9_gram442_run0 :=
  box27031_9_gram442_run0_eq

def box27031_9_gram442 : Tree 12 := .close 21 0x914393729172927193419241324071402140742092a74297a9749274917442a0a4704270327073407140
private theorem box27031_9_gram442_checked : box27031_9_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram440_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram442_run (by decide +kernel)

def box27031_9_gram440 : Tree 12 := .split 3 0x42a0a470a270 4 7 (-92379220116637) box27031_9_gram441 box27031_9_gram442
private theorem box27031_9_gram440_checked : box27031_9_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram439_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram440_run box27031_9_gram440_left_eq box27031_9_gram440_right_eq box27031_9_gram441_checked box27031_9_gram442_checked

private def box27031_9_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram439_right.bind (run row27031Orientation.signs 32 0x90a74297a974a4514231a140214092a74297a974a4514231a14092a7a974a451a140a451a140a451a140a451a140a451a140a451a140a451a140a451a120213032a0a470a270))).map Grid.toRows)
private def box27031_9_gram443_run0 : Option (Grid 12) := box27031_9_gram443_run0Rows.map Grid.ofRows
private theorem box27031_9_gram443_run0_eq : (box27031_9_gram439_right.bind (run row27031Orientation.signs 32 0x90a74297a974a4514231a140214092a74297a974a4514231a14092a7a974a451a140a451a140a451a140a451a140a451a140a451a140a451a140a451a120213032a0a470a270)) = box27031_9_gram443_run0 := by decide +kernel

private def box27031_9_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram443_run0.bind (run row27031Orientation.signs 3 0x90a74297a974))).map Grid.toRows)
private def box27031_9_gram443_run32 : Option (Grid 12) := box27031_9_gram443_run32Rows.map Grid.ofRows
private theorem box27031_9_gram443_run32_eq : (box27031_9_gram443_run0.bind (run row27031Orientation.signs 3 0x90a74297a974)) = box27031_9_gram443_run32 := by decide +kernel

private theorem box27031_9_gram443_run : box27031_9_gram439_right.bind (run row27031Orientation.signs 35 0x90a74297a974a4514231a140214092a74297a974a4514231a14092a7a974a451a140a451a140a451a140a451a140a451a140a451a140a451a140a451a120213032a0a470a270) = box27031_9_gram443_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x90a74297a974a4514231a140214092a74297a974a4514231a14092a7a974a451a140a451a140a451a140a451a140a451a140a451a140a451a140a451a120213032a0a470a270 box27031_9_gram443_run0_eq (box27031_9_gram443_run32_eq)

private def box27031_9_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram443_run32 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box27031_9_gram443_left : Option (Grid 12) := box27031_9_gram443_leftRows.map Grid.ofRows
private theorem box27031_9_gram443_left_eq : splitChild? row27031Orientation.signs box27031_9_gram443_run32 0 0 4 7 (-92379220116637) false = box27031_9_gram443_left := by decide +kernel

private def box27031_9_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram443_run32 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box27031_9_gram443_right : Option (Grid 12) := box27031_9_gram443_rightRows.map Grid.ofRows
private theorem box27031_9_gram443_right_eq : splitChild? row27031Orientation.signs box27031_9_gram443_run32 0 0 4 7 (-92379220116637) true = box27031_9_gram443_right := by decide +kernel

private def box27031_9_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram443_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_9_gram444_run0 : Option (Grid 12) := box27031_9_gram444_run0Rows.map Grid.ofRows
private theorem box27031_9_gram444_run0_eq : (box27031_9_gram443_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_9_gram444_run0 := by decide +kernel

private theorem box27031_9_gram444_run : box27031_9_gram443_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_9_gram444_run0 :=
  box27031_9_gram444_run0_eq

def box27031_9_gram444 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_9_gram444_checked : box27031_9_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram443_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram444_run (by decide +kernel)

private def box27031_9_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram443_right.bind (run row27031Orientation.signs 10 0x429792a4a9749274a4514231a470a14021403210))).map Grid.toRows)
private def box27031_9_gram445_run0 : Option (Grid 12) := box27031_9_gram445_run0Rows.map Grid.ofRows
private theorem box27031_9_gram445_run0_eq : (box27031_9_gram443_right.bind (run row27031Orientation.signs 10 0x429792a4a9749274a4514231a470a14021403210)) = box27031_9_gram445_run0 := by decide +kernel

private theorem box27031_9_gram445_run : box27031_9_gram443_right.bind (run row27031Orientation.signs 10 0x429792a4a9749274a4514231a470a14021403210) = box27031_9_gram445_run0 :=
  box27031_9_gram445_run0_eq

def box27031_9_gram445 : Tree 12 := .close 10 0x429792a4a9749274a4514231a470a14021403210
private theorem box27031_9_gram445_checked : box27031_9_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram443_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram445_run (by decide +kernel)

def box27031_9_gram443 : Tree 12 := .split 35 0x90a74297a974a4514231a140214092a74297a974a4514231a14092a7a974a451a140a451a140a451a140a451a140a451a140a451a140a451a140a451a120213032a0a470a270 4 7 (-92379220116637) box27031_9_gram444 box27031_9_gram445
private theorem box27031_9_gram443_checked : box27031_9_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram439_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram443_run box27031_9_gram443_left_eq box27031_9_gram443_right_eq box27031_9_gram444_checked box27031_9_gram445_checked

def box27031_9_gram439 : Tree 12 := .split 8 0x32102130321021303210213032707340 0 10 (50988409712526) box27031_9_gram440 box27031_9_gram443
private theorem box27031_9_gram439_checked : box27031_9_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram437_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram439_run box27031_9_gram439_left_eq box27031_9_gram439_right_eq box27031_9_gram440_checked box27031_9_gram443_checked

def box27031_9_gram437 : Tree 12 := .split 2 0x73417140 0 7 (56587267607579) box27031_9_gram438 box27031_9_gram439
private theorem box27031_9_gram437_checked : box27031_9_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram436_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram437_run box27031_9_gram437_left_eq box27031_9_gram437_right_eq box27031_9_gram438_checked box27031_9_gram439_checked

private def box27031_9_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram436_right.bind (run row27031Orientation.signs 20 0x90312130321091439341213091439341914393419143904393419143934132707340917473417140))).map Grid.toRows)
private def box27031_9_gram446_run0 : Option (Grid 12) := box27031_9_gram446_run0Rows.map Grid.ofRows
private theorem box27031_9_gram446_run0_eq : (box27031_9_gram436_right.bind (run row27031Orientation.signs 20 0x90312130321091439341213091439341914393419143904393419143934132707340917473417140)) = box27031_9_gram446_run0 := by decide +kernel

private theorem box27031_9_gram446_run : box27031_9_gram436_right.bind (run row27031Orientation.signs 20 0x90312130321091439341213091439341914393419143904393419143934132707340917473417140) = box27031_9_gram446_run0 :=
  box27031_9_gram446_run0_eq

private def box27031_9_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram446_run0 0 0 0 7 (56587267607579) false).map Grid.toRows)
private def box27031_9_gram446_left : Option (Grid 12) := box27031_9_gram446_leftRows.map Grid.ofRows
private theorem box27031_9_gram446_left_eq : splitChild? row27031Orientation.signs box27031_9_gram446_run0 0 0 0 7 (56587267607579) false = box27031_9_gram446_left := by decide +kernel

private def box27031_9_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram446_run0 0 0 0 7 (56587267607579) true).map Grid.toRows)
private def box27031_9_gram446_right : Option (Grid 12) := box27031_9_gram446_rightRows.map Grid.ofRows
private theorem box27031_9_gram446_right_eq : splitChild? row27031Orientation.signs box27031_9_gram446_run0 0 0 0 7 (56587267607579) true = box27031_9_gram446_right := by decide +kernel

private def box27031_9_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram446_left.bind (run row27031Orientation.signs 10 0x9174914393729341923132707340713073203210))).map Grid.toRows)
private def box27031_9_gram447_run0 : Option (Grid 12) := box27031_9_gram447_run0Rows.map Grid.ofRows
private theorem box27031_9_gram447_run0_eq : (box27031_9_gram446_left.bind (run row27031Orientation.signs 10 0x9174914393729341923132707340713073203210)) = box27031_9_gram447_run0 := by decide +kernel

private theorem box27031_9_gram447_run : box27031_9_gram446_left.bind (run row27031Orientation.signs 10 0x9174914393729341923132707340713073203210) = box27031_9_gram447_run0 :=
  box27031_9_gram447_run0_eq

def box27031_9_gram447 : Tree 12 := .close 10 0x9174914393729341923132707340713073203210
private theorem box27031_9_gram447_checked : box27031_9_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram446_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram447_run (by decide +kernel)

private def box27031_9_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram446_right.bind (run row27031Orientation.signs 6 0x914393419140907290419231))).map Grid.toRows)
private def box27031_9_gram448_run0 : Option (Grid 12) := box27031_9_gram448_run0Rows.map Grid.ofRows
private theorem box27031_9_gram448_run0_eq : (box27031_9_gram446_right.bind (run row27031Orientation.signs 6 0x914393419140907290419231)) = box27031_9_gram448_run0 := by decide +kernel

private theorem box27031_9_gram448_run : box27031_9_gram446_right.bind (run row27031Orientation.signs 6 0x914393419140907290419231) = box27031_9_gram448_run0 :=
  box27031_9_gram448_run0_eq

def box27031_9_gram448 : Tree 12 := .close 6 0x914393419140907290419231
private theorem box27031_9_gram448_checked : box27031_9_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram446_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram448_run (by decide +kernel)

def box27031_9_gram446 : Tree 12 := .split 20 0x90312130321091439341213091439341914393419143904393419143934132707340917473417140 0 7 (56587267607579) box27031_9_gram447 box27031_9_gram448
private theorem box27031_9_gram446_checked : box27031_9_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram436_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram446_run box27031_9_gram446_left_eq box27031_9_gram446_right_eq box27031_9_gram447_checked box27031_9_gram448_checked

def box27031_9_gram436 : Tree 12 := .split 7 0x3210712021303210213032a0a430 4 7 (-69358615698396) box27031_9_gram437 box27031_9_gram446
private theorem box27031_9_gram436_checked : box27031_9_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram432_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram436_run box27031_9_gram436_left_eq box27031_9_gram436_right_eq box27031_9_gram437_checked box27031_9_gram446_checked

def box27031_9_gram432 : Tree 12 := .split 0 0x0 0 10 (27491077719765) box27031_9_gram433 box27031_9_gram436
private theorem box27031_9_gram432_checked : box27031_9_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram431_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram432_run box27031_9_gram432_left_eq box27031_9_gram432_right_eq box27031_9_gram433_checked box27031_9_gram436_checked

private theorem box27031_9_gram449_run : box27031_9_gram431_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram431_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram431_right

private def box27031_9_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram431_right 0 0 0 10 (27491077719765) false).map Grid.toRows)
private def box27031_9_gram449_left : Option (Grid 12) := box27031_9_gram449_leftRows.map Grid.ofRows
private theorem box27031_9_gram449_left_eq : splitChild? row27031Orientation.signs box27031_9_gram431_right 0 0 0 10 (27491077719765) false = box27031_9_gram449_left := by decide +kernel

private def box27031_9_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram431_right 0 0 0 10 (27491077719765) true).map Grid.toRows)
private def box27031_9_gram449_right : Option (Grid 12) := box27031_9_gram449_rightRows.map Grid.ofRows
private theorem box27031_9_gram449_right_eq : splitChild? row27031Orientation.signs box27031_9_gram431_right 0 0 0 10 (27491077719765) true = box27031_9_gram449_right := by decide +kernel

private def box27031_9_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram449_left.bind (run row27031Orientation.signs 5 0x734070a273a0a430a410))).map Grid.toRows)
private def box27031_9_gram450_run0 : Option (Grid 12) := box27031_9_gram450_run0Rows.map Grid.ofRows
private theorem box27031_9_gram450_run0_eq : (box27031_9_gram449_left.bind (run row27031Orientation.signs 5 0x734070a273a0a430a410)) = box27031_9_gram450_run0 := by decide +kernel

private theorem box27031_9_gram450_run : box27031_9_gram449_left.bind (run row27031Orientation.signs 5 0x734070a273a0a430a410) = box27031_9_gram450_run0 :=
  box27031_9_gram450_run0_eq

private def box27031_9_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram450_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box27031_9_gram450_left : Option (Grid 12) := box27031_9_gram450_leftRows.map Grid.ofRows
private theorem box27031_9_gram450_left_eq : splitChild? row27031Orientation.signs box27031_9_gram450_run0 0 0 4 7 (-69358615698396) false = box27031_9_gram450_left := by decide +kernel

private def box27031_9_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram450_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box27031_9_gram450_right : Option (Grid 12) := box27031_9_gram450_rightRows.map Grid.ofRows
private theorem box27031_9_gram450_right_eq : splitChild? row27031Orientation.signs box27031_9_gram450_run0 0 0 4 7 (-69358615698396) true = box27031_9_gram450_right := by decide +kernel

private def box27031_9_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram450_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_9_gram451_run0 : Option (Grid 12) := box27031_9_gram451_run0Rows.map Grid.ofRows
private theorem box27031_9_gram451_run0_eq : (box27031_9_gram450_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_9_gram451_run0 := by decide +kernel

private theorem box27031_9_gram451_run : box27031_9_gram450_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_9_gram451_run0 :=
  box27031_9_gram451_run0_eq

private def box27031_9_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram451_run0 0 0 0 7 (122499535591429) false).map Grid.toRows)
private def box27031_9_gram451_left : Option (Grid 12) := box27031_9_gram451_leftRows.map Grid.ofRows
private theorem box27031_9_gram451_left_eq : splitChild? row27031Orientation.signs box27031_9_gram451_run0 0 0 0 7 (122499535591429) false = box27031_9_gram451_left := by decide +kernel

private def box27031_9_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram451_run0 0 0 0 7 (122499535591429) true).map Grid.toRows)
private def box27031_9_gram451_right : Option (Grid 12) := box27031_9_gram451_rightRows.map Grid.ofRows
private theorem box27031_9_gram451_right_eq : splitChild? row27031Orientation.signs box27031_9_gram451_run0 0 0 0 7 (122499535591429) true = box27031_9_gram451_right := by decide +kernel

private def box27031_9_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram451_left.bind (run row27031Orientation.signs 4 0x9174a47071407130))).map Grid.toRows)
private def box27031_9_gram452_run0 : Option (Grid 12) := box27031_9_gram452_run0Rows.map Grid.ofRows
private theorem box27031_9_gram452_run0_eq : (box27031_9_gram451_left.bind (run row27031Orientation.signs 4 0x9174a47071407130)) = box27031_9_gram452_run0 := by decide +kernel

private theorem box27031_9_gram452_run : box27031_9_gram451_left.bind (run row27031Orientation.signs 4 0x9174a47071407130) = box27031_9_gram452_run0 :=
  box27031_9_gram452_run0_eq

private def box27031_9_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram452_run0 0 0 0 10 (3993745727004) false).map Grid.toRows)
private def box27031_9_gram452_left : Option (Grid 12) := box27031_9_gram452_leftRows.map Grid.ofRows
private theorem box27031_9_gram452_left_eq : splitChild? row27031Orientation.signs box27031_9_gram452_run0 0 0 0 10 (3993745727004) false = box27031_9_gram452_left := by decide +kernel

private def box27031_9_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram452_run0 0 0 0 10 (3993745727004) true).map Grid.toRows)
private def box27031_9_gram452_right : Option (Grid 12) := box27031_9_gram452_rightRows.map Grid.ofRows
private theorem box27031_9_gram452_right_eq : splitChild? row27031Orientation.signs box27031_9_gram452_run0 0 0 0 10 (3993745727004) true = box27031_9_gram452_right := by decide +kernel

private def box27031_9_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram452_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140))).map Grid.toRows)
private def box27031_9_gram453_run0 : Option (Grid 12) := box27031_9_gram453_run0Rows.map Grid.ofRows
private theorem box27031_9_gram453_run0_eq : (box27031_9_gram452_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140)) = box27031_9_gram453_run0 := by decide +kernel

private theorem box27031_9_gram453_run : box27031_9_gram452_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140) = box27031_9_gram453_run0 :=
  box27031_9_gram453_run0_eq

def box27031_9_gram453 : Tree 12 := .close 8 0x7420429792a1a97142a021a0a270a140
private theorem box27031_9_gram453_checked : box27031_9_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram452_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram453_run (by decide +kernel)

private def box27031_9_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram452_right.bind (run row27031Orientation.signs 32 0xa094a9749074907292a1a47021407420429792a1a97421a0a480a180804384a0a480804384a0804384a0804384a0804384a0804384a080a342a0a470a270a340a140))).map Grid.toRows)
private def box27031_9_gram454_run0 : Option (Grid 12) := box27031_9_gram454_run0Rows.map Grid.ofRows
private theorem box27031_9_gram454_run0_eq : (box27031_9_gram452_right.bind (run row27031Orientation.signs 32 0xa094a9749074907292a1a47021407420429792a1a97421a0a480a180804384a0a480804384a0804384a0804384a0804384a0804384a080a342a0a470a270a340a140)) = box27031_9_gram454_run0 := by decide +kernel

private def box27031_9_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram454_run0.bind (run row27031Orientation.signs 1 0xa094))).map Grid.toRows)
private def box27031_9_gram454_run32 : Option (Grid 12) := box27031_9_gram454_run32Rows.map Grid.ofRows
private theorem box27031_9_gram454_run32_eq : (box27031_9_gram454_run0.bind (run row27031Orientation.signs 1 0xa094)) = box27031_9_gram454_run32 := by decide +kernel

private theorem box27031_9_gram454_run : box27031_9_gram452_right.bind (run row27031Orientation.signs 33 0xa094a9749074907292a1a47021407420429792a1a97421a0a480a180804384a0a480804384a0804384a0804384a0804384a0804384a080a342a0a470a270a340a140) = box27031_9_gram454_run32 :=
  run_from_eq row27031Orientation.signs 32 1 0xa094a9749074907292a1a47021407420429792a1a97421a0a480a180804384a0a480804384a0804384a0804384a0804384a0804384a080a342a0a470a270a340a140 box27031_9_gram454_run0_eq (box27031_9_gram454_run32_eq)

def box27031_9_gram454 : Tree 12 := .close 33 0xa094a9749074907292a1a47021407420429792a1a97421a0a480a180804384a0a480804384a0804384a0804384a0804384a0804384a080a342a0a470a270a340a140
private theorem box27031_9_gram454_checked : box27031_9_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram452_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram454_run (by decide +kernel)

def box27031_9_gram452 : Tree 12 := .split 4 0x9174a47071407130 0 10 (3993745727004) box27031_9_gram453 box27031_9_gram454
private theorem box27031_9_gram452_checked : box27031_9_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram451_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram452_run box27031_9_gram452_left_eq box27031_9_gram452_right_eq box27031_9_gram453_checked box27031_9_gram454_checked

private def box27031_9_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram451_right.bind (run row27031Orientation.signs 13 0x42a0a470a27042303270734070a273417140713073a0a2707340))).map Grid.toRows)
private def box27031_9_gram455_run0 : Option (Grid 12) := box27031_9_gram455_run0Rows.map Grid.ofRows
private theorem box27031_9_gram455_run0_eq : (box27031_9_gram451_right.bind (run row27031Orientation.signs 13 0x42a0a470a27042303270734070a273417140713073a0a2707340)) = box27031_9_gram455_run0 := by decide +kernel

private theorem box27031_9_gram455_run : box27031_9_gram451_right.bind (run row27031Orientation.signs 13 0x42a0a470a27042303270734070a273417140713073a0a2707340) = box27031_9_gram455_run0 :=
  box27031_9_gram455_run0_eq

private def box27031_9_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram455_run0 0 0 0 10 (3993745727004) false).map Grid.toRows)
private def box27031_9_gram455_left : Option (Grid 12) := box27031_9_gram455_leftRows.map Grid.ofRows
private theorem box27031_9_gram455_left_eq : splitChild? row27031Orientation.signs box27031_9_gram455_run0 0 0 0 10 (3993745727004) false = box27031_9_gram455_left := by decide +kernel

private def box27031_9_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram455_run0 0 0 0 10 (3993745727004) true).map Grid.toRows)
private def box27031_9_gram455_right : Option (Grid 12) := box27031_9_gram455_rightRows.map Grid.ofRows
private theorem box27031_9_gram455_right_eq : splitChild? row27031Orientation.signs box27031_9_gram455_run0 0 0 0 10 (3993745727004) true = box27031_9_gram455_right := by decide +kernel

private def box27031_9_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram455_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_9_gram456_run0 : Option (Grid 12) := box27031_9_gram456_run0Rows.map Grid.ofRows
private theorem box27031_9_gram456_run0_eq : (box27031_9_gram455_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_9_gram456_run0 := by decide +kernel

private theorem box27031_9_gram456_run : box27031_9_gram455_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_9_gram456_run0 :=
  box27031_9_gram456_run0_eq

private def box27031_9_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram456_run0 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box27031_9_gram456_left : Option (Grid 12) := box27031_9_gram456_leftRows.map Grid.ofRows
private theorem box27031_9_gram456_left_eq : splitChild? row27031Orientation.signs box27031_9_gram456_run0 0 0 4 7 (-92379220116637) false = box27031_9_gram456_left := by decide +kernel

private def box27031_9_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram456_run0 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box27031_9_gram456_right : Option (Grid 12) := box27031_9_gram456_rightRows.map Grid.ofRows
private theorem box27031_9_gram456_right_eq : splitChild? row27031Orientation.signs box27031_9_gram456_run0 0 0 4 7 (-92379220116637) true = box27031_9_gram456_right := by decide +kernel

private def box27031_9_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram456_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_9_gram457_run0 : Option (Grid 12) := box27031_9_gram457_run0Rows.map Grid.ofRows
private theorem box27031_9_gram457_run0_eq : (box27031_9_gram456_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_9_gram457_run0 := by decide +kernel

private theorem box27031_9_gram457_run : box27031_9_gram456_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_9_gram457_run0 :=
  box27031_9_gram457_run0_eq

def box27031_9_gram457 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_9_gram457_checked : box27031_9_gram457.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram456_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram457_run (by decide +kernel)

private def box27031_9_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram456_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_9_gram458_run0 : Option (Grid 12) := box27031_9_gram458_run0Rows.map Grid.ofRows
private theorem box27031_9_gram458_run0_eq : (box27031_9_gram456_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_9_gram458_run0 := by decide +kernel

private theorem box27031_9_gram458_run : box27031_9_gram456_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_9_gram458_run0 :=
  box27031_9_gram458_run0_eq

def box27031_9_gram458 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_9_gram458_checked : box27031_9_gram458.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram456_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram458_run (by decide +kernel)

def box27031_9_gram456 : Tree 12 := .split 1 0xa270 4 7 (-92379220116637) box27031_9_gram457 box27031_9_gram458
private theorem box27031_9_gram456_checked : box27031_9_gram456.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram455_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram456_run box27031_9_gram456_left_eq box27031_9_gram456_right_eq box27031_9_gram457_checked box27031_9_gram458_checked

private def box27031_9_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram455_right.bind (run row27031Orientation.signs 10 0x74204297927442704297927470a2a270427070a2))).map Grid.toRows)
private def box27031_9_gram459_run0 : Option (Grid 12) := box27031_9_gram459_run0Rows.map Grid.ofRows
private theorem box27031_9_gram459_run0_eq : (box27031_9_gram455_right.bind (run row27031Orientation.signs 10 0x74204297927442704297927470a2a270427070a2)) = box27031_9_gram459_run0 := by decide +kernel

private theorem box27031_9_gram459_run : box27031_9_gram455_right.bind (run row27031Orientation.signs 10 0x74204297927442704297927470a2a270427070a2) = box27031_9_gram459_run0 :=
  box27031_9_gram459_run0_eq

def box27031_9_gram459 : Tree 12 := .close 10 0x74204297927442704297927470a2a270427070a2
private theorem box27031_9_gram459_checked : box27031_9_gram459.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram455_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram459_run (by decide +kernel)

def box27031_9_gram455 : Tree 12 := .split 13 0x42a0a470a27042303270734070a273417140713073a0a2707340 0 10 (3993745727004) box27031_9_gram456 box27031_9_gram459
private theorem box27031_9_gram455_checked : box27031_9_gram455.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram451_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram455_run box27031_9_gram455_left_eq box27031_9_gram455_right_eq box27031_9_gram456_checked box27031_9_gram459_checked

def box27031_9_gram451 : Tree 12 := .split 1 0x4297 0 7 (122499535591429) box27031_9_gram452 box27031_9_gram455
private theorem box27031_9_gram451_checked : box27031_9_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram450_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram451_run box27031_9_gram451_left_eq box27031_9_gram451_right_eq box27031_9_gram452_checked box27031_9_gram455_checked

private def box27031_9_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram450_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_9_gram460_run0 : Option (Grid 12) := box27031_9_gram460_run0Rows.map Grid.ofRows
private theorem box27031_9_gram460_run0_eq : (box27031_9_gram450_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_9_gram460_run0 := by decide +kernel

private theorem box27031_9_gram460_run : box27031_9_gram450_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_9_gram460_run0 :=
  box27031_9_gram460_run0_eq

private def box27031_9_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram460_run0 0 0 0 7 (122499535591429) false).map Grid.toRows)
private def box27031_9_gram460_left : Option (Grid 12) := box27031_9_gram460_leftRows.map Grid.ofRows
private theorem box27031_9_gram460_left_eq : splitChild? row27031Orientation.signs box27031_9_gram460_run0 0 0 0 7 (122499535591429) false = box27031_9_gram460_left := by decide +kernel

private def box27031_9_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram460_run0 0 0 0 7 (122499535591429) true).map Grid.toRows)
private def box27031_9_gram460_right : Option (Grid 12) := box27031_9_gram460_rightRows.map Grid.ofRows
private theorem box27031_9_gram460_right_eq : splitChild? row27031Orientation.signs box27031_9_gram460_run0 0 0 0 7 (122499535591429) true = box27031_9_gram460_right := by decide +kernel

private def box27031_9_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram460_left.bind (run row27031Orientation.signs 32 0x9074907292819041903174a0a48091802180827098408740987490748273914381438043934187a084a0a4808740914380439072934184a09274a483807391438471934187a04270a34080739143934187a042a0a470a430807391439341a370734091747341a27071407130))).map Grid.toRows)
private def box27031_9_gram461_run0 : Option (Grid 12) := box27031_9_gram461_run0Rows.map Grid.ofRows
private theorem box27031_9_gram461_run0_eq : (box27031_9_gram460_left.bind (run row27031Orientation.signs 32 0x9074907292819041903174a0a48091802180827098408740987490748273914381438043934187a084a0a4808740914380439072934184a09274a483807391438471934187a04270a34080739143934187a042a0a470a430807391439341a370734091747341a27071407130)) = box27031_9_gram461_run0 := by decide +kernel

private def box27031_9_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram461_run0.bind (run row27031Orientation.signs 22 0x9074907292819041903174a0a48091802180827098408740987490748273914381438043934187a084a0a480))).map Grid.toRows)
private def box27031_9_gram461_run32 : Option (Grid 12) := box27031_9_gram461_run32Rows.map Grid.ofRows
private theorem box27031_9_gram461_run32_eq : (box27031_9_gram461_run0.bind (run row27031Orientation.signs 22 0x9074907292819041903174a0a48091802180827098408740987490748273914381438043934187a084a0a480)) = box27031_9_gram461_run32 := by decide +kernel

private theorem box27031_9_gram461_run : box27031_9_gram460_left.bind (run row27031Orientation.signs 54 0x9074907292819041903174a0a48091802180827098408740987490748273914381438043934187a084a0a4808740914380439072934184a09274a483807391438471934187a04270a34080739143934187a042a0a470a430807391439341a370734091747341a27071407130) = box27031_9_gram461_run32 :=
  run_from_eq row27031Orientation.signs 32 22 0x9074907292819041903174a0a48091802180827098408740987490748273914381438043934187a084a0a4808740914380439072934184a09274a483807391438471934187a04270a34080739143934187a042a0a470a430807391439341a370734091747341a27071407130 box27031_9_gram461_run0_eq (box27031_9_gram461_run32_eq)

def box27031_9_gram461 : Tree 12 := .close 54 0x9074907292819041903174a0a48091802180827098408740987490748273914381438043934187a084a0a4808740914380439072934184a09274a483807391438471934187a04270a34080739143934187a042a0a470a430807391439341a370734091747341a27071407130
private theorem box27031_9_gram461_checked : box27031_9_gram461.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram460_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram461_run (by decide +kernel)

private def box27031_9_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram460_right.bind (run row27031Orientation.signs 7 0x4230327073407341714071307320))).map Grid.toRows)
private def box27031_9_gram462_run0 : Option (Grid 12) := box27031_9_gram462_run0Rows.map Grid.ofRows
private theorem box27031_9_gram462_run0_eq : (box27031_9_gram460_right.bind (run row27031Orientation.signs 7 0x4230327073407341714071307320)) = box27031_9_gram462_run0 := by decide +kernel

private theorem box27031_9_gram462_run : box27031_9_gram460_right.bind (run row27031Orientation.signs 7 0x4230327073407341714071307320) = box27031_9_gram462_run0 :=
  box27031_9_gram462_run0_eq

private def box27031_9_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram462_run0 0 0 0 10 (3993745727004) false).map Grid.toRows)
private def box27031_9_gram462_left : Option (Grid 12) := box27031_9_gram462_leftRows.map Grid.ofRows
private theorem box27031_9_gram462_left_eq : splitChild? row27031Orientation.signs box27031_9_gram462_run0 0 0 0 10 (3993745727004) false = box27031_9_gram462_left := by decide +kernel

private def box27031_9_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram462_run0 0 0 0 10 (3993745727004) true).map Grid.toRows)
private def box27031_9_gram462_right : Option (Grid 12) := box27031_9_gram462_rightRows.map Grid.ofRows
private theorem box27031_9_gram462_right_eq : splitChild? row27031Orientation.signs box27031_9_gram462_run0 0 0 0 10 (3993745727004) true = box27031_9_gram462_right := by decide +kernel

private def box27031_9_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram462_left.bind (run row27031Orientation.signs 21 0xa072a2404297927474a0a480804384a042a0a480804384a0a470a43080a370a28471a370a270a410a310))).map Grid.toRows)
private def box27031_9_gram463_run0 : Option (Grid 12) := box27031_9_gram463_run0Rows.map Grid.ofRows
private theorem box27031_9_gram463_run0_eq : (box27031_9_gram462_left.bind (run row27031Orientation.signs 21 0xa072a2404297927474a0a480804384a042a0a480804384a0a470a43080a370a28471a370a270a410a310)) = box27031_9_gram463_run0 := by decide +kernel

private theorem box27031_9_gram463_run : box27031_9_gram462_left.bind (run row27031Orientation.signs 21 0xa072a2404297927474a0a480804384a042a0a480804384a0a470a43080a370a28471a370a270a410a310) = box27031_9_gram463_run0 :=
  box27031_9_gram463_run0_eq

def box27031_9_gram463 : Tree 12 := .close 21 0xa072a2404297927474a0a480804384a042a0a480804384a0a470a43080a370a28471a370a270a410a310
private theorem box27031_9_gram463_checked : box27031_9_gram463.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram462_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram463_run (by decide +kernel)

private def box27031_9_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram462_right.bind (run row27031Orientation.signs 32 0x9140914390729341904190319274914391729072934121a0a180a14071408043917284a021a0a470a2704270a14092749174807370a28471a470a27042707340714070a242a0a470a270a430))).map Grid.toRows)
private def box27031_9_gram464_run0 : Option (Grid 12) := box27031_9_gram464_run0Rows.map Grid.ofRows
private theorem box27031_9_gram464_run0_eq : (box27031_9_gram462_right.bind (run row27031Orientation.signs 32 0x9140914390729341904190319274914391729072934121a0a180a14071408043917284a021a0a470a2704270a14092749174807370a28471a470a27042707340714070a242a0a470a270a430)) = box27031_9_gram464_run0 := by decide +kernel

private def box27031_9_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram464_run0.bind (run row27031Orientation.signs 6 0x914091439072934190419031))).map Grid.toRows)
private def box27031_9_gram464_run32 : Option (Grid 12) := box27031_9_gram464_run32Rows.map Grid.ofRows
private theorem box27031_9_gram464_run32_eq : (box27031_9_gram464_run0.bind (run row27031Orientation.signs 6 0x914091439072934190419031)) = box27031_9_gram464_run32 := by decide +kernel

private theorem box27031_9_gram464_run : box27031_9_gram462_right.bind (run row27031Orientation.signs 38 0x9140914390729341904190319274914391729072934121a0a180a14071408043917284a021a0a470a2704270a14092749174807370a28471a470a27042707340714070a242a0a470a270a430) = box27031_9_gram464_run32 :=
  run_from_eq row27031Orientation.signs 32 6 0x9140914390729341904190319274914391729072934121a0a180a14071408043917284a021a0a470a2704270a14092749174807370a28471a470a27042707340714070a242a0a470a270a430 box27031_9_gram464_run0_eq (box27031_9_gram464_run32_eq)

def box27031_9_gram464 : Tree 12 := .close 38 0x9140914390729341904190319274914391729072934121a0a180a14071408043917284a021a0a470a2704270a14092749174807370a28471a470a27042707340714070a242a0a470a270a430
private theorem box27031_9_gram464_checked : box27031_9_gram464.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram462_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram464_run (by decide +kernel)

def box27031_9_gram462 : Tree 12 := .split 7 0x4230327073407341714071307320 0 10 (3993745727004) box27031_9_gram463 box27031_9_gram464
private theorem box27031_9_gram462_checked : box27031_9_gram462.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram460_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram462_run box27031_9_gram462_left_eq box27031_9_gram462_right_eq box27031_9_gram463_checked box27031_9_gram464_checked

def box27031_9_gram460 : Tree 12 := .split 1 0x4297 0 7 (122499535591429) box27031_9_gram461 box27031_9_gram462
private theorem box27031_9_gram460_checked : box27031_9_gram460.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram450_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram460_run box27031_9_gram460_left_eq box27031_9_gram460_right_eq box27031_9_gram461_checked box27031_9_gram462_checked

def box27031_9_gram450 : Tree 12 := .split 5 0x734070a273a0a430a410 4 7 (-69358615698396) box27031_9_gram451 box27031_9_gram460
private theorem box27031_9_gram450_checked : box27031_9_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram449_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram450_run box27031_9_gram450_left_eq box27031_9_gram450_right_eq box27031_9_gram451_checked box27031_9_gram460_checked

private def box27031_9_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram449_right.bind (run row27031Orientation.signs 13 0x70a24231a270713021304210321070a2a270213070a273a032a0))).map Grid.toRows)
private def box27031_9_gram465_run0 : Option (Grid 12) := box27031_9_gram465_run0Rows.map Grid.ofRows
private theorem box27031_9_gram465_run0_eq : (box27031_9_gram449_right.bind (run row27031Orientation.signs 13 0x70a24231a270713021304210321070a2a270213070a273a032a0)) = box27031_9_gram465_run0 := by decide +kernel

private theorem box27031_9_gram465_run : box27031_9_gram449_right.bind (run row27031Orientation.signs 13 0x70a24231a270713021304210321070a2a270213070a273a032a0) = box27031_9_gram465_run0 :=
  box27031_9_gram465_run0_eq

private def box27031_9_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram465_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box27031_9_gram465_left : Option (Grid 12) := box27031_9_gram465_leftRows.map Grid.ofRows
private theorem box27031_9_gram465_left_eq : splitChild? row27031Orientation.signs box27031_9_gram465_run0 0 0 4 7 (-69358615698396) false = box27031_9_gram465_left := by decide +kernel

private def box27031_9_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram465_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box27031_9_gram465_right : Option (Grid 12) := box27031_9_gram465_rightRows.map Grid.ofRows
private theorem box27031_9_gram465_right_eq : splitChild? row27031Orientation.signs box27031_9_gram465_run0 0 0 4 7 (-69358615698396) true = box27031_9_gram465_right := by decide +kernel

private theorem box27031_9_gram466_run : box27031_9_gram465_left.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram465_left :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram465_left

private def box27031_9_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram465_left 0 0 0 10 (50988409712526) false).map Grid.toRows)
private def box27031_9_gram466_left : Option (Grid 12) := box27031_9_gram466_leftRows.map Grid.ofRows
private theorem box27031_9_gram466_left_eq : splitChild? row27031Orientation.signs box27031_9_gram465_left 0 0 0 10 (50988409712526) false = box27031_9_gram466_left := by decide +kernel

private def box27031_9_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram465_left 0 0 0 10 (50988409712526) true).map Grid.toRows)
private def box27031_9_gram466_right : Option (Grid 12) := box27031_9_gram466_rightRows.map Grid.ofRows
private theorem box27031_9_gram466_right_eq : splitChild? row27031Orientation.signs box27031_9_gram465_left 0 0 0 10 (50988409712526) true = box27031_9_gram466_right := by decide +kernel

private def box27031_9_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram466_left.bind (run row27031Orientation.signs 4 0xa27070a2a270a430))).map Grid.toRows)
private def box27031_9_gram467_run0 : Option (Grid 12) := box27031_9_gram467_run0Rows.map Grid.ofRows
private theorem box27031_9_gram467_run0_eq : (box27031_9_gram466_left.bind (run row27031Orientation.signs 4 0xa27070a2a270a430)) = box27031_9_gram467_run0 := by decide +kernel

private theorem box27031_9_gram467_run : box27031_9_gram466_left.bind (run row27031Orientation.signs 4 0xa27070a2a270a430) = box27031_9_gram467_run0 :=
  box27031_9_gram467_run0_eq

private def box27031_9_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram467_run0 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box27031_9_gram467_left : Option (Grid 12) := box27031_9_gram467_leftRows.map Grid.ofRows
private theorem box27031_9_gram467_left_eq : splitChild? row27031Orientation.signs box27031_9_gram467_run0 0 0 4 7 (-92379220116637) false = box27031_9_gram467_left := by decide +kernel

private def box27031_9_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram467_run0 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box27031_9_gram467_right : Option (Grid 12) := box27031_9_gram467_rightRows.map Grid.ofRows
private theorem box27031_9_gram467_right_eq : splitChild? row27031Orientation.signs box27031_9_gram467_run0 0 0 4 7 (-92379220116637) true = box27031_9_gram467_right := by decide +kernel

private def box27031_9_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram467_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270))).map Grid.toRows)
private def box27031_9_gram468_run0 : Option (Grid 12) := box27031_9_gram468_run0Rows.map Grid.ofRows
private theorem box27031_9_gram468_run0_eq : (box27031_9_gram467_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270)) = box27031_9_gram468_run0 := by decide +kernel

private theorem box27031_9_gram468_run : box27031_9_gram467_left.bind (run row27031Orientation.signs 6 0x7420429792a7a974a4704270) = box27031_9_gram468_run0 :=
  box27031_9_gram468_run0_eq

def box27031_9_gram468 : Tree 12 := .close 6 0x7420429792a7a974a4704270
private theorem box27031_9_gram468_checked : box27031_9_gram468.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram467_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram468_run (by decide +kernel)

private def box27031_9_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram467_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_9_gram469_run0 : Option (Grid 12) := box27031_9_gram469_run0Rows.map Grid.ofRows
private theorem box27031_9_gram469_run0_eq : (box27031_9_gram467_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_9_gram469_run0 := by decide +kernel

private theorem box27031_9_gram469_run : box27031_9_gram467_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_9_gram469_run0 :=
  box27031_9_gram469_run0_eq

def box27031_9_gram469 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_9_gram469_checked : box27031_9_gram469.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram467_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram469_run (by decide +kernel)

def box27031_9_gram467 : Tree 12 := .split 4 0xa27070a2a270a430 4 7 (-92379220116637) box27031_9_gram468 box27031_9_gram469
private theorem box27031_9_gram467_checked : box27031_9_gram467.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram466_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram467_run box27031_9_gram467_left_eq box27031_9_gram467_right_eq box27031_9_gram468_checked box27031_9_gram469_checked

private def box27031_9_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram466_right.bind (run row27031Orientation.signs 32 0x42979274427074204297742092a74297a974a4514270a14092a7a974a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a270a430))).map Grid.toRows)
private def box27031_9_gram470_run0 : Option (Grid 12) := box27031_9_gram470_run0Rows.map Grid.ofRows
private theorem box27031_9_gram470_run0_eq : (box27031_9_gram466_right.bind (run row27031Orientation.signs 32 0x42979274427074204297742092a74297a974a4514270a14092a7a974a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a270a430)) = box27031_9_gram470_run0 := by decide +kernel

private def box27031_9_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram470_run0.bind (run row27031Orientation.signs 9 0x42979274427074204297742092a74297a974))).map Grid.toRows)
private def box27031_9_gram470_run32 : Option (Grid 12) := box27031_9_gram470_run32Rows.map Grid.ofRows
private theorem box27031_9_gram470_run32_eq : (box27031_9_gram470_run0.bind (run row27031Orientation.signs 9 0x42979274427074204297742092a74297a974)) = box27031_9_gram470_run32 := by decide +kernel

private theorem box27031_9_gram470_run : box27031_9_gram466_right.bind (run row27031Orientation.signs 41 0x42979274427074204297742092a74297a974a4514270a14092a7a974a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a270a430) = box27031_9_gram470_run32 :=
  run_from_eq row27031Orientation.signs 32 9 0x42979274427074204297742092a74297a974a4514270a14092a7a974a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a270a430 box27031_9_gram470_run0_eq (box27031_9_gram470_run32_eq)

def box27031_9_gram470 : Tree 12 := .close 41 0x42979274427074204297742092a74297a974a4514270a14092a7a974a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a451a270a14070a2a470a270a430
private theorem box27031_9_gram470_checked : box27031_9_gram470.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram466_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram470_run (by decide +kernel)

def box27031_9_gram466 : Tree 12 := .split 0 0x0 0 10 (50988409712526) box27031_9_gram467 box27031_9_gram470
private theorem box27031_9_gram466_checked : box27031_9_gram466.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram465_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram466_run box27031_9_gram466_left_eq box27031_9_gram466_right_eq box27031_9_gram467_checked box27031_9_gram470_checked

private theorem box27031_9_gram471_run : box27031_9_gram465_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram465_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram465_right

private def box27031_9_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram465_right 0 0 0 10 (50988409712526) false).map Grid.toRows)
private def box27031_9_gram471_left : Option (Grid 12) := box27031_9_gram471_leftRows.map Grid.ofRows
private theorem box27031_9_gram471_left_eq : splitChild? row27031Orientation.signs box27031_9_gram465_right 0 0 0 10 (50988409712526) false = box27031_9_gram471_left := by decide +kernel

private def box27031_9_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram465_right 0 0 0 10 (50988409712526) true).map Grid.toRows)
private def box27031_9_gram471_right : Option (Grid 12) := box27031_9_gram471_rightRows.map Grid.ofRows
private theorem box27031_9_gram471_right_eq : splitChild? row27031Orientation.signs box27031_9_gram465_right 0 0 0 10 (50988409712526) true = box27031_9_gram471_right := by decide +kernel

private def box27031_9_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram471_left.bind (run row27031Orientation.signs 2 0x70a2a270))).map Grid.toRows)
private def box27031_9_gram472_run0 : Option (Grid 12) := box27031_9_gram472_run0Rows.map Grid.ofRows
private theorem box27031_9_gram472_run0_eq : (box27031_9_gram471_left.bind (run row27031Orientation.signs 2 0x70a2a270)) = box27031_9_gram472_run0 := by decide +kernel

private theorem box27031_9_gram472_run : box27031_9_gram471_left.bind (run row27031Orientation.signs 2 0x70a2a270) = box27031_9_gram472_run0 :=
  box27031_9_gram472_run0_eq

private def box27031_9_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram472_run0 0 0 4 7 (-46338011280155) false).map Grid.toRows)
private def box27031_9_gram472_left : Option (Grid 12) := box27031_9_gram472_leftRows.map Grid.ofRows
private theorem box27031_9_gram472_left_eq : splitChild? row27031Orientation.signs box27031_9_gram472_run0 0 0 4 7 (-46338011280155) false = box27031_9_gram472_left := by decide +kernel

private def box27031_9_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram472_run0 0 0 4 7 (-46338011280155) true).map Grid.toRows)
private def box27031_9_gram472_right : Option (Grid 12) := box27031_9_gram472_rightRows.map Grid.ofRows
private theorem box27031_9_gram472_right_eq : splitChild? row27031Orientation.signs box27031_9_gram472_run0 0 0 4 7 (-46338011280155) true = box27031_9_gram472_right := by decide +kernel

private def box27031_9_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram472_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_9_gram473_run0 : Option (Grid 12) := box27031_9_gram473_run0Rows.map Grid.ofRows
private theorem box27031_9_gram473_run0_eq : (box27031_9_gram472_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_9_gram473_run0 := by decide +kernel

private theorem box27031_9_gram473_run : box27031_9_gram472_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_9_gram473_run0 :=
  box27031_9_gram473_run0_eq

def box27031_9_gram473 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_9_gram473_checked : box27031_9_gram473.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram472_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram473_run (by decide +kernel)

private def box27031_9_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram472_right.bind (run row27031Orientation.signs 12 0x914091439341904190319143907293419274917442707140))).map Grid.toRows)
private def box27031_9_gram474_run0 : Option (Grid 12) := box27031_9_gram474_run0Rows.map Grid.ofRows
private theorem box27031_9_gram474_run0_eq : (box27031_9_gram472_right.bind (run row27031Orientation.signs 12 0x914091439341904190319143907293419274917442707140)) = box27031_9_gram474_run0 := by decide +kernel

private theorem box27031_9_gram474_run : box27031_9_gram472_right.bind (run row27031Orientation.signs 12 0x914091439341904190319143907293419274917442707140) = box27031_9_gram474_run0 :=
  box27031_9_gram474_run0_eq

def box27031_9_gram474 : Tree 12 := .close 12 0x914091439341904190319143907293419274917442707140
private theorem box27031_9_gram474_checked : box27031_9_gram474.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram472_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram474_run (by decide +kernel)

def box27031_9_gram472 : Tree 12 := .split 2 0x70a2a270 4 7 (-46338011280155) box27031_9_gram473 box27031_9_gram474
private theorem box27031_9_gram472_checked : box27031_9_gram472.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram471_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram472_run box27031_9_gram472_left_eq box27031_9_gram472_right_eq box27031_9_gram473_checked box27031_9_gram474_checked

private def box27031_9_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram471_right.bind (run row27031Orientation.signs 8 0x70a2a2703270734070a2a27070a2a270))).map Grid.toRows)
private def box27031_9_gram475_run0 : Option (Grid 12) := box27031_9_gram475_run0Rows.map Grid.ofRows
private theorem box27031_9_gram475_run0_eq : (box27031_9_gram471_right.bind (run row27031Orientation.signs 8 0x70a2a2703270734070a2a27070a2a270)) = box27031_9_gram475_run0 := by decide +kernel

private theorem box27031_9_gram475_run : box27031_9_gram471_right.bind (run row27031Orientation.signs 8 0x70a2a2703270734070a2a27070a2a270) = box27031_9_gram475_run0 :=
  box27031_9_gram475_run0_eq

private def box27031_9_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram475_run0 0 0 4 7 (-46338011280155) false).map Grid.toRows)
private def box27031_9_gram475_left : Option (Grid 12) := box27031_9_gram475_leftRows.map Grid.ofRows
private theorem box27031_9_gram475_left_eq : splitChild? row27031Orientation.signs box27031_9_gram475_run0 0 0 4 7 (-46338011280155) false = box27031_9_gram475_left := by decide +kernel

private def box27031_9_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram475_run0 0 0 4 7 (-46338011280155) true).map Grid.toRows)
private def box27031_9_gram475_right : Option (Grid 12) := box27031_9_gram475_rightRows.map Grid.ofRows
private theorem box27031_9_gram475_right_eq : splitChild? row27031Orientation.signs box27031_9_gram475_run0 0 0 4 7 (-46338011280155) true = box27031_9_gram475_right := by decide +kernel

private def box27031_9_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram475_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_9_gram476_run0 : Option (Grid 12) := box27031_9_gram476_run0Rows.map Grid.ofRows
private theorem box27031_9_gram476_run0_eq : (box27031_9_gram475_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_9_gram476_run0 := by decide +kernel

private theorem box27031_9_gram476_run : box27031_9_gram475_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_9_gram476_run0 :=
  box27031_9_gram476_run0_eq

def box27031_9_gram476 : Tree 12 := .close 3 0x429792744270
private theorem box27031_9_gram476_checked : box27031_9_gram476.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram475_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram476_run (by decide +kernel)

private def box27031_9_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram475_right.bind (run row27031Orientation.signs 10 0x3194917221303210927442703270734071402130))).map Grid.toRows)
private def box27031_9_gram477_run0 : Option (Grid 12) := box27031_9_gram477_run0Rows.map Grid.ofRows
private theorem box27031_9_gram477_run0_eq : (box27031_9_gram475_right.bind (run row27031Orientation.signs 10 0x3194917221303210927442703270734071402130)) = box27031_9_gram477_run0 := by decide +kernel

private theorem box27031_9_gram477_run : box27031_9_gram475_right.bind (run row27031Orientation.signs 10 0x3194917221303210927442703270734071402130) = box27031_9_gram477_run0 :=
  box27031_9_gram477_run0_eq

def box27031_9_gram477 : Tree 12 := .close 10 0x3194917221303210927442703270734071402130
private theorem box27031_9_gram477_checked : box27031_9_gram477.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram475_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram477_run (by decide +kernel)

def box27031_9_gram475 : Tree 12 := .split 8 0x70a2a2703270734070a2a27070a2a270 4 7 (-46338011280155) box27031_9_gram476 box27031_9_gram477
private theorem box27031_9_gram475_checked : box27031_9_gram475.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram471_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram475_run box27031_9_gram475_left_eq box27031_9_gram475_right_eq box27031_9_gram476_checked box27031_9_gram477_checked

def box27031_9_gram471 : Tree 12 := .split 0 0x0 0 10 (50988409712526) box27031_9_gram472 box27031_9_gram475
private theorem box27031_9_gram471_checked : box27031_9_gram471.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram465_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram471_run box27031_9_gram471_left_eq box27031_9_gram471_right_eq box27031_9_gram472_checked box27031_9_gram475_checked

def box27031_9_gram465 : Tree 12 := .split 13 0x70a24231a270713021304210321070a2a270213070a273a032a0 4 7 (-69358615698396) box27031_9_gram466 box27031_9_gram471
private theorem box27031_9_gram465_checked : box27031_9_gram465.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram449_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram465_run box27031_9_gram465_left_eq box27031_9_gram465_right_eq box27031_9_gram466_checked box27031_9_gram471_checked

def box27031_9_gram449 : Tree 12 := .split 0 0x0 0 10 (27491077719765) box27031_9_gram450 box27031_9_gram465
private theorem box27031_9_gram449_checked : box27031_9_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram431_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram449_run box27031_9_gram449_left_eq box27031_9_gram449_right_eq box27031_9_gram450_checked box27031_9_gram465_checked

def box27031_9_gram431 : Tree 12 := .split 0 0x0 0 7 (89857128353245) box27031_9_gram432 box27031_9_gram449
theorem box27031_9_gram431_checked : box27031_9_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram357_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram431_run box27031_9_gram431_left_eq box27031_9_gram431_right_eq box27031_9_gram432_checked box27031_9_gram449_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
