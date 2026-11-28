module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box233.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box233.Bounds

/-! # Motion replay on coherence interval 233
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box233_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram59_right.bind (run (encodedSigns sides) 19 0x819571549183638175317590908380538195809571549183a053504175314031739498534351))).map Grid.toRows)
private def box233_gram75_run0 : Option (Grid 12) := box233_gram75_run0Rows.map Grid.ofRows
private theorem box233_gram75_run0_eq : (box233_gram59_right.bind (run (encodedSigns sides) 19 0x819571549183638175317590908380538195809571549183a053504175314031739498534351)) = box233_gram75_run0 := by decide +kernel

private theorem box233_gram75_run : box233_gram59_right.bind (run (encodedSigns sides) 19 0x819571549183638175317590908380538195809571549183a053504175314031739498534351) = box233_gram75_run0 :=
  box233_gram75_run0_eq

private def box233_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box233_gram75_run0 0 0 1 3 (50060309931341) false).map Grid.toRows)
private def box233_gram75_left : Option (Grid 12) := box233_gram75_leftRows.map Grid.ofRows
private theorem box233_gram75_left_eq : splitChild? (encodedSigns sides) box233_gram75_run0 0 0 1 3 (50060309931341) false = box233_gram75_left := by decide +kernel

private def box233_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box233_gram75_run0 0 0 1 3 (50060309931341) true).map Grid.toRows)
private def box233_gram75_right : Option (Grid 12) := box233_gram75_rightRows.map Grid.ofRows
private theorem box233_gram75_right_eq : splitChild? (encodedSigns sides) box233_gram75_run0 0 0 1 3 (50060309931341) true = box233_gram75_right := by decide +kernel

private def box233_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram75_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box233_gram76_run0 : Option (Grid 12) := box233_gram76_run0Rows.map Grid.ofRows
private theorem box233_gram76_run0_eq : (box233_gram75_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310)) = box233_gram76_run0 := by decide +kernel

private theorem box233_gram76_run : box233_gram75_left.bind (run (encodedSigns sides) 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310) = box233_gram76_run0 :=
  box233_gram76_run0_eq

def box233_gram76 : Tree 12 := .close 27 0x87628731863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310
private theorem box233_gram76_checked : box233_gram76.checkToFrom (encodedSigns sides) (finish box233Bounds) box233_gram75_left = true :=
  Tree.checkToFrom_close_eq box233_gram76_run (by decide +kernel)

private def box233_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram75_right.bind (run (encodedSigns sides) 6 0xa731a9505041403173944351))).map Grid.toRows)
private def box233_gram77_run0 : Option (Grid 12) := box233_gram77_run0Rows.map Grid.ofRows
private theorem box233_gram77_run0_eq : (box233_gram75_right.bind (run (encodedSigns sides) 6 0xa731a9505041403173944351)) = box233_gram77_run0 := by decide +kernel

private theorem box233_gram77_run : box233_gram75_right.bind (run (encodedSigns sides) 6 0xa731a9505041403173944351) = box233_gram77_run0 :=
  box233_gram77_run0_eq

private def box233_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box233_gram77_run0 0 0 3 5 (-81902277125438) false).map Grid.toRows)
private def box233_gram77_left : Option (Grid 12) := box233_gram77_leftRows.map Grid.ofRows
private theorem box233_gram77_left_eq : splitChild? (encodedSigns sides) box233_gram77_run0 0 0 3 5 (-81902277125438) false = box233_gram77_left := by decide +kernel

private def box233_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box233_gram77_run0 0 0 3 5 (-81902277125438) true).map Grid.toRows)
private def box233_gram77_right : Option (Grid 12) := box233_gram77_rightRows.map Grid.ofRows
private theorem box233_gram77_right_eq : splitChild? (encodedSigns sides) box233_gram77_run0 0 0 3 5 (-81902277125438) true = box233_gram77_right := by decide +kernel

private def box233_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram77_left.bind (run (encodedSigns sides) 31 0xa57487936381a731a153a1868195a5746081a7317394715494517531917071547082873175317590a186819573a49083a8539853a15391538053a1434351))).map Grid.toRows)
private def box233_gram78_run0 : Option (Grid 12) := box233_gram78_run0Rows.map Grid.ofRows
private theorem box233_gram78_run0_eq : (box233_gram77_left.bind (run (encodedSigns sides) 31 0xa57487936381a731a153a1868195a5746081a7317394715494517531917071547082873175317590a186819573a49083a8539853a15391538053a1434351)) = box233_gram78_run0 := by decide +kernel

private theorem box233_gram78_run : box233_gram77_left.bind (run (encodedSigns sides) 31 0xa57487936381a731a153a1868195a5746081a7317394715494517531917071547082873175317590a186819573a49083a8539853a15391538053a1434351) = box233_gram78_run0 :=
  box233_gram78_run0_eq

private def box233_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box233_gram78_run0 0 0 1 3 (60574975545512) false).map Grid.toRows)
private def box233_gram78_left : Option (Grid 12) := box233_gram78_leftRows.map Grid.ofRows
private theorem box233_gram78_left_eq : splitChild? (encodedSigns sides) box233_gram78_run0 0 0 1 3 (60574975545512) false = box233_gram78_left := by decide +kernel

private def box233_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box233_gram78_run0 0 0 1 3 (60574975545512) true).map Grid.toRows)
private def box233_gram78_right : Option (Grid 12) := box233_gram78_rightRows.map Grid.ofRows
private theorem box233_gram78_right_eq : splitChild? (encodedSigns sides) box233_gram78_run0 0 0 1 3 (60574975545512) true = box233_gram78_right := by decide +kernel

private def box233_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram78_left.bind (run (encodedSigns sides) 27 0x318663a486726451635187317631653165a8819573a463a47394a5747154a893a953915386724351a731873176317531643173106310))).map Grid.toRows)
private def box233_gram79_run0 : Option (Grid 12) := box233_gram79_run0Rows.map Grid.ofRows
private theorem box233_gram79_run0_eq : (box233_gram78_left.bind (run (encodedSigns sides) 27 0x318663a486726451635187317631653165a8819573a463a47394a5747154a893a953915386724351a731873176317531643173106310)) = box233_gram79_run0 := by decide +kernel

private theorem box233_gram79_run : box233_gram78_left.bind (run (encodedSigns sides) 27 0x318663a486726451635187317631653165a8819573a463a47394a5747154a893a953915386724351a731873176317531643173106310) = box233_gram79_run0 :=
  box233_gram79_run0_eq

def box233_gram79 : Tree 12 := .close 27 0x318663a486726451635187317631653165a8819573a463a47394a5747154a893a953915386724351a731873176317531643173106310
private theorem box233_gram79_checked : box233_gram79.checkToFrom (encodedSigns sides) (finish box233Bounds) box233_gram78_left = true :=
  Tree.checkToFrom_close_eq box233_gram79_run (by decide +kernel)

private def box233_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram78_right.bind (run (encodedSigns sides) 32 0x51a4a56363816531a186819563a491a3a893a953a1438672873176316431731043a6a186819573a463a4a5747154a8939173a95370828672a731873176317531643143a673a463a49153a1434351643180316310))).map Grid.toRows)
private def box233_gram80_run0 : Option (Grid 12) := box233_gram80_run0Rows.map Grid.ofRows
private theorem box233_gram80_run0_eq : (box233_gram78_right.bind (run (encodedSigns sides) 32 0x51a4a56363816531a186819563a491a3a893a953a1438672873176316431731043a6a186819573a463a4a5747154a8939173a95370828672a731873176317531643143a673a463a49153a1434351643180316310)) = box233_gram80_run0 := by decide +kernel

private def box233_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram80_run0.bind (run (encodedSigns sides) 10 0x51a4a56363816531a186819563a491a3a893a953))).map Grid.toRows)
private def box233_gram80_run32 : Option (Grid 12) := box233_gram80_run32Rows.map Grid.ofRows
private theorem box233_gram80_run32_eq : (box233_gram80_run0.bind (run (encodedSigns sides) 10 0x51a4a56363816531a186819563a491a3a893a953)) = box233_gram80_run32 := by decide +kernel

private theorem box233_gram80_run : box233_gram78_right.bind (run (encodedSigns sides) 42 0x51a4a56363816531a186819563a491a3a893a953a1438672873176316431731043a6a186819573a463a4a5747154a8939173a95370828672a731873176317531643143a673a463a49153a1434351643180316310) = box233_gram80_run32 :=
  run_from_eq (encodedSigns sides) 32 10 0x51a4a56363816531a186819563a491a3a893a953a1438672873176316431731043a6a186819573a463a4a5747154a8939173a95370828672a731873176317531643143a673a463a49153a1434351643180316310 box233_gram80_run0_eq (box233_gram80_run32_eq)

def box233_gram80 : Tree 12 := .close 42 0x51a4a56363816531a186819563a491a3a893a953a1438672873176316431731043a6a186819573a463a4a5747154a8939173a95370828672a731873176317531643143a673a463a49153a1434351643180316310
private theorem box233_gram80_checked : box233_gram80.checkToFrom (encodedSigns sides) (finish box233Bounds) box233_gram78_right = true :=
  Tree.checkToFrom_close_eq box233_gram80_run (by decide +kernel)

def box233_gram78 : Tree 12 := .split 31 0xa57487936381a731a153a1868195a5746081a7317394715494517531917071547082873175317590a186819573a49083a8539853a15391538053a1434351 1 3 (60574975545512) box233_gram79 box233_gram80
private theorem box233_gram78_checked : box233_gram78.checkToFrom (encodedSigns sides) (finish box233Bounds) box233_gram77_left = true :=
  Tree.checkToFrom_split_eq box233_gram78_run box233_gram78_left_eq box233_gram78_right_eq box233_gram79_checked box233_gram80_checked

private def box233_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram77_right.bind (run (encodedSigns sides) 32 0x876287a186a1a186819591a3a8938793a953a15386728731763163a5a5747154a731753165317590631060a5819573a463a47394715490839853a1539153a0538053a143435175316531))).map Grid.toRows)
private def box233_gram81_run0 : Option (Grid 12) := box233_gram81_run0Rows.map Grid.ofRows
private theorem box233_gram81_run0_eq : (box233_gram77_right.bind (run (encodedSigns sides) 32 0x876287a186a1a186819591a3a8938793a953a15386728731763163a5a5747154a731753165317590631060a5819573a463a47394715490839853a1539153a0538053a143435175316531)) = box233_gram81_run0 := by decide +kernel

private def box233_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram81_run0.bind (run (encodedSigns sides) 5 0x876287a186a1a1868195))).map Grid.toRows)
private def box233_gram81_run32 : Option (Grid 12) := box233_gram81_run32Rows.map Grid.ofRows
private theorem box233_gram81_run32_eq : (box233_gram81_run0.bind (run (encodedSigns sides) 5 0x876287a186a1a1868195)) = box233_gram81_run32 := by decide +kernel

private theorem box233_gram81_run : box233_gram77_right.bind (run (encodedSigns sides) 37 0x876287a186a1a186819591a3a8938793a953a15386728731763163a5a5747154a731753165317590631060a5819573a463a47394715490839853a1539153a0538053a143435175316531) = box233_gram81_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x876287a186a1a186819591a3a8938793a953a15386728731763163a5a5747154a731753165317590631060a5819573a463a47394715490839853a1539153a0538053a143435175316531 box233_gram81_run0_eq (box233_gram81_run32_eq)

def box233_gram81 : Tree 12 := .close 37 0x876287a186a1a186819591a3a8938793a953a15386728731763163a5a5747154a731753165317590631060a5819573a463a47394715490839853a1539153a0538053a143435175316531
private theorem box233_gram81_checked : box233_gram81.checkToFrom (encodedSigns sides) (finish box233Bounds) box233_gram77_right = true :=
  Tree.checkToFrom_close_eq box233_gram81_run (by decide +kernel)

def box233_gram77 : Tree 12 := .split 6 0xa731a9505041403173944351 3 5 (-81902277125438) box233_gram78 box233_gram81
private theorem box233_gram77_checked : box233_gram77.checkToFrom (encodedSigns sides) (finish box233Bounds) box233_gram75_right = true :=
  Tree.checkToFrom_split_eq box233_gram77_run box233_gram77_left_eq box233_gram77_right_eq box233_gram78_checked box233_gram81_checked

def box233_gram75 : Tree 12 := .split 19 0x819571549183638175317590908380538195809571549183a053504175314031739498534351 1 3 (50060309931341) box233_gram76 box233_gram77
theorem box233_gram75_checked : box233_gram75.checkToFrom (encodedSigns sides) (finish box233Bounds) box233_gram59_right = true :=
  Tree.checkToFrom_split_eq box233_gram75_run box233_gram75_left_eq box233_gram75_right_eq box233_gram76_checked box233_gram77_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
