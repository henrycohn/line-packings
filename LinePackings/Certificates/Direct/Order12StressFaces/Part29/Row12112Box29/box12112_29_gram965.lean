module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_29_gram965_run : box12112_29_gram964_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram964_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram964_left

private def box12112_29_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram964_left 0 0 3 6 (44875049753697) false).map Grid.toRows)
private def box12112_29_gram965_left : Option (Grid 12) := box12112_29_gram965_leftRows.map Grid.ofRows
private theorem box12112_29_gram965_left_eq : splitChild? row12112Orientation.signs box12112_29_gram964_left 0 0 3 6 (44875049753697) false = box12112_29_gram965_left := by decide +kernel

private def box12112_29_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram964_left 0 0 3 6 (44875049753697) true).map Grid.toRows)
private def box12112_29_gram965_right : Option (Grid 12) := box12112_29_gram965_rightRows.map Grid.ofRows
private theorem box12112_29_gram965_right_eq : splitChild? row12112Orientation.signs box12112_29_gram964_left 0 0 3 6 (44875049753697) true = box12112_29_gram965_right := by decide +kernel

private def box12112_29_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram965_left.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_29_gram966_run0 : Option (Grid 12) := box12112_29_gram966_run0Rows.map Grid.ofRows
private theorem box12112_29_gram966_run0_eq : (box12112_29_gram965_left.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_29_gram966_run0 := by decide +kernel

private theorem box12112_29_gram966_run : box12112_29_gram965_left.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_29_gram966_run0 :=
  box12112_29_gram966_run0_eq

private def box12112_29_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram966_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram966_left : Option (Grid 12) := box12112_29_gram966_leftRows.map Grid.ofRows
private theorem box12112_29_gram966_left_eq : splitChild? row12112Orientation.signs box12112_29_gram966_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram966_left := by decide +kernel

private def box12112_29_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram966_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram966_right : Option (Grid 12) := box12112_29_gram966_rightRows.map Grid.ofRows
private theorem box12112_29_gram966_right_eq : splitChild? row12112Orientation.signs box12112_29_gram966_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram966_right := by decide +kernel

private theorem box12112_29_gram967_run : box12112_29_gram966_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram966_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram966_left

private def box12112_29_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram966_left 0 0 2 3 (45146451488163) false).map Grid.toRows)
private def box12112_29_gram967_left : Option (Grid 12) := box12112_29_gram967_leftRows.map Grid.ofRows
private theorem box12112_29_gram967_left_eq : splitChild? row12112Orientation.signs box12112_29_gram966_left 0 0 2 3 (45146451488163) false = box12112_29_gram967_left := by decide +kernel

private def box12112_29_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram966_left 0 0 2 3 (45146451488163) true).map Grid.toRows)
private def box12112_29_gram967_right : Option (Grid 12) := box12112_29_gram967_rightRows.map Grid.ofRows
private theorem box12112_29_gram967_right_eq : splitChild? row12112Orientation.signs box12112_29_gram966_left 0 0 2 3 (45146451488163) true = box12112_29_gram967_right := by decide +kernel

private def box12112_29_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram967_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_29_gram968_run0 : Option (Grid 12) := box12112_29_gram968_run0Rows.map Grid.ofRows
private theorem box12112_29_gram968_run0_eq : (box12112_29_gram967_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_29_gram968_run0 := by decide +kernel

private theorem box12112_29_gram968_run : box12112_29_gram967_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_29_gram968_run0 :=
  box12112_29_gram968_run0_eq

def box12112_29_gram968 : Tree 12 := .close 1 0x8632
private theorem box12112_29_gram968_checked : box12112_29_gram968.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram967_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram968_run (by decide +kernel)

private def box12112_29_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram967_right.bind (run row12112Orientation.signs 32 0x42b3b463426343b2b4326481843143214310b3874296b873b83264816451425164804031b3878465b873b26343b2b372b832653251324251549695865386b263b372b263b372653281325132538692867283b2637263816351628632613260322130))).map Grid.toRows)
private def box12112_29_gram969_run0 : Option (Grid 12) := box12112_29_gram969_run0Rows.map Grid.ofRows
private theorem box12112_29_gram969_run0_eq : (box12112_29_gram967_right.bind (run row12112Orientation.signs 32 0x42b3b463426343b2b4326481843143214310b3874296b873b83264816451425164804031b3878465b873b26343b2b372b832653251324251549695865386b263b372b263b372653281325132538692867283b2637263816351628632613260322130)) = box12112_29_gram969_run0 := by decide +kernel

private def box12112_29_gram969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram969_run0.bind (run row12112Orientation.signs 17 0x42b3b463426343b2b4326481843143214310b3874296b873b8326481645142516480))).map Grid.toRows)
private def box12112_29_gram969_run32 : Option (Grid 12) := box12112_29_gram969_run32Rows.map Grid.ofRows
private theorem box12112_29_gram969_run32_eq : (box12112_29_gram969_run0.bind (run row12112Orientation.signs 17 0x42b3b463426343b2b4326481843143214310b3874296b873b8326481645142516480)) = box12112_29_gram969_run32 := by decide +kernel

private theorem box12112_29_gram969_run : box12112_29_gram967_right.bind (run row12112Orientation.signs 49 0x42b3b463426343b2b4326481843143214310b3874296b873b83264816451425164804031b3878465b873b26343b2b372b832653251324251549695865386b263b372b263b372653281325132538692867283b2637263816351628632613260322130) = box12112_29_gram969_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x42b3b463426343b2b4326481843143214310b3874296b873b83264816451425164804031b3878465b873b26343b2b372b832653251324251549695865386b263b372b263b372653281325132538692867283b2637263816351628632613260322130 box12112_29_gram969_run0_eq (box12112_29_gram969_run32_eq)

def box12112_29_gram969 : Tree 12 := .close 49 0x42b3b463426343b2b4326481843143214310b3874296b873b83264816451425164804031b3878465b873b26343b2b372b832653251324251549695865386b263b372b263b372653281325132538692867283b2637263816351628632613260322130
private theorem box12112_29_gram969_checked : box12112_29_gram969.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram967_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram969_run (by decide +kernel)

def box12112_29_gram967 : Tree 12 := .split 0 0x0 2 3 (45146451488163) box12112_29_gram968 box12112_29_gram969
private theorem box12112_29_gram967_checked : box12112_29_gram967.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram966_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram967_run box12112_29_gram967_left_eq box12112_29_gram967_right_eq box12112_29_gram968_checked box12112_29_gram969_checked

private def box12112_29_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram966_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_29_gram970_run0 : Option (Grid 12) := box12112_29_gram970_run0Rows.map Grid.ofRows
private theorem box12112_29_gram970_run0_eq : (box12112_29_gram966_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_29_gram970_run0 := by decide +kernel

private theorem box12112_29_gram970_run : box12112_29_gram966_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_29_gram970_run0 :=
  box12112_29_gram970_run0_eq

def box12112_29_gram970 : Tree 12 := .close 1 0x8632
private theorem box12112_29_gram970_checked : box12112_29_gram970.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram966_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram970_run (by decide +kernel)

def box12112_29_gram966 : Tree 12 := .split 3 0x768386526532 2 8 (-96827986068340) box12112_29_gram967 box12112_29_gram970
private theorem box12112_29_gram966_checked : box12112_29_gram966.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram965_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram966_run box12112_29_gram966_left_eq box12112_29_gram966_right_eq box12112_29_gram967_checked box12112_29_gram970_checked

private def box12112_29_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram965_right.bind (run row12112Orientation.signs 6 0x7285756372637683b2636532))).map Grid.toRows)
private def box12112_29_gram971_run0 : Option (Grid 12) := box12112_29_gram971_run0Rows.map Grid.ofRows
private theorem box12112_29_gram971_run0_eq : (box12112_29_gram965_right.bind (run row12112Orientation.signs 6 0x7285756372637683b2636532)) = box12112_29_gram971_run0 := by decide +kernel

private theorem box12112_29_gram971_run : box12112_29_gram965_right.bind (run row12112Orientation.signs 6 0x7285756372637683b2636532) = box12112_29_gram971_run0 :=
  box12112_29_gram971_run0_eq

private def box12112_29_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram971_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram971_left : Option (Grid 12) := box12112_29_gram971_leftRows.map Grid.ofRows
private theorem box12112_29_gram971_left_eq : splitChild? row12112Orientation.signs box12112_29_gram971_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram971_left := by decide +kernel

private def box12112_29_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram971_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram971_right : Option (Grid 12) := box12112_29_gram971_rightRows.map Grid.ofRows
private theorem box12112_29_gram971_right_eq : splitChild? row12112Orientation.signs box12112_29_gram971_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram971_right := by decide +kernel

private def box12112_29_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram971_left.bind (run row12112Orientation.signs 27 0xb1949183b9638163936291628632b132613221309386328663828632928686b3b983b372b832b263b3729362b130b263b063b3727283))).map Grid.toRows)
private def box12112_29_gram972_run0 : Option (Grid 12) := box12112_29_gram972_run0Rows.map Grid.ofRows
private theorem box12112_29_gram972_run0_eq : (box12112_29_gram971_left.bind (run row12112Orientation.signs 27 0xb1949183b9638163936291628632b132613221309386328663828632928686b3b983b372b832b263b3729362b130b263b063b3727283)) = box12112_29_gram972_run0 := by decide +kernel

private theorem box12112_29_gram972_run : box12112_29_gram971_left.bind (run row12112Orientation.signs 27 0xb1949183b9638163936291628632b132613221309386328663828632928686b3b983b372b832b263b3729362b130b263b063b3727283) = box12112_29_gram972_run0 :=
  box12112_29_gram972_run0_eq

def box12112_29_gram972 : Tree 12 := .close 27 0xb1949183b9638163936291628632b132613221309386328663828632928686b3b983b372b832b263b3729362b130b263b063b3727283
private theorem box12112_29_gram972_checked : box12112_29_gram972.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram971_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram972_run (by decide +kernel)

private def box12112_29_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram971_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_29_gram973_run0 : Option (Grid 12) := box12112_29_gram973_run0Rows.map Grid.ofRows
private theorem box12112_29_gram973_run0_eq : (box12112_29_gram971_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_29_gram973_run0 := by decide +kernel

private theorem box12112_29_gram973_run : box12112_29_gram971_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_29_gram973_run0 :=
  box12112_29_gram973_run0_eq

def box12112_29_gram973 : Tree 12 := .close 2 0x86528632
private theorem box12112_29_gram973_checked : box12112_29_gram973.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram971_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram973_run (by decide +kernel)

def box12112_29_gram971 : Tree 12 := .split 6 0x7285756372637683b2636532 2 8 (-96827986068340) box12112_29_gram972 box12112_29_gram973
private theorem box12112_29_gram971_checked : box12112_29_gram971.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram965_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram971_run box12112_29_gram971_left_eq box12112_29_gram971_right_eq box12112_29_gram972_checked box12112_29_gram973_checked

def box12112_29_gram965 : Tree 12 := .split 0 0x0 3 6 (44875049753697) box12112_29_gram966 box12112_29_gram971
theorem box12112_29_gram965_checked : box12112_29_gram965.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram964_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram965_run box12112_29_gram965_left_eq box12112_29_gram965_right_eq box12112_29_gram966_checked box12112_29_gram971_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
