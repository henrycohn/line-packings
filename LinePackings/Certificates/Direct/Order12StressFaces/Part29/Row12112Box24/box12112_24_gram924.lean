module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram886_right.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_24_gram924_run0 : Option (Grid 12) := box12112_24_gram924_run0Rows.map Grid.ofRows
private theorem box12112_24_gram924_run0_eq : (box12112_24_gram886_right.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_24_gram924_run0 := by decide +kernel

private theorem box12112_24_gram924_run : box12112_24_gram886_right.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_24_gram924_run0 :=
  box12112_24_gram924_run0_eq

private def box12112_24_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram924_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram924_left : Option (Grid 12) := box12112_24_gram924_leftRows.map Grid.ofRows
private theorem box12112_24_gram924_left_eq : splitChild? row12112Orientation.signs box12112_24_gram924_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram924_left := by decide +kernel

private def box12112_24_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram924_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram924_right : Option (Grid 12) := box12112_24_gram924_rightRows.map Grid.ofRows
private theorem box12112_24_gram924_right_eq : splitChild? row12112Orientation.signs box12112_24_gram924_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram924_right := by decide +kernel

private theorem box12112_24_gram925_run : box12112_24_gram924_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram924_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram924_left

private def box12112_24_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram924_left 0 0 2 3 (74558552520078) false).map Grid.toRows)
private def box12112_24_gram925_left : Option (Grid 12) := box12112_24_gram925_leftRows.map Grid.ofRows
private theorem box12112_24_gram925_left_eq : splitChild? row12112Orientation.signs box12112_24_gram924_left 0 0 2 3 (74558552520078) false = box12112_24_gram925_left := by decide +kernel

private def box12112_24_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram924_left 0 0 2 3 (74558552520078) true).map Grid.toRows)
private def box12112_24_gram925_right : Option (Grid 12) := box12112_24_gram925_rightRows.map Grid.ofRows
private theorem box12112_24_gram925_right_eq : splitChild? row12112Orientation.signs box12112_24_gram924_left 0 0 2 3 (74558552520078) true = box12112_24_gram925_right := by decide +kernel

private def box12112_24_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram925_left.bind (run row12112Orientation.signs 7 0x9163936292717263b16261322130))).map Grid.toRows)
private def box12112_24_gram926_run0 : Option (Grid 12) := box12112_24_gram926_run0Rows.map Grid.ofRows
private theorem box12112_24_gram926_run0_eq : (box12112_24_gram925_left.bind (run row12112Orientation.signs 7 0x9163936292717263b16261322130)) = box12112_24_gram926_run0 := by decide +kernel

private theorem box12112_24_gram926_run : box12112_24_gram925_left.bind (run row12112Orientation.signs 7 0x9163936292717263b16261322130) = box12112_24_gram926_run0 :=
  box12112_24_gram926_run0_eq

private def box12112_24_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram926_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram926_left : Option (Grid 12) := box12112_24_gram926_leftRows.map Grid.ofRows
private theorem box12112_24_gram926_left_eq : splitChild? row12112Orientation.signs box12112_24_gram926_run0 0 0 3 6 (54727129396237) false = box12112_24_gram926_left := by decide +kernel

private def box12112_24_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram926_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram926_right : Option (Grid 12) := box12112_24_gram926_rightRows.map Grid.ofRows
private theorem box12112_24_gram926_right_eq : splitChild? row12112Orientation.signs box12112_24_gram926_run0 0 0 3 6 (54727129396237) true = box12112_24_gram926_right := by decide +kernel

private def box12112_24_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram926_left.bind (run row12112Orientation.signs 32 0xb142b4324281843143214310421042a55461403151ba43b2b372a1526532b13251324251a2b8549695865386a8b5b863b563b263b372653251325386b263b3728632813286738173b263b3727632713272837285756372637683b263816365326132))).map Grid.toRows)
private def box12112_24_gram927_run0 : Option (Grid 12) := box12112_24_gram927_run0Rows.map Grid.ofRows
private theorem box12112_24_gram927_run0_eq : (box12112_24_gram926_left.bind (run row12112Orientation.signs 32 0xb142b4324281843143214310421042a55461403151ba43b2b372a1526532b13251324251a2b8549695865386a8b5b863b563b263b372653251325386b263b3728632813286738173b263b3727632713272837285756372637683b263816365326132)) = box12112_24_gram927_run0 := by decide +kernel

private def box12112_24_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram927_run0.bind (run row12112Orientation.signs 17 0xb142b4324281843143214310421042a55461403151ba43b2b372a1526532b1325132))).map Grid.toRows)
private def box12112_24_gram927_run32 : Option (Grid 12) := box12112_24_gram927_run32Rows.map Grid.ofRows
private theorem box12112_24_gram927_run32_eq : (box12112_24_gram927_run0.bind (run row12112Orientation.signs 17 0xb142b4324281843143214310421042a55461403151ba43b2b372a1526532b1325132)) = box12112_24_gram927_run32 := by decide +kernel

private theorem box12112_24_gram927_run : box12112_24_gram926_left.bind (run row12112Orientation.signs 49 0xb142b4324281843143214310421042a55461403151ba43b2b372a1526532b13251324251a2b8549695865386a8b5b863b563b263b372653251325386b263b3728632813286738173b263b3727632713272837285756372637683b263816365326132) = box12112_24_gram927_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb142b4324281843143214310421042a55461403151ba43b2b372a1526532b13251324251a2b8549695865386a8b5b863b563b263b372653251325386b263b3728632813286738173b263b3727632713272837285756372637683b263816365326132 box12112_24_gram927_run0_eq (box12112_24_gram927_run32_eq)

def box12112_24_gram927 : Tree 12 := .close 49 0xb142b4324281843143214310421042a55461403151ba43b2b372a1526532b13251324251a2b8549695865386a8b5b863b563b263b372653251325386b263b3728632813286738173b263b3727632713272837285756372637683b263816365326132
private theorem box12112_24_gram927_checked : box12112_24_gram927.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram926_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram927_run (by decide +kernel)

private def box12112_24_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram926_right.bind (run row12112Orientation.signs 32 0x71547483718384b274b243b2b482b372845243528152543242b175815461532151ba4296b1a56194b563a1526532b132513264817521a2b87496538692865186a8b58465b863b563b2638263b3728632813286738173b263b37276327132a1947283726391629271728576837563b2637263816365326132))).map Grid.toRows)
private def box12112_24_gram928_run0 : Option (Grid 12) := box12112_24_gram928_run0Rows.map Grid.ofRows
private theorem box12112_24_gram928_run0_eq : (box12112_24_gram926_right.bind (run row12112Orientation.signs 32 0x71547483718384b274b243b2b482b372845243528152543242b175815461532151ba4296b1a56194b563a1526532b132513264817521a2b87496538692865186a8b58465b863b563b2638263b3728632813286738173b263b37276327132a1947283726391629271728576837563b2637263816365326132)) = box12112_24_gram928_run0 := by decide +kernel

private def box12112_24_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram928_run0.bind (run row12112Orientation.signs 28 0x71547483718384b274b243b2b482b372845243528152543242b175815461532151ba4296b1a56194b563a1526532b132513264817521a2b8))).map Grid.toRows)
private def box12112_24_gram928_run32 : Option (Grid 12) := box12112_24_gram928_run32Rows.map Grid.ofRows
private theorem box12112_24_gram928_run32_eq : (box12112_24_gram928_run0.bind (run row12112Orientation.signs 28 0x71547483718384b274b243b2b482b372845243528152543242b175815461532151ba4296b1a56194b563a1526532b132513264817521a2b8)) = box12112_24_gram928_run32 := by decide +kernel

private theorem box12112_24_gram928_run : box12112_24_gram926_right.bind (run row12112Orientation.signs 60 0x71547483718384b274b243b2b482b372845243528152543242b175815461532151ba4296b1a56194b563a1526532b132513264817521a2b87496538692865186a8b58465b863b563b2638263b3728632813286738173b263b37276327132a1947283726391629271728576837563b2637263816365326132) = box12112_24_gram928_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x71547483718384b274b243b2b482b372845243528152543242b175815461532151ba4296b1a56194b563a1526532b132513264817521a2b87496538692865186a8b58465b863b563b2638263b3728632813286738173b263b37276327132a1947283726391629271728576837563b2637263816365326132 box12112_24_gram928_run0_eq (box12112_24_gram928_run32_eq)

def box12112_24_gram928 : Tree 12 := .close 60 0x71547483718384b274b243b2b482b372845243528152543242b175815461532151ba4296b1a56194b563a1526532b132513264817521a2b87496538692865186a8b58465b863b563b2638263b3728632813286738173b263b37276327132a1947283726391629271728576837563b2637263816365326132
private theorem box12112_24_gram928_checked : box12112_24_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram926_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram928_run (by decide +kernel)

def box12112_24_gram926 : Tree 12 := .split 7 0x9163936292717263b16261322130 3 6 (54727129396237) box12112_24_gram927 box12112_24_gram928
private theorem box12112_24_gram926_checked : box12112_24_gram926.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram925_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram926_run box12112_24_gram926_left_eq box12112_24_gram926_right_eq box12112_24_gram927_checked box12112_24_gram928_checked

private def box12112_24_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram925_right.bind (run row12112Orientation.signs 10 0x91639362927172834253b1626132513272302130))).map Grid.toRows)
private def box12112_24_gram929_run0 : Option (Grid 12) := box12112_24_gram929_run0Rows.map Grid.ofRows
private theorem box12112_24_gram929_run0_eq : (box12112_24_gram925_right.bind (run row12112Orientation.signs 10 0x91639362927172834253b1626132513272302130)) = box12112_24_gram929_run0 := by decide +kernel

private theorem box12112_24_gram929_run : box12112_24_gram925_right.bind (run row12112Orientation.signs 10 0x91639362927172834253b1626132513272302130) = box12112_24_gram929_run0 :=
  box12112_24_gram929_run0_eq

private def box12112_24_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram929_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram929_left : Option (Grid 12) := box12112_24_gram929_leftRows.map Grid.ofRows
private theorem box12112_24_gram929_left_eq : splitChild? row12112Orientation.signs box12112_24_gram929_run0 0 0 3 6 (54727129396237) false = box12112_24_gram929_left := by decide +kernel

private def box12112_24_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram929_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram929_right : Option (Grid 12) := box12112_24_gram929_rightRows.map Grid.ofRows
private theorem box12112_24_gram929_right_eq : splitChild? row12112Orientation.signs box12112_24_gram929_run0 0 0 3 6 (54727129396237) true = box12112_24_gram929_right := by decide +kernel

private theorem box12112_24_gram930_run : box12112_24_gram929_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram929_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram929_left

private def box12112_24_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram929_left 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram930_left : Option (Grid 12) := box12112_24_gram930_leftRows.map Grid.ofRows
private theorem box12112_24_gram930_left_eq : splitChild? row12112Orientation.signs box12112_24_gram929_left 0 0 2 8 (-106133392324147) false = box12112_24_gram930_left := by decide +kernel

private def box12112_24_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram929_left 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram930_right : Option (Grid 12) := box12112_24_gram930_rightRows.map Grid.ofRows
private theorem box12112_24_gram930_right_eq : splitChild? row12112Orientation.signs box12112_24_gram929_left 0 0 2 8 (-106133392324147) true = box12112_24_gram930_right := by decide +kernel

private theorem box12112_24_gram931_run : box12112_24_gram930_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram930_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram930_left

private def box12112_24_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram930_left 0 0 2 3 (82553617692681) false).map Grid.toRows)
private def box12112_24_gram931_left : Option (Grid 12) := box12112_24_gram931_leftRows.map Grid.ofRows
private theorem box12112_24_gram931_left_eq : splitChild? row12112Orientation.signs box12112_24_gram930_left 0 0 2 3 (82553617692681) false = box12112_24_gram931_left := by decide +kernel

private def box12112_24_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram930_left 0 0 2 3 (82553617692681) true).map Grid.toRows)
private def box12112_24_gram931_right : Option (Grid 12) := box12112_24_gram931_rightRows.map Grid.ofRows
private theorem box12112_24_gram931_right_eq : splitChild? row12112Orientation.signs box12112_24_gram930_left 0 0 2 3 (82553617692681) true = box12112_24_gram931_right := by decide +kernel

private def box12112_24_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram931_left.bind (run row12112Orientation.signs 19 0x6194643040634031432142104391403193624391926191839362815281326132513260322130))).map Grid.toRows)
private def box12112_24_gram932_run0 : Option (Grid 12) := box12112_24_gram932_run0Rows.map Grid.ofRows
private theorem box12112_24_gram932_run0_eq : (box12112_24_gram931_left.bind (run row12112Orientation.signs 19 0x6194643040634031432142104391403193624391926191839362815281326132513260322130)) = box12112_24_gram932_run0 := by decide +kernel

private theorem box12112_24_gram932_run : box12112_24_gram931_left.bind (run row12112Orientation.signs 19 0x6194643040634031432142104391403193624391926191839362815281326132513260322130) = box12112_24_gram932_run0 :=
  box12112_24_gram932_run0_eq

def box12112_24_gram932 : Tree 12 := .close 19 0x6194643040634031432142104391403193624391926191839362815281326132513260322130
private theorem box12112_24_gram932_checked : box12112_24_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram931_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram932_run (by decide +kernel)

private def box12112_24_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram931_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130))).map Grid.toRows)
private def box12112_24_gram933_run0 : Option (Grid 12) := box12112_24_gram933_run0Rows.map Grid.ofRows
private theorem box12112_24_gram933_run0_eq : (box12112_24_gram931_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130)) = box12112_24_gram933_run0 := by decide +kernel

private theorem box12112_24_gram933_run : box12112_24_gram931_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130) = box12112_24_gram933_run0 :=
  box12112_24_gram933_run0_eq

def box12112_24_gram933 : Tree 12 := .close 12 0x619464304031432143914210918393628132613260322130
private theorem box12112_24_gram933_checked : box12112_24_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram931_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram933_run (by decide +kernel)

def box12112_24_gram931 : Tree 12 := .split 0 0x0 2 3 (82553617692681) box12112_24_gram932 box12112_24_gram933
private theorem box12112_24_gram931_checked : box12112_24_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram930_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram931_run box12112_24_gram931_left_eq box12112_24_gram931_right_eq box12112_24_gram932_checked box12112_24_gram933_checked

private def box12112_24_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram930_right.bind (run row12112Orientation.signs 6 0x768386528152653251325382))).map Grid.toRows)
private def box12112_24_gram934_run0 : Option (Grid 12) := box12112_24_gram934_run0Rows.map Grid.ofRows
private theorem box12112_24_gram934_run0_eq : (box12112_24_gram930_right.bind (run row12112Orientation.signs 6 0x768386528152653251325382)) = box12112_24_gram934_run0 := by decide +kernel

private theorem box12112_24_gram934_run : box12112_24_gram930_right.bind (run row12112Orientation.signs 6 0x768386528152653251325382) = box12112_24_gram934_run0 :=
  box12112_24_gram934_run0_eq

private def box12112_24_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram934_run0 0 0 2 3 (82553617692681) false).map Grid.toRows)
private def box12112_24_gram934_left : Option (Grid 12) := box12112_24_gram934_leftRows.map Grid.ofRows
private theorem box12112_24_gram934_left_eq : splitChild? row12112Orientation.signs box12112_24_gram934_run0 0 0 2 3 (82553617692681) false = box12112_24_gram934_left := by decide +kernel

private def box12112_24_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram934_run0 0 0 2 3 (82553617692681) true).map Grid.toRows)
private def box12112_24_gram934_right : Option (Grid 12) := box12112_24_gram934_rightRows.map Grid.ofRows
private theorem box12112_24_gram934_right_eq : splitChild? row12112Orientation.signs box12112_24_gram934_run0 0 0 2 3 (82553617692681) true = box12112_24_gram934_right := by decide +kernel

private def box12112_24_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram934_left.bind (run row12112Orientation.signs 14 0x85424281846154614251549695868465518286326532813261322130))).map Grid.toRows)
private def box12112_24_gram935_run0 : Option (Grid 12) := box12112_24_gram935_run0Rows.map Grid.ofRows
private theorem box12112_24_gram935_run0_eq : (box12112_24_gram934_left.bind (run row12112Orientation.signs 14 0x85424281846154614251549695868465518286326532813261322130)) = box12112_24_gram935_run0 := by decide +kernel

private theorem box12112_24_gram935_run : box12112_24_gram934_left.bind (run row12112Orientation.signs 14 0x85424281846154614251549695868465518286326532813261322130) = box12112_24_gram935_run0 :=
  box12112_24_gram935_run0_eq

def box12112_24_gram935 : Tree 12 := .close 14 0x85424281846154614251549695868465518286326532813261322130
private theorem box12112_24_gram935_checked : box12112_24_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram934_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram935_run (by decide +kernel)

private def box12112_24_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram934_right.bind (run row12112Orientation.signs 30 0xb16464b3b463b372b172b432648184314321b1a54285b563b263b372439154614210b276a19476837283726353825182916286328132613251322130))).map Grid.toRows)
private def box12112_24_gram936_run0 : Option (Grid 12) := box12112_24_gram936_run0Rows.map Grid.ofRows
private theorem box12112_24_gram936_run0_eq : (box12112_24_gram934_right.bind (run row12112Orientation.signs 30 0xb16464b3b463b372b172b432648184314321b1a54285b563b263b372439154614210b276a19476837283726353825182916286328132613251322130)) = box12112_24_gram936_run0 := by decide +kernel

private theorem box12112_24_gram936_run : box12112_24_gram934_right.bind (run row12112Orientation.signs 30 0xb16464b3b463b372b172b432648184314321b1a54285b563b263b372439154614210b276a19476837283726353825182916286328132613251322130) = box12112_24_gram936_run0 :=
  box12112_24_gram936_run0_eq

def box12112_24_gram936 : Tree 12 := .close 30 0xb16464b3b463b372b172b432648184314321b1a54285b563b263b372439154614210b276a19476837283726353825182916286328132613251322130
private theorem box12112_24_gram936_checked : box12112_24_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram934_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram936_run (by decide +kernel)

def box12112_24_gram934 : Tree 12 := .split 6 0x768386528152653251325382 2 3 (82553617692681) box12112_24_gram935 box12112_24_gram936
private theorem box12112_24_gram934_checked : box12112_24_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram930_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram934_run box12112_24_gram934_left_eq box12112_24_gram934_right_eq box12112_24_gram935_checked box12112_24_gram936_checked

def box12112_24_gram930 : Tree 12 := .split 0 0x0 2 8 (-106133392324147) box12112_24_gram931 box12112_24_gram934
private theorem box12112_24_gram930_checked : box12112_24_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram929_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram930_run box12112_24_gram930_left_eq box12112_24_gram930_right_eq box12112_24_gram931_checked box12112_24_gram934_checked

private def box12112_24_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram929_right.bind (run row12112Orientation.signs 4 0x7563b26391626132))).map Grid.toRows)
private def box12112_24_gram937_run0 : Option (Grid 12) := box12112_24_gram937_run0Rows.map Grid.ofRows
private theorem box12112_24_gram937_run0_eq : (box12112_24_gram929_right.bind (run row12112Orientation.signs 4 0x7563b26391626132)) = box12112_24_gram937_run0 := by decide +kernel

private theorem box12112_24_gram937_run : box12112_24_gram929_right.bind (run row12112Orientation.signs 4 0x7563b26391626132) = box12112_24_gram937_run0 :=
  box12112_24_gram937_run0_eq

private def box12112_24_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram937_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram937_left : Option (Grid 12) := box12112_24_gram937_leftRows.map Grid.ofRows
private theorem box12112_24_gram937_left_eq : splitChild? row12112Orientation.signs box12112_24_gram937_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram937_left := by decide +kernel

private def box12112_24_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram937_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram937_right : Option (Grid 12) := box12112_24_gram937_rightRows.map Grid.ofRows
private theorem box12112_24_gram937_right_eq : splitChild? row12112Orientation.signs box12112_24_gram937_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram937_right := by decide +kernel

private def box12112_24_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram937_left.bind (run row12112Orientation.signs 8 0x40314391728593629271752172857283))).map Grid.toRows)
private def box12112_24_gram938_run0 : Option (Grid 12) := box12112_24_gram938_run0Rows.map Grid.ofRows
private theorem box12112_24_gram938_run0_eq : (box12112_24_gram937_left.bind (run row12112Orientation.signs 8 0x40314391728593629271752172857283)) = box12112_24_gram938_run0 := by decide +kernel

private theorem box12112_24_gram938_run : box12112_24_gram937_left.bind (run row12112Orientation.signs 8 0x40314391728593629271752172857283) = box12112_24_gram938_run0 :=
  box12112_24_gram938_run0_eq

private def box12112_24_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram938_run0 0 0 2 3 (82553617692681) false).map Grid.toRows)
private def box12112_24_gram938_left : Option (Grid 12) := box12112_24_gram938_leftRows.map Grid.ofRows
private theorem box12112_24_gram938_left_eq : splitChild? row12112Orientation.signs box12112_24_gram938_run0 0 0 2 3 (82553617692681) false = box12112_24_gram938_left := by decide +kernel

private def box12112_24_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram938_run0 0 0 2 3 (82553617692681) true).map Grid.toRows)
private def box12112_24_gram938_right : Option (Grid 12) := box12112_24_gram938_rightRows.map Grid.ofRows
private theorem box12112_24_gram938_right_eq : splitChild? row12112Orientation.signs box12112_24_gram938_run0 0 0 2 3 (82553617692681) true = box12112_24_gram938_right := by decide +kernel

private def box12112_24_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram938_left.bind (run row12112Orientation.signs 32 0x6194917474b2b4324251742143216430423054ba42967483b563b26340638453b372b43240314321643042304210b263b372403143217285b263b372439175214210728572837183b263b372916281526532813261325132603275212130))).map Grid.toRows)
private def box12112_24_gram939_run0 : Option (Grid 12) := box12112_24_gram939_run0Rows.map Grid.ofRows
private theorem box12112_24_gram939_run0_eq : (box12112_24_gram938_left.bind (run row12112Orientation.signs 32 0x6194917474b2b4324251742143216430423054ba42967483b563b26340638453b372b43240314321643042304210b263b372403143217285b263b372439175214210728572837183b263b372916281526532813261325132603275212130)) = box12112_24_gram939_run0 := by decide +kernel

private def box12112_24_gram939_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram939_run0.bind (run row12112Orientation.signs 15 0x6194917474b2b4324251742143216430423054ba42967483b563b2634063))).map Grid.toRows)
private def box12112_24_gram939_run32 : Option (Grid 12) := box12112_24_gram939_run32Rows.map Grid.ofRows
private theorem box12112_24_gram939_run32_eq : (box12112_24_gram939_run0.bind (run row12112Orientation.signs 15 0x6194917474b2b4324251742143216430423054ba42967483b563b2634063)) = box12112_24_gram939_run32 := by decide +kernel

private theorem box12112_24_gram939_run : box12112_24_gram938_left.bind (run row12112Orientation.signs 47 0x6194917474b2b4324251742143216430423054ba42967483b563b26340638453b372b43240314321643042304210b263b372403143217285b263b372439175214210728572837183b263b372916281526532813261325132603275212130) = box12112_24_gram939_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x6194917474b2b4324251742143216430423054ba42967483b563b26340638453b372b43240314321643042304210b263b372403143217285b263b372439175214210728572837183b263b372916281526532813261325132603275212130 box12112_24_gram939_run0_eq (box12112_24_gram939_run32_eq)

def box12112_24_gram939 : Tree 12 := .close 47 0x6194917474b2b4324251742143216430423054ba42967483b563b26340638453b372b43240314321643042304210b263b372403143217285b263b372439175214210728572837183b263b372916281526532813261325132603275212130
private theorem box12112_24_gram939_checked : box12112_24_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram938_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram939_run (by decide +kernel)

private def box12112_24_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram938_right.bind (run row12112Orientation.signs 13 0x6194643040634031432143914251421091626132513260322130))).map Grid.toRows)
private def box12112_24_gram940_run0 : Option (Grid 12) := box12112_24_gram940_run0Rows.map Grid.ofRows
private theorem box12112_24_gram940_run0_eq : (box12112_24_gram938_right.bind (run row12112Orientation.signs 13 0x6194643040634031432143914251421091626132513260322130)) = box12112_24_gram940_run0 := by decide +kernel

private theorem box12112_24_gram940_run : box12112_24_gram938_right.bind (run row12112Orientation.signs 13 0x6194643040634031432143914251421091626132513260322130) = box12112_24_gram940_run0 :=
  box12112_24_gram940_run0_eq

def box12112_24_gram940 : Tree 12 := .close 13 0x6194643040634031432143914251421091626132513260322130
private theorem box12112_24_gram940_checked : box12112_24_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram938_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram940_run (by decide +kernel)

def box12112_24_gram938 : Tree 12 := .split 8 0x40314391728593629271752172857283 2 3 (82553617692681) box12112_24_gram939 box12112_24_gram940
private theorem box12112_24_gram938_checked : box12112_24_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram937_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram938_run box12112_24_gram938_left_eq box12112_24_gram938_right_eq box12112_24_gram939_checked box12112_24_gram940_checked

private def box12112_24_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram937_right.bind (run row12112Orientation.signs 6 0x768386528152653251325382))).map Grid.toRows)
private def box12112_24_gram941_run0 : Option (Grid 12) := box12112_24_gram941_run0Rows.map Grid.ofRows
private theorem box12112_24_gram941_run0_eq : (box12112_24_gram937_right.bind (run row12112Orientation.signs 6 0x768386528152653251325382)) = box12112_24_gram941_run0 := by decide +kernel

private theorem box12112_24_gram941_run : box12112_24_gram937_right.bind (run row12112Orientation.signs 6 0x768386528152653251325382) = box12112_24_gram941_run0 :=
  box12112_24_gram941_run0_eq

private def box12112_24_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram941_run0 0 0 2 3 (82553617692681) false).map Grid.toRows)
private def box12112_24_gram941_left : Option (Grid 12) := box12112_24_gram941_leftRows.map Grid.ofRows
private theorem box12112_24_gram941_left_eq : splitChild? row12112Orientation.signs box12112_24_gram941_run0 0 0 2 3 (82553617692681) false = box12112_24_gram941_left := by decide +kernel

private def box12112_24_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram941_run0 0 0 2 3 (82553617692681) true).map Grid.toRows)
private def box12112_24_gram941_right : Option (Grid 12) := box12112_24_gram941_rightRows.map Grid.ofRows
private theorem box12112_24_gram941_right_eq : splitChild? row12112Orientation.signs box12112_24_gram941_run0 0 0 2 3 (82553617692681) true = box12112_24_gram941_right := by decide +kernel

private def box12112_24_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram941_left.bind (run row12112Orientation.signs 17 0x54324381428184615461425154969586846551828162863265328132613251322130))).map Grid.toRows)
private def box12112_24_gram942_run0 : Option (Grid 12) := box12112_24_gram942_run0Rows.map Grid.ofRows
private theorem box12112_24_gram942_run0_eq : (box12112_24_gram941_left.bind (run row12112Orientation.signs 17 0x54324381428184615461425154969586846551828162863265328132613251322130)) = box12112_24_gram942_run0 := by decide +kernel

private theorem box12112_24_gram942_run : box12112_24_gram941_left.bind (run row12112Orientation.signs 17 0x54324381428184615461425154969586846551828162863265328132613251322130) = box12112_24_gram942_run0 :=
  box12112_24_gram942_run0_eq

def box12112_24_gram942 : Tree 12 := .close 17 0x54324381428184615461425154969586846551828162863265328132613251322130
private theorem box12112_24_gram942_checked : box12112_24_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram941_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram942_run (by decide +kernel)

private def box12112_24_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram941_right.bind (run row12112Orientation.signs 25 0x71b6b1a5a1946194b563a982b372b17265326481a251b276a194768372837183726353825182916286328132613251322130))).map Grid.toRows)
private def box12112_24_gram943_run0 : Option (Grid 12) := box12112_24_gram943_run0Rows.map Grid.ofRows
private theorem box12112_24_gram943_run0_eq : (box12112_24_gram941_right.bind (run row12112Orientation.signs 25 0x71b6b1a5a1946194b563a982b372b17265326481a251b276a194768372837183726353825182916286328132613251322130)) = box12112_24_gram943_run0 := by decide +kernel

private theorem box12112_24_gram943_run : box12112_24_gram941_right.bind (run row12112Orientation.signs 25 0x71b6b1a5a1946194b563a982b372b17265326481a251b276a194768372837183726353825182916286328132613251322130) = box12112_24_gram943_run0 :=
  box12112_24_gram943_run0_eq

def box12112_24_gram943 : Tree 12 := .close 25 0x71b6b1a5a1946194b563a982b372b17265326481a251b276a194768372837183726353825182916286328132613251322130
private theorem box12112_24_gram943_checked : box12112_24_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram941_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram943_run (by decide +kernel)

def box12112_24_gram941 : Tree 12 := .split 6 0x768386528152653251325382 2 3 (82553617692681) box12112_24_gram942 box12112_24_gram943
private theorem box12112_24_gram941_checked : box12112_24_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram937_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram941_run box12112_24_gram941_left_eq box12112_24_gram941_right_eq box12112_24_gram942_checked box12112_24_gram943_checked

def box12112_24_gram937 : Tree 12 := .split 4 0x7563b26391626132 2 8 (-106133392324147) box12112_24_gram938 box12112_24_gram941
private theorem box12112_24_gram937_checked : box12112_24_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram929_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram937_run box12112_24_gram937_left_eq box12112_24_gram937_right_eq box12112_24_gram938_checked box12112_24_gram941_checked

def box12112_24_gram929 : Tree 12 := .split 10 0x91639362927172834253b1626132513272302130 3 6 (54727129396237) box12112_24_gram930 box12112_24_gram937
private theorem box12112_24_gram929_checked : box12112_24_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram925_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram929_run box12112_24_gram929_left_eq box12112_24_gram929_right_eq box12112_24_gram930_checked box12112_24_gram937_checked

def box12112_24_gram925 : Tree 12 := .split 0 0x0 2 3 (74558552520078) box12112_24_gram926 box12112_24_gram929
private theorem box12112_24_gram925_checked : box12112_24_gram925.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram924_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram925_run box12112_24_gram925_left_eq box12112_24_gram925_right_eq box12112_24_gram926_checked box12112_24_gram929_checked

private theorem box12112_24_gram944_run : box12112_24_gram924_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram924_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram924_right

private def box12112_24_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram924_right 0 0 2 3 (74558552520078) false).map Grid.toRows)
private def box12112_24_gram944_left : Option (Grid 12) := box12112_24_gram944_leftRows.map Grid.ofRows
private theorem box12112_24_gram944_left_eq : splitChild? row12112Orientation.signs box12112_24_gram924_right 0 0 2 3 (74558552520078) false = box12112_24_gram944_left := by decide +kernel

private def box12112_24_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram924_right 0 0 2 3 (74558552520078) true).map Grid.toRows)
private def box12112_24_gram944_right : Option (Grid 12) := box12112_24_gram944_rightRows.map Grid.ofRows
private theorem box12112_24_gram944_right_eq : splitChild? row12112Orientation.signs box12112_24_gram924_right 0 0 2 3 (74558552520078) true = box12112_24_gram944_right := by decide +kernel

private def box12112_24_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram944_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_24_gram945_run0 : Option (Grid 12) := box12112_24_gram945_run0Rows.map Grid.ofRows
private theorem box12112_24_gram945_run0_eq : (box12112_24_gram944_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_24_gram945_run0 := by decide +kernel

private theorem box12112_24_gram945_run : box12112_24_gram944_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_24_gram945_run0 :=
  box12112_24_gram945_run0_eq

def box12112_24_gram945 : Tree 12 := .close 3 0x865286326532
private theorem box12112_24_gram945_checked : box12112_24_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram944_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram945_run (by decide +kernel)

private def box12112_24_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram944_right.bind (run row12112Orientation.signs 20 0x61946182916281326481213092863286846582638163658263826182863286218652813261322130))).map Grid.toRows)
private def box12112_24_gram946_run0 : Option (Grid 12) := box12112_24_gram946_run0Rows.map Grid.ofRows
private theorem box12112_24_gram946_run0_eq : (box12112_24_gram944_right.bind (run row12112Orientation.signs 20 0x61946182916281326481213092863286846582638163658263826182863286218652813261322130)) = box12112_24_gram946_run0 := by decide +kernel

private theorem box12112_24_gram946_run : box12112_24_gram944_right.bind (run row12112Orientation.signs 20 0x61946182916281326481213092863286846582638163658263826182863286218652813261322130) = box12112_24_gram946_run0 :=
  box12112_24_gram946_run0_eq

def box12112_24_gram946 : Tree 12 := .close 20 0x61946182916281326481213092863286846582638163658263826182863286218652813261322130
private theorem box12112_24_gram946_checked : box12112_24_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram944_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram946_run (by decide +kernel)

def box12112_24_gram944 : Tree 12 := .split 0 0x0 2 3 (74558552520078) box12112_24_gram945 box12112_24_gram946
private theorem box12112_24_gram944_checked : box12112_24_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram924_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram944_run box12112_24_gram944_left_eq box12112_24_gram944_right_eq box12112_24_gram945_checked box12112_24_gram946_checked

def box12112_24_gram924 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-94769787918477) box12112_24_gram925 box12112_24_gram944
theorem box12112_24_gram924_checked : box12112_24_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram886_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram924_run box12112_24_gram924_left_eq box12112_24_gram924_right_eq box12112_24_gram925_checked box12112_24_gram944_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
