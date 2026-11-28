module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_7_gram78_run : box18909_7_gram42_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram42_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram42_right

private def box18909_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram42_right 0 0 5 9 (27445641140480) false).map Grid.toRows)
private def box18909_7_gram78_left : Option (Grid 12) := box18909_7_gram78_leftRows.map Grid.ofRows
private theorem box18909_7_gram78_left_eq : splitChild? row18909Orientation.signs box18909_7_gram42_right 0 0 5 9 (27445641140480) false = box18909_7_gram78_left := by decide +kernel

private def box18909_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram42_right 0 0 5 9 (27445641140480) true).map Grid.toRows)
private def box18909_7_gram78_right : Option (Grid 12) := box18909_7_gram78_rightRows.map Grid.ofRows
private theorem box18909_7_gram78_right_eq : splitChild? row18909Orientation.signs box18909_7_gram42_right 0 0 5 9 (27445641140480) true = box18909_7_gram78_right := by decide +kernel

private theorem box18909_7_gram79_run : box18909_7_gram78_left.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram78_left :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram78_left

private def box18909_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram78_left 0 0 1 9 (51736125059987) false).map Grid.toRows)
private def box18909_7_gram79_left : Option (Grid 12) := box18909_7_gram79_leftRows.map Grid.ofRows
private theorem box18909_7_gram79_left_eq : splitChild? row18909Orientation.signs box18909_7_gram78_left 0 0 1 9 (51736125059987) false = box18909_7_gram79_left := by decide +kernel

private def box18909_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram78_left 0 0 1 9 (51736125059987) true).map Grid.toRows)
private def box18909_7_gram79_right : Option (Grid 12) := box18909_7_gram79_rightRows.map Grid.ofRows
private theorem box18909_7_gram79_right_eq : splitChild? row18909Orientation.signs box18909_7_gram78_left 0 0 1 9 (51736125059987) true = box18909_7_gram79_right := by decide +kernel

private def box18909_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram79_left.bind (run row18909Orientation.signs 20 0x21303210215360923210925321539051213032102153213032102130321061942153549153914391))).map Grid.toRows)
private def box18909_7_gram80_run0 : Option (Grid 12) := box18909_7_gram80_run0Rows.map Grid.ofRows
private theorem box18909_7_gram80_run0_eq : (box18909_7_gram79_left.bind (run row18909Orientation.signs 20 0x21303210215360923210925321539051213032102153213032102130321061942153549153914391)) = box18909_7_gram80_run0 := by decide +kernel

private theorem box18909_7_gram80_run : box18909_7_gram79_left.bind (run row18909Orientation.signs 20 0x21303210215360923210925321539051213032102153213032102130321061942153549153914391) = box18909_7_gram80_run0 :=
  box18909_7_gram80_run0_eq

private def box18909_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram80_run0 0 0 3 9 (-40595933065233) false).map Grid.toRows)
private def box18909_7_gram80_left : Option (Grid 12) := box18909_7_gram80_leftRows.map Grid.ofRows
private theorem box18909_7_gram80_left_eq : splitChild? row18909Orientation.signs box18909_7_gram80_run0 0 0 3 9 (-40595933065233) false = box18909_7_gram80_left := by decide +kernel

private def box18909_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram80_run0 0 0 3 9 (-40595933065233) true).map Grid.toRows)
private def box18909_7_gram80_right : Option (Grid 12) := box18909_7_gram80_rightRows.map Grid.ofRows
private theorem box18909_7_gram80_right_eq : splitChild? row18909Orientation.signs box18909_7_gram80_run0 0 0 3 9 (-40595933065233) true = box18909_7_gram80_right := by decide +kernel

private def box18909_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram80_left.bind (run row18909Orientation.signs 7 0x7691749163976193765363926390))).map Grid.toRows)
private def box18909_7_gram81_run0 : Option (Grid 12) := box18909_7_gram81_run0Rows.map Grid.ofRows
private theorem box18909_7_gram81_run0_eq : (box18909_7_gram80_left.bind (run row18909Orientation.signs 7 0x7691749163976193765363926390)) = box18909_7_gram81_run0 := by decide +kernel

private theorem box18909_7_gram81_run : box18909_7_gram80_left.bind (run row18909Orientation.signs 7 0x7691749163976193765363926390) = box18909_7_gram81_run0 :=
  box18909_7_gram81_run0_eq

private def box18909_7_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram81_run0 0 0 5 9 (11547251292103) false).map Grid.toRows)
private def box18909_7_gram81_left : Option (Grid 12) := box18909_7_gram81_leftRows.map Grid.ofRows
private theorem box18909_7_gram81_left_eq : splitChild? row18909Orientation.signs box18909_7_gram81_run0 0 0 5 9 (11547251292103) false = box18909_7_gram81_left := by decide +kernel

private def box18909_7_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram81_run0 0 0 5 9 (11547251292103) true).map Grid.toRows)
private def box18909_7_gram81_right : Option (Grid 12) := box18909_7_gram81_rightRows.map Grid.ofRows
private theorem box18909_7_gram81_right_eq : splitChild? row18909Orientation.signs box18909_7_gram81_run0 0 0 5 9 (11547251292103) true = box18909_7_gram81_right := by decide +kernel

private def box18909_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram81_left.bind (run row18909Orientation.signs 6 0x617272964395725354915391))).map Grid.toRows)
private def box18909_7_gram82_run0 : Option (Grid 12) := box18909_7_gram82_run0Rows.map Grid.ofRows
private theorem box18909_7_gram82_run0_eq : (box18909_7_gram81_left.bind (run row18909Orientation.signs 6 0x617272964395725354915391)) = box18909_7_gram82_run0 := by decide +kernel

private theorem box18909_7_gram82_run : box18909_7_gram81_left.bind (run row18909Orientation.signs 6 0x617272964395725354915391) = box18909_7_gram82_run0 :=
  box18909_7_gram82_run0_eq

private def box18909_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram82_run0 0 0 1 9 (36441363266383) false).map Grid.toRows)
private def box18909_7_gram82_left : Option (Grid 12) := box18909_7_gram82_leftRows.map Grid.ofRows
private theorem box18909_7_gram82_left_eq : splitChild? row18909Orientation.signs box18909_7_gram82_run0 0 0 1 9 (36441363266383) false = box18909_7_gram82_left := by decide +kernel

private def box18909_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram82_run0 0 0 1 9 (36441363266383) true).map Grid.toRows)
private def box18909_7_gram82_right : Option (Grid 12) := box18909_7_gram82_rightRows.map Grid.ofRows
private theorem box18909_7_gram82_right_eq : splitChild? row18909Orientation.signs box18909_7_gram82_run0 0 0 1 9 (36441363266383) true = box18909_7_gram82_right := by decide +kernel

private def box18909_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram82_left.bind (run row18909Orientation.signs 32 0x42808296429664959853925386318231423186508540814063956472617260526532659174917291435140518541423150315021213032107296429661949253215361727691649154915391))).map Grid.toRows)
private def box18909_7_gram83_run0 : Option (Grid 12) := box18909_7_gram83_run0Rows.map Grid.ofRows
private theorem box18909_7_gram83_run0_eq : (box18909_7_gram82_left.bind (run row18909Orientation.signs 32 0x42808296429664959853925386318231423186508540814063956472617260526532659174917291435140518541423150315021213032107296429661949253215361727691649154915391)) = box18909_7_gram83_run0 := by decide +kernel

private def box18909_7_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram83_run0.bind (run row18909Orientation.signs 6 0x428082964296649598539253))).map Grid.toRows)
private def box18909_7_gram83_run32 : Option (Grid 12) := box18909_7_gram83_run32Rows.map Grid.ofRows
private theorem box18909_7_gram83_run32_eq : (box18909_7_gram83_run0.bind (run row18909Orientation.signs 6 0x428082964296649598539253)) = box18909_7_gram83_run32 := by decide +kernel

private theorem box18909_7_gram83_run : box18909_7_gram82_left.bind (run row18909Orientation.signs 38 0x42808296429664959853925386318231423186508540814063956472617260526532659174917291435140518541423150315021213032107296429661949253215361727691649154915391) = box18909_7_gram83_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x42808296429664959853925386318231423186508540814063956472617260526532659174917291435140518541423150315021213032107296429661949253215361727691649154915391 box18909_7_gram83_run0_eq (box18909_7_gram83_run32_eq)

def box18909_7_gram83 : Tree 12 := .close 38 0x42808296429664959853925386318231423186508540814063956472617260526532659174917291435140518541423150315021213032107296429661949253215361727691649154915391
private theorem box18909_7_gram83_checked : box18909_7_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram82_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram83_run (by decide +kernel)

private def box18909_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram82_right.bind (run row18909Orientation.signs 9 0x312021966194649361726352769165915391))).map Grid.toRows)
private def box18909_7_gram84_run0 : Option (Grid 12) := box18909_7_gram84_run0Rows.map Grid.ofRows
private theorem box18909_7_gram84_run0_eq : (box18909_7_gram82_right.bind (run row18909Orientation.signs 9 0x312021966194649361726352769165915391)) = box18909_7_gram84_run0 := by decide +kernel

private theorem box18909_7_gram84_run : box18909_7_gram82_right.bind (run row18909Orientation.signs 9 0x312021966194649361726352769165915391) = box18909_7_gram84_run0 :=
  box18909_7_gram84_run0_eq

def box18909_7_gram84 : Tree 12 := .close 9 0x312021966194649361726352769165915391
private theorem box18909_7_gram84_checked : box18909_7_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram84_run (by decide +kernel)

def box18909_7_gram82 : Tree 12 := .split 6 0x617272964395725354915391 1 9 (36441363266383) box18909_7_gram83 box18909_7_gram84
private theorem box18909_7_gram82_checked : box18909_7_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram81_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram82_run box18909_7_gram82_left_eq box18909_7_gram82_right_eq box18909_7_gram83_checked box18909_7_gram84_checked

private def box18909_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram81_right.bind (run row18909Orientation.signs 32 0x42966472617276914231213032104296729392532153647261723210429672939253215364727691649142312130321042967293925321536172729121303210439572939253215354915391))).map Grid.toRows)
private def box18909_7_gram85_run0 : Option (Grid 12) := box18909_7_gram85_run0Rows.map Grid.ofRows
private theorem box18909_7_gram85_run0_eq : (box18909_7_gram81_right.bind (run row18909Orientation.signs 32 0x42966472617276914231213032104296729392532153647261723210429672939253215364727691649142312130321042967293925321536172729121303210439572939253215354915391)) = box18909_7_gram85_run0 := by decide +kernel

private def box18909_7_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram85_run0.bind (run row18909Orientation.signs 6 0x429664726172769142312130))).map Grid.toRows)
private def box18909_7_gram85_run32 : Option (Grid 12) := box18909_7_gram85_run32Rows.map Grid.ofRows
private theorem box18909_7_gram85_run32_eq : (box18909_7_gram85_run0.bind (run row18909Orientation.signs 6 0x429664726172769142312130)) = box18909_7_gram85_run32 := by decide +kernel

private theorem box18909_7_gram85_run : box18909_7_gram81_right.bind (run row18909Orientation.signs 38 0x42966472617276914231213032104296729392532153647261723210429672939253215364727691649142312130321042967293925321536172729121303210439572939253215354915391) = box18909_7_gram85_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x42966472617276914231213032104296729392532153647261723210429672939253215364727691649142312130321042967293925321536172729121303210439572939253215354915391 box18909_7_gram85_run0_eq (box18909_7_gram85_run32_eq)

private def box18909_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram85_run32 0 0 1 9 (36441363266383) false).map Grid.toRows)
private def box18909_7_gram85_left : Option (Grid 12) := box18909_7_gram85_leftRows.map Grid.ofRows
private theorem box18909_7_gram85_left_eq : splitChild? row18909Orientation.signs box18909_7_gram85_run32 0 0 1 9 (36441363266383) false = box18909_7_gram85_left := by decide +kernel

private def box18909_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram85_run32 0 0 1 9 (36441363266383) true).map Grid.toRows)
private def box18909_7_gram85_right : Option (Grid 12) := box18909_7_gram85_rightRows.map Grid.ofRows
private theorem box18909_7_gram85_right_eq : splitChild? row18909Orientation.signs box18909_7_gram85_run32 0 0 1 9 (36441363266383) true = box18909_7_gram85_right := by decide +kernel

private def box18909_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram85_left.bind (run row18909Orientation.signs 32 0x92868694985392538543647295327432769174917291925185415431923182314231532143212130321082b6b296729642966495439571939253215381436472659154915391923143213210))).map Grid.toRows)
private def box18909_7_gram86_run0 : Option (Grid 12) := box18909_7_gram86_run0Rows.map Grid.ofRows
private theorem box18909_7_gram86_run0_eq : (box18909_7_gram85_left.bind (run row18909Orientation.signs 32 0x92868694985392538543647295327432769174917291925185415431923182314231532143212130321082b6b296729642966495439571939253215381436472659154915391923143213210)) = box18909_7_gram86_run0 := by decide +kernel

private def box18909_7_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram86_run0.bind (run row18909Orientation.signs 6 0x928686949853925385436472))).map Grid.toRows)
private def box18909_7_gram86_run32 : Option (Grid 12) := box18909_7_gram86_run32Rows.map Grid.ofRows
private theorem box18909_7_gram86_run32_eq : (box18909_7_gram86_run0.bind (run row18909Orientation.signs 6 0x928686949853925385436472)) = box18909_7_gram86_run32 := by decide +kernel

private theorem box18909_7_gram86_run : box18909_7_gram85_left.bind (run row18909Orientation.signs 38 0x92868694985392538543647295327432769174917291925185415431923182314231532143212130321082b6b296729642966495439571939253215381436472659154915391923143213210) = box18909_7_gram86_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x92868694985392538543647295327432769174917291925185415431923182314231532143212130321082b6b296729642966495439571939253215381436472659154915391923143213210 box18909_7_gram86_run0_eq (box18909_7_gram86_run32_eq)

def box18909_7_gram86 : Tree 12 := .close 38 0x92868694985392538543647295327432769174917291925185415431923182314231532143212130321082b6b296729642966495439571939253215381436472659154915391923143213210
private theorem box18909_7_gram86_checked : box18909_7_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram85_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram86_run (by decide +kernel)

private def box18909_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram85_right.bind (run row18909Orientation.signs 2 0x21966194))).map Grid.toRows)
private def box18909_7_gram87_run0 : Option (Grid 12) := box18909_7_gram87_run0Rows.map Grid.ofRows
private theorem box18909_7_gram87_run0_eq : (box18909_7_gram85_right.bind (run row18909Orientation.signs 2 0x21966194)) = box18909_7_gram87_run0 := by decide +kernel

private theorem box18909_7_gram87_run : box18909_7_gram85_right.bind (run row18909Orientation.signs 2 0x21966194) = box18909_7_gram87_run0 :=
  box18909_7_gram87_run0_eq

def box18909_7_gram87 : Tree 12 := .close 2 0x21966194
private theorem box18909_7_gram87_checked : box18909_7_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram85_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram87_run (by decide +kernel)

def box18909_7_gram85 : Tree 12 := .split 38 0x42966472617276914231213032104296729392532153647261723210429672939253215364727691649142312130321042967293925321536172729121303210439572939253215354915391 1 9 (36441363266383) box18909_7_gram86 box18909_7_gram87
private theorem box18909_7_gram85_checked : box18909_7_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram81_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram85_run box18909_7_gram85_left_eq box18909_7_gram85_right_eq box18909_7_gram86_checked box18909_7_gram87_checked

def box18909_7_gram81 : Tree 12 := .split 7 0x7691749163976193765363926390 5 9 (11547251292103) box18909_7_gram82 box18909_7_gram85
private theorem box18909_7_gram81_checked : box18909_7_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram80_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram81_run box18909_7_gram81_left_eq box18909_7_gram81_right_eq box18909_7_gram82_checked box18909_7_gram85_checked

private def box18909_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram80_right.bind (run row18909Orientation.signs 32 0x7261763172316321213032102196619492536392647261727691749153917291423121303210429643956493729371936193917376532153639253919231639021303210))).map Grid.toRows)
private def box18909_7_gram88_run0 : Option (Grid 12) := box18909_7_gram88_run0Rows.map Grid.ofRows
private theorem box18909_7_gram88_run0_eq : (box18909_7_gram80_right.bind (run row18909Orientation.signs 32 0x7261763172316321213032102196619492536392647261727691749153917291423121303210429643956493729371936193917376532153639253919231639021303210)) = box18909_7_gram88_run0 := by decide +kernel

private def box18909_7_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram88_run0.bind (run row18909Orientation.signs 2 0x72617631))).map Grid.toRows)
private def box18909_7_gram88_run32 : Option (Grid 12) := box18909_7_gram88_run32Rows.map Grid.ofRows
private theorem box18909_7_gram88_run32_eq : (box18909_7_gram88_run0.bind (run row18909Orientation.signs 2 0x72617631)) = box18909_7_gram88_run32 := by decide +kernel

private theorem box18909_7_gram88_run : box18909_7_gram80_right.bind (run row18909Orientation.signs 34 0x7261763172316321213032102196619492536392647261727691749153917291423121303210429643956493729371936193917376532153639253919231639021303210) = box18909_7_gram88_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x7261763172316321213032102196619492536392647261727691749153917291423121303210429643956493729371936193917376532153639253919231639021303210 box18909_7_gram88_run0_eq (box18909_7_gram88_run32_eq)

def box18909_7_gram88 : Tree 12 := .close 34 0x7261763172316321213032102196619492536392647261727691749153917291423121303210429643956493729371936193917376532153639253919231639021303210
private theorem box18909_7_gram88_checked : box18909_7_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram80_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram88_run (by decide +kernel)

def box18909_7_gram80 : Tree 12 := .split 20 0x21303210215360923210925321539051213032102153213032102130321061942153549153914391 3 9 (-40595933065233) box18909_7_gram81 box18909_7_gram88
private theorem box18909_7_gram80_checked : box18909_7_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram79_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram80_run box18909_7_gram80_left_eq box18909_7_gram80_right_eq box18909_7_gram81_checked box18909_7_gram88_checked

private def box18909_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram79_right.bind (run row18909Orientation.signs 22 0x9253725332102153609221303210925321532130321021532130321021532130321043952153549153919031))).map Grid.toRows)
private def box18909_7_gram89_run0 : Option (Grid 12) := box18909_7_gram89_run0Rows.map Grid.ofRows
private theorem box18909_7_gram89_run0_eq : (box18909_7_gram79_right.bind (run row18909Orientation.signs 22 0x9253725332102153609221303210925321532130321021532130321021532130321043952153549153919031)) = box18909_7_gram89_run0 := by decide +kernel

private theorem box18909_7_gram89_run : box18909_7_gram79_right.bind (run row18909Orientation.signs 22 0x9253725332102153609221303210925321532130321021532130321021532130321043952153549153919031) = box18909_7_gram89_run0 :=
  box18909_7_gram89_run0_eq

private def box18909_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram89_run0 0 0 3 9 (-40595933065233) false).map Grid.toRows)
private def box18909_7_gram89_left : Option (Grid 12) := box18909_7_gram89_leftRows.map Grid.ofRows
private theorem box18909_7_gram89_left_eq : splitChild? row18909Orientation.signs box18909_7_gram89_run0 0 0 3 9 (-40595933065233) false = box18909_7_gram89_left := by decide +kernel

private def box18909_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram89_run0 0 0 3 9 (-40595933065233) true).map Grid.toRows)
private def box18909_7_gram89_right : Option (Grid 12) := box18909_7_gram89_rightRows.map Grid.ofRows
private theorem box18909_7_gram89_right_eq : splitChild? row18909Orientation.signs box18909_7_gram89_run0 0 0 3 9 (-40595933065233) true = box18909_7_gram89_right := by decide +kernel

private def box18909_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram89_left.bind (run row18909Orientation.signs 20 0x61526532659163913210219661946493619363526591659461946593649361936392539143916390))).map Grid.toRows)
private def box18909_7_gram90_run0 : Option (Grid 12) := box18909_7_gram90_run0Rows.map Grid.ofRows
private theorem box18909_7_gram90_run0_eq : (box18909_7_gram89_left.bind (run row18909Orientation.signs 20 0x61526532659163913210219661946493619363526591659461946593649361936392539143916390)) = box18909_7_gram90_run0 := by decide +kernel

private theorem box18909_7_gram90_run : box18909_7_gram89_left.bind (run row18909Orientation.signs 20 0x61526532659163913210219661946493619363526591659461946593649361936392539143916390) = box18909_7_gram90_run0 :=
  box18909_7_gram90_run0_eq

def box18909_7_gram90 : Tree 12 := .close 20 0x61526532659163913210219661946493619363526591659461946593649361936392539143916390
private theorem box18909_7_gram90_checked : box18909_7_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram89_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram90_run (by decide +kernel)

private def box18909_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram89_right.bind (run row18909Orientation.signs 32 0x2173216371626352615265326391726121303210219661947693659364936172635276916591619465936493617263527691659163916594619476936493729361939253639243916390))).map Grid.toRows)
private def box18909_7_gram91_run0 : Option (Grid 12) := box18909_7_gram91_run0Rows.map Grid.ofRows
private theorem box18909_7_gram91_run0_eq : (box18909_7_gram89_right.bind (run row18909Orientation.signs 32 0x2173216371626352615265326391726121303210219661947693659364936172635276916591619465936493617263527691659163916594619476936493729361939253639243916390)) = box18909_7_gram91_run0 := by decide +kernel

private def box18909_7_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram91_run0.bind (run row18909Orientation.signs 5 0x21732163716263526152))).map Grid.toRows)
private def box18909_7_gram91_run32 : Option (Grid 12) := box18909_7_gram91_run32Rows.map Grid.ofRows
private theorem box18909_7_gram91_run32_eq : (box18909_7_gram91_run0.bind (run row18909Orientation.signs 5 0x21732163716263526152)) = box18909_7_gram91_run32 := by decide +kernel

private theorem box18909_7_gram91_run : box18909_7_gram89_right.bind (run row18909Orientation.signs 37 0x2173216371626352615265326391726121303210219661947693659364936172635276916591619465936493617263527691659163916594619476936493729361939253639243916390) = box18909_7_gram91_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x2173216371626352615265326391726121303210219661947693659364936172635276916591619465936493617263527691659163916594619476936493729361939253639243916390 box18909_7_gram91_run0_eq (box18909_7_gram91_run32_eq)

def box18909_7_gram91 : Tree 12 := .close 37 0x2173216371626352615265326391726121303210219661947693659364936172635276916591619465936493617263527691659163916594619476936493729361939253639243916390
private theorem box18909_7_gram91_checked : box18909_7_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram89_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram91_run (by decide +kernel)

def box18909_7_gram89 : Tree 12 := .split 22 0x9253725332102153609221303210925321532130321021532130321021532130321043952153549153919031 3 9 (-40595933065233) box18909_7_gram90 box18909_7_gram91
private theorem box18909_7_gram89_checked : box18909_7_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram79_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram89_run box18909_7_gram89_left_eq box18909_7_gram89_right_eq box18909_7_gram90_checked box18909_7_gram91_checked

def box18909_7_gram79 : Tree 12 := .split 0 0x0 1 9 (51736125059987) box18909_7_gram80 box18909_7_gram89
private theorem box18909_7_gram79_checked : box18909_7_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram79_run box18909_7_gram79_left_eq box18909_7_gram79_right_eq box18909_7_gram80_checked box18909_7_gram89_checked

private theorem box18909_7_gram92_run : box18909_7_gram78_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram78_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram78_right

private def box18909_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram78_right 0 0 1 9 (51736125059987) false).map Grid.toRows)
private def box18909_7_gram92_left : Option (Grid 12) := box18909_7_gram92_leftRows.map Grid.ofRows
private theorem box18909_7_gram92_left_eq : splitChild? row18909Orientation.signs box18909_7_gram78_right 0 0 1 9 (51736125059987) false = box18909_7_gram92_left := by decide +kernel

private def box18909_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram78_right 0 0 1 9 (51736125059987) true).map Grid.toRows)
private def box18909_7_gram92_right : Option (Grid 12) := box18909_7_gram92_rightRows.map Grid.ofRows
private theorem box18909_7_gram92_right_eq : splitChild? row18909Orientation.signs box18909_7_gram78_right 0 0 1 9 (51736125059987) true = box18909_7_gram92_right := by decide +kernel

private def box18909_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram92_left.bind (run row18909Orientation.signs 32 0x405186508540549340518541503193214321502143802130321042962196549392538143647261727432913260327691659174915491639153917291425140519231932143212130321042962196549372939253647261727432913276917291425193214321438021303210429621965493729392536472617274327691729142514051923193214321438021303210429621965493729392536472617274327291405192314231932143214380213032104296219672939253647261727432543276917291405154319231423193214321213032104296219672939253647261727691213032104296729392532153647261727691729192314231932121303210925321536172769172914380213032104296649372936193765392532153639240519231503150216390213032106194925321537491549153919051))).map Grid.toRows)
private def box18909_7_gram93_run0 : Option (Grid 12) := box18909_7_gram93_run0Rows.map Grid.ofRows
private theorem box18909_7_gram93_run0_eq : (box18909_7_gram92_left.bind (run row18909Orientation.signs 32 0x405186508540549340518541503193214321502143802130321042962196549392538143647261727432913260327691659174915491639153917291425140519231932143212130321042962196549372939253647261727432913276917291425193214321438021303210429621965493729392536472617274327691729142514051923193214321438021303210429621965493729392536472617274327291405192314231932143214380213032104296219672939253647261727432543276917291405154319231423193214321213032104296219672939253647261727691213032104296729392532153647261727691729192314231932121303210925321536172769172914380213032104296649372936193765392532153639240519231503150216390213032106194925321537491549153919051)) = box18909_7_gram93_run0 := by decide +kernel

private def box18909_7_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram93_run0.bind (run row18909Orientation.signs 32 0x4051865085405493405185415031932143215021438021303210429621965493925381436472617274329132603276916591749154916391539172914251405192319321432121303210429621965493729392536472617274329132769172914251932143214380213032104296219654937293925364726172743276917291425140519231932143214380213032104296219654937293925364726172743272914051923142319321432143802130321042962196729392536472617274325432769172914051543192314231932143212130321042962196729392536472617276912130321042967293925321536472617276917291923142319321))).map Grid.toRows)
private def box18909_7_gram93_run32 : Option (Grid 12) := box18909_7_gram93_run32Rows.map Grid.ofRows
private theorem box18909_7_gram93_run32_eq : (box18909_7_gram93_run0.bind (run row18909Orientation.signs 32 0x4051865085405493405185415031932143215021438021303210429621965493925381436472617274329132603276916591749154916391539172914251405192319321432121303210429621965493729392536472617274329132769172914251932143214380213032104296219654937293925364726172743276917291425140519231932143214380213032104296219654937293925364726172743272914051923142319321432143802130321042962196729392536472617274325432769172914051543192314231932143212130321042962196729392536472617276912130321042967293925321536472617276917291923142319321)) = box18909_7_gram93_run32 := by decide +kernel

private def box18909_7_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram93_run32.bind (run row18909Orientation.signs 32 0x40518650854054934051854150319321432150214380213032104296219654939253814364726172743291326032769165917491549163915391729142514051923193214321213032104296219654937293925364726172743291327691729142519321432143802130321042962196549372939253647261727432769172914251405192319321432143802130321042962196549372939253647261727432729140519231423193214321438021303210429621967293925364726172))).map Grid.toRows)
private def box18909_7_gram93_run64 : Option (Grid 12) := box18909_7_gram93_run64Rows.map Grid.ofRows
private theorem box18909_7_gram93_run64_eq : (box18909_7_gram93_run32.bind (run row18909Orientation.signs 32 0x40518650854054934051854150319321432150214380213032104296219654939253814364726172743291326032769165917491549163915391729142514051923193214321213032104296219654937293925364726172743291327691729142519321432143802130321042962196549372939253647261727432769172914251405192319321432143802130321042962196549372939253647261727432729140519231423193214321438021303210429621967293925364726172)) = box18909_7_gram93_run64 := by decide +kernel

private def box18909_7_gram93_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram93_run64.bind (run row18909Orientation.signs 32 0x405186508540549340518541503193214321502143802130321042962196549392538143647261727432913260327691659174915491639153917291425140519231932143212130321042962196549372939253647261727432913276917291425193214321438021303210429621965493729392536472617274327691))).map Grid.toRows)
private def box18909_7_gram93_run96 : Option (Grid 12) := box18909_7_gram93_run96Rows.map Grid.ofRows
private theorem box18909_7_gram93_run96_eq : (box18909_7_gram93_run64.bind (run row18909Orientation.signs 32 0x405186508540549340518541503193214321502143802130321042962196549392538143647261727432913260327691659174915491639153917291425140519231932143212130321042962196549372939253647261727432913276917291425193214321438021303210429621965493729392536472617274327691)) = box18909_7_gram93_run96 := by decide +kernel

private def box18909_7_gram93_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram93_run96.bind (run row18909Orientation.signs 31 0x4051865085405493405185415031932143215021438021303210429621965493925381436472617274329132603276916591749154916391539172914251))).map Grid.toRows)
private def box18909_7_gram93_run128 : Option (Grid 12) := box18909_7_gram93_run128Rows.map Grid.ofRows
private theorem box18909_7_gram93_run128_eq : (box18909_7_gram93_run96.bind (run row18909Orientation.signs 31 0x4051865085405493405185415031932143215021438021303210429621965493925381436472617274329132603276916591749154916391539172914251)) = box18909_7_gram93_run128 := by decide +kernel

private theorem box18909_7_gram93_run : box18909_7_gram92_left.bind (run row18909Orientation.signs 159 0x405186508540549340518541503193214321502143802130321042962196549392538143647261727432913260327691659174915491639153917291425140519231932143212130321042962196549372939253647261727432913276917291425193214321438021303210429621965493729392536472617274327691729142514051923193214321438021303210429621965493729392536472617274327291405192314231932143214380213032104296219672939253647261727432543276917291405154319231423193214321213032104296219672939253647261727691213032104296729392532153647261727691729192314231932121303210925321536172769172914380213032104296649372936193765392532153639240519231503150216390213032106194925321537491549153919051) = box18909_7_gram93_run128 :=
  run_from_eq row18909Orientation.signs 32 127 0x405186508540549340518541503193214321502143802130321042962196549392538143647261727432913260327691659174915491639153917291425140519231932143212130321042962196549372939253647261727432913276917291425193214321438021303210429621965493729392536472617274327691729142514051923193214321438021303210429621965493729392536472617274327291405192314231932143214380213032104296219672939253647261727432543276917291405154319231423193214321213032104296219672939253647261727691213032104296729392532153647261727691729192314231932121303210925321536172769172914380213032104296649372936193765392532153639240519231503150216390213032106194925321537491549153919051 box18909_7_gram93_run0_eq (run_from_eq row18909Orientation.signs 32 95 0x4051865085405493405185415031932143215021438021303210429621965493925381436472617274329132603276916591749154916391539172914251405192319321432121303210429621965493729392536472617274329132769172914251932143214380213032104296219654937293925364726172743276917291425140519231932143214380213032104296219654937293925364726172743272914051923142319321432143802130321042962196729392536472617274325432769172914051543192314231932143212130321042962196729392536472617276912130321042967293925321536472617276917291923142319321 box18909_7_gram93_run32_eq (run_from_eq row18909Orientation.signs 32 63 0x40518650854054934051854150319321432150214380213032104296219654939253814364726172743291326032769165917491549163915391729142514051923193214321213032104296219654937293925364726172743291327691729142519321432143802130321042962196549372939253647261727432769172914251405192319321432143802130321042962196549372939253647261727432729140519231423193214321438021303210429621967293925364726172 box18909_7_gram93_run64_eq (run_from_eq row18909Orientation.signs 32 31 0x405186508540549340518541503193214321502143802130321042962196549392538143647261727432913260327691659174915491639153917291425140519231932143212130321042962196549372939253647261727432913276917291425193214321438021303210429621965493729392536472617274327691 box18909_7_gram93_run96_eq (box18909_7_gram93_run128_eq))))

private def box18909_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram93_run128 0 0 3 9 (-41463526456609) false).map Grid.toRows)
private def box18909_7_gram93_left : Option (Grid 12) := box18909_7_gram93_leftRows.map Grid.ofRows
private theorem box18909_7_gram93_left_eq : splitChild? row18909Orientation.signs box18909_7_gram93_run128 0 0 3 9 (-41463526456609) false = box18909_7_gram93_left := by decide +kernel

private def box18909_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram93_run128 0 0 3 9 (-41463526456609) true).map Grid.toRows)
private def box18909_7_gram93_right : Option (Grid 12) := box18909_7_gram93_rightRows.map Grid.ofRows
private theorem box18909_7_gram93_right_eq : splitChild? row18909Orientation.signs box18909_7_gram93_run128 0 0 3 9 (-41463526456609) true = box18909_7_gram93_right := by decide +kernel

private def box18909_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram93_left.bind (run row18909Orientation.signs 5 0x82969853983182318640))).map Grid.toRows)
private def box18909_7_gram94_run0 : Option (Grid 12) := box18909_7_gram94_run0Rows.map Grid.ofRows
private theorem box18909_7_gram94_run0_eq : (box18909_7_gram93_left.bind (run row18909Orientation.signs 5 0x82969853983182318640)) = box18909_7_gram94_run0 := by decide +kernel

private theorem box18909_7_gram94_run : box18909_7_gram93_left.bind (run row18909Orientation.signs 5 0x82969853983182318640) = box18909_7_gram94_run0 :=
  box18909_7_gram94_run0_eq

def box18909_7_gram94 : Tree 12 := .close 5 0x82969853983182318640
private theorem box18909_7_gram94_checked : box18909_7_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram93_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram94_run (by decide +kernel)

private def box18909_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram93_right.bind (run row18909Orientation.signs 5 0x51945493915295329231))).map Grid.toRows)
private def box18909_7_gram95_run0 : Option (Grid 12) := box18909_7_gram95_run0Rows.map Grid.ofRows
private theorem box18909_7_gram95_run0_eq : (box18909_7_gram93_right.bind (run row18909Orientation.signs 5 0x51945493915295329231)) = box18909_7_gram95_run0 := by decide +kernel

private theorem box18909_7_gram95_run : box18909_7_gram93_right.bind (run row18909Orientation.signs 5 0x51945493915295329231) = box18909_7_gram95_run0 :=
  box18909_7_gram95_run0_eq

def box18909_7_gram95 : Tree 12 := .close 5 0x51945493915295329231
private theorem box18909_7_gram95_checked : box18909_7_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram93_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram95_run (by decide +kernel)

def box18909_7_gram93 : Tree 12 := .split 159 0x405186508540549340518541503193214321502143802130321042962196549392538143647261727432913260327691659174915491639153917291425140519231932143212130321042962196549372939253647261727432913276917291425193214321438021303210429621965493729392536472617274327691729142514051923193214321438021303210429621965493729392536472617274327291405192314231932143214380213032104296219672939253647261727432543276917291405154319231423193214321213032104296219672939253647261727691213032104296729392532153647261727691729192314231932121303210925321536172769172914380213032104296649372936193765392532153639240519231503150216390213032106194925321537491549153919051 3 9 (-41463526456609) box18909_7_gram94 box18909_7_gram95
private theorem box18909_7_gram93_checked : box18909_7_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram92_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram93_run box18909_7_gram93_left_eq box18909_7_gram93_right_eq box18909_7_gram94_checked box18909_7_gram95_checked

private def box18909_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram92_right.bind (run row18909Orientation.signs 3 0x439554919051))).map Grid.toRows)
private def box18909_7_gram96_run0 : Option (Grid 12) := box18909_7_gram96_run0Rows.map Grid.ofRows
private theorem box18909_7_gram96_run0_eq : (box18909_7_gram92_right.bind (run row18909Orientation.signs 3 0x439554919051)) = box18909_7_gram96_run0 := by decide +kernel

private theorem box18909_7_gram96_run : box18909_7_gram92_right.bind (run row18909Orientation.signs 3 0x439554919051) = box18909_7_gram96_run0 :=
  box18909_7_gram96_run0_eq

private def box18909_7_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram96_run0 0 0 3 9 (-40595933065233) false).map Grid.toRows)
private def box18909_7_gram96_left : Option (Grid 12) := box18909_7_gram96_leftRows.map Grid.ofRows
private theorem box18909_7_gram96_left_eq : splitChild? row18909Orientation.signs box18909_7_gram96_run0 0 0 3 9 (-40595933065233) false = box18909_7_gram96_left := by decide +kernel

private def box18909_7_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram96_run0 0 0 3 9 (-40595933065233) true).map Grid.toRows)
private def box18909_7_gram96_right : Option (Grid 12) := box18909_7_gram96_rightRows.map Grid.ofRows
private theorem box18909_7_gram96_right_eq : splitChild? row18909Orientation.signs box18909_7_gram96_run0 0 0 3 9 (-40595933065233) true = box18909_7_gram96_right := by decide +kernel

private def box18909_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram96_left.bind (run row18909Orientation.signs 2 0x43916390))).map Grid.toRows)
private def box18909_7_gram97_run0 : Option (Grid 12) := box18909_7_gram97_run0Rows.map Grid.ofRows
private theorem box18909_7_gram97_run0_eq : (box18909_7_gram96_left.bind (run row18909Orientation.signs 2 0x43916390)) = box18909_7_gram97_run0 := by decide +kernel

private theorem box18909_7_gram97_run : box18909_7_gram96_left.bind (run row18909Orientation.signs 2 0x43916390) = box18909_7_gram97_run0 :=
  box18909_7_gram97_run0_eq

private def box18909_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram97_run0 0 0 5 9 (43344030988856) false).map Grid.toRows)
private def box18909_7_gram97_left : Option (Grid 12) := box18909_7_gram97_leftRows.map Grid.ofRows
private theorem box18909_7_gram97_left_eq : splitChild? row18909Orientation.signs box18909_7_gram97_run0 0 0 5 9 (43344030988856) false = box18909_7_gram97_left := by decide +kernel

private def box18909_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram97_run0 0 0 5 9 (43344030988856) true).map Grid.toRows)
private def box18909_7_gram97_right : Option (Grid 12) := box18909_7_gram97_rightRows.map Grid.ofRows
private theorem box18909_7_gram97_right_eq : splitChild? row18909Orientation.signs box18909_7_gram97_run0 0 0 5 9 (43344030988856) true = box18909_7_gram97_right := by decide +kernel

private def box18909_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram97_left.bind (run row18909Orientation.signs 14 0x31202196619561526532659163916194659364936193639292535391))).map Grid.toRows)
private def box18909_7_gram98_run0 : Option (Grid 12) := box18909_7_gram98_run0Rows.map Grid.ofRows
private theorem box18909_7_gram98_run0_eq : (box18909_7_gram97_left.bind (run row18909Orientation.signs 14 0x31202196619561526532659163916194659364936193639292535391)) = box18909_7_gram98_run0 := by decide +kernel

private theorem box18909_7_gram98_run : box18909_7_gram97_left.bind (run row18909Orientation.signs 14 0x31202196619561526532659163916194659364936193639292535391) = box18909_7_gram98_run0 :=
  box18909_7_gram98_run0_eq

def box18909_7_gram98 : Tree 12 := .close 14 0x31202196619561526532659163916194659364936193639292535391
private theorem box18909_7_gram98_checked : box18909_7_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram97_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram98_run (by decide +kernel)

private def box18909_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram97_right.bind (run row18909Orientation.signs 16 0x3120219661959253615265326591639132102196619465936493619363929253))).map Grid.toRows)
private def box18909_7_gram99_run0 : Option (Grid 12) := box18909_7_gram99_run0Rows.map Grid.ofRows
private theorem box18909_7_gram99_run0_eq : (box18909_7_gram97_right.bind (run row18909Orientation.signs 16 0x3120219661959253615265326591639132102196619465936493619363929253)) = box18909_7_gram99_run0 := by decide +kernel

private theorem box18909_7_gram99_run : box18909_7_gram97_right.bind (run row18909Orientation.signs 16 0x3120219661959253615265326591639132102196619465936493619363929253) = box18909_7_gram99_run0 :=
  box18909_7_gram99_run0_eq

def box18909_7_gram99 : Tree 12 := .close 16 0x3120219661959253615265326591639132102196619465936493619363929253
private theorem box18909_7_gram99_checked : box18909_7_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram97_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram99_run (by decide +kernel)

def box18909_7_gram97 : Tree 12 := .split 2 0x43916390 5 9 (43344030988856) box18909_7_gram98 box18909_7_gram99
private theorem box18909_7_gram97_checked : box18909_7_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram96_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram97_run box18909_7_gram97_left_eq box18909_7_gram97_right_eq box18909_7_gram98_checked box18909_7_gram99_checked

private def box18909_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram96_right.bind (run row18909Orientation.signs 32 0x312021966194925364726152653276916591639142312130321042962196619465936493925372536392617276913210619476937293619392537253215363927491639021303210719392532153539143919031))).map Grid.toRows)
private def box18909_7_gram100_run0 : Option (Grid 12) := box18909_7_gram100_run0Rows.map Grid.ofRows
private theorem box18909_7_gram100_run0_eq : (box18909_7_gram96_right.bind (run row18909Orientation.signs 32 0x312021966194925364726152653276916591639142312130321042962196619465936493925372536392617276913210619476937293619392537253215363927491639021303210719392532153539143919031)) = box18909_7_gram100_run0 := by decide +kernel

private def box18909_7_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram100_run0.bind (run row18909Orientation.signs 10 0x3120219661949253647261526532769165916391))).map Grid.toRows)
private def box18909_7_gram100_run32 : Option (Grid 12) := box18909_7_gram100_run32Rows.map Grid.ofRows
private theorem box18909_7_gram100_run32_eq : (box18909_7_gram100_run0.bind (run row18909Orientation.signs 10 0x3120219661949253647261526532769165916391)) = box18909_7_gram100_run32 := by decide +kernel

private theorem box18909_7_gram100_run : box18909_7_gram96_right.bind (run row18909Orientation.signs 42 0x312021966194925364726152653276916591639142312130321042962196619465936493925372536392617276913210619476937293619392537253215363927491639021303210719392532153539143919031) = box18909_7_gram100_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x312021966194925364726152653276916591639142312130321042962196619465936493925372536392617276913210619476937293619392537253215363927491639021303210719392532153539143919031 box18909_7_gram100_run0_eq (box18909_7_gram100_run32_eq)

def box18909_7_gram100 : Tree 12 := .close 42 0x312021966194925364726152653276916591639142312130321042962196619465936493925372536392617276913210619476937293619392537253215363927491639021303210719392532153539143919031
private theorem box18909_7_gram100_checked : box18909_7_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram96_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram100_run (by decide +kernel)

def box18909_7_gram96 : Tree 12 := .split 3 0x439554919051 3 9 (-40595933065233) box18909_7_gram97 box18909_7_gram100
private theorem box18909_7_gram96_checked : box18909_7_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram92_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram96_run box18909_7_gram96_left_eq box18909_7_gram96_right_eq box18909_7_gram97_checked box18909_7_gram100_checked

def box18909_7_gram92 : Tree 12 := .split 0 0x0 1 9 (51736125059987) box18909_7_gram93 box18909_7_gram96
private theorem box18909_7_gram92_checked : box18909_7_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram78_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram92_run box18909_7_gram92_left_eq box18909_7_gram92_right_eq box18909_7_gram93_checked box18909_7_gram96_checked

def box18909_7_gram78 : Tree 12 := .split 0 0x0 5 9 (27445641140480) box18909_7_gram79 box18909_7_gram92
theorem box18909_7_gram78_checked : box18909_7_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram78_run box18909_7_gram78_left_eq box18909_7_gram78_right_eq box18909_7_gram79_checked box18909_7_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
