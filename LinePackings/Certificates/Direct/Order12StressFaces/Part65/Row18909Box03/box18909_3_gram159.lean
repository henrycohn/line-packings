module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_3_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram141_right.bind (run row18909Orientation.signs 1 0x9174))).map Grid.toRows)
private def box18909_3_gram159_run0 : Option (Grid 12) := box18909_3_gram159_run0Rows.map Grid.ofRows
private theorem box18909_3_gram159_run0_eq : (box18909_3_gram141_right.bind (run row18909Orientation.signs 1 0x9174)) = box18909_3_gram159_run0 := by decide +kernel

private theorem box18909_3_gram159_run : box18909_3_gram141_right.bind (run row18909Orientation.signs 1 0x9174) = box18909_3_gram159_run0 :=
  box18909_3_gram159_run0_eq

private def box18909_3_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram159_run0 0 0 5 9 (89908653646550) false).map Grid.toRows)
private def box18909_3_gram159_left : Option (Grid 12) := box18909_3_gram159_leftRows.map Grid.ofRows
private theorem box18909_3_gram159_left_eq : splitChild? row18909Orientation.signs box18909_3_gram159_run0 0 0 5 9 (89908653646550) false = box18909_3_gram159_left := by decide +kernel

private def box18909_3_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram159_run0 0 0 5 9 (89908653646550) true).map Grid.toRows)
private def box18909_3_gram159_right : Option (Grid 12) := box18909_3_gram159_rightRows.map Grid.ofRows
private theorem box18909_3_gram159_right_eq : splitChild? row18909Orientation.signs box18909_3_gram159_run0 0 0 5 9 (89908653646550) true = box18909_3_gram159_right := by decide +kernel

private def box18909_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram159_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_3_gram160_run0 : Option (Grid 12) := box18909_3_gram160_run0Rows.map Grid.ofRows
private theorem box18909_3_gram160_run0_eq : (box18909_3_gram159_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_3_gram160_run0 := by decide +kernel

private theorem box18909_3_gram160_run : box18909_3_gram159_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_3_gram160_run0 :=
  box18909_3_gram160_run0_eq

private def box18909_3_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram160_run0 0 0 1 9 (109769308644660) false).map Grid.toRows)
private def box18909_3_gram160_left : Option (Grid 12) := box18909_3_gram160_leftRows.map Grid.ofRows
private theorem box18909_3_gram160_left_eq : splitChild? row18909Orientation.signs box18909_3_gram160_run0 0 0 1 9 (109769308644660) false = box18909_3_gram160_left := by decide +kernel

private def box18909_3_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram160_run0 0 0 1 9 (109769308644660) true).map Grid.toRows)
private def box18909_3_gram160_right : Option (Grid 12) := box18909_3_gram160_rightRows.map Grid.ofRows
private theorem box18909_3_gram160_right_eq : splitChild? row18909Orientation.signs box18909_3_gram160_run0 0 0 1 9 (109769308644660) true = box18909_3_gram160_right := by decide +kernel

private def box18909_3_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram160_left.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_3_gram161_run0 : Option (Grid 12) := box18909_3_gram161_run0Rows.map Grid.ofRows
private theorem box18909_3_gram161_run0_eq : (box18909_3_gram160_left.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_3_gram161_run0 := by decide +kernel

private theorem box18909_3_gram161_run : box18909_3_gram160_left.bind (run row18909Orientation.signs 2 0x54919051) = box18909_3_gram161_run0 :=
  box18909_3_gram161_run0_eq

private def box18909_3_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram161_run0 0 0 3 9 (-40382935357843) false).map Grid.toRows)
private def box18909_3_gram161_left : Option (Grid 12) := box18909_3_gram161_leftRows.map Grid.ofRows
private theorem box18909_3_gram161_left_eq : splitChild? row18909Orientation.signs box18909_3_gram161_run0 0 0 3 9 (-40382935357843) false = box18909_3_gram161_left := by decide +kernel

private def box18909_3_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram161_run0 0 0 3 9 (-40382935357843) true).map Grid.toRows)
private def box18909_3_gram161_right : Option (Grid 12) := box18909_3_gram161_rightRows.map Grid.ofRows
private theorem box18909_3_gram161_right_eq : splitChild? row18909Orientation.signs box18909_3_gram161_run0 0 0 3 9 (-40382935357843) true = box18909_3_gram161_right := by decide +kernel

private def box18909_3_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram161_left.bind (run row18909Orientation.signs 1 0x4391))).map Grid.toRows)
private def box18909_3_gram162_run0 : Option (Grid 12) := box18909_3_gram162_run0Rows.map Grid.ofRows
private theorem box18909_3_gram162_run0_eq : (box18909_3_gram161_left.bind (run row18909Orientation.signs 1 0x4391)) = box18909_3_gram162_run0 := by decide +kernel

private theorem box18909_3_gram162_run : box18909_3_gram161_left.bind (run row18909Orientation.signs 1 0x4391) = box18909_3_gram162_run0 :=
  box18909_3_gram162_run0_eq

private def box18909_3_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram162_run0 0 0 5 9 (70935269949845) false).map Grid.toRows)
private def box18909_3_gram162_left : Option (Grid 12) := box18909_3_gram162_leftRows.map Grid.ofRows
private theorem box18909_3_gram162_left_eq : splitChild? row18909Orientation.signs box18909_3_gram162_run0 0 0 5 9 (70935269949845) false = box18909_3_gram162_left := by decide +kernel

private def box18909_3_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram162_run0 0 0 5 9 (70935269949845) true).map Grid.toRows)
private def box18909_3_gram162_right : Option (Grid 12) := box18909_3_gram162_rightRows.map Grid.ofRows
private theorem box18909_3_gram162_right_eq : splitChild? row18909Orientation.signs box18909_3_gram162_run0 0 0 5 9 (70935269949845) true = box18909_3_gram162_right := by decide +kernel

private def box18909_3_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram162_left.bind (run row18909Orientation.signs 21 0x504250414031432121303210429621966194649361936392423163903210439592532153549153919051))).map Grid.toRows)
private def box18909_3_gram163_run0 : Option (Grid 12) := box18909_3_gram163_run0Rows.map Grid.ofRows
private theorem box18909_3_gram163_run0_eq : (box18909_3_gram162_left.bind (run row18909Orientation.signs 21 0x504250414031432121303210429621966194649361936392423163903210439592532153549153919051)) = box18909_3_gram163_run0 := by decide +kernel

private theorem box18909_3_gram163_run : box18909_3_gram162_left.bind (run row18909Orientation.signs 21 0x504250414031432121303210429621966194649361936392423163903210439592532153549153919051) = box18909_3_gram163_run0 :=
  box18909_3_gram163_run0_eq

def box18909_3_gram163 : Tree 12 := .close 21 0x504250414031432121303210429621966194649361936392423163903210439592532153549153919051
private theorem box18909_3_gram163_checked : box18909_3_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram162_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram163_run (by decide +kernel)

private def box18909_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram162_right.bind (run row18909Orientation.signs 15 0x916561946453615265326391321021966194649361936392639060929253))).map Grid.toRows)
private def box18909_3_gram164_run0 : Option (Grid 12) := box18909_3_gram164_run0Rows.map Grid.ofRows
private theorem box18909_3_gram164_run0_eq : (box18909_3_gram162_right.bind (run row18909Orientation.signs 15 0x916561946453615265326391321021966194649361936392639060929253)) = box18909_3_gram164_run0 := by decide +kernel

private theorem box18909_3_gram164_run : box18909_3_gram162_right.bind (run row18909Orientation.signs 15 0x916561946453615265326391321021966194649361936392639060929253) = box18909_3_gram164_run0 :=
  box18909_3_gram164_run0_eq

def box18909_3_gram164 : Tree 12 := .close 15 0x916561946453615265326391321021966194649361936392639060929253
private theorem box18909_3_gram164_checked : box18909_3_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram162_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram164_run (by decide +kernel)

def box18909_3_gram162 : Tree 12 := .split 1 0x4391 5 9 (70935269949845) box18909_3_gram163 box18909_3_gram164
private theorem box18909_3_gram162_checked : box18909_3_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram161_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram162_run box18909_3_gram162_left_eq box18909_3_gram162_right_eq box18909_3_gram163_checked box18909_3_gram164_checked

private def box18909_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram161_right.bind (run row18909Orientation.signs 23 0x21966195926361526532659163912130321021966194645361526532639161946593649363926390609292534391))).map Grid.toRows)
private def box18909_3_gram165_run0 : Option (Grid 12) := box18909_3_gram165_run0Rows.map Grid.ofRows
private theorem box18909_3_gram165_run0_eq : (box18909_3_gram161_right.bind (run row18909Orientation.signs 23 0x21966195926361526532659163912130321021966194645361526532639161946593649363926390609292534391)) = box18909_3_gram165_run0 := by decide +kernel

private theorem box18909_3_gram165_run : box18909_3_gram161_right.bind (run row18909Orientation.signs 23 0x21966195926361526532659163912130321021966194645361526532639161946593649363926390609292534391) = box18909_3_gram165_run0 :=
  box18909_3_gram165_run0_eq

def box18909_3_gram165 : Tree 12 := .close 23 0x21966195926361526532659163912130321021966194645361526532639161946593649363926390609292534391
private theorem box18909_3_gram165_checked : box18909_3_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram161_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram165_run (by decide +kernel)

def box18909_3_gram161 : Tree 12 := .split 2 0x54919051 3 9 (-40382935357843) box18909_3_gram162 box18909_3_gram165
private theorem box18909_3_gram161_checked : box18909_3_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram160_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram161_run box18909_3_gram161_left_eq box18909_3_gram161_right_eq box18909_3_gram162_checked box18909_3_gram165_checked

private def box18909_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram160_right.bind (run row18909Orientation.signs 11 0x91749253215374915491539191747491917474917194))).map Grid.toRows)
private def box18909_3_gram166_run0 : Option (Grid 12) := box18909_3_gram166_run0Rows.map Grid.ofRows
private theorem box18909_3_gram166_run0_eq : (box18909_3_gram160_right.bind (run row18909Orientation.signs 11 0x91749253215374915491539191747491917474917194)) = box18909_3_gram166_run0 := by decide +kernel

private theorem box18909_3_gram166_run : box18909_3_gram160_right.bind (run row18909Orientation.signs 11 0x91749253215374915491539191747491917474917194) = box18909_3_gram166_run0 :=
  box18909_3_gram166_run0_eq

private def box18909_3_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram166_run0 0 0 3 9 (-40382935357843) false).map Grid.toRows)
private def box18909_3_gram166_left : Option (Grid 12) := box18909_3_gram166_leftRows.map Grid.ofRows
private theorem box18909_3_gram166_left_eq : splitChild? row18909Orientation.signs box18909_3_gram166_run0 0 0 3 9 (-40382935357843) false = box18909_3_gram166_left := by decide +kernel

private def box18909_3_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram166_run0 0 0 3 9 (-40382935357843) true).map Grid.toRows)
private def box18909_3_gram166_right : Option (Grid 12) := box18909_3_gram166_rightRows.map Grid.ofRows
private theorem box18909_3_gram166_right_eq : splitChild? row18909Orientation.signs box18909_3_gram166_run0 0 0 3 9 (-40382935357843) true = box18909_3_gram166_right := by decide +kernel

private def box18909_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram166_left.bind (run row18909Orientation.signs 21 0x653265916391321021966194649361936392435163903210925321536092539143919051953190313210))).map Grid.toRows)
private def box18909_3_gram167_run0 : Option (Grid 12) := box18909_3_gram167_run0Rows.map Grid.ofRows
private theorem box18909_3_gram167_run0_eq : (box18909_3_gram166_left.bind (run row18909Orientation.signs 21 0x653265916391321021966194649361936392435163903210925321536092539143919051953190313210)) = box18909_3_gram167_run0 := by decide +kernel

private theorem box18909_3_gram167_run : box18909_3_gram166_left.bind (run row18909Orientation.signs 21 0x653265916391321021966194649361936392435163903210925321536092539143919051953190313210) = box18909_3_gram167_run0 :=
  box18909_3_gram167_run0_eq

def box18909_3_gram167 : Tree 12 := .close 21 0x653265916391321021966194649361936392435163903210925321536092539143919051953190313210
private theorem box18909_3_gram167_checked : box18909_3_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram166_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram167_run (by decide +kernel)

private def box18909_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram166_right.bind (run row18909Orientation.signs 32 0x21656594619421949263645363526152653265916391423132104296619464936193639263902130321092532153609290513210925321535391439121303210))).map Grid.toRows)
private def box18909_3_gram168_run0 : Option (Grid 12) := box18909_3_gram168_run0Rows.map Grid.ofRows
private theorem box18909_3_gram168_run0_eq : (box18909_3_gram166_right.bind (run row18909Orientation.signs 32 0x21656594619421949263645363526152653265916391423132104296619464936193639263902130321092532153609290513210925321535391439121303210)) = box18909_3_gram168_run0 := by decide +kernel

private theorem box18909_3_gram168_run : box18909_3_gram166_right.bind (run row18909Orientation.signs 32 0x21656594619421949263645363526152653265916391423132104296619464936193639263902130321092532153609290513210925321535391439121303210) = box18909_3_gram168_run0 :=
  box18909_3_gram168_run0_eq

def box18909_3_gram168 : Tree 12 := .close 32 0x21656594619421949263645363526152653265916391423132104296619464936193639263902130321092532153609290513210925321535391439121303210
private theorem box18909_3_gram168_checked : box18909_3_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram166_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram168_run (by decide +kernel)

def box18909_3_gram166 : Tree 12 := .split 11 0x91749253215374915491539191747491917474917194 3 9 (-40382935357843) box18909_3_gram167 box18909_3_gram168
private theorem box18909_3_gram166_checked : box18909_3_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram160_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram166_run box18909_3_gram166_left_eq box18909_3_gram166_right_eq box18909_3_gram167_checked box18909_3_gram168_checked

def box18909_3_gram160 : Tree 12 := .split 2 0x43955491 1 9 (109769308644660) box18909_3_gram161 box18909_3_gram166
private theorem box18909_3_gram160_checked : box18909_3_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram159_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram160_run box18909_3_gram160_left_eq box18909_3_gram160_right_eq box18909_3_gram161_checked box18909_3_gram166_checked

private def box18909_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram159_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_3_gram169_run0 : Option (Grid 12) := box18909_3_gram169_run0Rows.map Grid.ofRows
private theorem box18909_3_gram169_run0_eq : (box18909_3_gram159_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_3_gram169_run0 := by decide +kernel

private theorem box18909_3_gram169_run : box18909_3_gram159_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_3_gram169_run0 :=
  box18909_3_gram169_run0_eq

private def box18909_3_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram169_run0 0 0 1 9 (109769308644660) false).map Grid.toRows)
private def box18909_3_gram169_left : Option (Grid 12) := box18909_3_gram169_leftRows.map Grid.ofRows
private theorem box18909_3_gram169_left_eq : splitChild? row18909Orientation.signs box18909_3_gram169_run0 0 0 1 9 (109769308644660) false = box18909_3_gram169_left := by decide +kernel

private def box18909_3_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram169_run0 0 0 1 9 (109769308644660) true).map Grid.toRows)
private def box18909_3_gram169_right : Option (Grid 12) := box18909_3_gram169_rightRows.map Grid.ofRows
private theorem box18909_3_gram169_right_eq : splitChild? row18909Orientation.signs box18909_3_gram169_run0 0 0 1 9 (109769308644660) true = box18909_3_gram169_right := by decide +kernel

private def box18909_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram169_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_3_gram170_run0 : Option (Grid 12) := box18909_3_gram170_run0Rows.map Grid.ofRows
private theorem box18909_3_gram170_run0_eq : (box18909_3_gram169_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_3_gram170_run0 := by decide +kernel

private theorem box18909_3_gram170_run : box18909_3_gram169_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_3_gram170_run0 :=
  box18909_3_gram170_run0_eq

private def box18909_3_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram170_run0 0 0 3 9 (-40382935357843) false).map Grid.toRows)
private def box18909_3_gram170_left : Option (Grid 12) := box18909_3_gram170_leftRows.map Grid.ofRows
private theorem box18909_3_gram170_left_eq : splitChild? row18909Orientation.signs box18909_3_gram170_run0 0 0 3 9 (-40382935357843) false = box18909_3_gram170_left := by decide +kernel

private def box18909_3_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram170_run0 0 0 3 9 (-40382935357843) true).map Grid.toRows)
private def box18909_3_gram170_right : Option (Grid 12) := box18909_3_gram170_rightRows.map Grid.ofRows
private theorem box18909_3_gram170_right_eq : splitChild? row18909Orientation.signs box18909_3_gram170_run0 0 0 3 9 (-40382935357843) true = box18909_3_gram170_right := by decide +kernel

private theorem box18909_3_gram171_run : box18909_3_gram170_left.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram170_left :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram170_left

private def box18909_3_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram170_left 0 0 5 9 (108882037343255) false).map Grid.toRows)
private def box18909_3_gram171_left : Option (Grid 12) := box18909_3_gram171_leftRows.map Grid.ofRows
private theorem box18909_3_gram171_left_eq : splitChild? row18909Orientation.signs box18909_3_gram170_left 0 0 5 9 (108882037343255) false = box18909_3_gram171_left := by decide +kernel

private def box18909_3_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram170_left 0 0 5 9 (108882037343255) true).map Grid.toRows)
private def box18909_3_gram171_right : Option (Grid 12) := box18909_3_gram171_rightRows.map Grid.ofRows
private theorem box18909_3_gram171_right_eq : splitChild? row18909Orientation.signs box18909_3_gram170_left 0 0 5 9 (108882037343255) true = box18909_3_gram171_right := by decide +kernel

private def box18909_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram171_left.bind (run row18909Orientation.signs 1 0x9253))).map Grid.toRows)
private def box18909_3_gram172_run0 : Option (Grid 12) := box18909_3_gram172_run0Rows.map Grid.ofRows
private theorem box18909_3_gram172_run0_eq : (box18909_3_gram171_left.bind (run row18909Orientation.signs 1 0x9253)) = box18909_3_gram172_run0 := by decide +kernel

private theorem box18909_3_gram172_run : box18909_3_gram171_left.bind (run row18909Orientation.signs 1 0x9253) = box18909_3_gram172_run0 :=
  box18909_3_gram172_run0_eq

private def box18909_3_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram172_run0 0 0 1 9 (94914243729756) false).map Grid.toRows)
private def box18909_3_gram172_left : Option (Grid 12) := box18909_3_gram172_leftRows.map Grid.ofRows
private theorem box18909_3_gram172_left_eq : splitChild? row18909Orientation.signs box18909_3_gram172_run0 0 0 1 9 (94914243729756) false = box18909_3_gram172_left := by decide +kernel

private def box18909_3_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram172_run0 0 0 1 9 (94914243729756) true).map Grid.toRows)
private def box18909_3_gram172_right : Option (Grid 12) := box18909_3_gram172_rightRows.map Grid.ofRows
private theorem box18909_3_gram172_right_eq : splitChild? row18909Orientation.signs box18909_3_gram172_run0 0 0 1 9 (94914243729756) true = box18909_3_gram172_right := by decide +kernel

private def box18909_3_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram172_left.bind (run row18909Orientation.signs 12 0x429664936392423163902130321092532153539143919031))).map Grid.toRows)
private def box18909_3_gram173_run0 : Option (Grid 12) := box18909_3_gram173_run0Rows.map Grid.ofRows
private theorem box18909_3_gram173_run0_eq : (box18909_3_gram172_left.bind (run row18909Orientation.signs 12 0x429664936392423163902130321092532153539143919031)) = box18909_3_gram173_run0 := by decide +kernel

private theorem box18909_3_gram173_run : box18909_3_gram172_left.bind (run row18909Orientation.signs 12 0x429664936392423163902130321092532153539143919031) = box18909_3_gram173_run0 :=
  box18909_3_gram173_run0_eq

def box18909_3_gram173 : Tree 12 := .close 12 0x429664936392423163902130321092532153539143919031
private theorem box18909_3_gram173_checked : box18909_3_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram172_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram173_run (by decide +kernel)

private def box18909_3_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram172_right.bind (run row18909Orientation.signs 18 0x432121303210429621966194645361526532639161946593649363906092549143919051))).map Grid.toRows)
private def box18909_3_gram174_run0 : Option (Grid 12) := box18909_3_gram174_run0Rows.map Grid.ofRows
private theorem box18909_3_gram174_run0_eq : (box18909_3_gram172_right.bind (run row18909Orientation.signs 18 0x432121303210429621966194645361526532639161946593649363906092549143919051)) = box18909_3_gram174_run0 := by decide +kernel

private theorem box18909_3_gram174_run : box18909_3_gram172_right.bind (run row18909Orientation.signs 18 0x432121303210429621966194645361526532639161946593649363906092549143919051) = box18909_3_gram174_run0 :=
  box18909_3_gram174_run0_eq

def box18909_3_gram174 : Tree 12 := .close 18 0x432121303210429621966194645361526532639161946593649363906092549143919051
private theorem box18909_3_gram174_checked : box18909_3_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram172_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram174_run (by decide +kernel)

def box18909_3_gram172 : Tree 12 := .split 1 0x9253 1 9 (94914243729756) box18909_3_gram173 box18909_3_gram174
private theorem box18909_3_gram172_checked : box18909_3_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram171_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram172_run box18909_3_gram172_left_eq box18909_3_gram172_right_eq box18909_3_gram173_checked box18909_3_gram174_checked

private def box18909_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram171_right.bind (run row18909Orientation.signs 3 0x639565939253))).map Grid.toRows)
private def box18909_3_gram175_run0 : Option (Grid 12) := box18909_3_gram175_run0Rows.map Grid.ofRows
private theorem box18909_3_gram175_run0_eq : (box18909_3_gram171_right.bind (run row18909Orientation.signs 3 0x639565939253)) = box18909_3_gram175_run0 := by decide +kernel

private theorem box18909_3_gram175_run : box18909_3_gram171_right.bind (run row18909Orientation.signs 3 0x639565939253) = box18909_3_gram175_run0 :=
  box18909_3_gram175_run0_eq

private def box18909_3_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram175_run0 0 0 1 9 (94914243729756) false).map Grid.toRows)
private def box18909_3_gram175_left : Option (Grid 12) := box18909_3_gram175_leftRows.map Grid.ofRows
private theorem box18909_3_gram175_left_eq : splitChild? row18909Orientation.signs box18909_3_gram175_run0 0 0 1 9 (94914243729756) false = box18909_3_gram175_left := by decide +kernel

private def box18909_3_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram175_run0 0 0 1 9 (94914243729756) true).map Grid.toRows)
private def box18909_3_gram175_right : Option (Grid 12) := box18909_3_gram175_rightRows.map Grid.ofRows
private theorem box18909_3_gram175_right_eq : splitChild? row18909Orientation.signs box18909_3_gram175_run0 0 0 1 9 (94914243729756) true = box18909_3_gram175_right := by decide +kernel

private def box18909_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram175_left.bind (run row18909Orientation.signs 18 0x219661946453925363926152653292519231639021303210219392535491539143919031))).map Grid.toRows)
private def box18909_3_gram176_run0 : Option (Grid 12) := box18909_3_gram176_run0Rows.map Grid.ofRows
private theorem box18909_3_gram176_run0_eq : (box18909_3_gram175_left.bind (run row18909Orientation.signs 18 0x219661946453925363926152653292519231639021303210219392535491539143919031)) = box18909_3_gram176_run0 := by decide +kernel

private theorem box18909_3_gram176_run : box18909_3_gram175_left.bind (run row18909Orientation.signs 18 0x219661946453925363926152653292519231639021303210219392535491539143919031) = box18909_3_gram176_run0 :=
  box18909_3_gram176_run0_eq

def box18909_3_gram176 : Tree 12 := .close 18 0x219661946453925363926152653292519231639021303210219392535491539143919031
private theorem box18909_3_gram176_checked : box18909_3_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram175_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram176_run (by decide +kernel)

private def box18909_3_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram175_right.bind (run row18909Orientation.signs 19 0x4321213032104296219661946453615265326391619464536532639032905491439190519031))).map Grid.toRows)
private def box18909_3_gram177_run0 : Option (Grid 12) := box18909_3_gram177_run0Rows.map Grid.ofRows
private theorem box18909_3_gram177_run0_eq : (box18909_3_gram175_right.bind (run row18909Orientation.signs 19 0x4321213032104296219661946453615265326391619464536532639032905491439190519031)) = box18909_3_gram177_run0 := by decide +kernel

private theorem box18909_3_gram177_run : box18909_3_gram175_right.bind (run row18909Orientation.signs 19 0x4321213032104296219661946453615265326391619464536532639032905491439190519031) = box18909_3_gram177_run0 :=
  box18909_3_gram177_run0_eq

def box18909_3_gram177 : Tree 12 := .close 19 0x4321213032104296219661946453615265326391619464536532639032905491439190519031
private theorem box18909_3_gram177_checked : box18909_3_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram175_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram177_run (by decide +kernel)

def box18909_3_gram175 : Tree 12 := .split 3 0x639565939253 1 9 (94914243729756) box18909_3_gram176 box18909_3_gram177
private theorem box18909_3_gram175_checked : box18909_3_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram171_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram175_run box18909_3_gram175_left_eq box18909_3_gram175_right_eq box18909_3_gram176_checked box18909_3_gram177_checked

def box18909_3_gram171 : Tree 12 := .split 0 0x0 5 9 (108882037343255) box18909_3_gram172 box18909_3_gram175
private theorem box18909_3_gram171_checked : box18909_3_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram170_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram171_run box18909_3_gram171_left_eq box18909_3_gram171_right_eq box18909_3_gram172_checked box18909_3_gram175_checked

private def box18909_3_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram170_right.bind (run row18909Orientation.signs 19 0x4321429664936392923142316390213032102193925360525021213032102193925343919031))).map Grid.toRows)
private def box18909_3_gram178_run0 : Option (Grid 12) := box18909_3_gram178_run0Rows.map Grid.ofRows
private theorem box18909_3_gram178_run0_eq : (box18909_3_gram170_right.bind (run row18909Orientation.signs 19 0x4321429664936392923142316390213032102193925360525021213032102193925343919031)) = box18909_3_gram178_run0 := by decide +kernel

private theorem box18909_3_gram178_run : box18909_3_gram170_right.bind (run row18909Orientation.signs 19 0x4321429664936392923142316390213032102193925360525021213032102193925343919031) = box18909_3_gram178_run0 :=
  box18909_3_gram178_run0_eq

def box18909_3_gram178 : Tree 12 := .close 19 0x4321429664936392923142316390213032102193925360525021213032102193925343919031
private theorem box18909_3_gram178_checked : box18909_3_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram170_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram178_run (by decide +kernel)

def box18909_3_gram170 : Tree 12 := .split 2 0x43955491 3 9 (-40382935357843) box18909_3_gram171 box18909_3_gram178
private theorem box18909_3_gram170_checked : box18909_3_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram169_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram170_run box18909_3_gram170_left_eq box18909_3_gram170_right_eq box18909_3_gram171_checked box18909_3_gram178_checked

private def box18909_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram169_right.bind (run row18909Orientation.signs 11 0x91747491435161949174749154919174749143717194))).map Grid.toRows)
private def box18909_3_gram179_run0 : Option (Grid 12) := box18909_3_gram179_run0Rows.map Grid.ofRows
private theorem box18909_3_gram179_run0_eq : (box18909_3_gram169_right.bind (run row18909Orientation.signs 11 0x91747491435161949174749154919174749143717194)) = box18909_3_gram179_run0 := by decide +kernel

private theorem box18909_3_gram179_run : box18909_3_gram169_right.bind (run row18909Orientation.signs 11 0x91747491435161949174749154919174749143717194) = box18909_3_gram179_run0 :=
  box18909_3_gram179_run0_eq

private def box18909_3_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram179_run0 0 0 3 9 (-40382935357843) false).map Grid.toRows)
private def box18909_3_gram179_left : Option (Grid 12) := box18909_3_gram179_leftRows.map Grid.ofRows
private theorem box18909_3_gram179_left_eq : splitChild? row18909Orientation.signs box18909_3_gram179_run0 0 0 3 9 (-40382935357843) false = box18909_3_gram179_left := by decide +kernel

private def box18909_3_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram179_run0 0 0 3 9 (-40382935357843) true).map Grid.toRows)
private def box18909_3_gram179_right : Option (Grid 12) := box18909_3_gram179_rightRows.map Grid.ofRows
private theorem box18909_3_gram179_right_eq : splitChild? row18909Orientation.signs box18909_3_gram179_run0 0 0 3 9 (-40382935357843) true = box18909_3_gram179_right := by decide +kernel

private def box18909_3_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram179_left.bind (run row18909Orientation.signs 3 0x639143916390))).map Grid.toRows)
private def box18909_3_gram180_run0 : Option (Grid 12) := box18909_3_gram180_run0Rows.map Grid.ofRows
private theorem box18909_3_gram180_run0_eq : (box18909_3_gram179_left.bind (run row18909Orientation.signs 3 0x639143916390)) = box18909_3_gram180_run0 := by decide +kernel

private theorem box18909_3_gram180_run : box18909_3_gram179_left.bind (run row18909Orientation.signs 3 0x639143916390) = box18909_3_gram180_run0 :=
  box18909_3_gram180_run0_eq

private def box18909_3_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram180_run0 0 0 5 9 (108882037343255) false).map Grid.toRows)
private def box18909_3_gram180_left : Option (Grid 12) := box18909_3_gram180_leftRows.map Grid.ofRows
private theorem box18909_3_gram180_left_eq : splitChild? row18909Orientation.signs box18909_3_gram180_run0 0 0 5 9 (108882037343255) false = box18909_3_gram180_left := by decide +kernel

private def box18909_3_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram180_run0 0 0 5 9 (108882037343255) true).map Grid.toRows)
private def box18909_3_gram180_right : Option (Grid 12) := box18909_3_gram180_rightRows.map Grid.ofRows
private theorem box18909_3_gram180_right_eq : splitChild? row18909Orientation.signs box18909_3_gram180_run0 0 0 5 9 (108882037343255) true = box18909_3_gram180_right := by decide +kernel

private def box18909_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram180_left.bind (run row18909Orientation.signs 24 0x105250424031432121303210429621966194619364536392423163903210659321536092435163909253549153919051))).map Grid.toRows)
private def box18909_3_gram181_run0 : Option (Grid 12) := box18909_3_gram181_run0Rows.map Grid.ofRows
private theorem box18909_3_gram181_run0_eq : (box18909_3_gram180_left.bind (run row18909Orientation.signs 24 0x105250424031432121303210429621966194619364536392423163903210659321536092435163909253549153919051)) = box18909_3_gram181_run0 := by decide +kernel

private theorem box18909_3_gram181_run : box18909_3_gram180_left.bind (run row18909Orientation.signs 24 0x105250424031432121303210429621966194619364536392423163903210659321536092435163909253549153919051) = box18909_3_gram181_run0 :=
  box18909_3_gram181_run0_eq

def box18909_3_gram181 : Tree 12 := .close 24 0x105250424031432121303210429621966194619364536392423163903210659321536092435163909253549153919051
private theorem box18909_3_gram181_checked : box18909_3_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram180_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram181_run (by decide +kernel)

private def box18909_3_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram180_right.bind (run row18909Orientation.signs 6 0x653263906395659392539051))).map Grid.toRows)
private def box18909_3_gram182_run0 : Option (Grid 12) := box18909_3_gram182_run0Rows.map Grid.ofRows
private theorem box18909_3_gram182_run0_eq : (box18909_3_gram180_right.bind (run row18909Orientation.signs 6 0x653263906395659392539051)) = box18909_3_gram182_run0 := by decide +kernel

private theorem box18909_3_gram182_run : box18909_3_gram180_right.bind (run row18909Orientation.signs 6 0x653263906395659392539051) = box18909_3_gram182_run0 :=
  box18909_3_gram182_run0_eq

private def box18909_3_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram182_run0 0 0 1 9 (121818760297405) false).map Grid.toRows)
private def box18909_3_gram182_left : Option (Grid 12) := box18909_3_gram182_leftRows.map Grid.ofRows
private theorem box18909_3_gram182_left_eq : splitChild? row18909Orientation.signs box18909_3_gram182_run0 0 0 1 9 (121818760297405) false = box18909_3_gram182_left := by decide +kernel

private def box18909_3_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram182_run0 0 0 1 9 (121818760297405) true).map Grid.toRows)
private def box18909_3_gram182_right : Option (Grid 12) := box18909_3_gram182_rightRows.map Grid.ofRows
private theorem box18909_3_gram182_right_eq : splitChild? row18909Orientation.signs box18909_3_gram182_run0 0 0 1 9 (121818760297405) true = box18909_3_gram182_right := by decide +kernel

private def box18909_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram182_left.bind (run row18909Orientation.signs 19 0x4321213032104296219661946453925361526532639163903290619464535491439190519031))).map Grid.toRows)
private def box18909_3_gram183_run0 : Option (Grid 12) := box18909_3_gram183_run0Rows.map Grid.ofRows
private theorem box18909_3_gram183_run0_eq : (box18909_3_gram182_left.bind (run row18909Orientation.signs 19 0x4321213032104296219661946453925361526532639163903290619464535491439190519031)) = box18909_3_gram183_run0 := by decide +kernel

private theorem box18909_3_gram183_run : box18909_3_gram182_left.bind (run row18909Orientation.signs 19 0x4321213032104296219661946453925361526532639163903290619464535491439190519031) = box18909_3_gram183_run0 :=
  box18909_3_gram183_run0_eq

def box18909_3_gram183 : Tree 12 := .close 19 0x4321213032104296219661946453925361526532639163903290619464535491439190519031
private theorem box18909_3_gram183_checked : box18909_3_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram182_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram183_run (by decide +kernel)

private def box18909_3_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram182_right.bind (run row18909Orientation.signs 13 0x5042403142965093645392534253653254916391539143919031))).map Grid.toRows)
private def box18909_3_gram184_run0 : Option (Grid 12) := box18909_3_gram184_run0Rows.map Grid.ofRows
private theorem box18909_3_gram184_run0_eq : (box18909_3_gram182_right.bind (run row18909Orientation.signs 13 0x5042403142965093645392534253653254916391539143919031)) = box18909_3_gram184_run0 := by decide +kernel

private theorem box18909_3_gram184_run : box18909_3_gram182_right.bind (run row18909Orientation.signs 13 0x5042403142965093645392534253653254916391539143919031) = box18909_3_gram184_run0 :=
  box18909_3_gram184_run0_eq

def box18909_3_gram184 : Tree 12 := .close 13 0x5042403142965093645392534253653254916391539143919031
private theorem box18909_3_gram184_checked : box18909_3_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram182_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram184_run (by decide +kernel)

def box18909_3_gram182 : Tree 12 := .split 6 0x653263906395659392539051 1 9 (121818760297405) box18909_3_gram183 box18909_3_gram184
private theorem box18909_3_gram182_checked : box18909_3_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram180_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram182_run box18909_3_gram182_left_eq box18909_3_gram182_right_eq box18909_3_gram183_checked box18909_3_gram184_checked

def box18909_3_gram180 : Tree 12 := .split 3 0x639143916390 5 9 (108882037343255) box18909_3_gram181 box18909_3_gram182
private theorem box18909_3_gram180_checked : box18909_3_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram179_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram180_run box18909_3_gram180_left_eq box18909_3_gram180_right_eq box18909_3_gram181_checked box18909_3_gram182_checked

private def box18909_3_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram179_right.bind (run row18909Orientation.signs 1 0x4391))).map Grid.toRows)
private def box18909_3_gram185_run0 : Option (Grid 12) := box18909_3_gram185_run0Rows.map Grid.ofRows
private theorem box18909_3_gram185_run0_eq : (box18909_3_gram179_right.bind (run row18909Orientation.signs 1 0x4391)) = box18909_3_gram185_run0 := by decide +kernel

private theorem box18909_3_gram185_run : box18909_3_gram179_right.bind (run row18909Orientation.signs 1 0x4391) = box18909_3_gram185_run0 :=
  box18909_3_gram185_run0_eq

private def box18909_3_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram185_run0 0 0 5 9 (108882037343255) false).map Grid.toRows)
private def box18909_3_gram185_left : Option (Grid 12) := box18909_3_gram185_leftRows.map Grid.ofRows
private theorem box18909_3_gram185_left_eq : splitChild? row18909Orientation.signs box18909_3_gram185_run0 0 0 5 9 (108882037343255) false = box18909_3_gram185_left := by decide +kernel

private def box18909_3_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram185_run0 0 0 5 9 (108882037343255) true).map Grid.toRows)
private def box18909_3_gram185_right : Option (Grid 12) := box18909_3_gram185_rightRows.map Grid.ofRows
private theorem box18909_3_gram185_right_eq : splitChild? row18909Orientation.signs box18909_3_gram185_run0 0 0 5 9 (108882037343255) true = box18909_3_gram185_right := by decide +kernel

private def box18909_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram185_left.bind (run row18909Orientation.signs 14 0x42314321213032104296219661946493619363926390609292539051))).map Grid.toRows)
private def box18909_3_gram186_run0 : Option (Grid 12) := box18909_3_gram186_run0Rows.map Grid.ofRows
private theorem box18909_3_gram186_run0_eq : (box18909_3_gram185_left.bind (run row18909Orientation.signs 14 0x42314321213032104296219661946493619363926390609292539051)) = box18909_3_gram186_run0 := by decide +kernel

private theorem box18909_3_gram186_run : box18909_3_gram185_left.bind (run row18909Orientation.signs 14 0x42314321213032104296219661946493619363926390609292539051) = box18909_3_gram186_run0 :=
  box18909_3_gram186_run0_eq

def box18909_3_gram186 : Tree 12 := .close 14 0x42314321213032104296219661946493619363926390609292539051
private theorem box18909_3_gram186_checked : box18909_3_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram185_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram186_run (by decide +kernel)

private def box18909_3_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram185_right.bind (run row18909Orientation.signs 5 0x65936390609292539051))).map Grid.toRows)
private def box18909_3_gram187_run0 : Option (Grid 12) := box18909_3_gram187_run0Rows.map Grid.ofRows
private theorem box18909_3_gram187_run0_eq : (box18909_3_gram185_right.bind (run row18909Orientation.signs 5 0x65936390609292539051)) = box18909_3_gram187_run0 := by decide +kernel

private theorem box18909_3_gram187_run : box18909_3_gram185_right.bind (run row18909Orientation.signs 5 0x65936390609292539051) = box18909_3_gram187_run0 :=
  box18909_3_gram187_run0_eq

private def box18909_3_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram187_run0 0 0 1 9 (121818760297405) false).map Grid.toRows)
private def box18909_3_gram187_left : Option (Grid 12) := box18909_3_gram187_leftRows.map Grid.ofRows
private theorem box18909_3_gram187_left_eq : splitChild? row18909Orientation.signs box18909_3_gram187_run0 0 0 1 9 (121818760297405) false = box18909_3_gram187_left := by decide +kernel

private def box18909_3_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram187_run0 0 0 1 9 (121818760297405) true).map Grid.toRows)
private def box18909_3_gram187_right : Option (Grid 12) := box18909_3_gram187_rightRows.map Grid.ofRows
private theorem box18909_3_gram187_right_eq : splitChild? row18909Orientation.signs box18909_3_gram187_run0 0 0 1 9 (121818760297405) true = box18909_3_gram187_right := by decide +kernel

private def box18909_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram187_left.bind (run row18909Orientation.signs 16 0x4296645392536392639142316390213032106194219392535491539143919031))).map Grid.toRows)
private def box18909_3_gram188_run0 : Option (Grid 12) := box18909_3_gram188_run0Rows.map Grid.ofRows
private theorem box18909_3_gram188_run0_eq : (box18909_3_gram187_left.bind (run row18909Orientation.signs 16 0x4296645392536392639142316390213032106194219392535491539143919031)) = box18909_3_gram188_run0 := by decide +kernel

private theorem box18909_3_gram188_run : box18909_3_gram187_left.bind (run row18909Orientation.signs 16 0x4296645392536392639142316390213032106194219392535491539143919031) = box18909_3_gram188_run0 :=
  box18909_3_gram188_run0_eq

def box18909_3_gram188 : Tree 12 := .close 16 0x4296645392536392639142316390213032106194219392535491539143919031
private theorem box18909_3_gram188_checked : box18909_3_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram187_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram188_run (by decide +kernel)

private def box18909_3_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram187_right.bind (run row18909Orientation.signs 13 0x4296645392536532639142313290619464535491639143919051))).map Grid.toRows)
private def box18909_3_gram189_run0 : Option (Grid 12) := box18909_3_gram189_run0Rows.map Grid.ofRows
private theorem box18909_3_gram189_run0_eq : (box18909_3_gram187_right.bind (run row18909Orientation.signs 13 0x4296645392536532639142313290619464535491639143919051)) = box18909_3_gram189_run0 := by decide +kernel

private theorem box18909_3_gram189_run : box18909_3_gram187_right.bind (run row18909Orientation.signs 13 0x4296645392536532639142313290619464535491639143919051) = box18909_3_gram189_run0 :=
  box18909_3_gram189_run0_eq

def box18909_3_gram189 : Tree 12 := .close 13 0x4296645392536532639142313290619464535491639143919051
private theorem box18909_3_gram189_checked : box18909_3_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram187_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram189_run (by decide +kernel)

def box18909_3_gram187 : Tree 12 := .split 5 0x65936390609292539051 1 9 (121818760297405) box18909_3_gram188 box18909_3_gram189
private theorem box18909_3_gram187_checked : box18909_3_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram185_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram187_run box18909_3_gram187_left_eq box18909_3_gram187_right_eq box18909_3_gram188_checked box18909_3_gram189_checked

def box18909_3_gram185 : Tree 12 := .split 1 0x4391 5 9 (108882037343255) box18909_3_gram186 box18909_3_gram187
private theorem box18909_3_gram185_checked : box18909_3_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram179_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram185_run box18909_3_gram185_left_eq box18909_3_gram185_right_eq box18909_3_gram186_checked box18909_3_gram187_checked

def box18909_3_gram179 : Tree 12 := .split 11 0x91747491435161949174749154919174749143717194 3 9 (-40382935357843) box18909_3_gram180 box18909_3_gram185
private theorem box18909_3_gram179_checked : box18909_3_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram169_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram179_run box18909_3_gram179_left_eq box18909_3_gram179_right_eq box18909_3_gram180_checked box18909_3_gram185_checked

def box18909_3_gram169 : Tree 12 := .split 1 0x9051 1 9 (109769308644660) box18909_3_gram170 box18909_3_gram179
private theorem box18909_3_gram169_checked : box18909_3_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram159_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram169_run box18909_3_gram169_left_eq box18909_3_gram169_right_eq box18909_3_gram170_checked box18909_3_gram179_checked

def box18909_3_gram159 : Tree 12 := .split 1 0x9174 5 9 (89908653646550) box18909_3_gram160 box18909_3_gram169
theorem box18909_3_gram159_checked : box18909_3_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram141_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram159_run box18909_3_gram159_left_eq box18909_3_gram159_right_eq box18909_3_gram160_checked box18909_3_gram169_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
