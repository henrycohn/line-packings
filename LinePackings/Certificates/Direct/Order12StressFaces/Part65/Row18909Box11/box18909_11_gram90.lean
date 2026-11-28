module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_11_gram90_run : box18909_11_gram48_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram48_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram48_right

private def box18909_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram48_right 0 0 5 9 (31575348841848) false).map Grid.toRows)
private def box18909_11_gram90_left : Option (Grid 12) := box18909_11_gram90_leftRows.map Grid.ofRows
private theorem box18909_11_gram90_left_eq : splitChild? row18909Orientation.signs box18909_11_gram48_right 0 0 5 9 (31575348841848) false = box18909_11_gram90_left := by decide +kernel

private def box18909_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram48_right 0 0 5 9 (31575348841848) true).map Grid.toRows)
private def box18909_11_gram90_right : Option (Grid 12) := box18909_11_gram90_rightRows.map Grid.ofRows
private theorem box18909_11_gram90_right_eq : splitChild? row18909Orientation.signs box18909_11_gram48_right 0 0 5 9 (31575348841848) true = box18909_11_gram90_right := by decide +kernel

private theorem box18909_11_gram91_run : box18909_11_gram90_left.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram90_left :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram90_left

private def box18909_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram90_left 0 0 1 9 (55013483816505) false).map Grid.toRows)
private def box18909_11_gram91_left : Option (Grid 12) := box18909_11_gram91_leftRows.map Grid.ofRows
private theorem box18909_11_gram91_left_eq : splitChild? row18909Orientation.signs box18909_11_gram90_left 0 0 1 9 (55013483816505) false = box18909_11_gram91_left := by decide +kernel

private def box18909_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram90_left 0 0 1 9 (55013483816505) true).map Grid.toRows)
private def box18909_11_gram91_right : Option (Grid 12) := box18909_11_gram91_rightRows.map Grid.ofRows
private theorem box18909_11_gram91_right_eq : splitChild? row18909Orientation.signs box18909_11_gram90_left 0 0 1 9 (55013483816505) true = box18909_11_gram91_right := by decide +kernel

private def box18909_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram91_left.bind (run row18909Orientation.signs 9 0x215321303210215321303210619421535391))).map Grid.toRows)
private def box18909_11_gram92_run0 : Option (Grid 12) := box18909_11_gram92_run0Rows.map Grid.ofRows
private theorem box18909_11_gram92_run0_eq : (box18909_11_gram91_left.bind (run row18909Orientation.signs 9 0x215321303210215321303210619421535391)) = box18909_11_gram92_run0 := by decide +kernel

private theorem box18909_11_gram92_run : box18909_11_gram91_left.bind (run row18909Orientation.signs 9 0x215321303210215321303210619421535391) = box18909_11_gram92_run0 :=
  box18909_11_gram92_run0_eq

private def box18909_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram92_run0 0 0 3 9 (-44410488596969) false).map Grid.toRows)
private def box18909_11_gram92_left : Option (Grid 12) := box18909_11_gram92_leftRows.map Grid.ofRows
private theorem box18909_11_gram92_left_eq : splitChild? row18909Orientation.signs box18909_11_gram92_run0 0 0 3 9 (-44410488596969) false = box18909_11_gram92_left := by decide +kernel

private def box18909_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram92_run0 0 0 3 9 (-44410488596969) true).map Grid.toRows)
private def box18909_11_gram92_right : Option (Grid 12) := box18909_11_gram92_rightRows.map Grid.ofRows
private theorem box18909_11_gram92_right_eq : splitChild? row18909Orientation.signs box18909_11_gram92_run0 0 0 3 9 (-44410488596969) true = box18909_11_gram92_right := by decide +kernel

private def box18909_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram92_left.bind (run row18909Orientation.signs 10 0x6390605250212130321063972153903121303210))).map Grid.toRows)
private def box18909_11_gram93_run0 : Option (Grid 12) := box18909_11_gram93_run0Rows.map Grid.ofRows
private theorem box18909_11_gram93_run0_eq : (box18909_11_gram92_left.bind (run row18909Orientation.signs 10 0x6390605250212130321063972153903121303210)) = box18909_11_gram93_run0 := by decide +kernel

private theorem box18909_11_gram93_run : box18909_11_gram92_left.bind (run row18909Orientation.signs 10 0x6390605250212130321063972153903121303210) = box18909_11_gram93_run0 :=
  box18909_11_gram93_run0_eq

private def box18909_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram93_run0 0 0 5 9 (13938951992519) false).map Grid.toRows)
private def box18909_11_gram93_left : Option (Grid 12) := box18909_11_gram93_leftRows.map Grid.ofRows
private theorem box18909_11_gram93_left_eq : splitChild? row18909Orientation.signs box18909_11_gram93_run0 0 0 5 9 (13938951992519) false = box18909_11_gram93_left := by decide +kernel

private def box18909_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram93_run0 0 0 5 9 (13938951992519) true).map Grid.toRows)
private def box18909_11_gram93_right : Option (Grid 12) := box18909_11_gram93_rightRows.map Grid.ofRows
private theorem box18909_11_gram93_right_eq : splitChild? row18909Orientation.signs box18909_11_gram93_run0 0 0 5 9 (13938951992519) true = box18909_11_gram93_right := by decide +kernel

private def box18909_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram93_left.bind (run row18909Orientation.signs 13 0x6172769176937293619363923210439592537253215354915391))).map Grid.toRows)
private def box18909_11_gram94_run0 : Option (Grid 12) := box18909_11_gram94_run0Rows.map Grid.ofRows
private theorem box18909_11_gram94_run0_eq : (box18909_11_gram93_left.bind (run row18909Orientation.signs 13 0x6172769176937293619363923210439592537253215354915391)) = box18909_11_gram94_run0 := by decide +kernel

private theorem box18909_11_gram94_run : box18909_11_gram93_left.bind (run row18909Orientation.signs 13 0x6172769176937293619363923210439592537253215354915391) = box18909_11_gram94_run0 :=
  box18909_11_gram94_run0_eq

private def box18909_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram94_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram94_left : Option (Grid 12) := box18909_11_gram94_leftRows.map Grid.ofRows
private theorem box18909_11_gram94_left_eq : splitChild? row18909Orientation.signs box18909_11_gram94_run0 0 0 1 9 (40254727110801) false = box18909_11_gram94_left := by decide +kernel

private def box18909_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram94_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram94_right : Option (Grid 12) := box18909_11_gram94_rightRows.map Grid.ofRows
private theorem box18909_11_gram94_right_eq : splitChild? row18909Orientation.signs box18909_11_gram94_run0 0 0 1 9 (40254727110801) true = box18909_11_gram94_right := by decide +kernel

private def box18909_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram94_left.bind (run row18909Orientation.signs 28 0x6495639565329051405150216491213032102153617276916591213032107253215361728541503182302130321072532153769154915391))).map Grid.toRows)
private def box18909_11_gram95_run0 : Option (Grid 12) := box18909_11_gram95_run0Rows.map Grid.ofRows
private theorem box18909_11_gram95_run0_eq : (box18909_11_gram94_left.bind (run row18909Orientation.signs 28 0x6495639565329051405150216491213032102153617276916591213032107253215361728541503182302130321072532153769154915391)) = box18909_11_gram95_run0 := by decide +kernel

private theorem box18909_11_gram95_run : box18909_11_gram94_left.bind (run row18909Orientation.signs 28 0x6495639565329051405150216491213032102153617276916591213032107253215361728541503182302130321072532153769154915391) = box18909_11_gram95_run0 :=
  box18909_11_gram95_run0_eq

private def box18909_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram95_run0 0 0 3 9 (-53867747692905) false).map Grid.toRows)
private def box18909_11_gram95_left : Option (Grid 12) := box18909_11_gram95_leftRows.map Grid.ofRows
private theorem box18909_11_gram95_left_eq : splitChild? row18909Orientation.signs box18909_11_gram95_run0 0 0 3 9 (-53867747692905) false = box18909_11_gram95_left := by decide +kernel

private def box18909_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram95_run0 0 0 3 9 (-53867747692905) true).map Grid.toRows)
private def box18909_11_gram95_right : Option (Grid 12) := box18909_11_gram95_rightRows.map Grid.ofRows
private theorem box18909_11_gram95_right_eq : splitChild? row18909Orientation.signs box18909_11_gram95_run0 0 0 3 9 (-53867747692905) true = box18909_11_gram95_right := by decide +kernel

private def box18909_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram95_left.bind (run row18909Orientation.signs 24 0x918398628132823186402130321082968695649586948194985392532153653260325391405150219840854021303210))).map Grid.toRows)
private def box18909_11_gram96_run0 : Option (Grid 12) := box18909_11_gram96_run0Rows.map Grid.ofRows
private theorem box18909_11_gram96_run0_eq : (box18909_11_gram95_left.bind (run row18909Orientation.signs 24 0x918398628132823186402130321082968695649586948194985392532153653260325391405150219840854021303210)) = box18909_11_gram96_run0 := by decide +kernel

private theorem box18909_11_gram96_run : box18909_11_gram95_left.bind (run row18909Orientation.signs 24 0x918398628132823186402130321082968695649586948194985392532153653260325391405150219840854021303210) = box18909_11_gram96_run0 :=
  box18909_11_gram96_run0_eq

def box18909_11_gram96 : Tree 12 := .close 24 0x918398628132823186402130321082968695649586948194985392532153653260325391405150219840854021303210
private theorem box18909_11_gram96_checked : box18909_11_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram95_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram96_run (by decide +kernel)

private def box18909_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram95_right.bind (run row18909Orientation.signs 15 0x986298328231864081208296869586948194985392532153603253918540))).map Grid.toRows)
private def box18909_11_gram97_run0 : Option (Grid 12) := box18909_11_gram97_run0Rows.map Grid.ofRows
private theorem box18909_11_gram97_run0_eq : (box18909_11_gram95_right.bind (run row18909Orientation.signs 15 0x986298328231864081208296869586948194985392532153603253918540)) = box18909_11_gram97_run0 := by decide +kernel

private theorem box18909_11_gram97_run : box18909_11_gram95_right.bind (run row18909Orientation.signs 15 0x986298328231864081208296869586948194985392532153603253918540) = box18909_11_gram97_run0 :=
  box18909_11_gram97_run0_eq

def box18909_11_gram97 : Tree 12 := .close 15 0x986298328231864081208296869586948194985392532153603253918540
private theorem box18909_11_gram97_checked : box18909_11_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram97_run (by decide +kernel)

def box18909_11_gram95 : Tree 12 := .split 28 0x6495639565329051405150216491213032102153617276916591213032107253215361728541503182302130321072532153769154915391 3 9 (-53867747692905) box18909_11_gram96 box18909_11_gram97
private theorem box18909_11_gram95_checked : box18909_11_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram95_run box18909_11_gram95_left_eq box18909_11_gram95_right_eq box18909_11_gram96_checked box18909_11_gram97_checked

private def box18909_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram94_right.bind (run row18909Orientation.signs 19 0x4183816381436352615265326591639143912130321021964395619464936172769154915391))).map Grid.toRows)
private def box18909_11_gram98_run0 : Option (Grid 12) := box18909_11_gram98_run0Rows.map Grid.ofRows
private theorem box18909_11_gram98_run0_eq : (box18909_11_gram94_right.bind (run row18909Orientation.signs 19 0x4183816381436352615265326591639143912130321021964395619464936172769154915391)) = box18909_11_gram98_run0 := by decide +kernel

private theorem box18909_11_gram98_run : box18909_11_gram94_right.bind (run row18909Orientation.signs 19 0x4183816381436352615265326591639143912130321021964395619464936172769154915391) = box18909_11_gram98_run0 :=
  box18909_11_gram98_run0_eq

def box18909_11_gram98 : Tree 12 := .close 19 0x4183816381436352615265326591639143912130321021964395619464936172769154915391
private theorem box18909_11_gram98_checked : box18909_11_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram94_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram98_run (by decide +kernel)

def box18909_11_gram94 : Tree 12 := .split 13 0x6172769176937293619363923210439592537253215354915391 1 9 (40254727110801) box18909_11_gram95 box18909_11_gram98
private theorem box18909_11_gram94_checked : box18909_11_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram93_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram94_run box18909_11_gram94_left_eq box18909_11_gram94_right_eq box18909_11_gram95_checked box18909_11_gram98_checked

private def box18909_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram93_right.bind (run row18909Orientation.signs 20 0x64936392619261727691729121303210729361937653925321536392321043959253215354915391))).map Grid.toRows)
private def box18909_11_gram99_run0 : Option (Grid 12) := box18909_11_gram99_run0Rows.map Grid.ofRows
private theorem box18909_11_gram99_run0_eq : (box18909_11_gram93_right.bind (run row18909Orientation.signs 20 0x64936392619261727691729121303210729361937653925321536392321043959253215354915391)) = box18909_11_gram99_run0 := by decide +kernel

private theorem box18909_11_gram99_run : box18909_11_gram93_right.bind (run row18909Orientation.signs 20 0x64936392619261727691729121303210729361937653925321536392321043959253215354915391) = box18909_11_gram99_run0 :=
  box18909_11_gram99_run0_eq

private def box18909_11_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram99_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram99_left : Option (Grid 12) := box18909_11_gram99_leftRows.map Grid.ofRows
private theorem box18909_11_gram99_left_eq : splitChild? row18909Orientation.signs box18909_11_gram99_run0 0 0 1 9 (40254727110801) false = box18909_11_gram99_left := by decide +kernel

private def box18909_11_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram99_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram99_right : Option (Grid 12) := box18909_11_gram99_rightRows.map Grid.ofRows
private theorem box18909_11_gram99_right_eq : splitChild? row18909Orientation.signs box18909_11_gram99_run0 0 0 1 9 (40254727110801) true = box18909_11_gram99_right := by decide +kernel

private def box18909_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram99_left.bind (run row18909Orientation.signs 31 0x4280829642969853865392536392925192318231865085408140213053103210609265324251905140518541923150315021213032102153659154915391))).map Grid.toRows)
private def box18909_11_gram100_run0 : Option (Grid 12) := box18909_11_gram100_run0Rows.map Grid.ofRows
private theorem box18909_11_gram100_run0_eq : (box18909_11_gram99_left.bind (run row18909Orientation.signs 31 0x4280829642969853865392536392925192318231865085408140213053103210609265324251905140518541923150315021213032102153659154915391)) = box18909_11_gram100_run0 := by decide +kernel

private theorem box18909_11_gram100_run : box18909_11_gram99_left.bind (run row18909Orientation.signs 31 0x4280829642969853865392536392925192318231865085408140213053103210609265324251905140518541923150315021213032102153659154915391) = box18909_11_gram100_run0 :=
  box18909_11_gram100_run0_eq

def box18909_11_gram100 : Tree 12 := .close 31 0x4280829642969853865392536392925192318231865085408140213053103210609265324251905140518541923150315021213032102153659154915391
private theorem box18909_11_gram100_checked : box18909_11_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram99_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram100_run (by decide +kernel)

private def box18909_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram99_right.bind (run row18909Orientation.signs 8 0x31202196619492536172769153913210))).map Grid.toRows)
private def box18909_11_gram101_run0 : Option (Grid 12) := box18909_11_gram101_run0Rows.map Grid.ofRows
private theorem box18909_11_gram101_run0_eq : (box18909_11_gram99_right.bind (run row18909Orientation.signs 8 0x31202196619492536172769153913210)) = box18909_11_gram101_run0 := by decide +kernel

private theorem box18909_11_gram101_run : box18909_11_gram99_right.bind (run row18909Orientation.signs 8 0x31202196619492536172769153913210) = box18909_11_gram101_run0 :=
  box18909_11_gram101_run0_eq

def box18909_11_gram101 : Tree 12 := .close 8 0x31202196619492536172769153913210
private theorem box18909_11_gram101_checked : box18909_11_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram99_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram101_run (by decide +kernel)

def box18909_11_gram99 : Tree 12 := .split 20 0x64936392619261727691729121303210729361937653925321536392321043959253215354915391 1 9 (40254727110801) box18909_11_gram100 box18909_11_gram101
private theorem box18909_11_gram99_checked : box18909_11_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram93_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram99_run box18909_11_gram99_left_eq box18909_11_gram99_right_eq box18909_11_gram100_checked box18909_11_gram101_checked

def box18909_11_gram93 : Tree 12 := .split 10 0x6390605250212130321063972153903121303210 5 9 (13938951992519) box18909_11_gram94 box18909_11_gram99
private theorem box18909_11_gram93_checked : box18909_11_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram93_run box18909_11_gram93_left_eq box18909_11_gram93_right_eq box18909_11_gram94_checked box18909_11_gram99_checked

private def box18909_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram92_right.bind (run row18909Orientation.signs 15 0x769321536392749163902130612032107193917321536092539192319031))).map Grid.toRows)
private def box18909_11_gram102_run0 : Option (Grid 12) := box18909_11_gram102_run0Rows.map Grid.ofRows
private theorem box18909_11_gram102_run0_eq : (box18909_11_gram92_right.bind (run row18909Orientation.signs 15 0x769321536392749163902130612032107193917321536092539192319031)) = box18909_11_gram102_run0 := by decide +kernel

private theorem box18909_11_gram102_run : box18909_11_gram92_right.bind (run row18909Orientation.signs 15 0x769321536392749163902130612032107193917321536092539192319031) = box18909_11_gram102_run0 :=
  box18909_11_gram102_run0_eq

private def box18909_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram102_run0 0 0 5 9 (13938951992519) false).map Grid.toRows)
private def box18909_11_gram102_left : Option (Grid 12) := box18909_11_gram102_leftRows.map Grid.ofRows
private theorem box18909_11_gram102_left_eq : splitChild? row18909Orientation.signs box18909_11_gram102_run0 0 0 5 9 (13938951992519) false = box18909_11_gram102_left := by decide +kernel

private def box18909_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram102_run0 0 0 5 9 (13938951992519) true).map Grid.toRows)
private def box18909_11_gram102_right : Option (Grid 12) := box18909_11_gram102_rightRows.map Grid.ofRows
private theorem box18909_11_gram102_right_eq : splitChild? row18909Orientation.signs box18909_11_gram102_run0 0 0 5 9 (13938951992519) true = box18909_11_gram102_right := by decide +kernel

private def box18909_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram102_left.bind (run row18909Orientation.signs 32 0x4231502121303210925321536172769153912130321042964395a1959375759372937193925372532153617276915391725361727691a9718541213032109375759372939253725321535491539121303210))).map Grid.toRows)
private def box18909_11_gram103_run0 : Option (Grid 12) := box18909_11_gram103_run0Rows.map Grid.ofRows
private theorem box18909_11_gram103_run0_eq : (box18909_11_gram102_left.bind (run row18909Orientation.signs 32 0x4231502121303210925321536172769153912130321042964395a1959375759372937193925372532153617276915391725361727691a9718541213032109375759372939253725321535491539121303210)) = box18909_11_gram103_run0 := by decide +kernel

private def box18909_11_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram103_run0.bind (run row18909Orientation.signs 9 0x423150212130321092532153617276915391))).map Grid.toRows)
private def box18909_11_gram103_run32 : Option (Grid 12) := box18909_11_gram103_run32Rows.map Grid.ofRows
private theorem box18909_11_gram103_run32_eq : (box18909_11_gram103_run0.bind (run row18909Orientation.signs 9 0x423150212130321092532153617276915391)) = box18909_11_gram103_run32 := by decide +kernel

private theorem box18909_11_gram103_run : box18909_11_gram102_left.bind (run row18909Orientation.signs 41 0x4231502121303210925321536172769153912130321042964395a1959375759372937193925372532153617276915391725361727691a9718541213032109375759372939253725321535491539121303210) = box18909_11_gram103_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x4231502121303210925321536172769153912130321042964395a1959375759372937193925372532153617276915391725361727691a9718541213032109375759372939253725321535491539121303210 box18909_11_gram103_run0_eq (box18909_11_gram103_run32_eq)

private def box18909_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram103_run32 0 0 1 9 (40365654105736) false).map Grid.toRows)
private def box18909_11_gram103_left : Option (Grid 12) := box18909_11_gram103_leftRows.map Grid.ofRows
private theorem box18909_11_gram103_left_eq : splitChild? row18909Orientation.signs box18909_11_gram103_run32 0 0 1 9 (40365654105736) false = box18909_11_gram103_left := by decide +kernel

private def box18909_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram103_run32 0 0 1 9 (40365654105736) true).map Grid.toRows)
private def box18909_11_gram103_right : Option (Grid 12) := box18909_11_gram103_rightRows.map Grid.ofRows
private theorem box18909_11_gram103_right_eq : splitChild? row18909Orientation.signs box18909_11_gram103_run32 0 0 1 9 (40365654105736) true = box18909_11_gram103_right := by decide +kernel

private def box18909_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram103_left.bind (run row18909Orientation.signs 32 0x71657193658361838573817387538653814363928762769165917291863192318231532143218650854081402130321082b6b2964296b9a5649563954395867593757593729371939253215361726032769165917291a97140519231503153215021874085402130321093756194759372937193709350939253215361727691749164915491639153917291409192319031))).map Grid.toRows)
private def box18909_11_gram104_run0 : Option (Grid 12) := box18909_11_gram104_run0Rows.map Grid.ofRows
private theorem box18909_11_gram104_run0_eq : (box18909_11_gram103_left.bind (run row18909Orientation.signs 32 0x71657193658361838573817387538653814363928762769165917291863192318231532143218650854081402130321082b6b2964296b9a5649563954395867593757593729371939253215361726032769165917291a97140519231503153215021874085402130321093756194759372937193709350939253215361727691749164915491639153917291409192319031)) = box18909_11_gram104_run0 := by decide +kernel

private def box18909_11_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram104_run0.bind (run row18909Orientation.signs 32 0x71657193658361838573817387538653814363928762769165917291863192318231532143218650854081402130321082b6b2964296b9a56495639543958675937575937293719392532153617260327691))).map Grid.toRows)
private def box18909_11_gram104_run32 : Option (Grid 12) := box18909_11_gram104_run32Rows.map Grid.ofRows
private theorem box18909_11_gram104_run32_eq : (box18909_11_gram104_run0.bind (run row18909Orientation.signs 32 0x71657193658361838573817387538653814363928762769165917291863192318231532143218650854081402130321082b6b2964296b9a56495639543958675937575937293719392532153617260327691)) = box18909_11_gram104_run32 := by decide +kernel

private def box18909_11_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram104_run32.bind (run row18909Orientation.signs 9 0x716571936583618385738173875386538143))).map Grid.toRows)
private def box18909_11_gram104_run64 : Option (Grid 12) := box18909_11_gram104_run64Rows.map Grid.ofRows
private theorem box18909_11_gram104_run64_eq : (box18909_11_gram104_run32.bind (run row18909Orientation.signs 9 0x716571936583618385738173875386538143)) = box18909_11_gram104_run64 := by decide +kernel

private theorem box18909_11_gram104_run : box18909_11_gram103_left.bind (run row18909Orientation.signs 73 0x71657193658361838573817387538653814363928762769165917291863192318231532143218650854081402130321082b6b2964296b9a5649563954395867593757593729371939253215361726032769165917291a97140519231503153215021874085402130321093756194759372937193709350939253215361727691749164915491639153917291409192319031) = box18909_11_gram104_run64 :=
  run_from_eq row18909Orientation.signs 32 41 0x71657193658361838573817387538653814363928762769165917291863192318231532143218650854081402130321082b6b2964296b9a5649563954395867593757593729371939253215361726032769165917291a97140519231503153215021874085402130321093756194759372937193709350939253215361727691749164915491639153917291409192319031 box18909_11_gram104_run0_eq (run_from_eq row18909Orientation.signs 32 9 0x71657193658361838573817387538653814363928762769165917291863192318231532143218650854081402130321082b6b2964296b9a56495639543958675937575937293719392532153617260327691 box18909_11_gram104_run32_eq (box18909_11_gram104_run64_eq))

def box18909_11_gram104 : Tree 12 := .close 73 0x71657193658361838573817387538653814363928762769165917291863192318231532143218650854081402130321082b6b2964296b9a5649563954395867593757593729371939253215361726032769165917291a97140519231503153215021874085402130321093756194759372937193709350939253215361727691749164915491639153917291409192319031
private theorem box18909_11_gram104_checked : box18909_11_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram103_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram104_run (by decide +kernel)

private def box18909_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram103_right.bind (run row18909Orientation.signs 5 0x31202196619464727491))).map Grid.toRows)
private def box18909_11_gram105_run0 : Option (Grid 12) := box18909_11_gram105_run0Rows.map Grid.ofRows
private theorem box18909_11_gram105_run0_eq : (box18909_11_gram103_right.bind (run row18909Orientation.signs 5 0x31202196619464727491)) = box18909_11_gram105_run0 := by decide +kernel

private theorem box18909_11_gram105_run : box18909_11_gram103_right.bind (run row18909Orientation.signs 5 0x31202196619464727491) = box18909_11_gram105_run0 :=
  box18909_11_gram105_run0_eq

def box18909_11_gram105 : Tree 12 := .close 5 0x31202196619464727491
private theorem box18909_11_gram105_checked : box18909_11_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram103_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram105_run (by decide +kernel)

def box18909_11_gram103 : Tree 12 := .split 41 0x4231502121303210925321536172769153912130321042964395a1959375759372937193925372532153617276915391725361727691a9718541213032109375759372939253725321535491539121303210 1 9 (40365654105736) box18909_11_gram104 box18909_11_gram105
private theorem box18909_11_gram103_checked : box18909_11_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram102_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram103_run box18909_11_gram103_left_eq box18909_11_gram103_right_eq box18909_11_gram104_checked box18909_11_gram105_checked

private def box18909_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram102_right.bind (run row18909Orientation.signs 32 0x2196619492536472617291327691749172919231532121303210219661949253647261729132769172919231423121305310321042967293925321536172769172919231503150212130321043957293925321535491539121303210))).map Grid.toRows)
private def box18909_11_gram106_run0 : Option (Grid 12) := box18909_11_gram106_run0Rows.map Grid.ofRows
private theorem box18909_11_gram106_run0_eq : (box18909_11_gram102_right.bind (run row18909Orientation.signs 32 0x2196619492536472617291327691749172919231532121303210219661949253647261729132769172919231423121305310321042967293925321536172769172919231503150212130321043957293925321535491539121303210)) = box18909_11_gram106_run0 := by decide +kernel

private def box18909_11_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram106_run0.bind (run row18909Orientation.signs 14 0x21966194925364726172913276917491729192315321213032102196))).map Grid.toRows)
private def box18909_11_gram106_run32 : Option (Grid 12) := box18909_11_gram106_run32Rows.map Grid.ofRows
private theorem box18909_11_gram106_run32_eq : (box18909_11_gram106_run0.bind (run row18909Orientation.signs 14 0x21966194925364726172913276917491729192315321213032102196)) = box18909_11_gram106_run32 := by decide +kernel

private theorem box18909_11_gram106_run : box18909_11_gram102_right.bind (run row18909Orientation.signs 46 0x2196619492536472617291327691749172919231532121303210219661949253647261729132769172919231423121305310321042967293925321536172769172919231503150212130321043957293925321535491539121303210) = box18909_11_gram106_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x2196619492536472617291327691749172919231532121303210219661949253647261729132769172919231423121305310321042967293925321536172769172919231503150212130321043957293925321535491539121303210 box18909_11_gram106_run0_eq (box18909_11_gram106_run32_eq)

def box18909_11_gram106 : Tree 12 := .close 46 0x2196619492536472617291327691749172919231532121303210219661949253647261729132769172919231423121305310321042967293925321536172769172919231503150212130321043957293925321535491539121303210
private theorem box18909_11_gram106_checked : box18909_11_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram102_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram106_run (by decide +kernel)

def box18909_11_gram102 : Tree 12 := .split 15 0x769321536392749163902130612032107193917321536092539192319031 5 9 (13938951992519) box18909_11_gram103 box18909_11_gram106
private theorem box18909_11_gram102_checked : box18909_11_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram92_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram102_run box18909_11_gram102_left_eq box18909_11_gram102_right_eq box18909_11_gram103_checked box18909_11_gram106_checked

def box18909_11_gram92 : Tree 12 := .split 9 0x215321303210215321303210619421535391 3 9 (-44410488596969) box18909_11_gram93 box18909_11_gram102
private theorem box18909_11_gram92_checked : box18909_11_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram91_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram92_run box18909_11_gram92_left_eq box18909_11_gram92_right_eq box18909_11_gram93_checked box18909_11_gram102_checked

private def box18909_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram91_right.bind (run row18909Orientation.signs 5 0x43959253215354915391))).map Grid.toRows)
private def box18909_11_gram107_run0 : Option (Grid 12) := box18909_11_gram107_run0Rows.map Grid.ofRows
private theorem box18909_11_gram107_run0_eq : (box18909_11_gram91_right.bind (run row18909Orientation.signs 5 0x43959253215354915391)) = box18909_11_gram107_run0 := by decide +kernel

private theorem box18909_11_gram107_run : box18909_11_gram91_right.bind (run row18909Orientation.signs 5 0x43959253215354915391) = box18909_11_gram107_run0 :=
  box18909_11_gram107_run0_eq

private def box18909_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram107_run0 0 0 3 9 (-44410488596969) false).map Grid.toRows)
private def box18909_11_gram107_left : Option (Grid 12) := box18909_11_gram107_leftRows.map Grid.ofRows
private theorem box18909_11_gram107_left_eq : splitChild? row18909Orientation.signs box18909_11_gram107_run0 0 0 3 9 (-44410488596969) false = box18909_11_gram107_left := by decide +kernel

private def box18909_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram107_run0 0 0 3 9 (-44410488596969) true).map Grid.toRows)
private def box18909_11_gram107_right : Option (Grid 12) := box18909_11_gram107_rightRows.map Grid.ofRows
private theorem box18909_11_gram107_right_eq : splitChild? row18909Orientation.signs box18909_11_gram107_run0 0 0 3 9 (-44410488596969) true = box18909_11_gram107_right := by decide +kernel

private def box18909_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram107_left.bind (run row18909Orientation.signs 23 0x61946193925321536392213032106593649392532153639263902130321092532153609253914391903121303210))).map Grid.toRows)
private def box18909_11_gram108_run0 : Option (Grid 12) := box18909_11_gram108_run0Rows.map Grid.ofRows
private theorem box18909_11_gram108_run0_eq : (box18909_11_gram107_left.bind (run row18909Orientation.signs 23 0x61946193925321536392213032106593649392532153639263902130321092532153609253914391903121303210)) = box18909_11_gram108_run0 := by decide +kernel

private theorem box18909_11_gram108_run : box18909_11_gram107_left.bind (run row18909Orientation.signs 23 0x61946193925321536392213032106593649392532153639263902130321092532153609253914391903121303210) = box18909_11_gram108_run0 :=
  box18909_11_gram108_run0_eq

private def box18909_11_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram108_run0 0 0 5 9 (13938951992519) false).map Grid.toRows)
private def box18909_11_gram108_left : Option (Grid 12) := box18909_11_gram108_leftRows.map Grid.ofRows
private theorem box18909_11_gram108_left_eq : splitChild? row18909Orientation.signs box18909_11_gram108_run0 0 0 5 9 (13938951992519) false = box18909_11_gram108_left := by decide +kernel

private def box18909_11_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram108_run0 0 0 5 9 (13938951992519) true).map Grid.toRows)
private def box18909_11_gram108_right : Option (Grid 12) := box18909_11_gram108_rightRows.map Grid.ofRows
private theorem box18909_11_gram108_right_eq : splitChild? row18909Orientation.signs box18909_11_gram108_run0 0 0 5 9 (13938951992519) true = box18909_11_gram108_right := by decide +kernel

private def box18909_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram108_left.bind (run row18909Orientation.signs 24 0x615353626352653265916391321021966194649361936352659121303210619465936493619321536392639153913210))).map Grid.toRows)
private def box18909_11_gram109_run0 : Option (Grid 12) := box18909_11_gram109_run0Rows.map Grid.ofRows
private theorem box18909_11_gram109_run0_eq : (box18909_11_gram108_left.bind (run row18909Orientation.signs 24 0x615353626352653265916391321021966194649361936352659121303210619465936493619321536392639153913210)) = box18909_11_gram109_run0 := by decide +kernel

private theorem box18909_11_gram109_run : box18909_11_gram108_left.bind (run row18909Orientation.signs 24 0x615353626352653265916391321021966194649361936352659121303210619465936493619321536392639153913210) = box18909_11_gram109_run0 :=
  box18909_11_gram109_run0_eq

def box18909_11_gram109 : Tree 12 := .close 24 0x615353626352653265916391321021966194649361936352659121303210619465936493619321536392639153913210
private theorem box18909_11_gram109_checked : box18909_11_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram108_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram109_run (by decide +kernel)

private def box18909_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram108_right.bind (run row18909Orientation.signs 22 0x3120219661959165659461949263645363526152653265916391321061946593649321536352659121303210))).map Grid.toRows)
private def box18909_11_gram110_run0 : Option (Grid 12) := box18909_11_gram110_run0Rows.map Grid.ofRows
private theorem box18909_11_gram110_run0_eq : (box18909_11_gram108_right.bind (run row18909Orientation.signs 22 0x3120219661959165659461949263645363526152653265916391321061946593649321536352659121303210)) = box18909_11_gram110_run0 := by decide +kernel

private theorem box18909_11_gram110_run : box18909_11_gram108_right.bind (run row18909Orientation.signs 22 0x3120219661959165659461949263645363526152653265916391321061946593649321536352659121303210) = box18909_11_gram110_run0 :=
  box18909_11_gram110_run0_eq

def box18909_11_gram110 : Tree 12 := .close 22 0x3120219661959165659461949263645363526152653265916391321061946593649321536352659121303210
private theorem box18909_11_gram110_checked : box18909_11_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram108_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram110_run (by decide +kernel)

def box18909_11_gram108 : Tree 12 := .split 23 0x61946193925321536392213032106593649392532153639263902130321092532153609253914391903121303210 5 9 (13938951992519) box18909_11_gram109 box18909_11_gram110
private theorem box18909_11_gram108_checked : box18909_11_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram107_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram108_run box18909_11_gram108_left_eq box18909_11_gram108_right_eq box18909_11_gram109_checked box18909_11_gram110_checked

private def box18909_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram107_right.bind (run row18909Orientation.signs 10 0x6493639254716390719392536092439190313210))).map Grid.toRows)
private def box18909_11_gram111_run0 : Option (Grid 12) := box18909_11_gram111_run0Rows.map Grid.ofRows
private theorem box18909_11_gram111_run0_eq : (box18909_11_gram107_right.bind (run row18909Orientation.signs 10 0x6493639254716390719392536092439190313210)) = box18909_11_gram111_run0 := by decide +kernel

private theorem box18909_11_gram111_run : box18909_11_gram107_right.bind (run row18909Orientation.signs 10 0x6493639254716390719392536092439190313210) = box18909_11_gram111_run0 :=
  box18909_11_gram111_run0_eq

private def box18909_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram111_run0 0 0 5 9 (13938951992519) false).map Grid.toRows)
private def box18909_11_gram111_left : Option (Grid 12) := box18909_11_gram111_leftRows.map Grid.ofRows
private theorem box18909_11_gram111_left_eq : splitChild? row18909Orientation.signs box18909_11_gram111_run0 0 0 5 9 (13938951992519) false = box18909_11_gram111_left := by decide +kernel

private def box18909_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram111_run0 0 0 5 9 (13938951992519) true).map Grid.toRows)
private def box18909_11_gram111_right : Option (Grid 12) := box18909_11_gram111_rightRows.map Grid.ofRows
private theorem box18909_11_gram111_right_eq : splitChild? row18909Orientation.signs box18909_11_gram111_run0 0 0 5 9 (13938951992519) true = box18909_11_gram111_right := by decide +kernel

private def box18909_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram111_left.bind (run row18909Orientation.signs 23 0x31606130631061946493619363526052639165946194659364936352503132109375659475936593215354915391))).map Grid.toRows)
private def box18909_11_gram112_run0 : Option (Grid 12) := box18909_11_gram112_run0Rows.map Grid.ofRows
private theorem box18909_11_gram112_run0_eq : (box18909_11_gram111_left.bind (run row18909Orientation.signs 23 0x31606130631061946493619363526052639165946194659364936352503132109375659475936593215354915391)) = box18909_11_gram112_run0 := by decide +kernel

private theorem box18909_11_gram112_run : box18909_11_gram111_left.bind (run row18909Orientation.signs 23 0x31606130631061946493619363526052639165946194659364936352503132109375659475936593215354915391) = box18909_11_gram112_run0 :=
  box18909_11_gram112_run0_eq

def box18909_11_gram112 : Tree 12 := .close 23 0x31606130631061946493619363526052639165946194659364936352503132109375659475936593215354915391
private theorem box18909_11_gram112_checked : box18909_11_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram111_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram112_run (by decide +kernel)

private def box18909_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram111_right.bind (run row18909Orientation.signs 22 0x3120219661959263653263913210219661946593649361936352659464936352659465936493639292535491))).map Grid.toRows)
private def box18909_11_gram113_run0 : Option (Grid 12) := box18909_11_gram113_run0Rows.map Grid.ofRows
private theorem box18909_11_gram113_run0_eq : (box18909_11_gram111_right.bind (run row18909Orientation.signs 22 0x3120219661959263653263913210219661946593649361936352659464936352659465936493639292535491)) = box18909_11_gram113_run0 := by decide +kernel

private theorem box18909_11_gram113_run : box18909_11_gram111_right.bind (run row18909Orientation.signs 22 0x3120219661959263653263913210219661946593649361936352659464936352659465936493639292535491) = box18909_11_gram113_run0 :=
  box18909_11_gram113_run0_eq

def box18909_11_gram113 : Tree 12 := .close 22 0x3120219661959263653263913210219661946593649361936352659464936352659465936493639292535491
private theorem box18909_11_gram113_checked : box18909_11_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram111_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram113_run (by decide +kernel)

def box18909_11_gram111 : Tree 12 := .split 10 0x6493639254716390719392536092439190313210 5 9 (13938951992519) box18909_11_gram112 box18909_11_gram113
private theorem box18909_11_gram111_checked : box18909_11_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram107_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram111_run box18909_11_gram111_left_eq box18909_11_gram111_right_eq box18909_11_gram112_checked box18909_11_gram113_checked

def box18909_11_gram107 : Tree 12 := .split 5 0x43959253215354915391 3 9 (-44410488596969) box18909_11_gram108 box18909_11_gram111
private theorem box18909_11_gram107_checked : box18909_11_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram91_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram107_run box18909_11_gram107_left_eq box18909_11_gram107_right_eq box18909_11_gram108_checked box18909_11_gram111_checked

def box18909_11_gram91 : Tree 12 := .split 0 0x0 1 9 (55013483816505) box18909_11_gram92 box18909_11_gram107
private theorem box18909_11_gram91_checked : box18909_11_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram90_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram91_run box18909_11_gram91_left_eq box18909_11_gram91_right_eq box18909_11_gram92_checked box18909_11_gram107_checked

private theorem box18909_11_gram114_run : box18909_11_gram90_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram90_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram90_right

private def box18909_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram90_right 0 0 1 9 (55013483816505) false).map Grid.toRows)
private def box18909_11_gram114_left : Option (Grid 12) := box18909_11_gram114_leftRows.map Grid.ofRows
private theorem box18909_11_gram114_left_eq : splitChild? row18909Orientation.signs box18909_11_gram90_right 0 0 1 9 (55013483816505) false = box18909_11_gram114_left := by decide +kernel

private def box18909_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram90_right 0 0 1 9 (55013483816505) true).map Grid.toRows)
private def box18909_11_gram114_right : Option (Grid 12) := box18909_11_gram114_rightRows.map Grid.ofRows
private theorem box18909_11_gram114_right_eq : splitChild? row18909Orientation.signs box18909_11_gram90_right 0 0 1 9 (55013483816505) true = box18909_11_gram114_right := by decide +kernel

private def box18909_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram114_left.bind (run row18909Orientation.signs 18 0x213092532153321061937653215363929251923163902130321061942153539190519031))).map Grid.toRows)
private def box18909_11_gram115_run0 : Option (Grid 12) := box18909_11_gram115_run0Rows.map Grid.ofRows
private theorem box18909_11_gram115_run0_eq : (box18909_11_gram114_left.bind (run row18909Orientation.signs 18 0x213092532153321061937653215363929251923163902130321061942153539190519031)) = box18909_11_gram115_run0 := by decide +kernel

private theorem box18909_11_gram115_run : box18909_11_gram114_left.bind (run row18909Orientation.signs 18 0x213092532153321061937653215363929251923163902130321061942153539190519031) = box18909_11_gram115_run0 :=
  box18909_11_gram115_run0_eq

private def box18909_11_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram115_run0 0 0 3 9 (-44410488596969) false).map Grid.toRows)
private def box18909_11_gram115_left : Option (Grid 12) := box18909_11_gram115_leftRows.map Grid.ofRows
private theorem box18909_11_gram115_left_eq : splitChild? row18909Orientation.signs box18909_11_gram115_run0 0 0 3 9 (-44410488596969) false = box18909_11_gram115_left := by decide +kernel

private def box18909_11_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram115_run0 0 0 3 9 (-44410488596969) true).map Grid.toRows)
private def box18909_11_gram115_right : Option (Grid 12) := box18909_11_gram115_rightRows.map Grid.ofRows
private theorem box18909_11_gram115_right_eq : splitChild? row18909Orientation.signs box18909_11_gram115_run0 0 0 3 9 (-44410488596969) true = box18909_11_gram115_right := by decide +kernel

private def box18909_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram115_left.bind (run row18909Orientation.signs 18 0x219392536172769121303210729321939253617276919231213061727691321072937291))).map Grid.toRows)
private def box18909_11_gram116_run0 : Option (Grid 12) := box18909_11_gram116_run0Rows.map Grid.ofRows
private theorem box18909_11_gram116_run0_eq : (box18909_11_gram115_left.bind (run row18909Orientation.signs 18 0x219392536172769121303210729321939253617276919231213061727691321072937291)) = box18909_11_gram116_run0 := by decide +kernel

private theorem box18909_11_gram116_run : box18909_11_gram115_left.bind (run row18909Orientation.signs 18 0x219392536172769121303210729321939253617276919231213061727691321072937291) = box18909_11_gram116_run0 :=
  box18909_11_gram116_run0_eq

private def box18909_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram116_run0 0 0 5 9 (49211745691177) false).map Grid.toRows)
private def box18909_11_gram116_left : Option (Grid 12) := box18909_11_gram116_leftRows.map Grid.ofRows
private theorem box18909_11_gram116_left_eq : splitChild? row18909Orientation.signs box18909_11_gram116_run0 0 0 5 9 (49211745691177) false = box18909_11_gram116_left := by decide +kernel

private def box18909_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram116_run0 0 0 5 9 (49211745691177) true).map Grid.toRows)
private def box18909_11_gram116_right : Option (Grid 12) := box18909_11_gram116_rightRows.map Grid.ofRows
private theorem box18909_11_gram116_right_eq : splitChild? row18909Orientation.signs box18909_11_gram116_run0 0 0 5 9 (49211745691177) true = box18909_11_gram116_right := by decide +kernel

private def box18909_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram116_left.bind (run row18909Orientation.signs 5 0x64912130321021535391))).map Grid.toRows)
private def box18909_11_gram117_run0 : Option (Grid 12) := box18909_11_gram117_run0Rows.map Grid.ofRows
private theorem box18909_11_gram117_run0_eq : (box18909_11_gram116_left.bind (run row18909Orientation.signs 5 0x64912130321021535391)) = box18909_11_gram117_run0 := by decide +kernel

private theorem box18909_11_gram117_run : box18909_11_gram116_left.bind (run row18909Orientation.signs 5 0x64912130321021535391) = box18909_11_gram117_run0 :=
  box18909_11_gram117_run0_eq

private def box18909_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram117_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram117_left : Option (Grid 12) := box18909_11_gram117_leftRows.map Grid.ofRows
private theorem box18909_11_gram117_left_eq : splitChild? row18909Orientation.signs box18909_11_gram117_run0 0 0 1 9 (40254727110801) false = box18909_11_gram117_left := by decide +kernel

private def box18909_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram117_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram117_right : Option (Grid 12) := box18909_11_gram117_rightRows.map Grid.ofRows
private theorem box18909_11_gram117_right_eq : splitChild? row18909Orientation.signs box18909_11_gram117_run0 0 0 1 9 (40254727110801) true = box18909_11_gram117_right := by decide +kernel

private def box18909_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram117_left.bind (run row18909Orientation.signs 8 0x21966194619291326491329192519231))).map Grid.toRows)
private def box18909_11_gram118_run0 : Option (Grid 12) := box18909_11_gram118_run0Rows.map Grid.ofRows
private theorem box18909_11_gram118_run0_eq : (box18909_11_gram117_left.bind (run row18909Orientation.signs 8 0x21966194619291326491329192519231)) = box18909_11_gram118_run0 := by decide +kernel

private theorem box18909_11_gram118_run : box18909_11_gram117_left.bind (run row18909Orientation.signs 8 0x21966194619291326491329192519231) = box18909_11_gram118_run0 :=
  box18909_11_gram118_run0_eq

def box18909_11_gram118 : Tree 12 := .close 8 0x21966194619291326491329192519231
private theorem box18909_11_gram118_checked : box18909_11_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram117_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram118_run (by decide +kernel)

private def box18909_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram117_right.bind (run row18909Orientation.signs 2 0x21966194))).map Grid.toRows)
private def box18909_11_gram119_run0 : Option (Grid 12) := box18909_11_gram119_run0Rows.map Grid.ofRows
private theorem box18909_11_gram119_run0_eq : (box18909_11_gram117_right.bind (run row18909Orientation.signs 2 0x21966194)) = box18909_11_gram119_run0 := by decide +kernel

private theorem box18909_11_gram119_run : box18909_11_gram117_right.bind (run row18909Orientation.signs 2 0x21966194) = box18909_11_gram119_run0 :=
  box18909_11_gram119_run0_eq

def box18909_11_gram119 : Tree 12 := .close 2 0x21966194
private theorem box18909_11_gram119_checked : box18909_11_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram117_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram119_run (by decide +kernel)

def box18909_11_gram117 : Tree 12 := .split 5 0x64912130321021535391 1 9 (40254727110801) box18909_11_gram118 box18909_11_gram119
private theorem box18909_11_gram117_checked : box18909_11_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram116_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram117_run box18909_11_gram117_left_eq box18909_11_gram117_right_eq box18909_11_gram118_checked box18909_11_gram119_checked

private def box18909_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram116_right.bind (run row18909Orientation.signs 9 0x312021966194913264919251923121303210))).map Grid.toRows)
private def box18909_11_gram120_run0 : Option (Grid 12) := box18909_11_gram120_run0Rows.map Grid.ofRows
private theorem box18909_11_gram120_run0_eq : (box18909_11_gram116_right.bind (run row18909Orientation.signs 9 0x312021966194913264919251923121303210)) = box18909_11_gram120_run0 := by decide +kernel

private theorem box18909_11_gram120_run : box18909_11_gram116_right.bind (run row18909Orientation.signs 9 0x312021966194913264919251923121303210) = box18909_11_gram120_run0 :=
  box18909_11_gram120_run0_eq

def box18909_11_gram120 : Tree 12 := .close 9 0x312021966194913264919251923121303210
private theorem box18909_11_gram120_checked : box18909_11_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram116_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram120_run (by decide +kernel)

def box18909_11_gram116 : Tree 12 := .split 18 0x219392536172769121303210729321939253617276919231213061727691321072937291 5 9 (49211745691177) box18909_11_gram117 box18909_11_gram120
private theorem box18909_11_gram116_checked : box18909_11_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram115_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram116_run box18909_11_gram116_left_eq box18909_11_gram116_right_eq box18909_11_gram117_checked box18909_11_gram120_checked

private def box18909_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram115_right.bind (run row18909Orientation.signs 15 0x312021966194649392536392619261729132769153917291923121303210))).map Grid.toRows)
private def box18909_11_gram121_run0 : Option (Grid 12) := box18909_11_gram121_run0Rows.map Grid.ofRows
private theorem box18909_11_gram121_run0_eq : (box18909_11_gram115_right.bind (run row18909Orientation.signs 15 0x312021966194649392536392619261729132769153917291923121303210)) = box18909_11_gram121_run0 := by decide +kernel

private theorem box18909_11_gram121_run : box18909_11_gram115_right.bind (run row18909Orientation.signs 15 0x312021966194649392536392619261729132769153917291923121303210) = box18909_11_gram121_run0 :=
  box18909_11_gram121_run0_eq

def box18909_11_gram121 : Tree 12 := .close 15 0x312021966194649392536392619261729132769153917291923121303210
private theorem box18909_11_gram121_checked : box18909_11_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram115_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram121_run (by decide +kernel)

def box18909_11_gram115 : Tree 12 := .split 18 0x213092532153321061937653215363929251923163902130321061942153539190519031 3 9 (-44410488596969) box18909_11_gram116 box18909_11_gram121
private theorem box18909_11_gram115_checked : box18909_11_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram114_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram115_run box18909_11_gram115_left_eq box18909_11_gram115_right_eq box18909_11_gram116_checked box18909_11_gram121_checked

private def box18909_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram114_right.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_11_gram122_run0 : Option (Grid 12) := box18909_11_gram122_run0Rows.map Grid.ofRows
private theorem box18909_11_gram122_run0_eq : (box18909_11_gram114_right.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_11_gram122_run0 := by decide +kernel

private theorem box18909_11_gram122_run : box18909_11_gram114_right.bind (run row18909Orientation.signs 2 0x43955491) = box18909_11_gram122_run0 :=
  box18909_11_gram122_run0_eq

private def box18909_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram122_run0 0 0 3 9 (-44410488596969) false).map Grid.toRows)
private def box18909_11_gram122_left : Option (Grid 12) := box18909_11_gram122_leftRows.map Grid.ofRows
private theorem box18909_11_gram122_left_eq : splitChild? row18909Orientation.signs box18909_11_gram122_run0 0 0 3 9 (-44410488596969) false = box18909_11_gram122_left := by decide +kernel

private def box18909_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram122_run0 0 0 3 9 (-44410488596969) true).map Grid.toRows)
private def box18909_11_gram122_right : Option (Grid 12) := box18909_11_gram122_rightRows.map Grid.ofRows
private theorem box18909_11_gram122_right_eq : splitChild? row18909Orientation.signs box18909_11_gram122_run0 0 0 3 9 (-44410488596969) true = box18909_11_gram122_right := by decide +kernel

private def box18909_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram122_left.bind (run row18909Orientation.signs 1 0x4391))).map Grid.toRows)
private def box18909_11_gram123_run0 : Option (Grid 12) := box18909_11_gram123_run0Rows.map Grid.ofRows
private theorem box18909_11_gram123_run0_eq : (box18909_11_gram122_left.bind (run row18909Orientation.signs 1 0x4391)) = box18909_11_gram123_run0 := by decide +kernel

private theorem box18909_11_gram123_run : box18909_11_gram122_left.bind (run row18909Orientation.signs 1 0x4391) = box18909_11_gram123_run0 :=
  box18909_11_gram123_run0_eq

private def box18909_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram123_run0 0 0 5 9 (49211745691177) false).map Grid.toRows)
private def box18909_11_gram123_left : Option (Grid 12) := box18909_11_gram123_leftRows.map Grid.ofRows
private theorem box18909_11_gram123_left_eq : splitChild? row18909Orientation.signs box18909_11_gram123_run0 0 0 5 9 (49211745691177) false = box18909_11_gram123_left := by decide +kernel

private def box18909_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram123_run0 0 0 5 9 (49211745691177) true).map Grid.toRows)
private def box18909_11_gram123_right : Option (Grid 12) := box18909_11_gram123_rightRows.map Grid.ofRows
private theorem box18909_11_gram123_right_eq : splitChild? row18909Orientation.signs box18909_11_gram123_run0 0 0 5 9 (49211745691177) true = box18909_11_gram123_right := by decide +kernel

private def box18909_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram123_left.bind (run row18909Orientation.signs 8 0x61946593649363926390609290519253))).map Grid.toRows)
private def box18909_11_gram124_run0 : Option (Grid 12) := box18909_11_gram124_run0Rows.map Grid.ofRows
private theorem box18909_11_gram124_run0_eq : (box18909_11_gram123_left.bind (run row18909Orientation.signs 8 0x61946593649363926390609290519253)) = box18909_11_gram124_run0 := by decide +kernel

private theorem box18909_11_gram124_run : box18909_11_gram123_left.bind (run row18909Orientation.signs 8 0x61946593649363926390609290519253) = box18909_11_gram124_run0 :=
  box18909_11_gram124_run0_eq

private def box18909_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram124_run0 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram124_left : Option (Grid 12) := box18909_11_gram124_leftRows.map Grid.ofRows
private theorem box18909_11_gram124_left_eq : splitChild? row18909Orientation.signs box18909_11_gram124_run0 0 0 1 9 (69772240522209) false = box18909_11_gram124_left := by decide +kernel

private def box18909_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram124_run0 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram124_right : Option (Grid 12) := box18909_11_gram124_rightRows.map Grid.ofRows
private theorem box18909_11_gram124_right_eq : splitChild? row18909Orientation.signs box18909_11_gram124_run0 0 0 1 9 (69772240522209) true = box18909_11_gram124_right := by decide +kernel

private def box18909_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram124_left.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391))).map Grid.toRows)
private def box18909_11_gram125_run0 : Option (Grid 12) := box18909_11_gram125_run0Rows.map Grid.ofRows
private theorem box18909_11_gram125_run0_eq : (box18909_11_gram124_left.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391)) = box18909_11_gram125_run0 := by decide +kernel

private theorem box18909_11_gram125_run : box18909_11_gram124_left.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391) = box18909_11_gram125_run0 :=
  box18909_11_gram125_run0_eq

def box18909_11_gram125 : Tree 12 := .close 11 0x31202196619565946194645361526532549163915391
private theorem box18909_11_gram125_checked : box18909_11_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram125_run (by decide +kernel)

private def box18909_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram124_right.bind (run row18909Orientation.signs 9 0x916565946194645361526532549163915391))).map Grid.toRows)
private def box18909_11_gram126_run0 : Option (Grid 12) := box18909_11_gram126_run0Rows.map Grid.ofRows
private theorem box18909_11_gram126_run0_eq : (box18909_11_gram124_right.bind (run row18909Orientation.signs 9 0x916565946194645361526532549163915391)) = box18909_11_gram126_run0 := by decide +kernel

private theorem box18909_11_gram126_run : box18909_11_gram124_right.bind (run row18909Orientation.signs 9 0x916565946194645361526532549163915391) = box18909_11_gram126_run0 :=
  box18909_11_gram126_run0_eq

def box18909_11_gram126 : Tree 12 := .close 9 0x916565946194645361526532549163915391
private theorem box18909_11_gram126_checked : box18909_11_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram124_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram126_run (by decide +kernel)

def box18909_11_gram124 : Tree 12 := .split 8 0x61946593649363926390609290519253 1 9 (69772240522209) box18909_11_gram125 box18909_11_gram126
private theorem box18909_11_gram124_checked : box18909_11_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram123_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram124_run box18909_11_gram124_left_eq box18909_11_gram124_right_eq box18909_11_gram125_checked box18909_11_gram126_checked

private def box18909_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram123_right.bind (run row18909Orientation.signs 8 0x61946593649363926390609292539051))).map Grid.toRows)
private def box18909_11_gram127_run0 : Option (Grid 12) := box18909_11_gram127_run0Rows.map Grid.ofRows
private theorem box18909_11_gram127_run0_eq : (box18909_11_gram123_right.bind (run row18909Orientation.signs 8 0x61946593649363926390609292539051)) = box18909_11_gram127_run0 := by decide +kernel

private theorem box18909_11_gram127_run : box18909_11_gram123_right.bind (run row18909Orientation.signs 8 0x61946593649363926390609292539051) = box18909_11_gram127_run0 :=
  box18909_11_gram127_run0_eq

private def box18909_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram127_run0 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram127_left : Option (Grid 12) := box18909_11_gram127_leftRows.map Grid.ofRows
private theorem box18909_11_gram127_left_eq : splitChild? row18909Orientation.signs box18909_11_gram127_run0 0 0 1 9 (69772240522209) false = box18909_11_gram127_left := by decide +kernel

private def box18909_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram127_run0 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram127_right : Option (Grid 12) := box18909_11_gram127_rightRows.map Grid.ofRows
private theorem box18909_11_gram127_right_eq : splitChild? row18909Orientation.signs box18909_11_gram127_run0 0 0 1 9 (69772240522209) true = box18909_11_gram127_right := by decide +kernel

private def box18909_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram127_left.bind (run row18909Orientation.signs 16 0x9162615265326591639121303210219661946493925361526532639153914391))).map Grid.toRows)
private def box18909_11_gram128_run0 : Option (Grid 12) := box18909_11_gram128_run0Rows.map Grid.ofRows
private theorem box18909_11_gram128_run0_eq : (box18909_11_gram127_left.bind (run row18909Orientation.signs 16 0x9162615265326591639121303210219661946493925361526532639153914391)) = box18909_11_gram128_run0 := by decide +kernel

private theorem box18909_11_gram128_run : box18909_11_gram127_left.bind (run row18909Orientation.signs 16 0x9162615265326591639121303210219661946493925361526532639153914391) = box18909_11_gram128_run0 :=
  box18909_11_gram128_run0_eq

def box18909_11_gram128 : Tree 12 := .close 16 0x9162615265326591639121303210219661946493925361526532639153914391
private theorem box18909_11_gram128_checked : box18909_11_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram127_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram128_run (by decide +kernel)

private def box18909_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram127_right.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391))).map Grid.toRows)
private def box18909_11_gram129_run0 : Option (Grid 12) := box18909_11_gram129_run0Rows.map Grid.ofRows
private theorem box18909_11_gram129_run0_eq : (box18909_11_gram127_right.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391)) = box18909_11_gram129_run0 := by decide +kernel

private theorem box18909_11_gram129_run : box18909_11_gram127_right.bind (run row18909Orientation.signs 11 0x31202196619565946194645361526532549163915391) = box18909_11_gram129_run0 :=
  box18909_11_gram129_run0_eq

def box18909_11_gram129 : Tree 12 := .close 11 0x31202196619565946194645361526532549163915391
private theorem box18909_11_gram129_checked : box18909_11_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram127_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram129_run (by decide +kernel)

def box18909_11_gram127 : Tree 12 := .split 8 0x61946593649363926390609292539051 1 9 (69772240522209) box18909_11_gram128 box18909_11_gram129
private theorem box18909_11_gram127_checked : box18909_11_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram123_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram127_run box18909_11_gram127_left_eq box18909_11_gram127_right_eq box18909_11_gram128_checked box18909_11_gram129_checked

def box18909_11_gram123 : Tree 12 := .split 1 0x4391 5 9 (49211745691177) box18909_11_gram124 box18909_11_gram127
private theorem box18909_11_gram123_checked : box18909_11_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram122_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram123_run box18909_11_gram123_left_eq box18909_11_gram123_right_eq box18909_11_gram124_checked box18909_11_gram127_checked

private def box18909_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram122_right.bind (run row18909Orientation.signs 4 0x2153539143919031))).map Grid.toRows)
private def box18909_11_gram130_run0 : Option (Grid 12) := box18909_11_gram130_run0Rows.map Grid.ofRows
private theorem box18909_11_gram130_run0_eq : (box18909_11_gram122_right.bind (run row18909Orientation.signs 4 0x2153539143919031)) = box18909_11_gram130_run0 := by decide +kernel

private theorem box18909_11_gram130_run : box18909_11_gram122_right.bind (run row18909Orientation.signs 4 0x2153539143919031) = box18909_11_gram130_run0 :=
  box18909_11_gram130_run0_eq

private def box18909_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram130_run0 0 0 5 9 (49211745691177) false).map Grid.toRows)
private def box18909_11_gram130_left : Option (Grid 12) := box18909_11_gram130_leftRows.map Grid.ofRows
private theorem box18909_11_gram130_left_eq : splitChild? row18909Orientation.signs box18909_11_gram130_run0 0 0 5 9 (49211745691177) false = box18909_11_gram130_left := by decide +kernel

private def box18909_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram130_run0 0 0 5 9 (49211745691177) true).map Grid.toRows)
private def box18909_11_gram130_right : Option (Grid 12) := box18909_11_gram130_rightRows.map Grid.ofRows
private theorem box18909_11_gram130_right_eq : splitChild? row18909Orientation.signs box18909_11_gram130_run0 0 0 5 9 (49211745691177) true = box18909_11_gram130_right := by decide +kernel

private def box18909_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram130_left.bind (run row18909Orientation.signs 8 0x61946593649361936392639092533210))).map Grid.toRows)
private def box18909_11_gram131_run0 : Option (Grid 12) := box18909_11_gram131_run0Rows.map Grid.ofRows
private theorem box18909_11_gram131_run0_eq : (box18909_11_gram130_left.bind (run row18909Orientation.signs 8 0x61946593649361936392639092533210)) = box18909_11_gram131_run0 := by decide +kernel

private theorem box18909_11_gram131_run : box18909_11_gram130_left.bind (run row18909Orientation.signs 8 0x61946593649361936392639092533210) = box18909_11_gram131_run0 :=
  box18909_11_gram131_run0_eq

private def box18909_11_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram131_run0 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram131_left : Option (Grid 12) := box18909_11_gram131_leftRows.map Grid.ofRows
private theorem box18909_11_gram131_left_eq : splitChild? row18909Orientation.signs box18909_11_gram131_run0 0 0 1 9 (69772240522209) false = box18909_11_gram131_left := by decide +kernel

private def box18909_11_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram131_run0 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram131_right : Option (Grid 12) := box18909_11_gram131_rightRows.map Grid.ofRows
private theorem box18909_11_gram131_right_eq : splitChild? row18909Orientation.signs box18909_11_gram131_run0 0 0 1 9 (69772240522209) true = box18909_11_gram131_right := by decide +kernel

private def box18909_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram131_left.bind (run row18909Orientation.signs 11 0x31202196619464939253635261526532659163915391))).map Grid.toRows)
private def box18909_11_gram132_run0 : Option (Grid 12) := box18909_11_gram132_run0Rows.map Grid.ofRows
private theorem box18909_11_gram132_run0_eq : (box18909_11_gram131_left.bind (run row18909Orientation.signs 11 0x31202196619464939253635261526532659163915391)) = box18909_11_gram132_run0 := by decide +kernel

private theorem box18909_11_gram132_run : box18909_11_gram131_left.bind (run row18909Orientation.signs 11 0x31202196619464939253635261526532659163915391) = box18909_11_gram132_run0 :=
  box18909_11_gram132_run0_eq

def box18909_11_gram132 : Tree 12 := .close 11 0x31202196619464939253635261526532659163915391
private theorem box18909_11_gram132_checked : box18909_11_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram131_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram132_run (by decide +kernel)

private def box18909_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram131_right.bind (run row18909Orientation.signs 10 0x2196619521656594619464536532549163915391))).map Grid.toRows)
private def box18909_11_gram133_run0 : Option (Grid 12) := box18909_11_gram133_run0Rows.map Grid.ofRows
private theorem box18909_11_gram133_run0_eq : (box18909_11_gram131_right.bind (run row18909Orientation.signs 10 0x2196619521656594619464536532549163915391)) = box18909_11_gram133_run0 := by decide +kernel

private theorem box18909_11_gram133_run : box18909_11_gram131_right.bind (run row18909Orientation.signs 10 0x2196619521656594619464536532549163915391) = box18909_11_gram133_run0 :=
  box18909_11_gram133_run0_eq

def box18909_11_gram133 : Tree 12 := .close 10 0x2196619521656594619464536532549163915391
private theorem box18909_11_gram133_checked : box18909_11_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram131_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram133_run (by decide +kernel)

def box18909_11_gram131 : Tree 12 := .split 8 0x61946593649361936392639092533210 1 9 (69772240522209) box18909_11_gram132 box18909_11_gram133
private theorem box18909_11_gram131_checked : box18909_11_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram130_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram131_run box18909_11_gram131_left_eq box18909_11_gram131_right_eq box18909_11_gram132_checked box18909_11_gram133_checked

private def box18909_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram130_right.bind (run row18909Orientation.signs 19 0x9341432121303210429621966194649361939253639221303210925321535391639021303210))).map Grid.toRows)
private def box18909_11_gram134_run0 : Option (Grid 12) := box18909_11_gram134_run0Rows.map Grid.ofRows
private theorem box18909_11_gram134_run0_eq : (box18909_11_gram130_right.bind (run row18909Orientation.signs 19 0x9341432121303210429621966194649361939253639221303210925321535391639021303210)) = box18909_11_gram134_run0 := by decide +kernel

private theorem box18909_11_gram134_run : box18909_11_gram130_right.bind (run row18909Orientation.signs 19 0x9341432121303210429621966194649361939253639221303210925321535391639021303210) = box18909_11_gram134_run0 :=
  box18909_11_gram134_run0_eq

def box18909_11_gram134 : Tree 12 := .close 19 0x9341432121303210429621966194649361939253639221303210925321535391639021303210
private theorem box18909_11_gram134_checked : box18909_11_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram130_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram134_run (by decide +kernel)

def box18909_11_gram130 : Tree 12 := .split 4 0x2153539143919031 5 9 (49211745691177) box18909_11_gram131 box18909_11_gram134
private theorem box18909_11_gram130_checked : box18909_11_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram122_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram130_run box18909_11_gram130_left_eq box18909_11_gram130_right_eq box18909_11_gram131_checked box18909_11_gram134_checked

def box18909_11_gram122 : Tree 12 := .split 2 0x43955491 3 9 (-44410488596969) box18909_11_gram123 box18909_11_gram130
private theorem box18909_11_gram122_checked : box18909_11_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram114_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram122_run box18909_11_gram122_left_eq box18909_11_gram122_right_eq box18909_11_gram123_checked box18909_11_gram130_checked

def box18909_11_gram114 : Tree 12 := .split 0 0x0 1 9 (55013483816505) box18909_11_gram115 box18909_11_gram122
private theorem box18909_11_gram114_checked : box18909_11_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram90_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram114_run box18909_11_gram114_left_eq box18909_11_gram114_right_eq box18909_11_gram115_checked box18909_11_gram122_checked

def box18909_11_gram90 : Tree 12 := .split 0 0x0 5 9 (31575348841848) box18909_11_gram91 box18909_11_gram114
theorem box18909_11_gram90_checked : box18909_11_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram90_run box18909_11_gram90_left_eq box18909_11_gram90_right_eq box18909_11_gram91_checked box18909_11_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
