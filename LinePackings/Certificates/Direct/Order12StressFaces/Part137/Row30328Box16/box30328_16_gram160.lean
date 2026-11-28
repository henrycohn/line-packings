module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_16_gram160_run : box30328_16_gram140_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram140_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram140_right

private def box30328_16_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram140_right 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram160_left : Option (Grid 12) := box30328_16_gram160_leftRows.map Grid.ofRows
private theorem box30328_16_gram160_left_eq : splitChild? row30328Orientation.signs box30328_16_gram140_right 0 0 5 7 (-185323202973695) false = box30328_16_gram160_left := by decide +kernel

private def box30328_16_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram140_right 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram160_right : Option (Grid 12) := box30328_16_gram160_rightRows.map Grid.ofRows
private theorem box30328_16_gram160_right_eq : splitChild? row30328Orientation.signs box30328_16_gram140_right 0 0 5 7 (-185323202973695) true = box30328_16_gram160_right := by decide +kernel

private def box30328_16_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram160_left.bind (run row30328Orientation.signs 24 0xa372b052b2a032a0a0b5a372b052a051a1b0b2a0a0b5b0a5b052a051a1b0a8b5a0b5b2a5b0a5ba75a075b05232707250))).map Grid.toRows)
private def box30328_16_gram161_run0 : Option (Grid 12) := box30328_16_gram161_run0Rows.map Grid.ofRows
private theorem box30328_16_gram161_run0_eq : (box30328_16_gram160_left.bind (run row30328Orientation.signs 24 0xa372b052b2a032a0a0b5a372b052a051a1b0b2a0a0b5b0a5b052a051a1b0a8b5a0b5b2a5b0a5ba75a075b05232707250)) = box30328_16_gram161_run0 := by decide +kernel

private theorem box30328_16_gram161_run : box30328_16_gram160_left.bind (run row30328Orientation.signs 24 0xa372b052b2a032a0a0b5a372b052a051a1b0b2a0a0b5b0a5b052a051a1b0a8b5a0b5b2a5b0a5ba75a075b05232707250) = box30328_16_gram161_run0 :=
  box30328_16_gram161_run0_eq

private def box30328_16_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram161_run0 0 0 0 5 (149210258988269) false).map Grid.toRows)
private def box30328_16_gram161_left : Option (Grid 12) := box30328_16_gram161_leftRows.map Grid.ofRows
private theorem box30328_16_gram161_left_eq : splitChild? row30328Orientation.signs box30328_16_gram161_run0 0 0 0 5 (149210258988269) false = box30328_16_gram161_left := by decide +kernel

private def box30328_16_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram161_run0 0 0 0 5 (149210258988269) true).map Grid.toRows)
private def box30328_16_gram161_right : Option (Grid 12) := box30328_16_gram161_rightRows.map Grid.ofRows
private theorem box30328_16_gram161_right_eq : splitChild? row30328Orientation.signs box30328_16_gram161_run0 0 0 0 5 (149210258988269) true = box30328_16_gram161_right := by decide +kernel

private def box30328_16_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram161_left.bind (run row30328Orientation.signs 13 0x32a0a37232a0a37232a071a5a0b5b0a5b052a051b3a072502150))).map Grid.toRows)
private def box30328_16_gram162_run0 : Option (Grid 12) := box30328_16_gram162_run0Rows.map Grid.ofRows
private theorem box30328_16_gram162_run0_eq : (box30328_16_gram161_left.bind (run row30328Orientation.signs 13 0x32a0a37232a0a37232a071a5a0b5b0a5b052a051b3a072502150)) = box30328_16_gram162_run0 := by decide +kernel

private theorem box30328_16_gram162_run : box30328_16_gram161_left.bind (run row30328Orientation.signs 13 0x32a0a37232a0a37232a071a5a0b5b0a5b052a051b3a072502150) = box30328_16_gram162_run0 :=
  box30328_16_gram162_run0_eq

private def box30328_16_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram162_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram162_left : Option (Grid 12) := box30328_16_gram162_leftRows.map Grid.ofRows
private theorem box30328_16_gram162_left_eq : splitChild? row30328Orientation.signs box30328_16_gram162_run0 0 0 0 7 (103035995500932) false = box30328_16_gram162_left := by decide +kernel

private def box30328_16_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram162_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram162_right : Option (Grid 12) := box30328_16_gram162_rightRows.map Grid.ofRows
private theorem box30328_16_gram162_right_eq : splitChild? row30328Orientation.signs box30328_16_gram162_run0 0 0 0 7 (103035995500932) true = box30328_16_gram162_right := by decide +kernel

private def box30328_16_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram162_left.bind (run row30328Orientation.signs 20 0x63b886a0637031508230321053b78073a8538753a672a37263726072b37053703170725071503120))).map Grid.toRows)
private def box30328_16_gram163_run0 : Option (Grid 12) := box30328_16_gram163_run0Rows.map Grid.ofRows
private theorem box30328_16_gram163_run0_eq : (box30328_16_gram162_left.bind (run row30328Orientation.signs 20 0x63b886a0637031508230321053b78073a8538753a672a37263726072b37053703170725071503120)) = box30328_16_gram163_run0 := by decide +kernel

private theorem box30328_16_gram163_run : box30328_16_gram162_left.bind (run row30328Orientation.signs 20 0x63b886a0637031508230321053b78073a8538753a672a37263726072b37053703170725071503120) = box30328_16_gram163_run0 :=
  box30328_16_gram163_run0_eq

private def box30328_16_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram163_run0 0 0 5 7 (-196125645660569) false).map Grid.toRows)
private def box30328_16_gram163_left : Option (Grid 12) := box30328_16_gram163_leftRows.map Grid.ofRows
private theorem box30328_16_gram163_left_eq : splitChild? row30328Orientation.signs box30328_16_gram163_run0 0 0 5 7 (-196125645660569) false = box30328_16_gram163_left := by decide +kernel

private def box30328_16_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram163_run0 0 0 5 7 (-196125645660569) true).map Grid.toRows)
private def box30328_16_gram163_right : Option (Grid 12) := box30328_16_gram163_rightRows.map Grid.ofRows
private theorem box30328_16_gram163_right_eq : splitChild? row30328Orientation.signs box30328_16_gram163_run0 0 0 5 7 (-196125645660569) true = box30328_16_gram163_right := by decide +kernel

private def box30328_16_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram163_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram164_run0 : Option (Grid 12) := box30328_16_gram164_run0Rows.map Grid.ofRows
private theorem box30328_16_gram164_run0_eq : (box30328_16_gram163_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram164_run0 := by decide +kernel

private theorem box30328_16_gram164_run : box30328_16_gram163_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram164_run0 :=
  box30328_16_gram164_run0_eq

def box30328_16_gram164 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram164_checked : box30328_16_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram164_run (by decide +kernel)

private def box30328_16_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram163_right.bind (run row30328Orientation.signs 32 0x708676b5876565837083807360738653538263728762805260528732853265325310321063b882b672b565838653825365b265726372b2a032a0a370317063b872b5a0b571a5b0a5ba7586738753a2535370))).map Grid.toRows)
private def box30328_16_gram165_run0 : Option (Grid 12) := box30328_16_gram165_run0Rows.map Grid.ofRows
private theorem box30328_16_gram165_run0_eq : (box30328_16_gram163_right.bind (run row30328Orientation.signs 32 0x708676b5876565837083807360738653538263728762805260528732853265325310321063b882b672b565838653825365b265726372b2a032a0a370317063b872b5a0b571a5b0a5ba7586738753a2535370)) = box30328_16_gram165_run0 := by decide +kernel

private def box30328_16_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram165_run0.bind (run row30328Orientation.signs 9 0x708676b58765658370838073607386535382))).map Grid.toRows)
private def box30328_16_gram165_run32 : Option (Grid 12) := box30328_16_gram165_run32Rows.map Grid.ofRows
private theorem box30328_16_gram165_run32_eq : (box30328_16_gram165_run0.bind (run row30328Orientation.signs 9 0x708676b58765658370838073607386535382)) = box30328_16_gram165_run32 := by decide +kernel

private theorem box30328_16_gram165_run : box30328_16_gram163_right.bind (run row30328Orientation.signs 41 0x708676b5876565837083807360738653538263728762805260528732853265325310321063b882b672b565838653825365b265726372b2a032a0a370317063b872b5a0b571a5b0a5ba7586738753a2535370) = box30328_16_gram165_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x708676b5876565837083807360738653538263728762805260528732853265325310321063b882b672b565838653825365b265726372b2a032a0a370317063b872b5a0b571a5b0a5ba7586738753a2535370 box30328_16_gram165_run0_eq (box30328_16_gram165_run32_eq)

def box30328_16_gram165 : Tree 12 := .close 41 0x708676b5876565837083807360738653538263728762805260528732853265325310321063b882b672b565838653825365b265726372b2a032a0a370317063b872b5a0b571a5b0a5ba7586738753a2535370
private theorem box30328_16_gram165_checked : box30328_16_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram163_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram165_run (by decide +kernel)

def box30328_16_gram163 : Tree 12 := .split 20 0x63b886a0637031508230321053b78073a8538753a672a37263726072b37053703170725071503120 5 7 (-196125645660569) box30328_16_gram164 box30328_16_gram165
private theorem box30328_16_gram163_checked : box30328_16_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram162_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram163_run box30328_16_gram163_left_eq box30328_16_gram163_right_eq box30328_16_gram164_checked box30328_16_gram165_checked

private def box30328_16_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram162_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram166_run0 : Option (Grid 12) := box30328_16_gram166_run0Rows.map Grid.ofRows
private theorem box30328_16_gram166_run0_eq : (box30328_16_gram162_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram166_run0 := by decide +kernel

private theorem box30328_16_gram166_run : box30328_16_gram162_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram166_run0 :=
  box30328_16_gram166_run0_eq

def box30328_16_gram166 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram166_checked : box30328_16_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram162_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram166_run (by decide +kernel)

def box30328_16_gram162 : Tree 12 := .split 13 0x32a0a37232a0a37232a071a5a0b5b0a5b052a051b3a072502150 0 7 (103035995500932) box30328_16_gram163 box30328_16_gram166
private theorem box30328_16_gram162_checked : box30328_16_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram161_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram162_run box30328_16_gram162_left_eq box30328_16_gram162_right_eq box30328_16_gram163_checked box30328_16_gram166_checked

private def box30328_16_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram161_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram167_run0 : Option (Grid 12) := box30328_16_gram167_run0Rows.map Grid.ofRows
private theorem box30328_16_gram167_run0_eq : (box30328_16_gram161_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram167_run0 := by decide +kernel

private theorem box30328_16_gram167_run : box30328_16_gram161_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram167_run0 :=
  box30328_16_gram167_run0_eq

def box30328_16_gram167 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram167_checked : box30328_16_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram161_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram167_run (by decide +kernel)

def box30328_16_gram161 : Tree 12 := .split 24 0xa372b052b2a032a0a0b5a372b052a051a1b0b2a0a0b5b0a5b052a051a1b0a8b5a0b5b2a5b0a5ba75a075b05232707250 0 5 (149210258988269) box30328_16_gram162 box30328_16_gram167
private theorem box30328_16_gram161_checked : box30328_16_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram160_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram161_run box30328_16_gram161_left_eq box30328_16_gram161_right_eq box30328_16_gram162_checked box30328_16_gram167_checked

private def box30328_16_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram160_right.bind (run row30328Orientation.signs 23 0x72b571a5a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram168_run0 : Option (Grid 12) := box30328_16_gram168_run0Rows.map Grid.ofRows
private theorem box30328_16_gram168_run0_eq : (box30328_16_gram160_right.bind (run row30328Orientation.signs 23 0x72b571a5a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_16_gram168_run0 := by decide +kernel

private theorem box30328_16_gram168_run : box30328_16_gram160_right.bind (run row30328Orientation.signs 23 0x72b571a5a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_16_gram168_run0 :=
  box30328_16_gram168_run0_eq

private def box30328_16_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram168_run0 0 0 0 5 (149210258988269) false).map Grid.toRows)
private def box30328_16_gram168_left : Option (Grid 12) := box30328_16_gram168_leftRows.map Grid.ofRows
private theorem box30328_16_gram168_left_eq : splitChild? row30328Orientation.signs box30328_16_gram168_run0 0 0 0 5 (149210258988269) false = box30328_16_gram168_left := by decide +kernel

private def box30328_16_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram168_run0 0 0 0 5 (149210258988269) true).map Grid.toRows)
private def box30328_16_gram168_right : Option (Grid 12) := box30328_16_gram168_rightRows.map Grid.ofRows
private theorem box30328_16_gram168_right_eq : splitChild? row30328Orientation.signs box30328_16_gram168_run0 0 0 0 5 (149210258988269) true = box30328_16_gram168_right := by decide +kernel

private def box30328_16_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram168_left.bind (run row30328Orientation.signs 19 0x87535310317232a053b7a37271b0b3a072a032a03120a0b5b0a5a372b052a05172a032a02150))).map Grid.toRows)
private def box30328_16_gram169_run0 : Option (Grid 12) := box30328_16_gram169_run0Rows.map Grid.ofRows
private theorem box30328_16_gram169_run0_eq : (box30328_16_gram168_left.bind (run row30328Orientation.signs 19 0x87535310317232a053b7a37271b0b3a072a032a03120a0b5b0a5a372b052a05172a032a02150)) = box30328_16_gram169_run0 := by decide +kernel

private theorem box30328_16_gram169_run : box30328_16_gram168_left.bind (run row30328Orientation.signs 19 0x87535310317232a053b7a37271b0b3a072a032a03120a0b5b0a5a372b052a05172a032a02150) = box30328_16_gram169_run0 :=
  box30328_16_gram169_run0_eq

private def box30328_16_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram169_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram169_left : Option (Grid 12) := box30328_16_gram169_leftRows.map Grid.ofRows
private theorem box30328_16_gram169_left_eq : splitChild? row30328Orientation.signs box30328_16_gram169_run0 0 0 0 7 (103035995500932) false = box30328_16_gram169_left := by decide +kernel

private def box30328_16_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram169_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram169_right : Option (Grid 12) := box30328_16_gram169_rightRows.map Grid.ofRows
private theorem box30328_16_gram169_right_eq : splitChild? row30328Orientation.signs box30328_16_gram169_run0 0 0 0 7 (103035995500932) true = box30328_16_gram169_right := by decide +kernel

private def box30328_16_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram169_left.bind (run row30328Orientation.signs 32 0x80738762805282b68653825365b086a065a063b8867382738073a8538753a37263726072b071a6b071b072a053103210a8b753b787b3a0726072b07171b072a0b3703170))).map Grid.toRows)
private def box30328_16_gram170_run0 : Option (Grid 12) := box30328_16_gram170_run0Rows.map Grid.ofRows
private theorem box30328_16_gram170_run0_eq : (box30328_16_gram169_left.bind (run row30328Orientation.signs 32 0x80738762805282b68653825365b086a065a063b8867382738073a8538753a37263726072b071a6b071b072a053103210a8b753b787b3a0726072b07171b072a0b3703170)) = box30328_16_gram170_run0 := by decide +kernel

private def box30328_16_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram170_run0.bind (run row30328Orientation.signs 2 0x80738762))).map Grid.toRows)
private def box30328_16_gram170_run32 : Option (Grid 12) := box30328_16_gram170_run32Rows.map Grid.ofRows
private theorem box30328_16_gram170_run32_eq : (box30328_16_gram170_run0.bind (run row30328Orientation.signs 2 0x80738762)) = box30328_16_gram170_run32 := by decide +kernel

private theorem box30328_16_gram170_run : box30328_16_gram169_left.bind (run row30328Orientation.signs 34 0x80738762805282b68653825365b086a065a063b8867382738073a8538753a37263726072b071a6b071b072a053103210a8b753b787b3a0726072b07171b072a0b3703170) = box30328_16_gram170_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x80738762805282b68653825365b086a065a063b8867382738073a8538753a37263726072b071a6b071b072a053103210a8b753b787b3a0726072b07171b072a0b3703170 box30328_16_gram170_run0_eq (box30328_16_gram170_run32_eq)

def box30328_16_gram170 : Tree 12 := .close 34 0x80738762805282b68653825365b086a065a063b8867382738073a8538753a37263726072b071a6b071b072a053103210a8b753b787b3a0726072b07171b072a0b3703170
private theorem box30328_16_gram170_checked : box30328_16_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram169_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram170_run (by decide +kernel)

private def box30328_16_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram169_right.bind (run row30328Orientation.signs 29 0x805282b6807386538762653265a063b882b686a0a8538253a672a372637260728230a8b753b780738753b3705310321053b7b073b37031707230))).map Grid.toRows)
private def box30328_16_gram171_run0 : Option (Grid 12) := box30328_16_gram171_run0Rows.map Grid.ofRows
private theorem box30328_16_gram171_run0_eq : (box30328_16_gram169_right.bind (run row30328Orientation.signs 29 0x805282b6807386538762653265a063b882b686a0a8538253a672a372637260728230a8b753b780738753b3705310321053b7b073b37031707230)) = box30328_16_gram171_run0 := by decide +kernel

private theorem box30328_16_gram171_run : box30328_16_gram169_right.bind (run row30328Orientation.signs 29 0x805282b6807386538762653265a063b882b686a0a8538253a672a372637260728230a8b753b780738753b3705310321053b7b073b37031707230) = box30328_16_gram171_run0 :=
  box30328_16_gram171_run0_eq

def box30328_16_gram171 : Tree 12 := .close 29 0x805282b6807386538762653265a063b882b686a0a8538253a672a372637260728230a8b753b780738753b3705310321053b7b073b37031707230
private theorem box30328_16_gram171_checked : box30328_16_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram169_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram171_run (by decide +kernel)

def box30328_16_gram169 : Tree 12 := .split 19 0x87535310317232a053b7a37271b0b3a072a032a03120a0b5b0a5a372b052a05172a032a02150 0 7 (103035995500932) box30328_16_gram170 box30328_16_gram171
private theorem box30328_16_gram169_checked : box30328_16_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram168_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram169_run box30328_16_gram169_left_eq box30328_16_gram169_right_eq box30328_16_gram170_checked box30328_16_gram171_checked

private def box30328_16_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram168_right.bind (run row30328Orientation.signs 24 0x71b03172b05272a032a0b0a5a3726372a051a1b071b032a0a372b3a0b2a072a032a0a0b5b0a5a372b05272a032a02150))).map Grid.toRows)
private def box30328_16_gram172_run0 : Option (Grid 12) := box30328_16_gram172_run0Rows.map Grid.ofRows
private theorem box30328_16_gram172_run0_eq : (box30328_16_gram168_right.bind (run row30328Orientation.signs 24 0x71b03172b05272a032a0b0a5a3726372a051a1b071b032a0a372b3a0b2a072a032a0a0b5b0a5a372b05272a032a02150)) = box30328_16_gram172_run0 := by decide +kernel

private theorem box30328_16_gram172_run : box30328_16_gram168_right.bind (run row30328Orientation.signs 24 0x71b03172b05272a032a0b0a5a3726372a051a1b071b032a0a372b3a0b2a072a032a0a0b5b0a5a372b05272a032a02150) = box30328_16_gram172_run0 :=
  box30328_16_gram172_run0_eq

private def box30328_16_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram172_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram172_left : Option (Grid 12) := box30328_16_gram172_leftRows.map Grid.ofRows
private theorem box30328_16_gram172_left_eq : splitChild? row30328Orientation.signs box30328_16_gram172_run0 0 0 0 7 (103035995500932) false = box30328_16_gram172_left := by decide +kernel

private def box30328_16_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram172_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram172_right : Option (Grid 12) := box30328_16_gram172_rightRows.map Grid.ofRows
private theorem box30328_16_gram172_right_eq : splitChild? row30328Orientation.signs box30328_16_gram172_run0 0 0 0 7 (103035995500932) true = box30328_16_gram172_right := by decide +kernel

private def box30328_16_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram172_left.bind (run row30328Orientation.signs 20 0x852082b68073867287628052873282b682538670823032108073875331705310607271b072a03170))).map Grid.toRows)
private def box30328_16_gram173_run0 : Option (Grid 12) := box30328_16_gram173_run0Rows.map Grid.ofRows
private theorem box30328_16_gram173_run0_eq : (box30328_16_gram172_left.bind (run row30328Orientation.signs 20 0x852082b68073867287628052873282b682538670823032108073875331705310607271b072a03170)) = box30328_16_gram173_run0 := by decide +kernel

private theorem box30328_16_gram173_run : box30328_16_gram172_left.bind (run row30328Orientation.signs 20 0x852082b68073867287628052873282b682538670823032108073875331705310607271b072a03170) = box30328_16_gram173_run0 :=
  box30328_16_gram173_run0_eq

def box30328_16_gram173 : Tree 12 := .close 20 0x852082b68073867287628052873282b682538670823032108073875331705310607271b072a03170
private theorem box30328_16_gram173_checked : box30328_16_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram172_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram173_run (by decide +kernel)

private def box30328_16_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram172_right.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653263b882b6825386a08073a853875363708230652053103210a8b753b780738753a672a3726072b37053703170725071507230))).map Grid.toRows)
private def box30328_16_gram174_run0 : Option (Grid 12) := box30328_16_gram174_run0Rows.map Grid.ofRows
private theorem box30328_16_gram174_run0_eq : (box30328_16_gram172_right.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653263b882b6825386a08073a853875363708230652053103210a8b753b780738753a672a3726072b37053703170725071507230)) = box30328_16_gram174_run0 := by decide +kernel

private theorem box30328_16_gram174_run : box30328_16_gram172_right.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653263b882b6825386a08073a853875363708230652053103210a8b753b780738753a672a3726072b37053703170725071507230) = box30328_16_gram174_run0 :=
  box30328_16_gram174_run0_eq

def box30328_16_gram174 : Tree 12 := .close 32 0x852082b68073865387628052653263b882b6825386a08073a853875363708230652053103210a8b753b780738753a672a3726072b37053703170725071507230
private theorem box30328_16_gram174_checked : box30328_16_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram172_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram174_run (by decide +kernel)

def box30328_16_gram172 : Tree 12 := .split 24 0x71b03172b05272a032a0b0a5a3726372a051a1b071b032a0a372b3a0b2a072a032a0a0b5b0a5a372b05272a032a02150 0 7 (103035995500932) box30328_16_gram173 box30328_16_gram174
private theorem box30328_16_gram172_checked : box30328_16_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram168_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram172_run box30328_16_gram172_left_eq box30328_16_gram172_right_eq box30328_16_gram173_checked box30328_16_gram174_checked

def box30328_16_gram168 : Tree 12 := .split 23 0x72b571a5a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (149210258988269) box30328_16_gram169 box30328_16_gram172
private theorem box30328_16_gram168_checked : box30328_16_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram160_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram168_run box30328_16_gram168_left_eq box30328_16_gram168_right_eq box30328_16_gram169_checked box30328_16_gram172_checked

def box30328_16_gram160 : Tree 12 := .split 0 0x0 5 7 (-185323202973695) box30328_16_gram161 box30328_16_gram168
theorem box30328_16_gram160_checked : box30328_16_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram140_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram160_run box30328_16_gram160_left_eq box30328_16_gram160_right_eq box30328_16_gram161_checked box30328_16_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
