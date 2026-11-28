module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram347_right.bind (run row12112Orientation.signs 3 0x512050636532))).map Grid.toRows)
private def box12112_16_gram375_run0 : Option (Grid 12) := box12112_16_gram375_run0Rows.map Grid.ofRows
private theorem box12112_16_gram375_run0_eq : (box12112_16_gram347_right.bind (run row12112Orientation.signs 3 0x512050636532)) = box12112_16_gram375_run0 := by decide +kernel

private theorem box12112_16_gram375_run : box12112_16_gram347_right.bind (run row12112Orientation.signs 3 0x512050636532) = box12112_16_gram375_run0 :=
  box12112_16_gram375_run0_eq

private def box12112_16_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram375_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram375_left : Option (Grid 12) := box12112_16_gram375_leftRows.map Grid.ofRows
private theorem box12112_16_gram375_left_eq : splitChild? row12112Orientation.signs box12112_16_gram375_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram375_left := by decide +kernel

private def box12112_16_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram375_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram375_right : Option (Grid 12) := box12112_16_gram375_rightRows.map Grid.ofRows
private theorem box12112_16_gram375_right_eq : splitChild? row12112Orientation.signs box12112_16_gram375_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram375_right := by decide +kernel

private theorem box12112_16_gram376_run : box12112_16_gram375_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram375_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram375_left

private def box12112_16_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram375_left 0 0 2 3 (70890125179713) false).map Grid.toRows)
private def box12112_16_gram376_left : Option (Grid 12) := box12112_16_gram376_leftRows.map Grid.ofRows
private theorem box12112_16_gram376_left_eq : splitChild? row12112Orientation.signs box12112_16_gram375_left 0 0 2 3 (70890125179713) false = box12112_16_gram376_left := by decide +kernel

private def box12112_16_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram375_left 0 0 2 3 (70890125179713) true).map Grid.toRows)
private def box12112_16_gram376_right : Option (Grid 12) := box12112_16_gram376_rightRows.map Grid.ofRows
private theorem box12112_16_gram376_right_eq : splitChild? row12112Orientation.signs box12112_16_gram375_left 0 0 2 3 (70890125179713) true = box12112_16_gram376_right := by decide +kernel

private def box12112_16_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram376_left.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387b263b832b387b873b263b832b387b832b873b263b372b263b37292715386b263b372b27676837283718372639182b16286328132768386528152653251322130))).map Grid.toRows)
private def box12112_16_gram377_run0 : Option (Grid 12) := box12112_16_gram377_run0Rows.map Grid.ofRows
private theorem box12112_16_gram377_run0_eq : (box12112_16_gram376_left.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387b263b832b387b873b263b832b387b832b873b263b372b263b37292715386b263b372b27676837283718372639182b16286328132768386528152653251322130)) = box12112_16_gram377_run0 := by decide +kernel

private def box12112_16_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram377_run0.bind (run row12112Orientation.signs 18 0xb387b873b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387))).map Grid.toRows)
private def box12112_16_gram377_run32 : Option (Grid 12) := box12112_16_gram377_run32Rows.map Grid.ofRows
private theorem box12112_16_gram377_run32_eq : (box12112_16_gram377_run0.bind (run row12112Orientation.signs 18 0xb387b873b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387)) = box12112_16_gram377_run32 := by decide +kernel

private theorem box12112_16_gram377_run : box12112_16_gram376_left.bind (run row12112Orientation.signs 50 0xb387b873b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387b263b832b387b873b263b832b387b832b873b263b372b263b37292715386b263b372b27676837283718372639182b16286328132768386528152653251322130) = box12112_16_gram377_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb387b873b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387b263b832b387b873b263b832b387b832b873b263b372b263b37292715386b263b372b27676837283718372639182b16286328132768386528152653251322130 box12112_16_gram377_run0_eq (box12112_16_gram377_run32_eq)

private def box12112_16_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram377_run32 0 0 3 6 (3991214769448) false).map Grid.toRows)
private def box12112_16_gram377_left : Option (Grid 12) := box12112_16_gram377_leftRows.map Grid.ofRows
private theorem box12112_16_gram377_left_eq : splitChild? row12112Orientation.signs box12112_16_gram377_run32 0 0 3 6 (3991214769448) false = box12112_16_gram377_left := by decide +kernel

private def box12112_16_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram377_run32 0 0 3 6 (3991214769448) true).map Grid.toRows)
private def box12112_16_gram377_right : Option (Grid 12) := box12112_16_gram377_rightRows.map Grid.ofRows
private theorem box12112_16_gram377_right_eq : splitChild? row12112Orientation.signs box12112_16_gram377_run32 0 0 3 6 (3991214769448) true = box12112_16_gram377_right := by decide +kernel

private def box12112_16_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram377_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b263b372815265327132513251ba5386b1a58673b563b2637263b372a1526532b1325132a251a2b85386a8b576b3b8738673b863b563b2637263b3726532538676b38673b263726365325132b387538676b3b873b86393626532))).map Grid.toRows)
private def box12112_16_gram378_run0 : Option (Grid 12) := box12112_16_gram378_run0Rows.map Grid.ofRows
private theorem box12112_16_gram378_run0_eq : (box12112_16_gram377_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b263b372815265327132513251ba5386b1a58673b563b2637263b372a1526532b1325132a251a2b85386a8b576b3b8738673b863b563b2637263b3726532538676b38673b263726365325132b387538676b3b873b86393626532)) = box12112_16_gram378_run0 := by decide +kernel

private def box12112_16_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram378_run0.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b372815265327132513251ba5386b1a58673b563b2637263))).map Grid.toRows)
private def box12112_16_gram378_run32 : Option (Grid 12) := box12112_16_gram378_run32Rows.map Grid.ofRows
private theorem box12112_16_gram378_run32_eq : (box12112_16_gram378_run0.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b372815265327132513251ba5386b1a58673b563b2637263)) = box12112_16_gram378_run32 := by decide +kernel

private theorem box12112_16_gram378_run : box12112_16_gram377_left.bind (run row12112Orientation.signs 50 0x21b7b1a5a1949183b563b263b372815265327132513251ba5386b1a58673b563b2637263b372a1526532b1325132a251a2b85386a8b576b3b8738673b863b563b2637263b3726532538676b38673b263726365325132b387538676b3b873b86393626532) = box12112_16_gram378_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x21b7b1a5a1949183b563b263b372815265327132513251ba5386b1a58673b563b2637263b372a1526532b1325132a251a2b85386a8b576b3b8738673b863b563b2637263b3726532538676b38673b263726365325132b387538676b3b873b86393626532 box12112_16_gram378_run0_eq (box12112_16_gram378_run32_eq)

def box12112_16_gram378 : Tree 12 := .close 50 0x21b7b1a5a1949183b563b263b372815265327132513251ba5386b1a58673b563b2637263b372a1526532b1325132a251a2b85386a8b576b3b8738673b863b563b2637263b3726532538676b38673b263726365325132b387538676b3b873b86393626532
private theorem box12112_16_gram378_checked : box12112_16_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram377_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram378_run (by decide +kernel)

private def box12112_16_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram377_right.bind (run row12112Orientation.signs 24 0x61946482845242b15461425154ba51bab1a5b563a1526532b1325132a2b8b3875386a8b5b863b563b263863265326132))).map Grid.toRows)
private def box12112_16_gram379_run0 : Option (Grid 12) := box12112_16_gram379_run0Rows.map Grid.ofRows
private theorem box12112_16_gram379_run0_eq : (box12112_16_gram377_right.bind (run row12112Orientation.signs 24 0x61946482845242b15461425154ba51bab1a5b563a1526532b1325132a2b8b3875386a8b5b863b563b263863265326132)) = box12112_16_gram379_run0 := by decide +kernel

private theorem box12112_16_gram379_run : box12112_16_gram377_right.bind (run row12112Orientation.signs 24 0x61946482845242b15461425154ba51bab1a5b563a1526532b1325132a2b8b3875386a8b5b863b563b263863265326132) = box12112_16_gram379_run0 :=
  box12112_16_gram379_run0_eq

def box12112_16_gram379 : Tree 12 := .close 24 0x61946482845242b15461425154ba51bab1a5b563a1526532b1325132a2b8b3875386a8b5b863b563b263863265326132
private theorem box12112_16_gram379_checked : box12112_16_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram377_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram379_run (by decide +kernel)

def box12112_16_gram377 : Tree 12 := .split 50 0xb387b873b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387b263b832b387b873b263b832b387b832b873b263b372b263b37292715386b263b372b27676837283718372639182b16286328132768386528152653251322130 3 6 (3991214769448) box12112_16_gram378 box12112_16_gram379
private theorem box12112_16_gram377_checked : box12112_16_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram376_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram377_run box12112_16_gram377_left_eq box12112_16_gram377_right_eq box12112_16_gram378_checked box12112_16_gram379_checked

private def box12112_16_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram376_right.bind (run row12112Orientation.signs 7 0x9271728386528132513272302130))).map Grid.toRows)
private def box12112_16_gram380_run0 : Option (Grid 12) := box12112_16_gram380_run0Rows.map Grid.ofRows
private theorem box12112_16_gram380_run0_eq : (box12112_16_gram376_right.bind (run row12112Orientation.signs 7 0x9271728386528132513272302130)) = box12112_16_gram380_run0 := by decide +kernel

private theorem box12112_16_gram380_run : box12112_16_gram376_right.bind (run row12112Orientation.signs 7 0x9271728386528132513272302130) = box12112_16_gram380_run0 :=
  box12112_16_gram380_run0_eq

private def box12112_16_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram380_run0 0 0 3 6 (3991214769448) false).map Grid.toRows)
private def box12112_16_gram380_left : Option (Grid 12) := box12112_16_gram380_leftRows.map Grid.ofRows
private theorem box12112_16_gram380_left_eq : splitChild? row12112Orientation.signs box12112_16_gram380_run0 0 0 3 6 (3991214769448) false = box12112_16_gram380_left := by decide +kernel

private def box12112_16_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram380_run0 0 0 3 6 (3991214769448) true).map Grid.toRows)
private def box12112_16_gram380_right : Option (Grid 12) := box12112_16_gram380_rightRows.map Grid.ofRows
private theorem box12112_16_gram380_right_eq : splitChild? row12112Orientation.signs box12112_16_gram380_run0 0 0 3 6 (3991214769448) true = box12112_16_gram380_right := by decide +kernel

private def box12112_16_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram380_left.bind (run row12112Orientation.signs 7 0x9021726390639362b16261326032))).map Grid.toRows)
private def box12112_16_gram381_run0 : Option (Grid 12) := box12112_16_gram381_run0Rows.map Grid.ofRows
private theorem box12112_16_gram381_run0_eq : (box12112_16_gram380_left.bind (run row12112Orientation.signs 7 0x9021726390639362b16261326032)) = box12112_16_gram381_run0 := by decide +kernel

private theorem box12112_16_gram381_run : box12112_16_gram380_left.bind (run row12112Orientation.signs 7 0x9021726390639362b16261326032) = box12112_16_gram381_run0 :=
  box12112_16_gram381_run0_eq

private def box12112_16_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram381_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram381_left : Option (Grid 12) := box12112_16_gram381_leftRows.map Grid.ofRows
private theorem box12112_16_gram381_left_eq : splitChild? row12112Orientation.signs box12112_16_gram381_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram381_left := by decide +kernel

private def box12112_16_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram381_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram381_right : Option (Grid 12) := box12112_16_gram381_rightRows.map Grid.ofRows
private theorem box12112_16_gram381_right_eq : splitChild? row12112Orientation.signs box12112_16_gram381_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram381_right := by decide +kernel

private def box12112_16_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram381_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b387b8608173b0637132b38772837263b8607683806386328690b063907170637683918386328132))).map Grid.toRows)
private def box12112_16_gram382_run0 : Option (Grid 12) := box12112_16_gram382_run0Rows.map Grid.ofRows
private theorem box12112_16_gram382_run0_eq : (box12112_16_gram381_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b387b8608173b0637132b38772837263b8607683806386328690b063907170637683918386328132)) = box12112_16_gram382_run0 := by decide +kernel

private theorem box12112_16_gram382_run : box12112_16_gram381_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b387b8608173b0637132b38772837263b8607683806386328690b063907170637683918386328132) = box12112_16_gram382_run0 :=
  box12112_16_gram382_run0_eq

private def box12112_16_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram382_run0 0 0 2 3 (78999973643317) false).map Grid.toRows)
private def box12112_16_gram382_left : Option (Grid 12) := box12112_16_gram382_leftRows.map Grid.ofRows
private theorem box12112_16_gram382_left_eq : splitChild? row12112Orientation.signs box12112_16_gram382_run0 0 0 2 3 (78999973643317) false = box12112_16_gram382_left := by decide +kernel

private def box12112_16_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram382_run0 0 0 2 3 (78999973643317) true).map Grid.toRows)
private def box12112_16_gram382_right : Option (Grid 12) := box12112_16_gram382_rightRows.map Grid.ofRows
private theorem box12112_16_gram382_right_eq : splitChild? row12112Orientation.signs box12112_16_gram382_run0 0 0 2 3 (78999973643317) true = box12112_16_gram382_right := by decide +kernel

private def box12112_16_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram382_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563a982b372b1729362653271329271a251a1947283b263538291825182b37281322130))).map Grid.toRows)
private def box12112_16_gram383_run0 : Option (Grid 12) := box12112_16_gram383_run0Rows.map Grid.ofRows
private theorem box12112_16_gram383_run0_eq : (box12112_16_gram382_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563a982b372b1729362653271329271a251a1947283b263538291825182b37281322130)) = box12112_16_gram383_run0 := by decide +kernel

private theorem box12112_16_gram383_run : box12112_16_gram382_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563a982b372b1729362653271329271a251a1947283b263538291825182b37281322130) = box12112_16_gram383_run0 :=
  box12112_16_gram383_run0_eq

def box12112_16_gram383 : Tree 12 := .close 21 0xb1a5a1949183b563a982b372b1729362653271329271a251a1947283b263538291825182b37281322130
private theorem box12112_16_gram383_checked : box12112_16_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram382_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram383_run (by decide +kernel)

private def box12112_16_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram382_right.bind (run row12112Orientation.signs 9 0x986286329271829692867283863292712130))).map Grid.toRows)
private def box12112_16_gram384_run0 : Option (Grid 12) := box12112_16_gram384_run0Rows.map Grid.ofRows
private theorem box12112_16_gram384_run0_eq : (box12112_16_gram382_right.bind (run row12112Orientation.signs 9 0x986286329271829692867283863292712130)) = box12112_16_gram384_run0 := by decide +kernel

private theorem box12112_16_gram384_run : box12112_16_gram382_right.bind (run row12112Orientation.signs 9 0x986286329271829692867283863292712130) = box12112_16_gram384_run0 :=
  box12112_16_gram384_run0_eq

def box12112_16_gram384 : Tree 12 := .close 9 0x986286329271829692867283863292712130
private theorem box12112_16_gram384_checked : box12112_16_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram382_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram384_run (by decide +kernel)

def box12112_16_gram382 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b387b8608173b0637132b38772837263b8607683806386328690b063907170637683918386328132 2 3 (78999973643317) box12112_16_gram383 box12112_16_gram384
private theorem box12112_16_gram382_checked : box12112_16_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram382_run box12112_16_gram382_left_eq box12112_16_gram382_right_eq box12112_16_gram383_checked box12112_16_gram384_checked

private def box12112_16_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram381_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa182a251a8b5b1a5b873b863b563b372b172b263b372b263b372b276a194768365829182518286326532813271327283538286528152))).map Grid.toRows)
private def box12112_16_gram385_run0 : Option (Grid 12) := box12112_16_gram385_run0Rows.map Grid.ofRows
private theorem box12112_16_gram385_run0_eq : (box12112_16_gram381_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa182a251a8b5b1a5b873b863b563b372b172b263b372b263b372b276a194768365829182518286326532813271327283538286528152)) = box12112_16_gram385_run0 := by decide +kernel

private theorem box12112_16_gram385_run : box12112_16_gram381_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa182a251a8b5b1a5b873b863b563b372b172b263b372b263b372b276a194768365829182518286326532813271327283538286528152) = box12112_16_gram385_run0 :=
  box12112_16_gram385_run0_eq

def box12112_16_gram385 : Tree 12 := .close 32 0xb1a5a1949183815251baa182a251a8b5b1a5b873b863b563b372b172b263b372b263b372b276a194768365829182518286326532813271327283538286528152
private theorem box12112_16_gram385_checked : box12112_16_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram381_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram385_run (by decide +kernel)

def box12112_16_gram381 : Tree 12 := .split 7 0x9021726390639362b16261326032 2 8 (-103035995500933) box12112_16_gram382 box12112_16_gram385
private theorem box12112_16_gram381_checked : box12112_16_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram381_run box12112_16_gram381_left_eq box12112_16_gram381_right_eq box12112_16_gram382_checked box12112_16_gram385_checked

private def box12112_16_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram380_right.bind (run row12112Orientation.signs 16 0x72637683869090717063902176839183b2639362b16290628652653261326032))).map Grid.toRows)
private def box12112_16_gram386_run0 : Option (Grid 12) := box12112_16_gram386_run0Rows.map Grid.ofRows
private theorem box12112_16_gram386_run0_eq : (box12112_16_gram380_right.bind (run row12112Orientation.signs 16 0x72637683869090717063902176839183b2639362b16290628652653261326032)) = box12112_16_gram386_run0 := by decide +kernel

private theorem box12112_16_gram386_run : box12112_16_gram380_right.bind (run row12112Orientation.signs 16 0x72637683869090717063902176839183b2639362b16290628652653261326032) = box12112_16_gram386_run0 :=
  box12112_16_gram386_run0_eq

private def box12112_16_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram386_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram386_left : Option (Grid 12) := box12112_16_gram386_leftRows.map Grid.ofRows
private theorem box12112_16_gram386_left_eq : splitChild? row12112Orientation.signs box12112_16_gram386_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram386_left := by decide +kernel

private def box12112_16_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram386_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram386_right : Option (Grid 12) := box12112_16_gram386_rightRows.map Grid.ofRows
private theorem box12112_16_gram386_right_eq : splitChild? row12112Orientation.signs box12112_16_gram386_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram386_right := by decide +kernel

private def box12112_16_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram386_left.bind (run row12112Orientation.signs 6 0x869090717063768381528632))).map Grid.toRows)
private def box12112_16_gram387_run0 : Option (Grid 12) := box12112_16_gram387_run0Rows.map Grid.ofRows
private theorem box12112_16_gram387_run0_eq : (box12112_16_gram386_left.bind (run row12112Orientation.signs 6 0x869090717063768381528632)) = box12112_16_gram387_run0 := by decide +kernel

private theorem box12112_16_gram387_run : box12112_16_gram386_left.bind (run row12112Orientation.signs 6 0x869090717063768381528632) = box12112_16_gram387_run0 :=
  box12112_16_gram387_run0_eq

private def box12112_16_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram387_run0 0 0 2 3 (78999973643317) false).map Grid.toRows)
private def box12112_16_gram387_left : Option (Grid 12) := box12112_16_gram387_leftRows.map Grid.ofRows
private theorem box12112_16_gram387_left_eq : splitChild? row12112Orientation.signs box12112_16_gram387_run0 0 0 2 3 (78999973643317) false = box12112_16_gram387_left := by decide +kernel

private def box12112_16_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram387_run0 0 0 2 3 (78999973643317) true).map Grid.toRows)
private def box12112_16_gram387_right : Option (Grid 12) := box12112_16_gram387_rightRows.map Grid.ofRows
private theorem box12112_16_gram387_right_eq : splitChild? row12112Orientation.signs box12112_16_gram387_run0 0 0 2 3 (78999973643317) true = box12112_16_gram387_right := by decide +kernel

private def box12112_16_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram387_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172b276a1947683728371836582538291825182863281322130))).map Grid.toRows)
private def box12112_16_gram388_run0 : Option (Grid 12) := box12112_16_gram388_run0Rows.map Grid.ofRows
private theorem box12112_16_gram388_run0_eq : (box12112_16_gram387_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172b276a1947683728371836582538291825182863281322130)) = box12112_16_gram388_run0 := by decide +kernel

private theorem box12112_16_gram388_run : box12112_16_gram387_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172b276a1947683728371836582538291825182863281322130) = box12112_16_gram388_run0 :=
  box12112_16_gram388_run0_eq

def box12112_16_gram388 : Tree 12 := .close 16 0xb1a5b563b372b172b276a1947683728371836582538291825182863281322130
private theorem box12112_16_gram388_checked : box12112_16_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram387_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram388_run (by decide +kernel)

private def box12112_16_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram387_right.bind (run row12112Orientation.signs 20 0x86418610619881969183869293628132849192719286728391837183816386328132613260322130))).map Grid.toRows)
private def box12112_16_gram389_run0 : Option (Grid 12) := box12112_16_gram389_run0Rows.map Grid.ofRows
private theorem box12112_16_gram389_run0_eq : (box12112_16_gram387_right.bind (run row12112Orientation.signs 20 0x86418610619881969183869293628132849192719286728391837183816386328132613260322130)) = box12112_16_gram389_run0 := by decide +kernel

private theorem box12112_16_gram389_run : box12112_16_gram387_right.bind (run row12112Orientation.signs 20 0x86418610619881969183869293628132849192719286728391837183816386328132613260322130) = box12112_16_gram389_run0 :=
  box12112_16_gram389_run0_eq

def box12112_16_gram389 : Tree 12 := .close 20 0x86418610619881969183869293628132849192719286728391837183816386328132613260322130
private theorem box12112_16_gram389_checked : box12112_16_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram387_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram389_run (by decide +kernel)

def box12112_16_gram387 : Tree 12 := .split 6 0x869090717063768381528632 2 3 (78999973643317) box12112_16_gram388 box12112_16_gram389
private theorem box12112_16_gram387_checked : box12112_16_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram386_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram387_run box12112_16_gram387_left_eq box12112_16_gram387_right_eq box12112_16_gram388_checked box12112_16_gram389_checked

private def box12112_16_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram386_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5b563b263a182b372b172a8b5b873b863b563b263b372a251a194b263658291825182b3728632813271327283538286528152))).map Grid.toRows)
private def box12112_16_gram390_run0 : Option (Grid 12) := box12112_16_gram390_run0Rows.map Grid.ofRows
private theorem box12112_16_gram390_run0_eq : (box12112_16_gram386_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5b563b263a182b372b172a8b5b873b863b563b263b372a251a194b263658291825182b3728632813271327283538286528152)) = box12112_16_gram390_run0 := by decide +kernel

private def box12112_16_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram390_run0.bind (run row12112Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12112_16_gram390_run32 : Option (Grid 12) := box12112_16_gram390_run32Rows.map Grid.ofRows
private theorem box12112_16_gram390_run32_eq : (box12112_16_gram390_run0.bind (run row12112Orientation.signs 1 0x51a4)) = box12112_16_gram390_run32 := by decide +kernel

private theorem box12112_16_gram390_run : box12112_16_gram386_right.bind (run row12112Orientation.signs 33 0x51a4a1b2a152a2b15461a25151bab1a5b563b263a182b372b172a8b5b873b863b563b263b372a251a194b263658291825182b3728632813271327283538286528152) = box12112_16_gram390_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51a4a1b2a152a2b15461a25151bab1a5b563b263a182b372b172a8b5b873b863b563b263b372a251a194b263658291825182b3728632813271327283538286528152 box12112_16_gram390_run0_eq (box12112_16_gram390_run32_eq)

def box12112_16_gram390 : Tree 12 := .close 33 0x51a4a1b2a152a2b15461a25151bab1a5b563b263a182b372b172a8b5b873b863b563b263b372a251a194b263658291825182b3728632813271327283538286528152
private theorem box12112_16_gram390_checked : box12112_16_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram390_run (by decide +kernel)

def box12112_16_gram386 : Tree 12 := .split 16 0x72637683869090717063902176839183b2639362b16290628652653261326032 2 8 (-103035995500933) box12112_16_gram387 box12112_16_gram390
private theorem box12112_16_gram386_checked : box12112_16_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram386_run box12112_16_gram386_left_eq box12112_16_gram386_right_eq box12112_16_gram387_checked box12112_16_gram390_checked

def box12112_16_gram380 : Tree 12 := .split 7 0x9271728386528132513272302130 3 6 (3991214769448) box12112_16_gram381 box12112_16_gram386
private theorem box12112_16_gram380_checked : box12112_16_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram376_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram380_run box12112_16_gram380_left_eq box12112_16_gram380_right_eq box12112_16_gram381_checked box12112_16_gram386_checked

def box12112_16_gram376 : Tree 12 := .split 0 0x0 2 3 (70890125179713) box12112_16_gram377 box12112_16_gram380
private theorem box12112_16_gram376_checked : box12112_16_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram375_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram376_run box12112_16_gram376_left_eq box12112_16_gram376_right_eq box12112_16_gram377_checked box12112_16_gram380_checked

private def box12112_16_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram375_right.bind (run row12112Orientation.signs 3 0x726376838652))).map Grid.toRows)
private def box12112_16_gram391_run0 : Option (Grid 12) := box12112_16_gram391_run0Rows.map Grid.ofRows
private theorem box12112_16_gram391_run0_eq : (box12112_16_gram375_right.bind (run row12112Orientation.signs 3 0x726376838652)) = box12112_16_gram391_run0 := by decide +kernel

private theorem box12112_16_gram391_run : box12112_16_gram375_right.bind (run row12112Orientation.signs 3 0x726376838652) = box12112_16_gram391_run0 :=
  box12112_16_gram391_run0_eq

private def box12112_16_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram391_run0 0 0 2 3 (70890125179713) false).map Grid.toRows)
private def box12112_16_gram391_left : Option (Grid 12) := box12112_16_gram391_leftRows.map Grid.ofRows
private theorem box12112_16_gram391_left_eq : splitChild? row12112Orientation.signs box12112_16_gram391_run0 0 0 2 3 (70890125179713) false = box12112_16_gram391_left := by decide +kernel

private def box12112_16_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram391_run0 0 0 2 3 (70890125179713) true).map Grid.toRows)
private def box12112_16_gram391_right : Option (Grid 12) := box12112_16_gram391_rightRows.map Grid.ofRows
private theorem box12112_16_gram391_right_eq : splitChild? row12112Orientation.signs box12112_16_gram391_run0 0 0 2 3 (70890125179713) true = box12112_16_gram391_right := by decide +kernel

private def box12112_16_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram391_left.bind (run row12112Orientation.signs 9 0x819491828461826381638632813261322130))).map Grid.toRows)
private def box12112_16_gram392_run0 : Option (Grid 12) := box12112_16_gram392_run0Rows.map Grid.ofRows
private theorem box12112_16_gram392_run0_eq : (box12112_16_gram391_left.bind (run row12112Orientation.signs 9 0x819491828461826381638632813261322130)) = box12112_16_gram392_run0 := by decide +kernel

private theorem box12112_16_gram392_run : box12112_16_gram391_left.bind (run row12112Orientation.signs 9 0x819491828461826381638632813261322130) = box12112_16_gram392_run0 :=
  box12112_16_gram392_run0_eq

def box12112_16_gram392 : Tree 12 := .close 9 0x819491828461826381638632813261322130
private theorem box12112_16_gram392_checked : box12112_16_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram391_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram392_run (by decide +kernel)

private def box12112_16_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram391_right.bind (run row12112Orientation.signs 32 0x42a54031a2b8a8b5b873b563b26343b2b832b38742a5b873b263b832a2b8b387a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b3875386b873b863b2636532b3875386b873b863b387b873b863b3724210b27676837283b263b162863281322130))).map Grid.toRows)
private def box12112_16_gram393_run0 : Option (Grid 12) := box12112_16_gram393_run0Rows.map Grid.ofRows
private theorem box12112_16_gram393_run0_eq : (box12112_16_gram391_right.bind (run row12112Orientation.signs 32 0x42a54031a2b8a8b5b873b563b26343b2b832b38742a5b873b263b832a2b8b387a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b3875386b873b863b2636532b3875386b873b863b387b873b863b3724210b27676837283b263b162863281322130)) = box12112_16_gram393_run0 := by decide +kernel

private def box12112_16_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram393_run0.bind (run row12112Orientation.signs 32 0x42a54031a2b8a8b5b873b563b26343b2b832b38742a5b873b263b832a2b8b387a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b387))).map Grid.toRows)
private def box12112_16_gram393_run32 : Option (Grid 12) := box12112_16_gram393_run32Rows.map Grid.ofRows
private theorem box12112_16_gram393_run32_eq : (box12112_16_gram393_run0.bind (run row12112Orientation.signs 32 0x42a54031a2b8a8b5b873b563b26343b2b832b38742a5b873b263b832a2b8b387a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b387)) = box12112_16_gram393_run32 := by decide +kernel

private def box12112_16_gram393_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram393_run32.bind (run row12112Orientation.signs 3 0x42a54031a2b8))).map Grid.toRows)
private def box12112_16_gram393_run64 : Option (Grid 12) := box12112_16_gram393_run64Rows.map Grid.ofRows
private theorem box12112_16_gram393_run64_eq : (box12112_16_gram393_run32.bind (run row12112Orientation.signs 3 0x42a54031a2b8)) = box12112_16_gram393_run64 := by decide +kernel

private theorem box12112_16_gram393_run : box12112_16_gram391_right.bind (run row12112Orientation.signs 67 0x42a54031a2b8a8b5b873b563b26343b2b832b38742a5b873b263b832a2b8b387a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b3875386b873b863b2636532b3875386b873b863b387b873b863b3724210b27676837283b263b162863281322130) = box12112_16_gram393_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x42a54031a2b8a8b5b873b563b26343b2b832b38742a5b873b263b832a2b8b387a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b3875386b873b863b2636532b3875386b873b863b387b873b863b3724210b27676837283b263b162863281322130 box12112_16_gram393_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x42a54031a2b8a8b5b873b563b26343b2b832b38742a5b873b263b832a2b8b387a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b387 box12112_16_gram393_run32_eq (box12112_16_gram393_run64_eq))

private def box12112_16_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram393_run64 0 0 3 6 (3991214769448) false).map Grid.toRows)
private def box12112_16_gram393_left : Option (Grid 12) := box12112_16_gram393_leftRows.map Grid.ofRows
private theorem box12112_16_gram393_left_eq : splitChild? row12112Orientation.signs box12112_16_gram393_run64 0 0 3 6 (3991214769448) false = box12112_16_gram393_left := by decide +kernel

private def box12112_16_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram393_run64 0 0 3 6 (3991214769448) true).map Grid.toRows)
private def box12112_16_gram393_right : Option (Grid 12) := box12112_16_gram393_rightRows.map Grid.ofRows
private theorem box12112_16_gram393_right_eq : splitChild? row12112Orientation.signs box12112_16_gram393_run64 0 0 3 6 (3991214769448) true = box12112_16_gram393_right := by decide +kernel

private def box12112_16_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram393_left.bind (run row12112Orientation.signs 8 0xb142b432b13242818431432143104210))).map Grid.toRows)
private def box12112_16_gram394_run0 : Option (Grid 12) := box12112_16_gram394_run0Rows.map Grid.ofRows
private theorem box12112_16_gram394_run0_eq : (box12112_16_gram393_left.bind (run row12112Orientation.signs 8 0xb142b432b13242818431432143104210)) = box12112_16_gram394_run0 := by decide +kernel

private theorem box12112_16_gram394_run : box12112_16_gram393_left.bind (run row12112Orientation.signs 8 0xb142b432b13242818431432143104210) = box12112_16_gram394_run0 :=
  box12112_16_gram394_run0_eq

def box12112_16_gram394 : Tree 12 := .close 8 0xb142b432b13242818431432143104210
private theorem box12112_16_gram394_checked : box12112_16_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram394_run (by decide +kernel)

private def box12112_16_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram393_right.bind (run row12112Orientation.signs 8 0xb142b432b13242818431432143104210))).map Grid.toRows)
private def box12112_16_gram395_run0 : Option (Grid 12) := box12112_16_gram395_run0Rows.map Grid.ofRows
private theorem box12112_16_gram395_run0_eq : (box12112_16_gram393_right.bind (run row12112Orientation.signs 8 0xb142b432b13242818431432143104210)) = box12112_16_gram395_run0 := by decide +kernel

private theorem box12112_16_gram395_run : box12112_16_gram393_right.bind (run row12112Orientation.signs 8 0xb142b432b13242818431432143104210) = box12112_16_gram395_run0 :=
  box12112_16_gram395_run0_eq

def box12112_16_gram395 : Tree 12 := .close 8 0xb142b432b13242818431432143104210
private theorem box12112_16_gram395_checked : box12112_16_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram395_run (by decide +kernel)

def box12112_16_gram393 : Tree 12 := .split 67 0x42a54031a2b8a8b5b873b563b26343b2b832b38742a5b873b263b832a2b8b387a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b3875386b873b863b2636532b3875386b873b863b387b873b863b3724210b27676837283b263b162863281322130 3 6 (3991214769448) box12112_16_gram394 box12112_16_gram395
private theorem box12112_16_gram393_checked : box12112_16_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram391_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram393_run box12112_16_gram393_left_eq box12112_16_gram393_right_eq box12112_16_gram394_checked box12112_16_gram395_checked

def box12112_16_gram391 : Tree 12 := .split 3 0x726376838652 2 3 (70890125179713) box12112_16_gram392 box12112_16_gram393
private theorem box12112_16_gram391_checked : box12112_16_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram375_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram391_run box12112_16_gram391_left_eq box12112_16_gram391_right_eq box12112_16_gram392_checked box12112_16_gram393_checked

def box12112_16_gram375 : Tree 12 := .split 3 0x512050636532 2 8 (-91492429629099) box12112_16_gram376 box12112_16_gram391
theorem box12112_16_gram375_checked : box12112_16_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram347_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram375_run box12112_16_gram375_left_eq box12112_16_gram375_right_eq box12112_16_gram376_checked box12112_16_gram391_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
