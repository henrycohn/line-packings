module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_27_gram114_run : box12112_27_gram113_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram113_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram113_left

private def box12112_27_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram113_left 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram114_left : Option (Grid 12) := box12112_27_gram114_leftRows.map Grid.ofRows
private theorem box12112_27_gram114_left_eq : splitChild? row12112Orientation.signs box12112_27_gram113_left 0 0 2 3 (40611498548930) false = box12112_27_gram114_left := by decide +kernel

private def box12112_27_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram113_left 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram114_right : Option (Grid 12) := box12112_27_gram114_rightRows.map Grid.ofRows
private theorem box12112_27_gram114_right_eq : splitChild? row12112Orientation.signs box12112_27_gram113_left 0 0 2 3 (40611498548930) true = box12112_27_gram114_right := by decide +kernel

private theorem box12112_27_gram115_run : box12112_27_gram114_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram114_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram114_left

private def box12112_27_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram114_left 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram115_left : Option (Grid 12) := box12112_27_gram115_leftRows.map Grid.ofRows
private theorem box12112_27_gram115_left_eq : splitChild? row12112Orientation.signs box12112_27_gram114_left 0 0 3 6 (-38353278161707) false = box12112_27_gram115_left := by decide +kernel

private def box12112_27_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram114_left 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram115_right : Option (Grid 12) := box12112_27_gram115_rightRows.map Grid.ofRows
private theorem box12112_27_gram115_right_eq : splitChild? row12112Orientation.signs box12112_27_gram114_left 0 0 3 6 (-38353278161707) true = box12112_27_gram115_right := by decide +kernel

private def box12112_27_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram115_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_27_gram116_run0 : Option (Grid 12) := box12112_27_gram116_run0Rows.map Grid.ofRows
private theorem box12112_27_gram116_run0_eq : (box12112_27_gram115_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_27_gram116_run0 := by decide +kernel

private theorem box12112_27_gram116_run : box12112_27_gram115_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_27_gram116_run0 :=
  box12112_27_gram116_run0_eq

private def box12112_27_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram116_run0 0 0 2 8 (-150138430306357) false).map Grid.toRows)
private def box12112_27_gram116_left : Option (Grid 12) := box12112_27_gram116_leftRows.map Grid.ofRows
private theorem box12112_27_gram116_left_eq : splitChild? row12112Orientation.signs box12112_27_gram116_run0 0 0 2 8 (-150138430306357) false = box12112_27_gram116_left := by decide +kernel

private def box12112_27_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram116_run0 0 0 2 8 (-150138430306357) true).map Grid.toRows)
private def box12112_27_gram116_right : Option (Grid 12) := box12112_27_gram116_rightRows.map Grid.ofRows
private theorem box12112_27_gram116_right_eq : splitChild? row12112Orientation.signs box12112_27_gram116_run0 0 0 2 8 (-150138430306357) true = box12112_27_gram116_right := by decide +kernel

private def box12112_27_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram116_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_27_gram117_run0 : Option (Grid 12) := box12112_27_gram117_run0Rows.map Grid.ofRows
private theorem box12112_27_gram117_run0_eq : (box12112_27_gram116_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_27_gram117_run0 := by decide +kernel

private theorem box12112_27_gram117_run : box12112_27_gram116_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_27_gram117_run0 :=
  box12112_27_gram117_run0_eq

private def box12112_27_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram117_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram117_left : Option (Grid 12) := box12112_27_gram117_leftRows.map Grid.ofRows
private theorem box12112_27_gram117_left_eq : splitChild? row12112Orientation.signs box12112_27_gram117_run0 0 0 2 3 (34420791643567) false = box12112_27_gram117_left := by decide +kernel

private def box12112_27_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram117_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram117_right : Option (Grid 12) := box12112_27_gram117_rightRows.map Grid.ofRows
private theorem box12112_27_gram117_right_eq : splitChild? row12112Orientation.signs box12112_27_gram117_run0 0 0 2 3 (34420791643567) true = box12112_27_gram117_right := by decide +kernel

private def box12112_27_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram117_left.bind (run row12112Orientation.signs 10 0xa194713291767683728391728632713261322130))).map Grid.toRows)
private def box12112_27_gram118_run0 : Option (Grid 12) := box12112_27_gram118_run0Rows.map Grid.ofRows
private theorem box12112_27_gram118_run0_eq : (box12112_27_gram117_left.bind (run row12112Orientation.signs 10 0xa194713291767683728391728632713261322130)) = box12112_27_gram118_run0 := by decide +kernel

private theorem box12112_27_gram118_run : box12112_27_gram117_left.bind (run row12112Orientation.signs 10 0xa194713291767683728391728632713261322130) = box12112_27_gram118_run0 :=
  box12112_27_gram118_run0_eq

private def box12112_27_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram118_run0 0 0 3 6 (-44241689209261) false).map Grid.toRows)
private def box12112_27_gram118_left : Option (Grid 12) := box12112_27_gram118_leftRows.map Grid.ofRows
private theorem box12112_27_gram118_left_eq : splitChild? row12112Orientation.signs box12112_27_gram118_run0 0 0 3 6 (-44241689209261) false = box12112_27_gram118_left := by decide +kernel

private def box12112_27_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram118_run0 0 0 3 6 (-44241689209261) true).map Grid.toRows)
private def box12112_27_gram118_right : Option (Grid 12) := box12112_27_gram118_rightRows.map Grid.ofRows
private theorem box12112_27_gram118_right_eq : splitChild? row12112Orientation.signs box12112_27_gram118_run0 0 0 3 6 (-44241689209261) true = box12112_27_gram118_right := by decide +kernel

private def box12112_27_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram118_left.bind (run row12112Orientation.signs 25 0x3196619391639172728593659265978375839563753265327132619753969176936521639582927161979286768386326532))).map Grid.toRows)
private def box12112_27_gram119_run0 : Option (Grid 12) := box12112_27_gram119_run0Rows.map Grid.ofRows
private theorem box12112_27_gram119_run0_eq : (box12112_27_gram118_left.bind (run row12112Orientation.signs 25 0x3196619391639172728593659265978375839563753265327132619753969176936521639582927161979286768386326532)) = box12112_27_gram119_run0 := by decide +kernel

private theorem box12112_27_gram119_run : box12112_27_gram118_left.bind (run row12112Orientation.signs 25 0x3196619391639172728593659265978375839563753265327132619753969176936521639582927161979286768386326532) = box12112_27_gram119_run0 :=
  box12112_27_gram119_run0_eq

def box12112_27_gram119 : Tree 12 := .close 25 0x3196619391639172728593659265978375839563753265327132619753969176936521639582927161979286768386326532
private theorem box12112_27_gram119_checked : box12112_27_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram119_run (by decide +kernel)

private def box12112_27_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram118_right.bind (run row12112Orientation.signs 21 0x8491917681639271619791769783936595829271928691768632619776838673b2635062653261326032))).map Grid.toRows)
private def box12112_27_gram120_run0 : Option (Grid 12) := box12112_27_gram120_run0Rows.map Grid.ofRows
private theorem box12112_27_gram120_run0_eq : (box12112_27_gram118_right.bind (run row12112Orientation.signs 21 0x8491917681639271619791769783936595829271928691768632619776838673b2635062653261326032)) = box12112_27_gram120_run0 := by decide +kernel

private theorem box12112_27_gram120_run : box12112_27_gram118_right.bind (run row12112Orientation.signs 21 0x8491917681639271619791769783936595829271928691768632619776838673b2635062653261326032) = box12112_27_gram120_run0 :=
  box12112_27_gram120_run0_eq

private def box12112_27_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram120_run0 0 0 2 8 (-155395662809602) false).map Grid.toRows)
private def box12112_27_gram120_left : Option (Grid 12) := box12112_27_gram120_leftRows.map Grid.ofRows
private theorem box12112_27_gram120_left_eq : splitChild? row12112Orientation.signs box12112_27_gram120_run0 0 0 2 8 (-155395662809602) false = box12112_27_gram120_left := by decide +kernel

private def box12112_27_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram120_run0 0 0 2 8 (-155395662809602) true).map Grid.toRows)
private def box12112_27_gram120_right : Option (Grid 12) := box12112_27_gram120_rightRows.map Grid.ofRows
private theorem box12112_27_gram120_right_eq : splitChild? row12112Orientation.signs box12112_27_gram120_run0 0 0 2 8 (-155395662809602) true = box12112_27_gram120_right := by decide +kernel

private def box12112_27_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram120_left.bind (run row12112Orientation.signs 32 0x91a4a174a764a163a653a64353927192a3729172a742a6327632743264327291a341423197214321421074ba439872984298a3b761972197a285a8759783b483b873926391637592b372a1729172936276327132927143616431a7218490648043987298219791769365906597839563b26392639582b372a17265327132849143914081903160314031439861979286b376b2769176a285936576837283816395825382508286328032))).map Grid.toRows)
private def box12112_27_gram121_run0 : Option (Grid 12) := box12112_27_gram121_run0Rows.map Grid.ofRows
private theorem box12112_27_gram121_run0_eq : (box12112_27_gram120_left.bind (run row12112Orientation.signs 32 0x91a4a174a764a163a653a64353927192a3729172a742a6327632743264327291a341423197214321421074ba439872984298a3b761972197a285a8759783b483b873926391637592b372a1729172936276327132927143616431a7218490648043987298219791769365906597839563b26392639582b372a17265327132849143914081903160314031439861979286b376b2769176a285936576837283816395825382508286328032)) = box12112_27_gram121_run0 := by decide +kernel

private def box12112_27_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram121_run0.bind (run row12112Orientation.signs 32 0x91a4a174a764a163a653a64353927192a3729172a742a6327632743264327291a341423197214321421074ba439872984298a3b761972197a285a8759783b483b873926391637592b372a1729172936276327132927143616431a7218490648043987298219791769365))).map Grid.toRows)
private def box12112_27_gram121_run32 : Option (Grid 12) := box12112_27_gram121_run32Rows.map Grid.ofRows
private theorem box12112_27_gram121_run32_eq : (box12112_27_gram121_run0.bind (run row12112Orientation.signs 32 0x91a4a174a764a163a653a64353927192a3729172a742a6327632743264327291a341423197214321421074ba439872984298a3b761972197a285a8759783b483b873926391637592b372a1729172936276327132927143616431a7218490648043987298219791769365)) = box12112_27_gram121_run32 := by decide +kernel

private def box12112_27_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram121_run32.bind (run row12112Orientation.signs 21 0x91a4a174a764a163a653a64353927192a3729172a742a6327632743264327291a3414231972143214210))).map Grid.toRows)
private def box12112_27_gram121_run64 : Option (Grid 12) := box12112_27_gram121_run64Rows.map Grid.ofRows
private theorem box12112_27_gram121_run64_eq : (box12112_27_gram121_run32.bind (run row12112Orientation.signs 21 0x91a4a174a764a163a653a64353927192a3729172a742a6327632743264327291a3414231972143214210)) = box12112_27_gram121_run64 := by decide +kernel

private theorem box12112_27_gram121_run : box12112_27_gram120_left.bind (run row12112Orientation.signs 85 0x91a4a174a764a163a653a64353927192a3729172a742a6327632743264327291a341423197214321421074ba439872984298a3b761972197a285a8759783b483b873926391637592b372a1729172936276327132927143616431a7218490648043987298219791769365906597839563b26392639582b372a17265327132849143914081903160314031439861979286b376b2769176a285936576837283816395825382508286328032) = box12112_27_gram121_run64 :=
  run_from_eq row12112Orientation.signs 32 53 0x91a4a174a764a163a653a64353927192a3729172a742a6327632743264327291a341423197214321421074ba439872984298a3b761972197a285a8759783b483b873926391637592b372a1729172936276327132927143616431a7218490648043987298219791769365906597839563b26392639582b372a17265327132849143914081903160314031439861979286b376b2769176a285936576837283816395825382508286328032 box12112_27_gram121_run0_eq (run_from_eq row12112Orientation.signs 32 21 0x91a4a174a764a163a653a64353927192a3729172a742a6327632743264327291a341423197214321421074ba439872984298a3b761972197a285a8759783b483b873926391637592b372a1729172936276327132927143616431a7218490648043987298219791769365 box12112_27_gram121_run32_eq (box12112_27_gram121_run64_eq))

def box12112_27_gram121 : Tree 12 := .close 85 0x91a4a174a764a163a653a64353927192a3729172a742a6327632743264327291a341423197214321421074ba439872984298a3b761972197a285a8759783b483b873926391637592b372a1729172936276327132927143616431a7218490648043987298219791769365906597839563b26392639582b372a17265327132849143914081903160314031439861979286b376b2769176a285936576837283816395825382508286328032
private theorem box12112_27_gram121_checked : box12112_27_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram121_run (by decide +kernel)

private def box12112_27_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram120_right.bind (run row12112Orientation.signs 14 0x91639172936271326132927121303296928693659283728353828632))).map Grid.toRows)
private def box12112_27_gram122_run0 : Option (Grid 12) := box12112_27_gram122_run0Rows.map Grid.ofRows
private theorem box12112_27_gram122_run0_eq : (box12112_27_gram120_right.bind (run row12112Orientation.signs 14 0x91639172936271326132927121303296928693659283728353828632)) = box12112_27_gram122_run0 := by decide +kernel

private theorem box12112_27_gram122_run : box12112_27_gram120_right.bind (run row12112Orientation.signs 14 0x91639172936271326132927121303296928693659283728353828632) = box12112_27_gram122_run0 :=
  box12112_27_gram122_run0_eq

def box12112_27_gram122 : Tree 12 := .close 14 0x91639172936271326132927121303296928693659283728353828632
private theorem box12112_27_gram122_checked : box12112_27_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram122_run (by decide +kernel)

def box12112_27_gram120 : Tree 12 := .split 21 0x8491917681639271619791769783936595829271928691768632619776838673b2635062653261326032 2 8 (-155395662809602) box12112_27_gram121 box12112_27_gram122
private theorem box12112_27_gram120_checked : box12112_27_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram118_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram120_run box12112_27_gram120_left_eq box12112_27_gram120_right_eq box12112_27_gram121_checked box12112_27_gram122_checked

def box12112_27_gram118 : Tree 12 := .split 10 0xa194713291767683728391728632713261322130 3 6 (-44241689209261) box12112_27_gram119 box12112_27_gram120
private theorem box12112_27_gram118_checked : box12112_27_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram117_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram118_run box12112_27_gram118_left_eq box12112_27_gram118_right_eq box12112_27_gram119_checked box12112_27_gram120_checked

private def box12112_27_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram117_right.bind (run row12112Orientation.signs 7 0x6197719676839172863261322130))).map Grid.toRows)
private def box12112_27_gram123_run0 : Option (Grid 12) := box12112_27_gram123_run0Rows.map Grid.ofRows
private theorem box12112_27_gram123_run0_eq : (box12112_27_gram117_right.bind (run row12112Orientation.signs 7 0x6197719676839172863261322130)) = box12112_27_gram123_run0 := by decide +kernel

private theorem box12112_27_gram123_run : box12112_27_gram117_right.bind (run row12112Orientation.signs 7 0x6197719676839172863261322130) = box12112_27_gram123_run0 :=
  box12112_27_gram123_run0_eq

def box12112_27_gram123 : Tree 12 := .close 7 0x6197719676839172863261322130
private theorem box12112_27_gram123_checked : box12112_27_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram117_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram123_run (by decide +kernel)

def box12112_27_gram117 : Tree 12 := .split 3 0x928672838632 2 3 (34420791643567) box12112_27_gram118 box12112_27_gram123
private theorem box12112_27_gram117_checked : box12112_27_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram116_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram117_run box12112_27_gram117_left_eq box12112_27_gram117_right_eq box12112_27_gram118_checked box12112_27_gram123_checked

private def box12112_27_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram116_right.bind (run row12112Orientation.signs 8 0x93659582917265329271928672838632))).map Grid.toRows)
private def box12112_27_gram124_run0 : Option (Grid 12) := box12112_27_gram124_run0Rows.map Grid.ofRows
private theorem box12112_27_gram124_run0_eq : (box12112_27_gram116_right.bind (run row12112Orientation.signs 8 0x93659582917265329271928672838632)) = box12112_27_gram124_run0 := by decide +kernel

private theorem box12112_27_gram124_run : box12112_27_gram116_right.bind (run row12112Orientation.signs 8 0x93659582917265329271928672838632) = box12112_27_gram124_run0 :=
  box12112_27_gram124_run0_eq

private def box12112_27_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram124_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram124_left : Option (Grid 12) := box12112_27_gram124_leftRows.map Grid.ofRows
private theorem box12112_27_gram124_left_eq : splitChild? row12112Orientation.signs box12112_27_gram124_run0 0 0 2 3 (34420791643567) false = box12112_27_gram124_left := by decide +kernel

private def box12112_27_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram124_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram124_right : Option (Grid 12) := box12112_27_gram124_rightRows.map Grid.ofRows
private theorem box12112_27_gram124_right_eq : splitChild? row12112Orientation.signs box12112_27_gram124_run0 0 0 2 3 (34420791643567) true = box12112_27_gram124_right := by decide +kernel

private def box12112_27_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram124_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b563b263b063b372b832b532a051a194b263b163b3729172a05297838073b2635163b3729362506265327132513270329286b27676839283728381635382863261326032503292712130))).map Grid.toRows)
private def box12112_27_gram125_run0 : Option (Grid 12) := box12112_27_gram125_run0Rows.map Grid.ofRows
private theorem box12112_27_gram125_run0_eq : (box12112_27_gram124_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b563b263b063b372b832b532a051a194b263b163b3729172a05297838073b2635163b3729362506265327132513270329286b27676839283728381635382863261326032503292712130)) = box12112_27_gram125_run0 := by decide +kernel

private def box12112_27_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram125_run0.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b563b263b063b372b832))).map Grid.toRows)
private def box12112_27_gram125_run32 : Option (Grid 12) := box12112_27_gram125_run32Rows.map Grid.ofRows
private theorem box12112_27_gram125_run32_eq : (box12112_27_gram125_run0.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b563b263b063b372b832)) = box12112_27_gram125_run32 := by decide +kernel

private theorem box12112_27_gram125_run : box12112_27_gram124_left.bind (run row12112Orientation.signs 47 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b563b263b063b372b832b532a051a194b263b163b3729172a05297838073b2635163b3729362506265327132513270329286b27676839283728381635382863261326032503292712130) = box12112_27_gram125_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b563b263b063b372b832b532a051a194b263b163b3729172a05297838073b2635163b3729362506265327132513270329286b27676839283728381635382863261326032503292712130 box12112_27_gram125_run0_eq (box12112_27_gram125_run32_eq)

def box12112_27_gram125 : Tree 12 := .close 47 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b563b263b063b372b832b532a051a194b263b163b3729172a05297838073b2635163b3729362506265327132513270329286b27676839283728381635382863261326032503292712130
private theorem box12112_27_gram125_checked : box12112_27_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram124_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram125_run (by decide +kernel)

private def box12112_27_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram124_right.bind (run row12112Orientation.signs 7 0x8296926393629271863271322130))).map Grid.toRows)
private def box12112_27_gram126_run0 : Option (Grid 12) := box12112_27_gram126_run0Rows.map Grid.ofRows
private theorem box12112_27_gram126_run0_eq : (box12112_27_gram124_right.bind (run row12112Orientation.signs 7 0x8296926393629271863271322130)) = box12112_27_gram126_run0 := by decide +kernel

private theorem box12112_27_gram126_run : box12112_27_gram124_right.bind (run row12112Orientation.signs 7 0x8296926393629271863271322130) = box12112_27_gram126_run0 :=
  box12112_27_gram126_run0_eq

def box12112_27_gram126 : Tree 12 := .close 7 0x8296926393629271863271322130
private theorem box12112_27_gram126_checked : box12112_27_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram126_run (by decide +kernel)

def box12112_27_gram124 : Tree 12 := .split 8 0x93659582917265329271928672838632 2 3 (34420791643567) box12112_27_gram125 box12112_27_gram126
private theorem box12112_27_gram124_checked : box12112_27_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram116_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram124_run box12112_27_gram124_left_eq box12112_27_gram124_right_eq box12112_27_gram125_checked box12112_27_gram126_checked

def box12112_27_gram116 : Tree 12 := .split 1 0x8673 2 8 (-150138430306357) box12112_27_gram117 box12112_27_gram124
private theorem box12112_27_gram116_checked : box12112_27_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram115_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram116_run box12112_27_gram116_left_eq box12112_27_gram116_right_eq box12112_27_gram117_checked box12112_27_gram124_checked

private def box12112_27_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram115_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_27_gram127_run0 : Option (Grid 12) := box12112_27_gram127_run0Rows.map Grid.ofRows
private theorem box12112_27_gram127_run0_eq : (box12112_27_gram115_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_27_gram127_run0 := by decide +kernel

private theorem box12112_27_gram127_run : box12112_27_gram115_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_27_gram127_run0 :=
  box12112_27_gram127_run0_eq

private def box12112_27_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram127_run0 0 0 2 8 (-150138430306357) false).map Grid.toRows)
private def box12112_27_gram127_left : Option (Grid 12) := box12112_27_gram127_leftRows.map Grid.ofRows
private theorem box12112_27_gram127_left_eq : splitChild? row12112Orientation.signs box12112_27_gram127_run0 0 0 2 8 (-150138430306357) false = box12112_27_gram127_left := by decide +kernel

private def box12112_27_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram127_run0 0 0 2 8 (-150138430306357) true).map Grid.toRows)
private def box12112_27_gram127_right : Option (Grid 12) := box12112_27_gram127_rightRows.map Grid.ofRows
private theorem box12112_27_gram127_right_eq : splitChild? row12112Orientation.signs box12112_27_gram127_run0 0 0 2 8 (-150138430306357) true = box12112_27_gram127_right := by decide +kernel

private def box12112_27_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram127_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_27_gram128_run0 : Option (Grid 12) := box12112_27_gram128_run0Rows.map Grid.ofRows
private theorem box12112_27_gram128_run0_eq : (box12112_27_gram127_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_27_gram128_run0 := by decide +kernel

private theorem box12112_27_gram128_run : box12112_27_gram127_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_27_gram128_run0 :=
  box12112_27_gram128_run0_eq

private def box12112_27_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram128_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram128_left : Option (Grid 12) := box12112_27_gram128_leftRows.map Grid.ofRows
private theorem box12112_27_gram128_left_eq : splitChild? row12112Orientation.signs box12112_27_gram128_run0 0 0 2 3 (34420791643567) false = box12112_27_gram128_left := by decide +kernel

private def box12112_27_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram128_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram128_right : Option (Grid 12) := box12112_27_gram128_rightRows.map Grid.ofRows
private theorem box12112_27_gram128_right_eq : splitChild? row12112Orientation.signs box12112_27_gram128_run0 0 0 2 3 (34420791643567) true = box12112_27_gram128_right := by decide +kernel

private def box12112_27_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram128_left.bind (run row12112Orientation.signs 4 0x7283865265322130))).map Grid.toRows)
private def box12112_27_gram129_run0 : Option (Grid 12) := box12112_27_gram129_run0Rows.map Grid.ofRows
private theorem box12112_27_gram129_run0_eq : (box12112_27_gram128_left.bind (run row12112Orientation.signs 4 0x7283865265322130)) = box12112_27_gram129_run0 := by decide +kernel

private theorem box12112_27_gram129_run : box12112_27_gram128_left.bind (run row12112Orientation.signs 4 0x7283865265322130) = box12112_27_gram129_run0 :=
  box12112_27_gram129_run0_eq

private def box12112_27_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram129_run0 0 0 3 6 (-32464867114153) false).map Grid.toRows)
private def box12112_27_gram129_left : Option (Grid 12) := box12112_27_gram129_leftRows.map Grid.ofRows
private theorem box12112_27_gram129_left_eq : splitChild? row12112Orientation.signs box12112_27_gram129_run0 0 0 3 6 (-32464867114153) false = box12112_27_gram129_left := by decide +kernel

private def box12112_27_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram129_run0 0 0 3 6 (-32464867114153) true).map Grid.toRows)
private def box12112_27_gram129_right : Option (Grid 12) := box12112_27_gram129_rightRows.map Grid.ofRows
private theorem box12112_27_gram129_right_eq : splitChild? row12112Orientation.signs box12112_27_gram129_run0 0 0 3 6 (-32464867114153) true = box12112_27_gram129_right := by decide +kernel

private def box12112_27_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram129_left.bind (run row12112Orientation.signs 6 0x917281635062863261326032))).map Grid.toRows)
private def box12112_27_gram130_run0 : Option (Grid 12) := box12112_27_gram130_run0Rows.map Grid.ofRows
private theorem box12112_27_gram130_run0_eq : (box12112_27_gram129_left.bind (run row12112Orientation.signs 6 0x917281635062863261326032)) = box12112_27_gram130_run0 := by decide +kernel

private theorem box12112_27_gram130_run : box12112_27_gram129_left.bind (run row12112Orientation.signs 6 0x917281635062863261326032) = box12112_27_gram130_run0 :=
  box12112_27_gram130_run0_eq

private def box12112_27_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram130_run0 0 0 2 8 (-155395662809602) false).map Grid.toRows)
private def box12112_27_gram130_left : Option (Grid 12) := box12112_27_gram130_leftRows.map Grid.ofRows
private theorem box12112_27_gram130_left_eq : splitChild? row12112Orientation.signs box12112_27_gram130_run0 0 0 2 8 (-155395662809602) false = box12112_27_gram130_left := by decide +kernel

private def box12112_27_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram130_run0 0 0 2 8 (-155395662809602) true).map Grid.toRows)
private def box12112_27_gram130_right : Option (Grid 12) := box12112_27_gram130_rightRows.map Grid.ofRows
private theorem box12112_27_gram130_right_eq : splitChild? row12112Orientation.signs box12112_27_gram130_run0 0 0 2 8 (-155395662809602) true = box12112_27_gram130_right := by decide +kernel

private def box12112_27_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram130_left.bind (run row12112Orientation.signs 32 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582b372713264819271a341a7214321849043986194b263426381632163713264814081436184906480428043104398a3b76197936590659783816321639582b372849140819271907140314398619793659065a194b26381639582a17291726532713270328491927161979286b3769176a2857683728381635382508286328032))).map Grid.toRows)
private def box12112_27_gram131_run0 : Option (Grid 12) := box12112_27_gram131_run0Rows.map Grid.ofRows
private theorem box12112_27_gram131_run0_eq : (box12112_27_gram130_left.bind (run row12112Orientation.signs 32 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582b372713264819271a341a7214321849043986194b263426381632163713264814081436184906480428043104398a3b76197936590659783816321639582b372849140819271907140314398619793659065a194b26381639582a17291726532713270328491927161979286b3769176a2857683728381635382508286328032)) = box12112_27_gram131_run0 := by decide +kernel

private def box12112_27_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram131_run0.bind (run row12112Orientation.signs 32 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582b372713264819271a341a7214321849043986194b263426381632163713264814081436184906480428043104398a3b76197936590659783816321639582b372))).map Grid.toRows)
private def box12112_27_gram131_run32 : Option (Grid 12) := box12112_27_gram131_run32Rows.map Grid.ofRows
private theorem box12112_27_gram131_run32_eq : (box12112_27_gram131_run0.bind (run row12112Orientation.signs 32 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582b372713264819271a341a7214321849043986194b263426381632163713264814081436184906480428043104398a3b76197936590659783816321639582b372)) = box12112_27_gram131_run32 := by decide +kernel

private def box12112_27_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram131_run32.bind (run row12112Orientation.signs 32 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582))).map Grid.toRows)
private def box12112_27_gram131_run64 : Option (Grid 12) := box12112_27_gram131_run64Rows.map Grid.ofRows
private theorem box12112_27_gram131_run64_eq : (box12112_27_gram131_run32.bind (run row12112Orientation.signs 32 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582)) = box12112_27_gram131_run64 := by decide +kernel

private def box12112_27_gram131_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram131_run64.bind (run row12112Orientation.signs 5 0xa25454a342a35463a263))).map Grid.toRows)
private def box12112_27_gram131_run96 : Option (Grid 12) := box12112_27_gram131_run96Rows.map Grid.ofRows
private theorem box12112_27_gram131_run96_eq : (box12112_27_gram131_run64.bind (run row12112Orientation.signs 5 0xa25454a342a35463a263)) = box12112_27_gram131_run96 := by decide +kernel

private theorem box12112_27_gram131_run : box12112_27_gram130_left.bind (run row12112Orientation.signs 101 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582b372713264819271a341a7214321849043986194b263426381632163713264814081436184906480428043104398a3b76197936590659783816321639582b372849140819271907140314398619793659065a194b26381639582a17291726532713270328491927161979286b3769176a2857683728381635382508286328032) = box12112_27_gram131_run96 :=
  run_from_eq row12112Orientation.signs 32 69 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582b372713264819271a341a7214321849043986194b263426381632163713264814081436184906480428043104398a3b76197936590659783816321639582b372849140819271907140314398619793659065a194b26381639582a17291726532713270328491927161979286b3769176a2857683728381635382508286328032 box12112_27_gram131_run0_eq (run_from_eq row12112Orientation.signs 32 37 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582b372713264819271a341a7214321849043986194b263426381632163713264814081436184906480428043104398a3b76197936590659783816321639582b372 box12112_27_gram131_run32_eq (run_from_eq row12112Orientation.signs 32 5 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582 box12112_27_gram131_run64_eq (box12112_27_gram131_run96_eq)))

def box12112_27_gram131 : Tree 12 := .close 101 0xa25454a342a35463a2634263a253a6435482a3724372a342a63264324271432174ba42632163a253b432643271324231a721a32143214398a3b79365a1946194a98442632163a2539582b372713264819271a341a7214321849043986194b263426381632163713264814081436184906480428043104398a3b76197936590659783816321639582b372849140819271907140314398619793659065a194b26381639582a17291726532713270328491927161979286b3769176a2857683728381635382508286328032
private theorem box12112_27_gram131_checked : box12112_27_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram130_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram131_run (by decide +kernel)

private def box12112_27_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram130_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b563b1635163b872b372b172a194b863b263b163b3729172b2769276768372836582538286328132))).map Grid.toRows)
private def box12112_27_gram132_run0 : Option (Grid 12) := box12112_27_gram132_run0Rows.map Grid.ofRows
private theorem box12112_27_gram132_run0_eq : (box12112_27_gram130_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b563b1635163b872b372b172a194b863b263b163b3729172b2769276768372836582538286328132)) = box12112_27_gram132_run0 := by decide +kernel

private theorem box12112_27_gram132_run : box12112_27_gram130_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b563b1635163b872b372b172a194b863b263b163b3729172b2769276768372836582538286328132) = box12112_27_gram132_run0 :=
  box12112_27_gram132_run0_eq

def box12112_27_gram132 : Tree 12 := .close 24 0x51baa1b8a8b5b1a5b563b1635163b872b372b172a194b863b263b163b3729172b2769276768372836582538286328132
private theorem box12112_27_gram132_checked : box12112_27_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram130_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram132_run (by decide +kernel)

def box12112_27_gram130 : Tree 12 := .split 6 0x917281635062863261326032 2 8 (-155395662809602) box12112_27_gram131 box12112_27_gram132
private theorem box12112_27_gram130_checked : box12112_27_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram129_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram130_run box12112_27_gram130_left_eq box12112_27_gram130_right_eq box12112_27_gram131_checked box12112_27_gram132_checked

private def box12112_27_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram129_right.bind (run row12112Orientation.signs 7 0x8163506286527632653261326032))).map Grid.toRows)
private def box12112_27_gram133_run0 : Option (Grid 12) := box12112_27_gram133_run0Rows.map Grid.ofRows
private theorem box12112_27_gram133_run0_eq : (box12112_27_gram129_right.bind (run row12112Orientation.signs 7 0x8163506286527632653261326032)) = box12112_27_gram133_run0 := by decide +kernel

private theorem box12112_27_gram133_run : box12112_27_gram129_right.bind (run row12112Orientation.signs 7 0x8163506286527632653261326032) = box12112_27_gram133_run0 :=
  box12112_27_gram133_run0_eq

private def box12112_27_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram133_run0 0 0 2 8 (-155395662809602) false).map Grid.toRows)
private def box12112_27_gram133_left : Option (Grid 12) := box12112_27_gram133_leftRows.map Grid.ofRows
private theorem box12112_27_gram133_left_eq : splitChild? row12112Orientation.signs box12112_27_gram133_run0 0 0 2 8 (-155395662809602) false = box12112_27_gram133_left := by decide +kernel

private def box12112_27_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram133_run0 0 0 2 8 (-155395662809602) true).map Grid.toRows)
private def box12112_27_gram133_right : Option (Grid 12) := box12112_27_gram133_rightRows.map Grid.ofRows
private theorem box12112_27_gram133_right_eq : splitChild? row12112Orientation.signs box12112_27_gram133_run0 0 0 2 8 (-155395662809602) true = box12112_27_gram133_right := by decide +kernel

private def box12112_27_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram133_left.bind (run row12112Orientation.signs 32 0x825442636453435253424321849054ba9065b56342632163b372b4326481408143614231432164804398429693656194b26381639582b3726481408192718490619790659783b263b37240819071403143989365b26381639582b372849192716197b26391726532713270329286b37690657683728381635382508286328032))).map Grid.toRows)
private def box12112_27_gram134_run0 : Option (Grid 12) := box12112_27_gram134_run0Rows.map Grid.ofRows
private theorem box12112_27_gram134_run0_eq : (box12112_27_gram133_left.bind (run row12112Orientation.signs 32 0x825442636453435253424321849054ba9065b56342632163b372b4326481408143614231432164804398429693656194b26381639582b3726481408192718490619790659783b263b37240819071403143989365b26381639582b372849192716197b26391726532713270329286b37690657683728381635382508286328032)) = box12112_27_gram134_run0 := by decide +kernel

private def box12112_27_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram134_run0.bind (run row12112Orientation.signs 32 0x825442636453435253424321849054ba9065b56342632163b372b4326481408143614231432164804398429693656194b26381639582b3726481408192718490))).map Grid.toRows)
private def box12112_27_gram134_run32 : Option (Grid 12) := box12112_27_gram134_run32Rows.map Grid.ofRows
private theorem box12112_27_gram134_run32_eq : (box12112_27_gram134_run0.bind (run row12112Orientation.signs 32 0x825442636453435253424321849054ba9065b56342632163b372b4326481408143614231432164804398429693656194b26381639582b3726481408192718490)) = box12112_27_gram134_run32 := by decide +kernel

private theorem box12112_27_gram134_run : box12112_27_gram133_left.bind (run row12112Orientation.signs 64 0x825442636453435253424321849054ba9065b56342632163b372b4326481408143614231432164804398429693656194b26381639582b3726481408192718490619790659783b263b37240819071403143989365b26381639582b372849192716197b26391726532713270329286b37690657683728381635382508286328032) = box12112_27_gram134_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0x825442636453435253424321849054ba9065b56342632163b372b4326481408143614231432164804398429693656194b26381639582b3726481408192718490619790659783b263b37240819071403143989365b26381639582b372849192716197b26391726532713270329286b37690657683728381635382508286328032 box12112_27_gram134_run0_eq (box12112_27_gram134_run32_eq)

def box12112_27_gram134 : Tree 12 := .close 64 0x825442636453435253424321849054ba9065b56342632163b372b4326481408143614231432164804398429693656194b26381639582b3726481408192718490619790659783b263b37240819071403143989365b26381639582b372849192716197b26391726532713270329286b37690657683728381635382508286328032
private theorem box12112_27_gram134_checked : box12112_27_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram133_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram134_run (by decide +kernel)

private def box12112_27_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram133_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b1635163b372917265329286b2767683728353828632))).map Grid.toRows)
private def box12112_27_gram135_run0 : Option (Grid 12) := box12112_27_gram135_run0Rows.map Grid.ofRows
private theorem box12112_27_gram135_run0_eq : (box12112_27_gram133_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b1635163b372917265329286b2767683728353828632)) = box12112_27_gram135_run0 := by decide +kernel

private theorem box12112_27_gram135_run : box12112_27_gram133_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b1635163b372917265329286b2767683728353828632) = box12112_27_gram135_run0 :=
  box12112_27_gram135_run0_eq

def box12112_27_gram135 : Tree 12 := .close 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b1635163b372917265329286b2767683728353828632
private theorem box12112_27_gram135_checked : box12112_27_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram133_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram135_run (by decide +kernel)

def box12112_27_gram133 : Tree 12 := .split 7 0x8163506286527632653261326032 2 8 (-155395662809602) box12112_27_gram134 box12112_27_gram135
private theorem box12112_27_gram133_checked : box12112_27_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram129_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram133_run box12112_27_gram133_left_eq box12112_27_gram133_right_eq box12112_27_gram134_checked box12112_27_gram135_checked

def box12112_27_gram129 : Tree 12 := .split 4 0x7283865265322130 3 6 (-32464867114153) box12112_27_gram130 box12112_27_gram133
private theorem box12112_27_gram129_checked : box12112_27_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram128_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram129_run box12112_27_gram129_left_eq box12112_27_gram129_right_eq box12112_27_gram130_checked box12112_27_gram133_checked

private def box12112_27_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram128_right.bind (run row12112Orientation.signs 21 0x619464818621619781967632849161978196917676837283918393628152863281326132513292712130))).map Grid.toRows)
private def box12112_27_gram136_run0 : Option (Grid 12) := box12112_27_gram136_run0Rows.map Grid.ofRows
private theorem box12112_27_gram136_run0_eq : (box12112_27_gram128_right.bind (run row12112Orientation.signs 21 0x619464818621619781967632849161978196917676837283918393628152863281326132513292712130)) = box12112_27_gram136_run0 := by decide +kernel

private theorem box12112_27_gram136_run : box12112_27_gram128_right.bind (run row12112Orientation.signs 21 0x619464818621619781967632849161978196917676837283918393628152863281326132513292712130) = box12112_27_gram136_run0 :=
  box12112_27_gram136_run0_eq

def box12112_27_gram136 : Tree 12 := .close 21 0x619464818621619781967632849161978196917676837283918393628152863281326132513292712130
private theorem box12112_27_gram136_checked : box12112_27_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram136_run (by decide +kernel)

def box12112_27_gram128 : Tree 12 := .split 1 0x7285 2 3 (34420791643567) box12112_27_gram129 box12112_27_gram136
private theorem box12112_27_gram128_checked : box12112_27_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram127_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram128_run box12112_27_gram128_left_eq box12112_27_gram128_right_eq box12112_27_gram129_checked box12112_27_gram136_checked

private def box12112_27_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram127_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b276b16576327283))).map Grid.toRows)
private def box12112_27_gram137_run0 : Option (Grid 12) := box12112_27_gram137_run0Rows.map Grid.ofRows
private theorem box12112_27_gram137_run0_eq : (box12112_27_gram127_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b276b16576327283)) = box12112_27_gram137_run0 := by decide +kernel

private theorem box12112_27_gram137_run : box12112_27_gram127_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b276b16576327283) = box12112_27_gram137_run0 :=
  box12112_27_gram137_run0_eq

private def box12112_27_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram137_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram137_left : Option (Grid 12) := box12112_27_gram137_leftRows.map Grid.ofRows
private theorem box12112_27_gram137_left_eq : splitChild? row12112Orientation.signs box12112_27_gram137_run0 0 0 2 3 (34420791643567) false = box12112_27_gram137_left := by decide +kernel

private def box12112_27_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram137_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram137_right : Option (Grid 12) := box12112_27_gram137_rightRows.map Grid.ofRows
private theorem box12112_27_gram137_right_eq : splitChild? row12112Orientation.signs box12112_27_gram137_run0 0 0 2 3 (34420791643567) true = box12112_27_gram137_right := by decide +kernel

private def box12112_27_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram137_left.bind (run row12112Orientation.signs 32 0x51baa1b8b132a150a0b8a8b5b1a5b832b532a051a194b2635163b063b37291725062a05265327132513292867283b26381635382b37250628632653261328032603250322130))).map Grid.toRows)
private def box12112_27_gram138_run0 : Option (Grid 12) := box12112_27_gram138_run0Rows.map Grid.ofRows
private theorem box12112_27_gram138_run0_eq : (box12112_27_gram137_left.bind (run row12112Orientation.signs 32 0x51baa1b8b132a150a0b8a8b5b1a5b832b532a051a194b2635163b063b37291725062a05265327132513292867283b26381635382b37250628632653261328032603250322130)) = box12112_27_gram138_run0 := by decide +kernel

private def box12112_27_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram138_run0.bind (run row12112Orientation.signs 3 0x51baa1b8b132))).map Grid.toRows)
private def box12112_27_gram138_run32 : Option (Grid 12) := box12112_27_gram138_run32Rows.map Grid.ofRows
private theorem box12112_27_gram138_run32_eq : (box12112_27_gram138_run0.bind (run row12112Orientation.signs 3 0x51baa1b8b132)) = box12112_27_gram138_run32 := by decide +kernel

private theorem box12112_27_gram138_run : box12112_27_gram137_left.bind (run row12112Orientation.signs 35 0x51baa1b8b132a150a0b8a8b5b1a5b832b532a051a194b2635163b063b37291725062a05265327132513292867283b26381635382b37250628632653261328032603250322130) = box12112_27_gram138_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51baa1b8b132a150a0b8a8b5b1a5b832b532a051a194b2635163b063b37291725062a05265327132513292867283b26381635382b37250628632653261328032603250322130 box12112_27_gram138_run0_eq (box12112_27_gram138_run32_eq)

def box12112_27_gram138 : Tree 12 := .close 35 0x51baa1b8b132a150a0b8a8b5b1a5b832b532a051a194b2635163b063b37291725062a05265327132513292867283b26381635382b37250628632653261328032603250322130
private theorem box12112_27_gram138_checked : box12112_27_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram138_run (by decide +kernel)

private def box12112_27_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram137_right.bind (run row12112Orientation.signs 32 0xb194b983b873b372b172b432713272b14391b9614251b32151bab1a5a194b563b263b3729172b96293626532b132713251329271421092867283b2635382b3729172863261322130))).map Grid.toRows)
private def box12112_27_gram139_run0 : Option (Grid 12) := box12112_27_gram139_run0Rows.map Grid.ofRows
private theorem box12112_27_gram139_run0_eq : (box12112_27_gram137_right.bind (run row12112Orientation.signs 32 0xb194b983b873b372b172b432713272b14391b9614251b32151bab1a5a194b563b263b3729172b96293626532b132713251329271421092867283b2635382b3729172863261322130)) = box12112_27_gram139_run0 := by decide +kernel

private def box12112_27_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram139_run0.bind (run row12112Orientation.signs 4 0xb194b983b873b372))).map Grid.toRows)
private def box12112_27_gram139_run32 : Option (Grid 12) := box12112_27_gram139_run32Rows.map Grid.ofRows
private theorem box12112_27_gram139_run32_eq : (box12112_27_gram139_run0.bind (run row12112Orientation.signs 4 0xb194b983b873b372)) = box12112_27_gram139_run32 := by decide +kernel

private theorem box12112_27_gram139_run : box12112_27_gram137_right.bind (run row12112Orientation.signs 36 0xb194b983b873b372b172b432713272b14391b9614251b32151bab1a5a194b563b263b3729172b96293626532b132713251329271421092867283b2635382b3729172863261322130) = box12112_27_gram139_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb194b983b873b372b172b432713272b14391b9614251b32151bab1a5a194b563b263b3729172b96293626532b132713251329271421092867283b2635382b3729172863261322130 box12112_27_gram139_run0_eq (box12112_27_gram139_run32_eq)

def box12112_27_gram139 : Tree 12 := .close 36 0xb194b983b873b372b172b432713272b14391b9614251b32151bab1a5a194b563b263b3729172b96293626532b132713251329271421092867283b2635382b3729172863261322130
private theorem box12112_27_gram139_checked : box12112_27_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram137_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram139_run (by decide +kernel)

def box12112_27_gram137 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b276b16576327283 2 3 (34420791643567) box12112_27_gram138 box12112_27_gram139
private theorem box12112_27_gram137_checked : box12112_27_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram127_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram137_run box12112_27_gram137_left_eq box12112_27_gram137_right_eq box12112_27_gram138_checked box12112_27_gram139_checked

def box12112_27_gram127 : Tree 12 := .split 1 0x8673 2 8 (-150138430306357) box12112_27_gram128 box12112_27_gram137
private theorem box12112_27_gram127_checked : box12112_27_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram115_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram127_run box12112_27_gram127_left_eq box12112_27_gram127_right_eq box12112_27_gram128_checked box12112_27_gram137_checked

def box12112_27_gram115 : Tree 12 := .split 0 0x0 3 6 (-38353278161707) box12112_27_gram116 box12112_27_gram127
private theorem box12112_27_gram115_checked : box12112_27_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram114_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram115_run box12112_27_gram115_left_eq box12112_27_gram115_right_eq box12112_27_gram116_checked box12112_27_gram127_checked

private def box12112_27_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram114_right.bind (run row12112Orientation.signs 11 0x92719172753271327521928672837263863251322130))).map Grid.toRows)
private def box12112_27_gram140_run0 : Option (Grid 12) := box12112_27_gram140_run0Rows.map Grid.ofRows
private theorem box12112_27_gram140_run0_eq : (box12112_27_gram114_right.bind (run row12112Orientation.signs 11 0x92719172753271327521928672837263863251322130)) = box12112_27_gram140_run0 := by decide +kernel

private theorem box12112_27_gram140_run : box12112_27_gram114_right.bind (run row12112Orientation.signs 11 0x92719172753271327521928672837263863251322130) = box12112_27_gram140_run0 :=
  box12112_27_gram140_run0_eq

private def box12112_27_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram140_run0 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram140_left : Option (Grid 12) := box12112_27_gram140_leftRows.map Grid.ofRows
private theorem box12112_27_gram140_left_eq : splitChild? row12112Orientation.signs box12112_27_gram140_run0 0 0 3 6 (-38353278161707) false = box12112_27_gram140_left := by decide +kernel

private def box12112_27_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram140_run0 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram140_right : Option (Grid 12) := box12112_27_gram140_rightRows.map Grid.ofRows
private theorem box12112_27_gram140_right_eq : splitChild? row12112Orientation.signs box12112_27_gram140_run0 0 0 3 6 (-38353278161707) true = box12112_27_gram140_right := by decide +kernel

private def box12112_27_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram140_left.bind (run row12112Orientation.signs 5 0x32988296926393628632))).map Grid.toRows)
private def box12112_27_gram141_run0 : Option (Grid 12) := box12112_27_gram141_run0Rows.map Grid.ofRows
private theorem box12112_27_gram141_run0_eq : (box12112_27_gram140_left.bind (run row12112Orientation.signs 5 0x32988296926393628632)) = box12112_27_gram141_run0 := by decide +kernel

private theorem box12112_27_gram141_run : box12112_27_gram140_left.bind (run row12112Orientation.signs 5 0x32988296926393628632) = box12112_27_gram141_run0 :=
  box12112_27_gram141_run0_eq

def box12112_27_gram141 : Tree 12 := .close 5 0x32988296926393628632
private theorem box12112_27_gram141_checked : box12112_27_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram140_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram141_run (by decide +kernel)

private def box12112_27_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram140_right.bind (run row12112Orientation.signs 7 0x8193936290629286867361326032))).map Grid.toRows)
private def box12112_27_gram142_run0 : Option (Grid 12) := box12112_27_gram142_run0Rows.map Grid.ofRows
private theorem box12112_27_gram142_run0_eq : (box12112_27_gram140_right.bind (run row12112Orientation.signs 7 0x8193936290629286867361326032)) = box12112_27_gram142_run0 := by decide +kernel

private theorem box12112_27_gram142_run : box12112_27_gram140_right.bind (run row12112Orientation.signs 7 0x8193936290629286867361326032) = box12112_27_gram142_run0 :=
  box12112_27_gram142_run0_eq

private def box12112_27_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram142_run0 0 0 2 8 (-150138430306357) false).map Grid.toRows)
private def box12112_27_gram142_left : Option (Grid 12) := box12112_27_gram142_leftRows.map Grid.ofRows
private theorem box12112_27_gram142_left_eq : splitChild? row12112Orientation.signs box12112_27_gram142_run0 0 0 2 8 (-150138430306357) false = box12112_27_gram142_left := by decide +kernel

private def box12112_27_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram142_run0 0 0 2 8 (-150138430306357) true).map Grid.toRows)
private def box12112_27_gram142_right : Option (Grid 12) := box12112_27_gram142_rightRows.map Grid.ofRows
private theorem box12112_27_gram142_right_eq : splitChild? row12112Orientation.signs box12112_27_gram142_run0 0 0 2 8 (-150138430306357) true = box12112_27_gram142_right := by decide +kernel

private def box12112_27_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram142_left.bind (run row12112Orientation.signs 5 0x71967683918386328132))).map Grid.toRows)
private def box12112_27_gram143_run0 : Option (Grid 12) := box12112_27_gram143_run0Rows.map Grid.ofRows
private theorem box12112_27_gram143_run0_eq : (box12112_27_gram142_left.bind (run row12112Orientation.signs 5 0x71967683918386328132)) = box12112_27_gram143_run0 := by decide +kernel

private theorem box12112_27_gram143_run : box12112_27_gram142_left.bind (run row12112Orientation.signs 5 0x71967683918386328132) = box12112_27_gram143_run0 :=
  box12112_27_gram143_run0_eq

def box12112_27_gram143 : Tree 12 := .close 5 0x71967683918386328132
private theorem box12112_27_gram143_checked : box12112_27_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram142_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram143_run (by decide +kernel)

private def box12112_27_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram142_right.bind (run row12112Orientation.signs 32 0x9862927186418690849064806197819692869086768371838063869291728491728140819271907140316198819692868193869291729362713270328491439192719286728591838132))).map Grid.toRows)
private def box12112_27_gram144_run0 : Option (Grid 12) := box12112_27_gram144_run0Rows.map Grid.ofRows
private theorem box12112_27_gram144_run0_eq : (box12112_27_gram142_right.bind (run row12112Orientation.signs 32 0x9862927186418690849064806197819692869086768371838063869291728491728140819271907140316198819692868193869291729362713270328491439192719286728591838132)) = box12112_27_gram144_run0 := by decide +kernel

private def box12112_27_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram144_run0.bind (run row12112Orientation.signs 5 0x98629271864186908490))).map Grid.toRows)
private def box12112_27_gram144_run32 : Option (Grid 12) := box12112_27_gram144_run32Rows.map Grid.ofRows
private theorem box12112_27_gram144_run32_eq : (box12112_27_gram144_run0.bind (run row12112Orientation.signs 5 0x98629271864186908490)) = box12112_27_gram144_run32 := by decide +kernel

private theorem box12112_27_gram144_run : box12112_27_gram142_right.bind (run row12112Orientation.signs 37 0x9862927186418690849064806197819692869086768371838063869291728491728140819271907140316198819692868193869291729362713270328491439192719286728591838132) = box12112_27_gram144_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x9862927186418690849064806197819692869086768371838063869291728491728140819271907140316198819692868193869291729362713270328491439192719286728591838132 box12112_27_gram144_run0_eq (box12112_27_gram144_run32_eq)

def box12112_27_gram144 : Tree 12 := .close 37 0x9862927186418690849064806197819692869086768371838063869291728491728140819271907140316198819692868193869291729362713270328491439192719286728591838132
private theorem box12112_27_gram144_checked : box12112_27_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram142_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram144_run (by decide +kernel)

def box12112_27_gram142 : Tree 12 := .split 7 0x8193936290629286867361326032 2 8 (-150138430306357) box12112_27_gram143 box12112_27_gram144
private theorem box12112_27_gram142_checked : box12112_27_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram140_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram142_run box12112_27_gram142_left_eq box12112_27_gram142_right_eq box12112_27_gram143_checked box12112_27_gram144_checked

def box12112_27_gram140 : Tree 12 := .split 11 0x92719172753271327521928672837263863251322130 3 6 (-38353278161707) box12112_27_gram141 box12112_27_gram142
private theorem box12112_27_gram140_checked : box12112_27_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram140_run box12112_27_gram140_left_eq box12112_27_gram140_right_eq box12112_27_gram141_checked box12112_27_gram142_checked

def box12112_27_gram114 : Tree 12 := .split 0 0x0 2 3 (40611498548930) box12112_27_gram115 box12112_27_gram140
theorem box12112_27_gram114_checked : box12112_27_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram113_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram114_run box12112_27_gram114_left_eq box12112_27_gram114_right_eq box12112_27_gram115_checked box12112_27_gram140_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
