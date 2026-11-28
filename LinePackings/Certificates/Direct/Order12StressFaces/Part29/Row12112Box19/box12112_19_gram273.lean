module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram205_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_19_gram273_run0 : Option (Grid 12) := box12112_19_gram273_run0Rows.map Grid.ofRows
private theorem box12112_19_gram273_run0_eq : (box12112_19_gram205_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_19_gram273_run0 := by decide +kernel

private theorem box12112_19_gram273_run : box12112_19_gram205_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_19_gram273_run0 :=
  box12112_19_gram273_run0_eq

private def box12112_19_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram273_run0 0 0 3 6 (-6617968113910) false).map Grid.toRows)
private def box12112_19_gram273_left : Option (Grid 12) := box12112_19_gram273_leftRows.map Grid.ofRows
private theorem box12112_19_gram273_left_eq : splitChild? row12112Orientation.signs box12112_19_gram273_run0 0 0 3 6 (-6617968113910) false = box12112_19_gram273_left := by decide +kernel

private def box12112_19_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram273_run0 0 0 3 6 (-6617968113910) true).map Grid.toRows)
private def box12112_19_gram273_right : Option (Grid 12) := box12112_19_gram273_rightRows.map Grid.ofRows
private theorem box12112_19_gram273_right_eq : splitChild? row12112Orientation.signs box12112_19_gram273_run0 0 0 3 6 (-6617968113910) true = box12112_19_gram273_right := by decide +kernel

private def box12112_19_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram273_left.bind (run row12112Orientation.signs 9 0x936251329271512086737263506365326032))).map Grid.toRows)
private def box12112_19_gram274_run0 : Option (Grid 12) := box12112_19_gram274_run0Rows.map Grid.ofRows
private theorem box12112_19_gram274_run0_eq : (box12112_19_gram273_left.bind (run row12112Orientation.signs 9 0x936251329271512086737263506365326032)) = box12112_19_gram274_run0 := by decide +kernel

private theorem box12112_19_gram274_run : box12112_19_gram273_left.bind (run row12112Orientation.signs 9 0x936251329271512086737263506365326032) = box12112_19_gram274_run0 :=
  box12112_19_gram274_run0_eq

private def box12112_19_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram274_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram274_left : Option (Grid 12) := box12112_19_gram274_leftRows.map Grid.ofRows
private theorem box12112_19_gram274_left_eq : splitChild? row12112Orientation.signs box12112_19_gram274_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram274_left := by decide +kernel

private def box12112_19_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram274_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram274_right : Option (Grid 12) := box12112_19_gram274_rightRows.map Grid.ofRows
private theorem box12112_19_gram274_right_eq : splitChild? row12112Orientation.signs box12112_19_gram274_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram274_right := by decide +kernel

private def box12112_19_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram274_left.bind (run row12112Orientation.signs 14 0x82968632829686329271829672859271752192867283918386328132))).map Grid.toRows)
private def box12112_19_gram275_run0 : Option (Grid 12) := box12112_19_gram275_run0Rows.map Grid.ofRows
private theorem box12112_19_gram275_run0_eq : (box12112_19_gram274_left.bind (run row12112Orientation.signs 14 0x82968632829686329271829672859271752192867283918386328132)) = box12112_19_gram275_run0 := by decide +kernel

private theorem box12112_19_gram275_run : box12112_19_gram274_left.bind (run row12112Orientation.signs 14 0x82968632829686329271829672859271752192867283918386328132) = box12112_19_gram275_run0 :=
  box12112_19_gram275_run0_eq

def box12112_19_gram275 : Tree 12 := .close 14 0x82968632829686329271829672859271752192867283918386328132
private theorem box12112_19_gram275_checked : box12112_19_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram274_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram275_run (by decide +kernel)

private theorem box12112_19_gram276_run : box12112_19_gram274_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram274_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram274_right

private def box12112_19_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram274_right 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram276_left : Option (Grid 12) := box12112_19_gram276_leftRows.map Grid.ofRows
private theorem box12112_19_gram276_left_eq : splitChild? row12112Orientation.signs box12112_19_gram274_right 0 0 2 3 (64298977038506) false = box12112_19_gram276_left := by decide +kernel

private def box12112_19_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram274_right 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram276_right : Option (Grid 12) := box12112_19_gram276_rightRows.map Grid.ofRows
private theorem box12112_19_gram276_right_eq : splitChild? row12112Orientation.signs box12112_19_gram274_right 0 0 2 3 (64298977038506) true = box12112_19_gram276_right := by decide +kernel

private def box12112_19_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram276_left.bind (run row12112Orientation.signs 5 0x86526532513250322130))).map Grid.toRows)
private def box12112_19_gram277_run0 : Option (Grid 12) := box12112_19_gram277_run0Rows.map Grid.ofRows
private theorem box12112_19_gram277_run0_eq : (box12112_19_gram276_left.bind (run row12112Orientation.signs 5 0x86526532513250322130)) = box12112_19_gram277_run0 := by decide +kernel

private theorem box12112_19_gram277_run : box12112_19_gram276_left.bind (run row12112Orientation.signs 5 0x86526532513250322130) = box12112_19_gram277_run0 :=
  box12112_19_gram277_run0_eq

private def box12112_19_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram277_run0 0 0 3 6 (-18512424242896) false).map Grid.toRows)
private def box12112_19_gram277_left : Option (Grid 12) := box12112_19_gram277_leftRows.map Grid.ofRows
private theorem box12112_19_gram277_left_eq : splitChild? row12112Orientation.signs box12112_19_gram277_run0 0 0 3 6 (-18512424242896) false = box12112_19_gram277_left := by decide +kernel

private def box12112_19_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram277_run0 0 0 3 6 (-18512424242896) true).map Grid.toRows)
private def box12112_19_gram277_right : Option (Grid 12) := box12112_19_gram277_rightRows.map Grid.ofRows
private theorem box12112_19_gram277_right_eq : splitChild? row12112Orientation.signs box12112_19_gram277_run0 0 0 3 6 (-18512424242896) true = box12112_19_gram277_right := by decide +kernel

private def box12112_19_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram277_left.bind (run row12112Orientation.signs 6 0xb26393629062653261326032))).map Grid.toRows)
private def box12112_19_gram278_run0 : Option (Grid 12) := box12112_19_gram278_run0Rows.map Grid.ofRows
private theorem box12112_19_gram278_run0_eq : (box12112_19_gram277_left.bind (run row12112Orientation.signs 6 0xb26393629062653261326032)) = box12112_19_gram278_run0 := by decide +kernel

private theorem box12112_19_gram278_run : box12112_19_gram277_left.bind (run row12112Orientation.signs 6 0xb26393629062653261326032) = box12112_19_gram278_run0 :=
  box12112_19_gram278_run0_eq

private def box12112_19_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram278_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram278_left : Option (Grid 12) := box12112_19_gram278_leftRows.map Grid.ofRows
private theorem box12112_19_gram278_left_eq : splitChild? row12112Orientation.signs box12112_19_gram278_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram278_left := by decide +kernel

private def box12112_19_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram278_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram278_right : Option (Grid 12) := box12112_19_gram278_rightRows.map Grid.ofRows
private theorem box12112_19_gram278_right_eq : splitChild? row12112Orientation.signs box12112_19_gram278_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram278_right := by decide +kernel

private def box12112_19_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram278_left.bind (run row12112Orientation.signs 32 0x81968632813286906198829692869186908681638690906595829562927190717132728575327285918370639362927175219286768372835082805286328132))).map Grid.toRows)
private def box12112_19_gram279_run0 : Option (Grid 12) := box12112_19_gram279_run0Rows.map Grid.ofRows
private theorem box12112_19_gram279_run0_eq : (box12112_19_gram278_left.bind (run row12112Orientation.signs 32 0x81968632813286906198829692869186908681638690906595829562927190717132728575327285918370639362927175219286768372835082805286328132)) = box12112_19_gram279_run0 := by decide +kernel

private theorem box12112_19_gram279_run : box12112_19_gram278_left.bind (run row12112Orientation.signs 32 0x81968632813286906198829692869186908681638690906595829562927190717132728575327285918370639362927175219286768372835082805286328132) = box12112_19_gram279_run0 :=
  box12112_19_gram279_run0_eq

def box12112_19_gram279 : Tree 12 := .close 32 0x81968632813286906198829692869186908681638690906595829562927190717132728575327285918370639362927175219286768372835082805286328132
private theorem box12112_19_gram279_checked : box12112_19_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram278_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram279_run (by decide +kernel)

private def box12112_19_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram278_right.bind (run row12112Orientation.signs 32 0xb873b863b37272b1b271b32186909086b1a5b563b26380636582b372b172907186909065a194b2639582b3729172927190719286b276b16576838063863265327132513270325032728391835382508286528132))).map Grid.toRows)
private def box12112_19_gram280_run0 : Option (Grid 12) := box12112_19_gram280_run0Rows.map Grid.ofRows
private theorem box12112_19_gram280_run0_eq : (box12112_19_gram278_right.bind (run row12112Orientation.signs 32 0xb873b863b37272b1b271b32186909086b1a5b563b26380636582b372b172907186909065a194b2639582b3729172927190719286b276b16576838063863265327132513270325032728391835382508286528132)) = box12112_19_gram280_run0 := by decide +kernel

private def box12112_19_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram280_run0.bind (run row12112Orientation.signs 10 0xb873b863b37272b1b271b32186909086b1a5b563))).map Grid.toRows)
private def box12112_19_gram280_run32 : Option (Grid 12) := box12112_19_gram280_run32Rows.map Grid.ofRows
private theorem box12112_19_gram280_run32_eq : (box12112_19_gram280_run0.bind (run row12112Orientation.signs 10 0xb873b863b37272b1b271b32186909086b1a5b563)) = box12112_19_gram280_run32 := by decide +kernel

private theorem box12112_19_gram280_run : box12112_19_gram278_right.bind (run row12112Orientation.signs 42 0xb873b863b37272b1b271b32186909086b1a5b563b26380636582b372b172907186909065a194b2639582b3729172927190719286b276b16576838063863265327132513270325032728391835382508286528132) = box12112_19_gram280_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb873b863b37272b1b271b32186909086b1a5b563b26380636582b372b172907186909065a194b2639582b3729172927190719286b276b16576838063863265327132513270325032728391835382508286528132 box12112_19_gram280_run0_eq (box12112_19_gram280_run32_eq)

def box12112_19_gram280 : Tree 12 := .close 42 0xb873b863b37272b1b271b32186909086b1a5b563b26380636582b372b172907186909065a194b2639582b3729172927190719286b276b16576838063863265327132513270325032728391835382508286528132
private theorem box12112_19_gram280_checked : box12112_19_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram280_run (by decide +kernel)

def box12112_19_gram278 : Tree 12 := .split 6 0xb26393629062653261326032 2 8 (-127148088925997) box12112_19_gram279 box12112_19_gram280
private theorem box12112_19_gram278_checked : box12112_19_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram277_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram278_run box12112_19_gram278_left_eq box12112_19_gram278_right_eq box12112_19_gram279_checked box12112_19_gram280_checked

private def box12112_19_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram277_right.bind (run row12112Orientation.signs 4 0x9362906261326032))).map Grid.toRows)
private def box12112_19_gram281_run0 : Option (Grid 12) := box12112_19_gram281_run0Rows.map Grid.ofRows
private theorem box12112_19_gram281_run0_eq : (box12112_19_gram277_right.bind (run row12112Orientation.signs 4 0x9362906261326032)) = box12112_19_gram281_run0 := by decide +kernel

private theorem box12112_19_gram281_run : box12112_19_gram277_right.bind (run row12112Orientation.signs 4 0x9362906261326032) = box12112_19_gram281_run0 :=
  box12112_19_gram281_run0_eq

private def box12112_19_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram281_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram281_left : Option (Grid 12) := box12112_19_gram281_leftRows.map Grid.ofRows
private theorem box12112_19_gram281_left_eq : splitChild? row12112Orientation.signs box12112_19_gram281_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram281_left := by decide +kernel

private def box12112_19_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram281_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram281_right : Option (Grid 12) := box12112_19_gram281_rightRows.map Grid.ofRows
private theorem box12112_19_gram281_right_eq : splitChild? row12112Orientation.signs box12112_19_gram281_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram281_right := by decide +kernel

private def box12112_19_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram281_left.bind (run row12112Orientation.signs 11 0x71327285752172857063752176837283918386328132))).map Grid.toRows)
private def box12112_19_gram282_run0 : Option (Grid 12) := box12112_19_gram282_run0Rows.map Grid.ofRows
private theorem box12112_19_gram282_run0_eq : (box12112_19_gram281_left.bind (run row12112Orientation.signs 11 0x71327285752172857063752176837283918386328132)) = box12112_19_gram282_run0 := by decide +kernel

private theorem box12112_19_gram282_run : box12112_19_gram281_left.bind (run row12112Orientation.signs 11 0x71327285752172857063752176837283918386328132) = box12112_19_gram282_run0 :=
  box12112_19_gram282_run0_eq

private def box12112_19_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram282_run0 0 0 2 3 (57559367602216) false).map Grid.toRows)
private def box12112_19_gram282_left : Option (Grid 12) := box12112_19_gram282_leftRows.map Grid.ofRows
private theorem box12112_19_gram282_left_eq : splitChild? row12112Orientation.signs box12112_19_gram282_run0 0 0 2 3 (57559367602216) false = box12112_19_gram282_left := by decide +kernel

private def box12112_19_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram282_run0 0 0 2 3 (57559367602216) true).map Grid.toRows)
private def box12112_19_gram282_right : Option (Grid 12) := box12112_19_gram282_rightRows.map Grid.ofRows
private theorem box12112_19_gram282_right_eq : splitChild? row12112Orientation.signs box12112_19_gram282_run0 0 0 2 3 (57559367602216) true = box12112_19_gram282_right := by decide +kernel

private def box12112_19_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram282_left.bind (run row12112Orientation.signs 29 0x84918461869061988196908690659183806395829362813290718690928690628652815280528632653271326132513270326032503290712130))).map Grid.toRows)
private def box12112_19_gram283_run0 : Option (Grid 12) := box12112_19_gram283_run0Rows.map Grid.ofRows
private theorem box12112_19_gram283_run0_eq : (box12112_19_gram282_left.bind (run row12112Orientation.signs 29 0x84918461869061988196908690659183806395829362813290718690928690628652815280528632653271326132513270326032503290712130)) = box12112_19_gram283_run0 := by decide +kernel

private theorem box12112_19_gram283_run : box12112_19_gram282_left.bind (run row12112Orientation.signs 29 0x84918461869061988196908690659183806395829362813290718690928690628652815280528632653271326132513270326032503290712130) = box12112_19_gram283_run0 :=
  box12112_19_gram283_run0_eq

def box12112_19_gram283 : Tree 12 := .close 29 0x84918461869061988196908690659183806395829362813290718690928690628652815280528632653271326132513270326032503290712130
private theorem box12112_19_gram283_checked : box12112_19_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram283_run (by decide +kernel)

private def box12112_19_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram282_right.bind (run row12112Orientation.signs 7 0x8296928686528632653292712130))).map Grid.toRows)
private def box12112_19_gram284_run0 : Option (Grid 12) := box12112_19_gram284_run0Rows.map Grid.ofRows
private theorem box12112_19_gram284_run0_eq : (box12112_19_gram282_right.bind (run row12112Orientation.signs 7 0x8296928686528632653292712130)) = box12112_19_gram284_run0 := by decide +kernel

private theorem box12112_19_gram284_run : box12112_19_gram282_right.bind (run row12112Orientation.signs 7 0x8296928686528632653292712130) = box12112_19_gram284_run0 :=
  box12112_19_gram284_run0_eq

def box12112_19_gram284 : Tree 12 := .close 7 0x8296928686528632653292712130
private theorem box12112_19_gram284_checked : box12112_19_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram284_run (by decide +kernel)

def box12112_19_gram282 : Tree 12 := .split 11 0x71327285752172857063752176837283918386328132 2 3 (57559367602216) box12112_19_gram283 box12112_19_gram284
private theorem box12112_19_gram282_checked : box12112_19_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram282_run box12112_19_gram282_left_eq box12112_19_gram282_right_eq box12112_19_gram283_checked box12112_19_gram284_checked

private def box12112_19_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram281_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b263b372a1949183b263b372936292719286b276b165863276326532713251327283538286528132))).map Grid.toRows)
private def box12112_19_gram285_run0 : Option (Grid 12) := box12112_19_gram285_run0Rows.map Grid.ofRows
private theorem box12112_19_gram285_run0_eq : (box12112_19_gram281_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b263b372a1949183b263b372936292719286b276b165863276326532713251327283538286528132)) = box12112_19_gram285_run0 := by decide +kernel

private theorem box12112_19_gram285_run : box12112_19_gram281_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b263b372a1949183b263b372936292719286b276b165863276326532713251327283538286528132) = box12112_19_gram285_run0 :=
  box12112_19_gram285_run0_eq

def box12112_19_gram285 : Tree 12 := .close 23 0x21b7b1a5b563b263b372a1949183b263b372936292719286b276b165863276326532713251327283538286528132
private theorem box12112_19_gram285_checked : box12112_19_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram281_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram285_run (by decide +kernel)

def box12112_19_gram281 : Tree 12 := .split 4 0x9362906261326032 2 8 (-127148088925997) box12112_19_gram282 box12112_19_gram285
private theorem box12112_19_gram281_checked : box12112_19_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram277_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram281_run box12112_19_gram281_left_eq box12112_19_gram281_right_eq box12112_19_gram282_checked box12112_19_gram285_checked

def box12112_19_gram277 : Tree 12 := .split 5 0x86526532513250322130 3 6 (-18512424242896) box12112_19_gram278 box12112_19_gram281
private theorem box12112_19_gram277_checked : box12112_19_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram276_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram277_run box12112_19_gram277_left_eq box12112_19_gram277_right_eq box12112_19_gram278_checked box12112_19_gram281_checked

private def box12112_19_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram276_right.bind (run row12112Orientation.signs 10 0x9271728391837183726381528632813250322130))).map Grid.toRows)
private def box12112_19_gram286_run0 : Option (Grid 12) := box12112_19_gram286_run0Rows.map Grid.ofRows
private theorem box12112_19_gram286_run0_eq : (box12112_19_gram276_right.bind (run row12112Orientation.signs 10 0x9271728391837183726381528632813250322130)) = box12112_19_gram286_run0 := by decide +kernel

private theorem box12112_19_gram286_run : box12112_19_gram276_right.bind (run row12112Orientation.signs 10 0x9271728391837183726381528632813250322130) = box12112_19_gram286_run0 :=
  box12112_19_gram286_run0_eq

private def box12112_19_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram286_run0 0 0 3 6 (-18512424242896) false).map Grid.toRows)
private def box12112_19_gram286_left : Option (Grid 12) := box12112_19_gram286_leftRows.map Grid.ofRows
private theorem box12112_19_gram286_left_eq : splitChild? row12112Orientation.signs box12112_19_gram286_run0 0 0 3 6 (-18512424242896) false = box12112_19_gram286_left := by decide +kernel

private def box12112_19_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram286_run0 0 0 3 6 (-18512424242896) true).map Grid.toRows)
private def box12112_19_gram286_right : Option (Grid 12) := box12112_19_gram286_rightRows.map Grid.ofRows
private theorem box12112_19_gram286_right_eq : splitChild? row12112Orientation.signs box12112_19_gram286_run0 0 0 3 6 (-18512424242896) true = box12112_19_gram286_right := by decide +kernel

private def box12112_19_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram286_left.bind (run row12112Orientation.signs 9 0x986286329271829692869183867393628632))).map Grid.toRows)
private def box12112_19_gram287_run0 : Option (Grid 12) := box12112_19_gram287_run0Rows.map Grid.ofRows
private theorem box12112_19_gram287_run0_eq : (box12112_19_gram286_left.bind (run row12112Orientation.signs 9 0x986286329271829692869183867393628632)) = box12112_19_gram287_run0 := by decide +kernel

private theorem box12112_19_gram287_run : box12112_19_gram286_left.bind (run row12112Orientation.signs 9 0x986286329271829692869183867393628632) = box12112_19_gram287_run0 :=
  box12112_19_gram287_run0_eq

def box12112_19_gram287 : Tree 12 := .close 9 0x986286329271829692869183867393628632
private theorem box12112_19_gram287_checked : box12112_19_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram286_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram287_run (by decide +kernel)

private def box12112_19_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram286_right.bind (run row12112Orientation.signs 11 0x90717063956290317683918386739362653261326032))).map Grid.toRows)
private def box12112_19_gram288_run0 : Option (Grid 12) := box12112_19_gram288_run0Rows.map Grid.ofRows
private theorem box12112_19_gram288_run0_eq : (box12112_19_gram286_right.bind (run row12112Orientation.signs 11 0x90717063956290317683918386739362653261326032)) = box12112_19_gram288_run0 := by decide +kernel

private theorem box12112_19_gram288_run : box12112_19_gram286_right.bind (run row12112Orientation.signs 11 0x90717063956290317683918386739362653261326032) = box12112_19_gram288_run0 :=
  box12112_19_gram288_run0_eq

private def box12112_19_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram288_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram288_left : Option (Grid 12) := box12112_19_gram288_leftRows.map Grid.ofRows
private theorem box12112_19_gram288_left_eq : splitChild? row12112Orientation.signs box12112_19_gram288_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram288_left := by decide +kernel

private def box12112_19_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram288_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram288_right : Option (Grid 12) := box12112_19_gram288_rightRows.map Grid.ofRows
private theorem box12112_19_gram288_right_eq : splitChild? row12112Orientation.signs box12112_19_gram288_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram288_right := by decide +kernel

private def box12112_19_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram288_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_19_gram289_run0 : Option (Grid 12) := box12112_19_gram289_run0Rows.map Grid.ofRows
private theorem box12112_19_gram289_run0_eq : (box12112_19_gram288_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_19_gram289_run0 := by decide +kernel

private theorem box12112_19_gram289_run : box12112_19_gram288_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_19_gram289_run0 :=
  box12112_19_gram289_run0_eq

def box12112_19_gram289 : Tree 12 := .close 2 0x82968632
private theorem box12112_19_gram289_checked : box12112_19_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram288_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram289_run (by decide +kernel)

private def box12112_19_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram288_right.bind (run row12112Orientation.signs 15 0x819691838692936292716198928671838163869090659183958250828132))).map Grid.toRows)
private def box12112_19_gram290_run0 : Option (Grid 12) := box12112_19_gram290_run0Rows.map Grid.ofRows
private theorem box12112_19_gram290_run0_eq : (box12112_19_gram288_right.bind (run row12112Orientation.signs 15 0x819691838692936292716198928671838163869090659183958250828132)) = box12112_19_gram290_run0 := by decide +kernel

private theorem box12112_19_gram290_run : box12112_19_gram288_right.bind (run row12112Orientation.signs 15 0x819691838692936292716198928671838163869090659183958250828132) = box12112_19_gram290_run0 :=
  box12112_19_gram290_run0_eq

def box12112_19_gram290 : Tree 12 := .close 15 0x819691838692936292716198928671838163869090659183958250828132
private theorem box12112_19_gram290_checked : box12112_19_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram288_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram290_run (by decide +kernel)

def box12112_19_gram288 : Tree 12 := .split 11 0x90717063956290317683918386739362653261326032 2 8 (-127148088925997) box12112_19_gram289 box12112_19_gram290
private theorem box12112_19_gram288_checked : box12112_19_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram286_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram288_run box12112_19_gram288_left_eq box12112_19_gram288_right_eq box12112_19_gram289_checked box12112_19_gram290_checked

def box12112_19_gram286 : Tree 12 := .split 10 0x9271728391837183726381528632813250322130 3 6 (-18512424242896) box12112_19_gram287 box12112_19_gram288
private theorem box12112_19_gram286_checked : box12112_19_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram276_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram286_run box12112_19_gram286_left_eq box12112_19_gram286_right_eq box12112_19_gram287_checked box12112_19_gram288_checked

def box12112_19_gram276 : Tree 12 := .split 0 0x0 2 3 (64298977038506) box12112_19_gram277 box12112_19_gram286
private theorem box12112_19_gram276_checked : box12112_19_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram274_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram276_run box12112_19_gram276_left_eq box12112_19_gram276_right_eq box12112_19_gram277_checked box12112_19_gram286_checked

def box12112_19_gram274 : Tree 12 := .split 9 0x936251329271512086737263506365326032 2 8 (-138624396537689) box12112_19_gram275 box12112_19_gram276
private theorem box12112_19_gram274_checked : box12112_19_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram274_run box12112_19_gram274_left_eq box12112_19_gram274_right_eq box12112_19_gram275_checked box12112_19_gram276_checked

private def box12112_19_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram273_right.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_19_gram291_run0 : Option (Grid 12) := box12112_19_gram291_run0Rows.map Grid.ofRows
private theorem box12112_19_gram291_run0_eq : (box12112_19_gram273_right.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_19_gram291_run0 := by decide +kernel

private theorem box12112_19_gram291_run : box12112_19_gram273_right.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_19_gram291_run0 :=
  box12112_19_gram291_run0_eq

private def box12112_19_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram291_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram291_left : Option (Grid 12) := box12112_19_gram291_leftRows.map Grid.ofRows
private theorem box12112_19_gram291_left_eq : splitChild? row12112Orientation.signs box12112_19_gram291_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram291_left := by decide +kernel

private def box12112_19_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram291_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram291_right : Option (Grid 12) := box12112_19_gram291_rightRows.map Grid.ofRows
private theorem box12112_19_gram291_right_eq : splitChild? row12112Orientation.signs box12112_19_gram291_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram291_right := by decide +kernel

private theorem box12112_19_gram292_run : box12112_19_gram291_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram291_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram291_left

private def box12112_19_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram291_left 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram292_left : Option (Grid 12) := box12112_19_gram292_leftRows.map Grid.ofRows
private theorem box12112_19_gram292_left_eq : splitChild? row12112Orientation.signs box12112_19_gram291_left 0 0 2 3 (64298977038506) false = box12112_19_gram292_left := by decide +kernel

private def box12112_19_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram291_left 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram292_right : Option (Grid 12) := box12112_19_gram292_rightRows.map Grid.ofRows
private theorem box12112_19_gram292_right_eq : splitChild? row12112Orientation.signs box12112_19_gram291_left 0 0 2 3 (64298977038506) true = box12112_19_gram292_right := by decide +kernel

private def box12112_19_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram292_left.bind (run row12112Orientation.signs 18 0x907170329271728590317521728391837183936281528052863281325132503292712130))).map Grid.toRows)
private def box12112_19_gram293_run0 : Option (Grid 12) := box12112_19_gram293_run0Rows.map Grid.ofRows
private theorem box12112_19_gram293_run0_eq : (box12112_19_gram292_left.bind (run row12112Orientation.signs 18 0x907170329271728590317521728391837183936281528052863281325132503292712130)) = box12112_19_gram293_run0 := by decide +kernel

private theorem box12112_19_gram293_run : box12112_19_gram292_left.bind (run row12112Orientation.signs 18 0x907170329271728590317521728391837183936281528052863281325132503292712130) = box12112_19_gram293_run0 :=
  box12112_19_gram293_run0_eq

private def box12112_19_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram293_run0 0 0 3 6 (5276488015076) false).map Grid.toRows)
private def box12112_19_gram293_left : Option (Grid 12) := box12112_19_gram293_leftRows.map Grid.ofRows
private theorem box12112_19_gram293_left_eq : splitChild? row12112Orientation.signs box12112_19_gram293_run0 0 0 3 6 (5276488015076) false = box12112_19_gram293_left := by decide +kernel

private def box12112_19_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram293_run0 0 0 3 6 (5276488015076) true).map Grid.toRows)
private def box12112_19_gram293_right : Option (Grid 12) := box12112_19_gram293_rightRows.map Grid.ofRows
private theorem box12112_19_gram293_right_eq : splitChild? row12112Orientation.signs box12112_19_gram293_run0 0 0 3 6 (5276488015076) true = box12112_19_gram293_right := by decide +kernel

private def box12112_19_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram293_left.bind (run row12112Orientation.signs 11 0x61988196918381638690867393629062863261326032))).map Grid.toRows)
private def box12112_19_gram294_run0 : Option (Grid 12) := box12112_19_gram294_run0Rows.map Grid.ofRows
private theorem box12112_19_gram294_run0_eq : (box12112_19_gram293_left.bind (run row12112Orientation.signs 11 0x61988196918381638690867393629062863261326032)) = box12112_19_gram294_run0 := by decide +kernel

private theorem box12112_19_gram294_run : box12112_19_gram293_left.bind (run row12112Orientation.signs 11 0x61988196918381638690867393629062863261326032) = box12112_19_gram294_run0 :=
  box12112_19_gram294_run0_eq

def box12112_19_gram294 : Tree 12 := .close 11 0x61988196918381638690867393629062863261326032
private theorem box12112_19_gram294_checked : box12112_19_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram293_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram294_run (by decide +kernel)

private def box12112_19_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram293_right.bind (run row12112Orientation.signs 27 0x864186908490619881969086918393629071403186909286718381638491439190719031869091838673706393629062763261326032))).map Grid.toRows)
private def box12112_19_gram295_run0 : Option (Grid 12) := box12112_19_gram295_run0Rows.map Grid.ofRows
private theorem box12112_19_gram295_run0_eq : (box12112_19_gram293_right.bind (run row12112Orientation.signs 27 0x864186908490619881969086918393629071403186909286718381638491439190719031869091838673706393629062763261326032)) = box12112_19_gram295_run0 := by decide +kernel

private theorem box12112_19_gram295_run : box12112_19_gram293_right.bind (run row12112Orientation.signs 27 0x864186908490619881969086918393629071403186909286718381638491439190719031869091838673706393629062763261326032) = box12112_19_gram295_run0 :=
  box12112_19_gram295_run0_eq

def box12112_19_gram295 : Tree 12 := .close 27 0x864186908490619881969086918393629071403186909286718381638491439190719031869091838673706393629062763261326032
private theorem box12112_19_gram295_checked : box12112_19_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram293_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram295_run (by decide +kernel)

def box12112_19_gram293 : Tree 12 := .split 18 0x907170329271728590317521728391837183936281528052863281325132503292712130 3 6 (5276488015076) box12112_19_gram294 box12112_19_gram295
private theorem box12112_19_gram293_checked : box12112_19_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram292_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram293_run box12112_19_gram293_left_eq box12112_19_gram293_right_eq box12112_19_gram294_checked box12112_19_gram295_checked

private def box12112_19_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram292_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram296_run0 : Option (Grid 12) := box12112_19_gram296_run0Rows.map Grid.ofRows
private theorem box12112_19_gram296_run0_eq : (box12112_19_gram292_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram296_run0 := by decide +kernel

private theorem box12112_19_gram296_run : box12112_19_gram292_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram296_run0 :=
  box12112_19_gram296_run0_eq

def box12112_19_gram296 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram296_checked : box12112_19_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram292_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram296_run (by decide +kernel)

def box12112_19_gram292 : Tree 12 := .split 0 0x0 2 3 (64298977038506) box12112_19_gram293 box12112_19_gram296
private theorem box12112_19_gram292_checked : box12112_19_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram291_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram292_run box12112_19_gram292_left_eq box12112_19_gram292_right_eq box12112_19_gram293_checked box12112_19_gram296_checked

private theorem box12112_19_gram297_run : box12112_19_gram291_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram291_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram291_right

private def box12112_19_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram291_right 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram297_left : Option (Grid 12) := box12112_19_gram297_leftRows.map Grid.ofRows
private theorem box12112_19_gram297_left_eq : splitChild? row12112Orientation.signs box12112_19_gram291_right 0 0 2 3 (64298977038506) false = box12112_19_gram297_left := by decide +kernel

private def box12112_19_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram291_right 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram297_right : Option (Grid 12) := box12112_19_gram297_rightRows.map Grid.ofRows
private theorem box12112_19_gram297_right_eq : splitChild? row12112Orientation.signs box12112_19_gram291_right 0 0 2 3 (64298977038506) true = box12112_19_gram297_right := by decide +kernel

private def box12112_19_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram297_left.bind (run row12112Orientation.signs 11 0x728592717521728575217285b1628652653251322130))).map Grid.toRows)
private def box12112_19_gram298_run0 : Option (Grid 12) := box12112_19_gram298_run0Rows.map Grid.ofRows
private theorem box12112_19_gram298_run0_eq : (box12112_19_gram297_left.bind (run row12112Orientation.signs 11 0x728592717521728575217285b1628652653251322130)) = box12112_19_gram298_run0 := by decide +kernel

private theorem box12112_19_gram298_run : box12112_19_gram297_left.bind (run row12112Orientation.signs 11 0x728592717521728575217285b1628652653251322130) = box12112_19_gram298_run0 :=
  box12112_19_gram298_run0_eq

private def box12112_19_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram298_run0 0 0 3 6 (5276488015076) false).map Grid.toRows)
private def box12112_19_gram298_left : Option (Grid 12) := box12112_19_gram298_leftRows.map Grid.ofRows
private theorem box12112_19_gram298_left_eq : splitChild? row12112Orientation.signs box12112_19_gram298_run0 0 0 3 6 (5276488015076) false = box12112_19_gram298_left := by decide +kernel

private def box12112_19_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram298_run0 0 0 3 6 (5276488015076) true).map Grid.toRows)
private def box12112_19_gram298_right : Option (Grid 12) := box12112_19_gram298_rightRows.map Grid.ofRows
private theorem box12112_19_gram298_right_eq : splitChild? row12112Orientation.signs box12112_19_gram298_run0 0 0 3 6 (5276488015076) true = box12112_19_gram298_right := by decide +kernel

private def box12112_19_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram298_left.bind (run row12112Orientation.signs 4 0xb263936290626032))).map Grid.toRows)
private def box12112_19_gram299_run0 : Option (Grid 12) := box12112_19_gram299_run0Rows.map Grid.ofRows
private theorem box12112_19_gram299_run0_eq : (box12112_19_gram298_left.bind (run row12112Orientation.signs 4 0xb263936290626032)) = box12112_19_gram299_run0 := by decide +kernel

private theorem box12112_19_gram299_run : box12112_19_gram298_left.bind (run row12112Orientation.signs 4 0xb263936290626032) = box12112_19_gram299_run0 :=
  box12112_19_gram299_run0_eq

private def box12112_19_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram299_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram299_left : Option (Grid 12) := box12112_19_gram299_leftRows.map Grid.ofRows
private theorem box12112_19_gram299_left_eq : splitChild? row12112Orientation.signs box12112_19_gram299_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram299_left := by decide +kernel

private def box12112_19_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram299_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram299_right : Option (Grid 12) := box12112_19_gram299_rightRows.map Grid.ofRows
private theorem box12112_19_gram299_right_eq : splitChild? row12112Orientation.signs box12112_19_gram299_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram299_right := by decide +kernel

private def box12112_19_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram299_left.bind (run row12112Orientation.signs 10 0x9071706371327285768375217283918386328132))).map Grid.toRows)
private def box12112_19_gram300_run0 : Option (Grid 12) := box12112_19_gram300_run0Rows.map Grid.ofRows
private theorem box12112_19_gram300_run0_eq : (box12112_19_gram299_left.bind (run row12112Orientation.signs 10 0x9071706371327285768375217283918386328132)) = box12112_19_gram300_run0 := by decide +kernel

private theorem box12112_19_gram300_run : box12112_19_gram299_left.bind (run row12112Orientation.signs 10 0x9071706371327285768375217283918386328132) = box12112_19_gram300_run0 :=
  box12112_19_gram300_run0_eq

private def box12112_19_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram300_run0 0 0 2 3 (57559367602216) false).map Grid.toRows)
private def box12112_19_gram300_left : Option (Grid 12) := box12112_19_gram300_leftRows.map Grid.ofRows
private theorem box12112_19_gram300_left_eq : splitChild? row12112Orientation.signs box12112_19_gram300_run0 0 0 2 3 (57559367602216) false = box12112_19_gram300_left := by decide +kernel

private def box12112_19_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram300_run0 0 0 2 3 (57559367602216) true).map Grid.toRows)
private def box12112_19_gram300_right : Option (Grid 12) := box12112_19_gram300_rightRows.map Grid.ofRows
private theorem box12112_19_gram300_right_eq : splitChild? row12112Orientation.signs box12112_19_gram300_run0 0 0 2 3 (57559367602216) true = box12112_19_gram300_right := by decide +kernel

private def box12112_19_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram300_left.bind (run row12112Orientation.signs 23 0x71b6b1a5b563b372b172a1727632653271325132a251b276a1947683728391835382936286326132513286902130))).map Grid.toRows)
private def box12112_19_gram301_run0 : Option (Grid 12) := box12112_19_gram301_run0Rows.map Grid.ofRows
private theorem box12112_19_gram301_run0_eq : (box12112_19_gram300_left.bind (run row12112Orientation.signs 23 0x71b6b1a5b563b372b172a1727632653271325132a251b276a1947683728391835382936286326132513286902130)) = box12112_19_gram301_run0 := by decide +kernel

private theorem box12112_19_gram301_run : box12112_19_gram300_left.bind (run row12112Orientation.signs 23 0x71b6b1a5b563b372b172a1727632653271325132a251b276a1947683728391835382936286326132513286902130) = box12112_19_gram301_run0 :=
  box12112_19_gram301_run0_eq

def box12112_19_gram301 : Tree 12 := .close 23 0x71b6b1a5b563b372b172a1727632653271325132a251b276a1947683728391835382936286326132513286902130
private theorem box12112_19_gram301_checked : box12112_19_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram300_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram301_run (by decide +kernel)

private def box12112_19_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram300_right.bind (run row12112Orientation.signs 13 0x6198819681938692917293629271928686328132613286902130))).map Grid.toRows)
private def box12112_19_gram302_run0 : Option (Grid 12) := box12112_19_gram302_run0Rows.map Grid.ofRows
private theorem box12112_19_gram302_run0_eq : (box12112_19_gram300_right.bind (run row12112Orientation.signs 13 0x6198819681938692917293629271928686328132613286902130)) = box12112_19_gram302_run0 := by decide +kernel

private theorem box12112_19_gram302_run : box12112_19_gram300_right.bind (run row12112Orientation.signs 13 0x6198819681938692917293629271928686328132613286902130) = box12112_19_gram302_run0 :=
  box12112_19_gram302_run0_eq

def box12112_19_gram302 : Tree 12 := .close 13 0x6198819681938692917293629271928686328132613286902130
private theorem box12112_19_gram302_checked : box12112_19_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram302_run (by decide +kernel)

def box12112_19_gram300 : Tree 12 := .split 10 0x9071706371327285768375217283918386328132 2 3 (57559367602216) box12112_19_gram301 box12112_19_gram302
private theorem box12112_19_gram300_checked : box12112_19_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram299_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram300_run box12112_19_gram300_left_eq box12112_19_gram300_right_eq box12112_19_gram301_checked box12112_19_gram302_checked

private def box12112_19_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram299_right.bind (run row12112Orientation.signs 20 0x217371b272b1b1a5b563b263b372b172b263b372b263b372653271325132a1947283918353828132))).map Grid.toRows)
private def box12112_19_gram303_run0 : Option (Grid 12) := box12112_19_gram303_run0Rows.map Grid.ofRows
private theorem box12112_19_gram303_run0_eq : (box12112_19_gram299_right.bind (run row12112Orientation.signs 20 0x217371b272b1b1a5b563b263b372b172b263b372b263b372653271325132a1947283918353828132)) = box12112_19_gram303_run0 := by decide +kernel

private theorem box12112_19_gram303_run : box12112_19_gram299_right.bind (run row12112Orientation.signs 20 0x217371b272b1b1a5b563b263b372b172b263b372b263b372653271325132a1947283918353828132) = box12112_19_gram303_run0 :=
  box12112_19_gram303_run0_eq

def box12112_19_gram303 : Tree 12 := .close 20 0x217371b272b1b1a5b563b263b372b172b263b372b263b372653271325132a1947283918353828132
private theorem box12112_19_gram303_checked : box12112_19_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram299_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram303_run (by decide +kernel)

def box12112_19_gram299 : Tree 12 := .split 4 0xb263936290626032 2 8 (-127148088925997) box12112_19_gram300 box12112_19_gram303
private theorem box12112_19_gram299_checked : box12112_19_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram298_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram299_run box12112_19_gram299_left_eq box12112_19_gram299_right_eq box12112_19_gram300_checked box12112_19_gram303_checked

private def box12112_19_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram298_right.bind (run row12112Orientation.signs 4 0xb263653261326032))).map Grid.toRows)
private def box12112_19_gram304_run0 : Option (Grid 12) := box12112_19_gram304_run0Rows.map Grid.ofRows
private theorem box12112_19_gram304_run0_eq : (box12112_19_gram298_right.bind (run row12112Orientation.signs 4 0xb263653261326032)) = box12112_19_gram304_run0 := by decide +kernel

private theorem box12112_19_gram304_run : box12112_19_gram298_right.bind (run row12112Orientation.signs 4 0xb263653261326032) = box12112_19_gram304_run0 :=
  box12112_19_gram304_run0_eq

private def box12112_19_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram304_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram304_left : Option (Grid 12) := box12112_19_gram304_leftRows.map Grid.ofRows
private theorem box12112_19_gram304_left_eq : splitChild? row12112Orientation.signs box12112_19_gram304_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram304_left := by decide +kernel

private def box12112_19_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram304_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram304_right : Option (Grid 12) := box12112_19_gram304_rightRows.map Grid.ofRows
private theorem box12112_19_gram304_right_eq : splitChild? row12112Orientation.signs box12112_19_gram304_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram304_right := by decide +kernel

private def box12112_19_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram304_left.bind (run row12112Orientation.signs 32 0xb1a5b563b263b372b132b321b1a57285a1949183b563b263b37293629271752172859183b263b3729362b263b372b172713275217285b263b372b263b372b263b372713275217285b263b3727132927175217285753271327285752172857283718381528132))).map Grid.toRows)
private def box12112_19_gram305_run0 : Option (Grid 12) := box12112_19_gram305_run0Rows.map Grid.ofRows
private theorem box12112_19_gram305_run0_eq : (box12112_19_gram304_left.bind (run row12112Orientation.signs 32 0xb1a5b563b263b372b132b321b1a57285a1949183b563b263b37293629271752172859183b263b3729362b263b372b172713275217285b263b372b263b372b263b372713275217285b263b3727132927175217285753271327285752172857283718381528132)) = box12112_19_gram305_run0 := by decide +kernel

private def box12112_19_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram305_run0.bind (run row12112Orientation.signs 19 0xb1a5b563b263b372b132b321b1a57285a1949183b563b263b37293629271752172859183b263))).map Grid.toRows)
private def box12112_19_gram305_run32 : Option (Grid 12) := box12112_19_gram305_run32Rows.map Grid.ofRows
private theorem box12112_19_gram305_run32_eq : (box12112_19_gram305_run0.bind (run row12112Orientation.signs 19 0xb1a5b563b263b372b132b321b1a57285a1949183b563b263b37293629271752172859183b263)) = box12112_19_gram305_run32 := by decide +kernel

private theorem box12112_19_gram305_run : box12112_19_gram304_left.bind (run row12112Orientation.signs 51 0xb1a5b563b263b372b132b321b1a57285a1949183b563b263b37293629271752172859183b263b3729362b263b372b172713275217285b263b372b263b372b263b372713275217285b263b3727132927175217285753271327285752172857283718381528132) = box12112_19_gram305_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb1a5b563b263b372b132b321b1a57285a1949183b563b263b37293629271752172859183b263b3729362b263b372b172713275217285b263b372b263b372b263b372713275217285b263b3727132927175217285753271327285752172857283718381528132 box12112_19_gram305_run0_eq (box12112_19_gram305_run32_eq)

private def box12112_19_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram305_run32 0 0 2 3 (57559367602216) false).map Grid.toRows)
private def box12112_19_gram305_left : Option (Grid 12) := box12112_19_gram305_leftRows.map Grid.ofRows
private theorem box12112_19_gram305_left_eq : splitChild? row12112Orientation.signs box12112_19_gram305_run32 0 0 2 3 (57559367602216) false = box12112_19_gram305_left := by decide +kernel

private def box12112_19_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram305_run32 0 0 2 3 (57559367602216) true).map Grid.toRows)
private def box12112_19_gram305_right : Option (Grid 12) := box12112_19_gram305_rightRows.map Grid.ofRows
private theorem box12112_19_gram305_right_eq : splitChild? row12112Orientation.signs box12112_19_gram305_run32 0 0 2 3 (57559367602216) true = box12112_19_gram305_right := by decide +kernel

private def box12112_19_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram305_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472839183b563b263b3729362653271325132))).map Grid.toRows)
private def box12112_19_gram306_run0 : Option (Grid 12) := box12112_19_gram306_run0Rows.map Grid.ofRows
private theorem box12112_19_gram306_run0_eq : (box12112_19_gram305_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472839183b563b263b3729362653271325132)) = box12112_19_gram306_run0 := by decide +kernel

private theorem box12112_19_gram306_run : box12112_19_gram305_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472839183b563b263b3729362653271325132) = box12112_19_gram306_run0 :=
  box12112_19_gram306_run0_eq

def box12112_19_gram306 : Tree 12 := .close 12 0x21b7b1a5a19472839183b563b263b3729362653271325132
private theorem box12112_19_gram306_checked : box12112_19_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram305_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram306_run (by decide +kernel)

private def box12112_19_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram305_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b3212130))).map Grid.toRows)
private def box12112_19_gram307_run0 : Option (Grid 12) := box12112_19_gram307_run0Rows.map Grid.ofRows
private theorem box12112_19_gram307_run0_eq : (box12112_19_gram305_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b3212130)) = box12112_19_gram307_run0 := by decide +kernel

private theorem box12112_19_gram307_run : box12112_19_gram305_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b3212130) = box12112_19_gram307_run0 :=
  box12112_19_gram307_run0_eq

def box12112_19_gram307 : Tree 12 := .close 19 0xb1a2a152a2b1a25151bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b3212130
private theorem box12112_19_gram307_checked : box12112_19_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram305_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram307_run (by decide +kernel)

def box12112_19_gram305 : Tree 12 := .split 51 0xb1a5b563b263b372b132b321b1a57285a1949183b563b263b37293629271752172859183b263b3729362b263b372b172713275217285b263b372b263b372b263b372713275217285b263b3727132927175217285753271327285752172857283718381528132 2 3 (57559367602216) box12112_19_gram306 box12112_19_gram307
private theorem box12112_19_gram305_checked : box12112_19_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram304_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram305_run box12112_19_gram305_left_eq box12112_19_gram305_right_eq box12112_19_gram306_checked box12112_19_gram307_checked

private def box12112_19_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram304_right.bind (run row12112Orientation.signs 32 0xb196b986b1a591a486b3b983b873b563b372a152a2b1b321a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b172936292719183b2638063b3729362a052863265327132513250327283538286528132))).map Grid.toRows)
private def box12112_19_gram308_run0 : Option (Grid 12) := box12112_19_gram308_run0Rows.map Grid.ofRows
private theorem box12112_19_gram308_run0_eq : (box12112_19_gram304_right.bind (run row12112Orientation.signs 32 0xb196b986b1a591a486b3b983b873b563b372a152a2b1b321a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b172936292719183b2638063b3729362a052863265327132513250327283538286528132)) = box12112_19_gram308_run0 := by decide +kernel

private def box12112_19_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram308_run0.bind (run row12112Orientation.signs 10 0xb196b986b1a591a486b3b983b873b563b372a152))).map Grid.toRows)
private def box12112_19_gram308_run32 : Option (Grid 12) := box12112_19_gram308_run32Rows.map Grid.ofRows
private theorem box12112_19_gram308_run32_eq : (box12112_19_gram308_run0.bind (run row12112Orientation.signs 10 0xb196b986b1a591a486b3b983b873b563b372a152)) = box12112_19_gram308_run32 := by decide +kernel

private theorem box12112_19_gram308_run : box12112_19_gram304_right.bind (run row12112Orientation.signs 42 0xb196b986b1a591a486b3b983b873b563b372a152a2b1b321a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b172936292719183b2638063b3729362a052863265327132513250327283538286528132) = box12112_19_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb196b986b1a591a486b3b983b873b563b372a152a2b1b321a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b172936292719183b2638063b3729362a052863265327132513250327283538286528132 box12112_19_gram308_run0_eq (box12112_19_gram308_run32_eq)

def box12112_19_gram308 : Tree 12 := .close 42 0xb196b986b1a591a486b3b983b873b563b372a152a2b1b321a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b172936292719183b2638063b3729362a052863265327132513250327283538286528132
private theorem box12112_19_gram308_checked : box12112_19_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram308_run (by decide +kernel)

def box12112_19_gram304 : Tree 12 := .split 4 0xb263653261326032 2 8 (-127148088925997) box12112_19_gram305 box12112_19_gram308
private theorem box12112_19_gram304_checked : box12112_19_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram298_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram304_run box12112_19_gram304_left_eq box12112_19_gram304_right_eq box12112_19_gram305_checked box12112_19_gram308_checked

def box12112_19_gram298 : Tree 12 := .split 11 0x728592717521728575217285b1628652653251322130 3 6 (5276488015076) box12112_19_gram299 box12112_19_gram304
private theorem box12112_19_gram298_checked : box12112_19_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram297_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram298_run box12112_19_gram298_left_eq box12112_19_gram298_right_eq box12112_19_gram299_checked box12112_19_gram304_checked

private def box12112_19_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram297_right.bind (run row12112Orientation.signs 8 0x92717183726381528632813251322130))).map Grid.toRows)
private def box12112_19_gram309_run0 : Option (Grid 12) := box12112_19_gram309_run0Rows.map Grid.ofRows
private theorem box12112_19_gram309_run0_eq : (box12112_19_gram297_right.bind (run row12112Orientation.signs 8 0x92717183726381528632813251322130)) = box12112_19_gram309_run0 := by decide +kernel

private theorem box12112_19_gram309_run : box12112_19_gram297_right.bind (run row12112Orientation.signs 8 0x92717183726381528632813251322130) = box12112_19_gram309_run0 :=
  box12112_19_gram309_run0_eq

private def box12112_19_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram309_run0 0 0 3 6 (5276488015076) false).map Grid.toRows)
private def box12112_19_gram309_left : Option (Grid 12) := box12112_19_gram309_leftRows.map Grid.ofRows
private theorem box12112_19_gram309_left_eq : splitChild? row12112Orientation.signs box12112_19_gram309_run0 0 0 3 6 (5276488015076) false = box12112_19_gram309_left := by decide +kernel

private def box12112_19_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram309_run0 0 0 3 6 (5276488015076) true).map Grid.toRows)
private def box12112_19_gram309_right : Option (Grid 12) := box12112_19_gram309_rightRows.map Grid.ofRows
private theorem box12112_19_gram309_right_eq : splitChild? row12112Orientation.signs box12112_19_gram309_run0 0 0 3 6 (5276488015076) true = box12112_19_gram309_right := by decide +kernel

private def box12112_19_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram309_left.bind (run row12112Orientation.signs 32 0x86418196918661949183869064809086816380639362906284919271907186909286918371838163806393629062927190718690928671838163806386909071706376839183867393629062863261326032))).map Grid.toRows)
private def box12112_19_gram310_run0 : Option (Grid 12) := box12112_19_gram310_run0Rows.map Grid.ofRows
private theorem box12112_19_gram310_run0_eq : (box12112_19_gram309_left.bind (run row12112Orientation.signs 32 0x86418196918661949183869064809086816380639362906284919271907186909286918371838163806393629062927190718690928671838163806386909071706376839183867393629062863261326032)) = box12112_19_gram310_run0 := by decide +kernel

private def box12112_19_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram310_run0.bind (run row12112Orientation.signs 9 0x864181969186619491838690648090868163))).map Grid.toRows)
private def box12112_19_gram310_run32 : Option (Grid 12) := box12112_19_gram310_run32Rows.map Grid.ofRows
private theorem box12112_19_gram310_run32_eq : (box12112_19_gram310_run0.bind (run row12112Orientation.signs 9 0x864181969186619491838690648090868163)) = box12112_19_gram310_run32 := by decide +kernel

private theorem box12112_19_gram310_run : box12112_19_gram309_left.bind (run row12112Orientation.signs 41 0x86418196918661949183869064809086816380639362906284919271907186909286918371838163806393629062927190718690928671838163806386909071706376839183867393629062863261326032) = box12112_19_gram310_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x86418196918661949183869064809086816380639362906284919271907186909286918371838163806393629062927190718690928671838163806386909071706376839183867393629062863261326032 box12112_19_gram310_run0_eq (box12112_19_gram310_run32_eq)

def box12112_19_gram310 : Tree 12 := .close 41 0x86418196918661949183869064809086816380639362906284919271907186909286918371838163806393629062927190718690928671838163806386909071706376839183867393629062863261326032
private theorem box12112_19_gram310_checked : box12112_19_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram310_run (by decide +kernel)

private def box12112_19_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram309_right.bind (run row12112Orientation.signs 11 0x90717063a1947683918386739362b162906261326032))).map Grid.toRows)
private def box12112_19_gram311_run0 : Option (Grid 12) := box12112_19_gram311_run0Rows.map Grid.ofRows
private theorem box12112_19_gram311_run0_eq : (box12112_19_gram309_right.bind (run row12112Orientation.signs 11 0x90717063a1947683918386739362b162906261326032)) = box12112_19_gram311_run0 := by decide +kernel

private theorem box12112_19_gram311_run : box12112_19_gram309_right.bind (run row12112Orientation.signs 11 0x90717063a1947683918386739362b162906261326032) = box12112_19_gram311_run0 :=
  box12112_19_gram311_run0_eq

private def box12112_19_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram311_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram311_left : Option (Grid 12) := box12112_19_gram311_leftRows.map Grid.ofRows
private theorem box12112_19_gram311_left_eq : splitChild? row12112Orientation.signs box12112_19_gram311_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram311_left := by decide +kernel

private def box12112_19_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram311_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram311_right : Option (Grid 12) := box12112_19_gram311_rightRows.map Grid.ofRows
private theorem box12112_19_gram311_right_eq : splitChild? row12112Orientation.signs box12112_19_gram311_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram311_right := by decide +kernel

private def box12112_19_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram311_left.bind (run row12112Orientation.signs 11 0x81969183816386929382927192867283863281328690))).map Grid.toRows)
private def box12112_19_gram312_run0 : Option (Grid 12) := box12112_19_gram312_run0Rows.map Grid.ofRows
private theorem box12112_19_gram312_run0_eq : (box12112_19_gram311_left.bind (run row12112Orientation.signs 11 0x81969183816386929382927192867283863281328690)) = box12112_19_gram312_run0 := by decide +kernel

private theorem box12112_19_gram312_run : box12112_19_gram311_left.bind (run row12112Orientation.signs 11 0x81969183816386929382927192867283863281328690) = box12112_19_gram312_run0 :=
  box12112_19_gram312_run0_eq

def box12112_19_gram312 : Tree 12 := .close 11 0x81969183816386929382927192867283863281328690
private theorem box12112_19_gram312_checked : box12112_19_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram311_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram312_run (by decide +kernel)

private def box12112_19_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram311_right.bind (run row12112Orientation.signs 2 0x72857521))).map Grid.toRows)
private def box12112_19_gram313_run0 : Option (Grid 12) := box12112_19_gram313_run0Rows.map Grid.ofRows
private theorem box12112_19_gram313_run0_eq : (box12112_19_gram311_right.bind (run row12112Orientation.signs 2 0x72857521)) = box12112_19_gram313_run0 := by decide +kernel

private theorem box12112_19_gram313_run : box12112_19_gram311_right.bind (run row12112Orientation.signs 2 0x72857521) = box12112_19_gram313_run0 :=
  box12112_19_gram313_run0_eq

private def box12112_19_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram313_run0 0 0 2 3 (71038586474796) false).map Grid.toRows)
private def box12112_19_gram313_left : Option (Grid 12) := box12112_19_gram313_leftRows.map Grid.ofRows
private theorem box12112_19_gram313_left_eq : splitChild? row12112Orientation.signs box12112_19_gram313_run0 0 0 2 3 (71038586474796) false = box12112_19_gram313_left := by decide +kernel

private def box12112_19_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram313_run0 0 0 2 3 (71038586474796) true).map Grid.toRows)
private def box12112_19_gram313_right : Option (Grid 12) := box12112_19_gram313_rightRows.map Grid.ofRows
private theorem box12112_19_gram313_right_eq : splitChild? row12112Orientation.signs box12112_19_gram313_run0 0 0 2 3 (71038586474796) true = box12112_19_gram313_right := by decide +kernel

private def box12112_19_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram313_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132b27676837283538286328690))).map Grid.toRows)
private def box12112_19_gram314_run0 : Option (Grid 12) := box12112_19_gram314_run0Rows.map Grid.ofRows
private theorem box12112_19_gram314_run0_eq : (box12112_19_gram313_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132b27676837283538286328690)) = box12112_19_gram314_run0 := by decide +kernel

private theorem box12112_19_gram314_run : box12112_19_gram313_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132b27676837283538286328690) = box12112_19_gram314_run0 :=
  box12112_19_gram314_run0_eq

def box12112_19_gram314 : Tree 12 := .close 14 0x21b7b1a5b563b263b372653271325132b27676837283538286328690
private theorem box12112_19_gram314_checked : box12112_19_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram313_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram314_run (by decide +kernel)

private def box12112_19_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram313_right.bind (run row12112Orientation.signs 13 0x8196918386929362927192867283718386328132613286902130))).map Grid.toRows)
private def box12112_19_gram315_run0 : Option (Grid 12) := box12112_19_gram315_run0Rows.map Grid.ofRows
private theorem box12112_19_gram315_run0_eq : (box12112_19_gram313_right.bind (run row12112Orientation.signs 13 0x8196918386929362927192867283718386328132613286902130)) = box12112_19_gram315_run0 := by decide +kernel

private theorem box12112_19_gram315_run : box12112_19_gram313_right.bind (run row12112Orientation.signs 13 0x8196918386929362927192867283718386328132613286902130) = box12112_19_gram315_run0 :=
  box12112_19_gram315_run0_eq

def box12112_19_gram315 : Tree 12 := .close 13 0x8196918386929362927192867283718386328132613286902130
private theorem box12112_19_gram315_checked : box12112_19_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram315_run (by decide +kernel)

def box12112_19_gram313 : Tree 12 := .split 2 0x72857521 2 3 (71038586474796) box12112_19_gram314 box12112_19_gram315
private theorem box12112_19_gram313_checked : box12112_19_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram311_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram313_run box12112_19_gram313_left_eq box12112_19_gram313_right_eq box12112_19_gram314_checked box12112_19_gram315_checked

def box12112_19_gram311 : Tree 12 := .split 11 0x90717063a1947683918386739362b162906261326032 2 8 (-127148088925997) box12112_19_gram312 box12112_19_gram313
private theorem box12112_19_gram311_checked : box12112_19_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram309_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram311_run box12112_19_gram311_left_eq box12112_19_gram311_right_eq box12112_19_gram312_checked box12112_19_gram313_checked

def box12112_19_gram309 : Tree 12 := .split 8 0x92717183726381528632813251322130 3 6 (5276488015076) box12112_19_gram310 box12112_19_gram311
private theorem box12112_19_gram309_checked : box12112_19_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram297_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram309_run box12112_19_gram309_left_eq box12112_19_gram309_right_eq box12112_19_gram310_checked box12112_19_gram311_checked

def box12112_19_gram297 : Tree 12 := .split 0 0x0 2 3 (64298977038506) box12112_19_gram298 box12112_19_gram309
private theorem box12112_19_gram297_checked : box12112_19_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram291_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram297_run box12112_19_gram297_left_eq box12112_19_gram297_right_eq box12112_19_gram298_checked box12112_19_gram309_checked

def box12112_19_gram291 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-138624396537689) box12112_19_gram292 box12112_19_gram297
private theorem box12112_19_gram291_checked : box12112_19_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram273_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram291_run box12112_19_gram291_left_eq box12112_19_gram291_right_eq box12112_19_gram292_checked box12112_19_gram297_checked

def box12112_19_gram273 : Tree 12 := .split 2 0x72832130 3 6 (-6617968113910) box12112_19_gram274 box12112_19_gram291
theorem box12112_19_gram273_checked : box12112_19_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram205_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram273_run box12112_19_gram273_left_eq box12112_19_gram273_right_eq box12112_19_gram274_checked box12112_19_gram291_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
