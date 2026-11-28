module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box01.Bounds

/-! # Gram checks for row 30129 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_1_gram36_run : box30129_1_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram2_right

private def box30129_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram2_right 0 0 5 8 (-79141623271361) false).map Grid.toRows)
private def box30129_1_gram36_left : Option (Grid 12) := box30129_1_gram36_leftRows.map Grid.ofRows
private theorem box30129_1_gram36_left_eq : splitChild? row30129Orientation.signs box30129_1_gram2_right 0 0 5 8 (-79141623271361) false = box30129_1_gram36_left := by decide +kernel

private def box30129_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram2_right 0 0 5 8 (-79141623271361) true).map Grid.toRows)
private def box30129_1_gram36_right : Option (Grid 12) := box30129_1_gram36_rightRows.map Grid.ofRows
private theorem box30129_1_gram36_right_eq : splitChild? row30129Orientation.signs box30129_1_gram2_right 0 0 5 8 (-79141623271361) true = box30129_1_gram36_right := by decide +kernel

private def box30129_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram36_left.bind (run row30129Orientation.signs 8 0xb2a585ba21a5ba85a28585ba86b5ba85))).map Grid.toRows)
private def box30129_1_gram37_run0 : Option (Grid 12) := box30129_1_gram37_run0Rows.map Grid.ofRows
private theorem box30129_1_gram37_run0_eq : (box30129_1_gram36_left.bind (run row30129Orientation.signs 8 0xb2a585ba21a5ba85a28585ba86b5ba85)) = box30129_1_gram37_run0 := by decide +kernel

private theorem box30129_1_gram37_run : box30129_1_gram36_left.bind (run row30129Orientation.signs 8 0xb2a585ba21a5ba85a28585ba86b5ba85) = box30129_1_gram37_run0 :=
  box30129_1_gram37_run0_eq

private def box30129_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram37_run0 0 0 4 5 (65744366799136) false).map Grid.toRows)
private def box30129_1_gram37_left : Option (Grid 12) := box30129_1_gram37_leftRows.map Grid.ofRows
private theorem box30129_1_gram37_left_eq : splitChild? row30129Orientation.signs box30129_1_gram37_run0 0 0 4 5 (65744366799136) false = box30129_1_gram37_left := by decide +kernel

private def box30129_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram37_run0 0 0 4 5 (65744366799136) true).map Grid.toRows)
private def box30129_1_gram37_right : Option (Grid 12) := box30129_1_gram37_rightRows.map Grid.ofRows
private theorem box30129_1_gram37_right_eq : splitChild? row30129Orientation.signs box30129_1_gram37_run0 0 0 4 5 (65744366799136) true = box30129_1_gram37_right := by decide +kernel

private def box30129_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram37_left.bind (run row30129Orientation.signs 16 0xa4b842b8a2b5b284b498b2549154984242b89854b254549142b8b49542959154))).map Grid.toRows)
private def box30129_1_gram38_run0 : Option (Grid 12) := box30129_1_gram38_run0Rows.map Grid.ofRows
private theorem box30129_1_gram38_run0_eq : (box30129_1_gram37_left.bind (run row30129Orientation.signs 16 0xa4b842b8a2b5b284b498b2549154984242b89854b254549142b8b49542959154)) = box30129_1_gram38_run0 := by decide +kernel

private theorem box30129_1_gram38_run : box30129_1_gram37_left.bind (run row30129Orientation.signs 16 0xa4b842b8a2b5b284b498b2549154984242b89854b254549142b8b49542959154) = box30129_1_gram38_run0 :=
  box30129_1_gram38_run0_eq

private def box30129_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram38_run0 0 0 2 8 (-87496844437334) false).map Grid.toRows)
private def box30129_1_gram38_left : Option (Grid 12) := box30129_1_gram38_leftRows.map Grid.ofRows
private theorem box30129_1_gram38_left_eq : splitChild? row30129Orientation.signs box30129_1_gram38_run0 0 0 2 8 (-87496844437334) false = box30129_1_gram38_left := by decide +kernel

private def box30129_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram38_run0 0 0 2 8 (-87496844437334) true).map Grid.toRows)
private def box30129_1_gram38_right : Option (Grid 12) := box30129_1_gram38_rightRows.map Grid.ofRows
private theorem box30129_1_gram38_right_eq : splitChild? row30129Orientation.signs box30129_1_gram38_run0 0 0 2 8 (-87496844437334) true = box30129_1_gram38_right := by decide +kernel

private def box30129_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram38_left.bind (run row30129Orientation.signs 15 0xba54a482b562ba5242a8a4b5a2b5ba85b284a254a482b56242b8a2b5b284))).map Grid.toRows)
private def box30129_1_gram39_run0 : Option (Grid 12) := box30129_1_gram39_run0Rows.map Grid.ofRows
private theorem box30129_1_gram39_run0_eq : (box30129_1_gram38_left.bind (run row30129Orientation.signs 15 0xba54a482b562ba5242a8a4b5a2b5ba85b284a254a482b56242b8a2b5b284)) = box30129_1_gram39_run0 := by decide +kernel

private theorem box30129_1_gram39_run : box30129_1_gram38_left.bind (run row30129Orientation.signs 15 0xba54a482b562ba5242a8a4b5a2b5ba85b284a254a482b56242b8a2b5b284) = box30129_1_gram39_run0 :=
  box30129_1_gram39_run0_eq

def box30129_1_gram39 : Tree 12 := .close 15 0xba54a482b562ba5242a8a4b5a2b5ba85b284a254a482b56242b8a2b5b284
private theorem box30129_1_gram39_checked : box30129_1_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram39_run (by decide +kernel)

private def box30129_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram38_right.bind (run row30129Orientation.signs 9 0xb2a882b5b2a5a285b284ba54b482a4825491))).map Grid.toRows)
private def box30129_1_gram40_run0 : Option (Grid 12) := box30129_1_gram40_run0Rows.map Grid.ofRows
private theorem box30129_1_gram40_run0_eq : (box30129_1_gram38_right.bind (run row30129Orientation.signs 9 0xb2a882b5b2a5a285b284ba54b482a4825491)) = box30129_1_gram40_run0 := by decide +kernel

private theorem box30129_1_gram40_run : box30129_1_gram38_right.bind (run row30129Orientation.signs 9 0xb2a882b5b2a5a285b284ba54b482a4825491) = box30129_1_gram40_run0 :=
  box30129_1_gram40_run0_eq

def box30129_1_gram40 : Tree 12 := .close 9 0xb2a882b5b2a5a285b284ba54b482a4825491
private theorem box30129_1_gram40_checked : box30129_1_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram40_run (by decide +kernel)

def box30129_1_gram38 : Tree 12 := .split 16 0xa4b842b8a2b5b284b498b2549154984242b89854b254549142b8b49542959154 2 8 (-87496844437334) box30129_1_gram39 box30129_1_gram40
private theorem box30129_1_gram38_checked : box30129_1_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram38_run box30129_1_gram38_left_eq box30129_1_gram38_right_eq box30129_1_gram39_checked box30129_1_gram40_checked

private def box30129_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram37_right.bind (run row30129Orientation.signs 7 0x4251219442b8b485759491544251))).map Grid.toRows)
private def box30129_1_gram41_run0 : Option (Grid 12) := box30129_1_gram41_run0Rows.map Grid.ofRows
private theorem box30129_1_gram41_run0_eq : (box30129_1_gram37_right.bind (run row30129Orientation.signs 7 0x4251219442b8b485759491544251)) = box30129_1_gram41_run0 := by decide +kernel

private theorem box30129_1_gram41_run : box30129_1_gram37_right.bind (run row30129Orientation.signs 7 0x4251219442b8b485759491544251) = box30129_1_gram41_run0 :=
  box30129_1_gram41_run0_eq

private def box30129_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram41_run0 0 0 2 8 (-87496844437334) false).map Grid.toRows)
private def box30129_1_gram41_left : Option (Grid 12) := box30129_1_gram41_leftRows.map Grid.ofRows
private theorem box30129_1_gram41_left_eq : splitChild? row30129Orientation.signs box30129_1_gram41_run0 0 0 2 8 (-87496844437334) false = box30129_1_gram41_left := by decide +kernel

private def box30129_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram41_run0 0 0 2 8 (-87496844437334) true).map Grid.toRows)
private def box30129_1_gram41_right : Option (Grid 12) := box30129_1_gram41_rightRows.map Grid.ofRows
private theorem box30129_1_gram41_right_eq : splitChild? row30129Orientation.signs box30129_1_gram41_run0 0 0 2 8 (-87496844437334) true = box30129_1_gram41_right := by decide +kernel

private def box30129_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram41_left.bind (run row30129Orientation.signs 32 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b49864b5a2b5b26572a4b194b28486b296826582a482b562b062b0529842603250213120321085ba64b842b8b498a2b5ba85a285b2652194b28486b26582b56298423120321085ba42b8ba85b2652194b28486b26582b56285ba42b872a5ba85b28486b2b56242b8a2b5b284a4b8b498b2949842425142b8b4982194984242b89852))).map Grid.toRows)
private def box30129_1_gram42_run0 : Option (Grid 12) := box30129_1_gram42_run0Rows.map Grid.ofRows
private theorem box30129_1_gram42_run0_eq : (box30129_1_gram41_left.bind (run row30129Orientation.signs 32 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b49864b5a2b5b26572a4b194b28486b296826582a482b562b062b0529842603250213120321085ba64b842b8b498a2b5ba85a285b2652194b28486b26582b56298423120321085ba42b8ba85b2652194b28486b26582b56285ba42b872a5ba85b28486b2b56242b8a2b5b284a4b8b498b2949842425142b8b4982194984242b89852)) = box30129_1_gram42_run0 := by decide +kernel

private def box30129_1_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram42_run0.bind (run row30129Orientation.signs 32 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b49864b5a2b5b26572a4b194b28486b296826582a482b562b062b0529842603250213120321085ba64b842b8b498a2b5ba85a285b2652194b28486b26582b5629842))).map Grid.toRows)
private def box30129_1_gram42_run32 : Option (Grid 12) := box30129_1_gram42_run32Rows.map Grid.ofRows
private theorem box30129_1_gram42_run32_eq : (box30129_1_gram42_run0.bind (run row30129Orientation.signs 32 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b49864b5a2b5b26572a4b194b28486b296826582a482b562b062b0529842603250213120321085ba64b842b8b498a2b5ba85a285b2652194b28486b26582b5629842)) = box30129_1_gram42_run32 := by decide +kernel

private def box30129_1_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram42_run32.bind (run row30129Orientation.signs 32 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b498))).map Grid.toRows)
private def box30129_1_gram42_run64 : Option (Grid 12) := box30129_1_gram42_run64Rows.map Grid.ofRows
private theorem box30129_1_gram42_run64_eq : (box30129_1_gram42_run32.bind (run row30129Orientation.signs 32 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b498)) = box30129_1_gram42_run64 := by decide +kernel

private def box30129_1_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram42_run64.bind (run row30129Orientation.signs 10 0x547074507540706360b250b2b0624062b0524052))).map Grid.toRows)
private def box30129_1_gram42_run96 : Option (Grid 12) := box30129_1_gram42_run96Rows.map Grid.ofRows
private theorem box30129_1_gram42_run96_eq : (box30129_1_gram42_run64.bind (run row30129Orientation.signs 10 0x547074507540706360b250b2b0624062b0524052)) = box30129_1_gram42_run96 := by decide +kernel

private theorem box30129_1_gram42_run : box30129_1_gram41_left.bind (run row30129Orientation.signs 106 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b49864b5a2b5b26572a4b194b28486b296826582a482b562b062b0529842603250213120321085ba64b842b8b498a2b5ba85a285b2652194b28486b26582b56298423120321085ba42b8ba85b2652194b28486b26582b56285ba42b872a5ba85b28486b2b56242b8a2b5b284a4b8b498b2949842425142b8b4982194984242b89852) = box30129_1_gram42_run96 :=
  run_from_eq row30129Orientation.signs 32 74 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b49864b5a2b5b26572a4b194b28486b296826582a482b562b062b0529842603250213120321085ba64b842b8b498a2b5ba85a285b2652194b28486b26582b56298423120321085ba42b8ba85b2652194b28486b26582b56285ba42b872a5ba85b28486b2b56242b8a2b5b284a4b8b498b2949842425142b8b4982194984242b89852 box30129_1_gram42_run0_eq (run_from_eq row30129Orientation.signs 32 42 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b49864b5a2b5b26572a4b194b28486b296826582a482b562b062b0529842603250213120321085ba64b842b8b498a2b5ba85a285b2652194b28486b26582b5629842 box30129_1_gram42_run32_eq (run_from_eq row30129Orientation.signs 32 10 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b498 box30129_1_gram42_run64_eq (box30129_1_gram42_run96_eq)))

def box30129_1_gram42 : Tree 12 := .close 106 0x547074507540706360b250b2b0624062b0524052764250b17230321064b942b8b49864b560b5b26572a4b194b2847063b1a2ba8296826582a482b562b062b05260529842764250b172303120321064b942b8b49864b5a2b5b26572a4b194b28486b296826582a482b562b062b0529842603250213120321085ba64b842b8b498a2b5ba85a285b2652194b28486b26582b56298423120321085ba42b8ba85b2652194b28486b26582b56285ba42b872a5ba85b28486b2b56242b8a2b5b284a4b8b498b2949842425142b8b4982194984242b89852
private theorem box30129_1_gram42_checked : box30129_1_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram42_run (by decide +kernel)

private def box30129_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram41_right.bind (run row30129Orientation.signs 15 0xb49898b49842425142b8b49882b52194b2849842425142b8b2a521a5a285))).map Grid.toRows)
private def box30129_1_gram43_run0 : Option (Grid 12) := box30129_1_gram43_run0Rows.map Grid.ofRows
private theorem box30129_1_gram43_run0_eq : (box30129_1_gram41_right.bind (run row30129Orientation.signs 15 0xb49898b49842425142b8b49882b52194b2849842425142b8b2a521a5a285)) = box30129_1_gram43_run0 := by decide +kernel

private theorem box30129_1_gram43_run : box30129_1_gram41_right.bind (run row30129Orientation.signs 15 0xb49898b49842425142b8b49882b52194b2849842425142b8b2a521a5a285) = box30129_1_gram43_run0 :=
  box30129_1_gram43_run0_eq

def box30129_1_gram43 : Tree 12 := .close 15 0xb49898b49842425142b8b49882b52194b2849842425142b8b2a521a5a285
private theorem box30129_1_gram43_checked : box30129_1_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram43_run (by decide +kernel)

def box30129_1_gram41 : Tree 12 := .split 7 0x4251219442b8b485759491544251 2 8 (-87496844437334) box30129_1_gram42 box30129_1_gram43
private theorem box30129_1_gram41_checked : box30129_1_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram41_run box30129_1_gram41_left_eq box30129_1_gram41_right_eq box30129_1_gram42_checked box30129_1_gram43_checked

def box30129_1_gram37 : Tree 12 := .split 8 0xb2a585ba21a5ba85a28585ba86b5ba85 4 5 (65744366799136) box30129_1_gram38 box30129_1_gram41
private theorem box30129_1_gram37_checked : box30129_1_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram36_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram37_run box30129_1_gram37_left_eq box30129_1_gram37_right_eq box30129_1_gram38_checked box30129_1_gram41_checked

private theorem box30129_1_gram44_run : box30129_1_gram36_right.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram36_right :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram36_right

private def box30129_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram36_right 0 0 4 5 (65744366799136) false).map Grid.toRows)
private def box30129_1_gram44_left : Option (Grid 12) := box30129_1_gram44_leftRows.map Grid.ofRows
private theorem box30129_1_gram44_left_eq : splitChild? row30129Orientation.signs box30129_1_gram36_right 0 0 4 5 (65744366799136) false = box30129_1_gram44_left := by decide +kernel

private def box30129_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram36_right 0 0 4 5 (65744366799136) true).map Grid.toRows)
private def box30129_1_gram44_right : Option (Grid 12) := box30129_1_gram44_rightRows.map Grid.ofRows
private theorem box30129_1_gram44_right_eq : splitChild? row30129Orientation.signs box30129_1_gram36_right 0 0 4 5 (65744366799136) true = box30129_1_gram44_right := by decide +kernel

private def box30129_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram44_left.bind (run row30129Orientation.signs 9 0xb874b754875474b954b9b495b4857594b754))).map Grid.toRows)
private def box30129_1_gram45_run0 : Option (Grid 12) := box30129_1_gram45_run0Rows.map Grid.ofRows
private theorem box30129_1_gram45_run0_eq : (box30129_1_gram44_left.bind (run row30129Orientation.signs 9 0xb874b754875474b954b9b495b4857594b754)) = box30129_1_gram45_run0 := by decide +kernel

private theorem box30129_1_gram45_run : box30129_1_gram44_left.bind (run row30129Orientation.signs 9 0xb874b754875474b954b9b495b4857594b754) = box30129_1_gram45_run0 :=
  box30129_1_gram45_run0_eq

def box30129_1_gram45 : Tree 12 := .close 9 0xb874b754875474b954b9b495b4857594b754
private theorem box30129_1_gram45_checked : box30129_1_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram45_run (by decide +kernel)

private def box30129_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram44_right.bind (run row30129Orientation.signs 2 0xb4959154))).map Grid.toRows)
private def box30129_1_gram46_run0 : Option (Grid 12) := box30129_1_gram46_run0Rows.map Grid.ofRows
private theorem box30129_1_gram46_run0_eq : (box30129_1_gram44_right.bind (run row30129Orientation.signs 2 0xb4959154)) = box30129_1_gram46_run0 := by decide +kernel

private theorem box30129_1_gram46_run : box30129_1_gram44_right.bind (run row30129Orientation.signs 2 0xb4959154) = box30129_1_gram46_run0 :=
  box30129_1_gram46_run0_eq

private def box30129_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram46_run0 0 0 2 8 (-87496844437334) false).map Grid.toRows)
private def box30129_1_gram46_left : Option (Grid 12) := box30129_1_gram46_leftRows.map Grid.ofRows
private theorem box30129_1_gram46_left_eq : splitChild? row30129Orientation.signs box30129_1_gram46_run0 0 0 2 8 (-87496844437334) false = box30129_1_gram46_left := by decide +kernel

private def box30129_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram46_run0 0 0 2 8 (-87496844437334) true).map Grid.toRows)
private def box30129_1_gram46_right : Option (Grid 12) := box30129_1_gram46_rightRows.map Grid.ofRows
private theorem box30129_1_gram46_right_eq : splitChild? row30129Orientation.signs box30129_1_gram46_run0 0 0 2 8 (-87496844437334) true = box30129_1_gram46_right := by decide +kernel

private def box30129_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram46_left.bind (run row30129Orientation.signs 12 0x2194425186b521946582425142b886b5b285b26565828652))).map Grid.toRows)
private def box30129_1_gram47_run0 : Option (Grid 12) := box30129_1_gram47_run0Rows.map Grid.ofRows
private theorem box30129_1_gram47_run0_eq : (box30129_1_gram46_left.bind (run row30129Orientation.signs 12 0x2194425186b521946582425142b886b5b285b26565828652)) = box30129_1_gram47_run0 := by decide +kernel

private theorem box30129_1_gram47_run : box30129_1_gram46_left.bind (run row30129Orientation.signs 12 0x2194425186b521946582425142b886b5b285b26565828652) = box30129_1_gram47_run0 :=
  box30129_1_gram47_run0_eq

private def box30129_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram47_run0 0 0 5 8 (-46911178750501) false).map Grid.toRows)
private def box30129_1_gram47_left : Option (Grid 12) := box30129_1_gram47_leftRows.map Grid.ofRows
private theorem box30129_1_gram47_left_eq : splitChild? row30129Orientation.signs box30129_1_gram47_run0 0 0 5 8 (-46911178750501) false = box30129_1_gram47_left := by decide +kernel

private def box30129_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram47_run0 0 0 5 8 (-46911178750501) true).map Grid.toRows)
private def box30129_1_gram47_right : Option (Grid 12) := box30129_1_gram47_rightRows.map Grid.ofRows
private theorem box30129_1_gram47_right_eq : splitChild? row30129Orientation.signs box30129_1_gram47_run0 0 0 5 8 (-46911178750501) true = box30129_1_gram47_right := by decide +kernel

private def box30129_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram47_left.bind (run row30129Orientation.signs 15 0x425154b842b8b498b26565829842984142b886b5b485b285b26565828152))).map Grid.toRows)
private def box30129_1_gram48_run0 : Option (Grid 12) := box30129_1_gram48_run0Rows.map Grid.ofRows
private theorem box30129_1_gram48_run0_eq : (box30129_1_gram47_left.bind (run row30129Orientation.signs 15 0x425154b842b8b498b26565829842984142b886b5b485b285b26565828152)) = box30129_1_gram48_run0 := by decide +kernel

private theorem box30129_1_gram48_run : box30129_1_gram47_left.bind (run row30129Orientation.signs 15 0x425154b842b8b498b26565829842984142b886b5b485b285b26565828152) = box30129_1_gram48_run0 :=
  box30129_1_gram48_run0_eq

def box30129_1_gram48 : Tree 12 := .close 15 0x425154b842b8b498b26565829842984142b886b5b485b285b26565828152
private theorem box30129_1_gram48_checked : box30129_1_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram48_run (by decide +kernel)

private def box30129_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram47_right.bind (run row30129Orientation.signs 3 0x865265b88652))).map Grid.toRows)
private def box30129_1_gram49_run0 : Option (Grid 12) := box30129_1_gram49_run0Rows.map Grid.ofRows
private theorem box30129_1_gram49_run0_eq : (box30129_1_gram47_right.bind (run row30129Orientation.signs 3 0x865265b88652)) = box30129_1_gram49_run0 := by decide +kernel

private theorem box30129_1_gram49_run : box30129_1_gram47_right.bind (run row30129Orientation.signs 3 0x865265b88652) = box30129_1_gram49_run0 :=
  box30129_1_gram49_run0_eq

def box30129_1_gram49 : Tree 12 := .close 3 0x865265b88652
private theorem box30129_1_gram49_checked : box30129_1_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram47_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram49_run (by decide +kernel)

def box30129_1_gram47 : Tree 12 := .split 12 0x2194425186b521946582425142b886b5b285b26565828652 5 8 (-46911178750501) box30129_1_gram48 box30129_1_gram49
private theorem box30129_1_gram47_checked : box30129_1_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram46_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram47_run box30129_1_gram47_left_eq box30129_1_gram47_right_eq box30129_1_gram48_checked box30129_1_gram49_checked

private def box30129_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram46_right.bind (run row30129Orientation.signs 25 0xb28482548542425154b842b8b498b265219465829842425142b886b5b26521946582425142b886b5658286b5b285b2656582))).map Grid.toRows)
private def box30129_1_gram50_run0 : Option (Grid 12) := box30129_1_gram50_run0Rows.map Grid.ofRows
private theorem box30129_1_gram50_run0_eq : (box30129_1_gram46_right.bind (run row30129Orientation.signs 25 0xb28482548542425154b842b8b498b265219465829842425142b886b5b26521946582425142b886b5658286b5b285b2656582)) = box30129_1_gram50_run0 := by decide +kernel

private theorem box30129_1_gram50_run : box30129_1_gram46_right.bind (run row30129Orientation.signs 25 0xb28482548542425154b842b8b498b265219465829842425142b886b5b26521946582425142b886b5658286b5b285b2656582) = box30129_1_gram50_run0 :=
  box30129_1_gram50_run0_eq

def box30129_1_gram50 : Tree 12 := .close 25 0xb28482548542425154b842b8b498b265219465829842425142b886b5b26521946582425142b886b5658286b5b285b2656582
private theorem box30129_1_gram50_checked : box30129_1_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram50_run (by decide +kernel)

def box30129_1_gram46 : Tree 12 := .split 2 0xb4959154 2 8 (-87496844437334) box30129_1_gram47 box30129_1_gram50
private theorem box30129_1_gram46_checked : box30129_1_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram46_run box30129_1_gram46_left_eq box30129_1_gram46_right_eq box30129_1_gram47_checked box30129_1_gram50_checked

def box30129_1_gram44 : Tree 12 := .split 0 0x0 4 5 (65744366799136) box30129_1_gram45 box30129_1_gram46
private theorem box30129_1_gram44_checked : box30129_1_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram44_run box30129_1_gram44_left_eq box30129_1_gram44_right_eq box30129_1_gram45_checked box30129_1_gram46_checked

def box30129_1_gram36 : Tree 12 := .split 0 0x0 5 8 (-79141623271361) box30129_1_gram37 box30129_1_gram44
theorem box30129_1_gram36_checked : box30129_1_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram36_run box30129_1_gram36_left_eq box30129_1_gram36_right_eq box30129_1_gram37_checked box30129_1_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
