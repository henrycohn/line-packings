module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram960_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_28_gram1008_run0 : Option (Grid 12) := box12112_28_gram1008_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1008_run0_eq : (box12112_28_gram960_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_28_gram1008_run0 := by decide +kernel

private theorem box12112_28_gram1008_run : box12112_28_gram960_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_28_gram1008_run0 :=
  box12112_28_gram1008_run0_eq

private def box12112_28_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1008_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram1008_left : Option (Grid 12) := box12112_28_gram1008_leftRows.map Grid.ofRows
private theorem box12112_28_gram1008_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1008_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram1008_left := by decide +kernel

private def box12112_28_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1008_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram1008_right : Option (Grid 12) := box12112_28_gram1008_rightRows.map Grid.ofRows
private theorem box12112_28_gram1008_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1008_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram1008_right := by decide +kernel

private theorem box12112_28_gram1009_run : box12112_28_gram1008_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1008_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1008_left

private def box12112_28_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1008_left 0 0 2 3 (76339006400543) false).map Grid.toRows)
private def box12112_28_gram1009_left : Option (Grid 12) := box12112_28_gram1009_leftRows.map Grid.ofRows
private theorem box12112_28_gram1009_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1008_left 0 0 2 3 (76339006400543) false = box12112_28_gram1009_left := by decide +kernel

private def box12112_28_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1008_left 0 0 2 3 (76339006400543) true).map Grid.toRows)
private def box12112_28_gram1009_right : Option (Grid 12) := box12112_28_gram1009_rightRows.map Grid.ofRows
private theorem box12112_28_gram1009_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1008_left 0 0 2 3 (76339006400543) true = box12112_28_gram1009_right := by decide +kernel

private def box12112_28_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1009_left.bind (run row12112Orientation.signs 3 0xb16261322130))).map Grid.toRows)
private def box12112_28_gram1010_run0 : Option (Grid 12) := box12112_28_gram1010_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1010_run0_eq : (box12112_28_gram1009_left.bind (run row12112Orientation.signs 3 0xb16261322130)) = box12112_28_gram1010_run0 := by decide +kernel

private theorem box12112_28_gram1010_run : box12112_28_gram1009_left.bind (run row12112Orientation.signs 3 0xb16261322130) = box12112_28_gram1010_run0 :=
  box12112_28_gram1010_run0_eq

private def box12112_28_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1010_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram1010_left : Option (Grid 12) := box12112_28_gram1010_leftRows.map Grid.ofRows
private theorem box12112_28_gram1010_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1010_run0 0 0 3 6 (56241106166754) false = box12112_28_gram1010_left := by decide +kernel

private def box12112_28_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1010_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram1010_right : Option (Grid 12) := box12112_28_gram1010_rightRows.map Grid.ofRows
private theorem box12112_28_gram1010_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1010_run0 0 0 3 6 (56241106166754) true = box12112_28_gram1010_right := by decide +kernel

private def box12112_28_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1010_left.bind (run row12112Orientation.signs 4 0x7263768386526532))).map Grid.toRows)
private def box12112_28_gram1011_run0 : Option (Grid 12) := box12112_28_gram1011_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1011_run0_eq : (box12112_28_gram1010_left.bind (run row12112Orientation.signs 4 0x7263768386526532)) = box12112_28_gram1011_run0 := by decide +kernel

private theorem box12112_28_gram1011_run : box12112_28_gram1010_left.bind (run row12112Orientation.signs 4 0x7263768386526532) = box12112_28_gram1011_run0 :=
  box12112_28_gram1011_run0_eq

private def box12112_28_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1011_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1011_left : Option (Grid 12) := box12112_28_gram1011_leftRows.map Grid.ofRows
private theorem box12112_28_gram1011_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1011_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1011_left := by decide +kernel

private def box12112_28_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1011_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1011_right : Option (Grid 12) := box12112_28_gram1011_rightRows.map Grid.ofRows
private theorem box12112_28_gram1011_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1011_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1011_right := by decide +kernel

private def box12112_28_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1011_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b3729286b2638163b37286328673b26376327283728575635382))).map Grid.toRows)
private def box12112_28_gram1012_run0 : Option (Grid 12) := box12112_28_gram1012_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1012_run0_eq : (box12112_28_gram1011_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b3729286b2638163b37286328673b26376327283728575635382)) = box12112_28_gram1012_run0 := by decide +kernel

private theorem box12112_28_gram1012_run : box12112_28_gram1011_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b3729286b2638163b37286328673b26376327283728575635382) = box12112_28_gram1012_run0 :=
  box12112_28_gram1012_run0_eq

private def box12112_28_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1012_run0 0 0 2 3 (68412232376904) false).map Grid.toRows)
private def box12112_28_gram1012_left : Option (Grid 12) := box12112_28_gram1012_leftRows.map Grid.ofRows
private theorem box12112_28_gram1012_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1012_run0 0 0 2 3 (68412232376904) false = box12112_28_gram1012_left := by decide +kernel

private def box12112_28_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1012_run0 0 0 2 3 (68412232376904) true).map Grid.toRows)
private def box12112_28_gram1012_right : Option (Grid 12) := box12112_28_gram1012_rightRows.map Grid.ofRows
private theorem box12112_28_gram1012_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1012_run0 0 0 2 3 (68412232376904) true = box12112_28_gram1012_right := by decide +kernel

private def box12112_28_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1012_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130))).map Grid.toRows)
private def box12112_28_gram1013_run0 : Option (Grid 12) := box12112_28_gram1013_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1013_run0_eq : (box12112_28_gram1012_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130)) = box12112_28_gram1013_run0 := by decide +kernel

private theorem box12112_28_gram1013_run : box12112_28_gram1012_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130) = box12112_28_gram1013_run0 :=
  box12112_28_gram1013_run0_eq

def box12112_28_gram1013 : Tree 12 := .close 12 0xb1a5a194b5635382518291626532b1328132613251322130
private theorem box12112_28_gram1013_checked : box12112_28_gram1013.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1012_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1013_run (by decide +kernel)

private def box12112_28_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1012_right.bind (run row12112Orientation.signs 30 0x514343b2b482b37284524352b832543242b154614251532151ba54969586b1a5a1947283b563b26353825182b37291626532b1328132613251322130))).map Grid.toRows)
private def box12112_28_gram1014_run0 : Option (Grid 12) := box12112_28_gram1014_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1014_run0_eq : (box12112_28_gram1012_right.bind (run row12112Orientation.signs 30 0x514343b2b482b37284524352b832543242b154614251532151ba54969586b1a5a1947283b563b26353825182b37291626532b1328132613251322130)) = box12112_28_gram1014_run0 := by decide +kernel

private theorem box12112_28_gram1014_run : box12112_28_gram1012_right.bind (run row12112Orientation.signs 30 0x514343b2b482b37284524352b832543242b154614251532151ba54969586b1a5a1947283b563b26353825182b37291626532b1328132613251322130) = box12112_28_gram1014_run0 :=
  box12112_28_gram1014_run0_eq

def box12112_28_gram1014 : Tree 12 := .close 30 0x514343b2b482b37284524352b832543242b154614251532151ba54969586b1a5a1947283b563b26353825182b37291626532b1328132613251322130
private theorem box12112_28_gram1014_checked : box12112_28_gram1014.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1012_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1014_run (by decide +kernel)

def box12112_28_gram1012 : Tree 12 := .split 18 0xb263b372b263b372b263b3729286b2638163b37286328673b26376327283728575635382 2 3 (68412232376904) box12112_28_gram1013 box12112_28_gram1014
private theorem box12112_28_gram1012_checked : box12112_28_gram1012.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1011_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1012_run box12112_28_gram1012_left_eq box12112_28_gram1012_right_eq box12112_28_gram1013_checked box12112_28_gram1014_checked

private def box12112_28_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1011_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563b172916265327132613251322130538692863286b376b27676837283658263828632))).map Grid.toRows)
private def box12112_28_gram1015_run0 : Option (Grid 12) := box12112_28_gram1015_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1015_run0_eq : (box12112_28_gram1011_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563b172916265327132613251322130538692863286b376b27676837283658263828632)) = box12112_28_gram1015_run0 := by decide +kernel

private theorem box12112_28_gram1015_run : box12112_28_gram1011_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563b172916265327132613251322130538692863286b376b27676837283658263828632) = box12112_28_gram1015_run0 :=
  box12112_28_gram1015_run0_eq

def box12112_28_gram1015 : Tree 12 := .close 20 0xb1a5a194b563b172916265327132613251322130538692863286b376b27676837283658263828632
private theorem box12112_28_gram1015_checked : box12112_28_gram1015.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1011_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1015_run (by decide +kernel)

def box12112_28_gram1011 : Tree 12 := .split 4 0x7263768386526532 2 8 (-107688636678230) box12112_28_gram1012 box12112_28_gram1015
private theorem box12112_28_gram1011_checked : box12112_28_gram1011.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1010_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1011_run box12112_28_gram1011_left_eq box12112_28_gram1011_right_eq box12112_28_gram1012_checked box12112_28_gram1015_checked

private def box12112_28_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1010_right.bind (run row12112Orientation.signs 8 0x72857563726376838163865265326132))).map Grid.toRows)
private def box12112_28_gram1016_run0 : Option (Grid 12) := box12112_28_gram1016_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1016_run0_eq : (box12112_28_gram1010_right.bind (run row12112Orientation.signs 8 0x72857563726376838163865265326132)) = box12112_28_gram1016_run0 := by decide +kernel

private theorem box12112_28_gram1016_run : box12112_28_gram1010_right.bind (run row12112Orientation.signs 8 0x72857563726376838163865265326132) = box12112_28_gram1016_run0 :=
  box12112_28_gram1016_run0_eq

private def box12112_28_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1016_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1016_left : Option (Grid 12) := box12112_28_gram1016_leftRows.map Grid.ofRows
private theorem box12112_28_gram1016_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1016_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1016_left := by decide +kernel

private def box12112_28_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1016_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1016_right : Option (Grid 12) := box12112_28_gram1016_rightRows.map Grid.ofRows
private theorem box12112_28_gram1016_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1016_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1016_right := by decide +kernel

private def box12112_28_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1016_left.bind (run row12112Orientation.signs 32 0x42b3426343b24321431042966481645164804081403143b2b3724251549695869286b2635182b3728632813286738173b263b37276326532713251327283b2635382))).map Grid.toRows)
private def box12112_28_gram1017_run0 : Option (Grid 12) := box12112_28_gram1017_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1017_run0_eq : (box12112_28_gram1016_left.bind (run row12112Orientation.signs 32 0x42b3426343b24321431042966481645164804081403143b2b3724251549695869286b2635182b3728632813286738173b263b37276326532713251327283b2635382)) = box12112_28_gram1017_run0 := by decide +kernel

private def box12112_28_gram1017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1017_run0.bind (run row12112Orientation.signs 1 0x42b3))).map Grid.toRows)
private def box12112_28_gram1017_run32 : Option (Grid 12) := box12112_28_gram1017_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1017_run32_eq : (box12112_28_gram1017_run0.bind (run row12112Orientation.signs 1 0x42b3)) = box12112_28_gram1017_run32 := by decide +kernel

private theorem box12112_28_gram1017_run : box12112_28_gram1016_left.bind (run row12112Orientation.signs 33 0x42b3426343b24321431042966481645164804081403143b2b3724251549695869286b2635182b3728632813286738173b263b37276326532713251327283b2635382) = box12112_28_gram1017_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x42b3426343b24321431042966481645164804081403143b2b3724251549695869286b2635182b3728632813286738173b263b37276326532713251327283b2635382 box12112_28_gram1017_run0_eq (box12112_28_gram1017_run32_eq)

def box12112_28_gram1017 : Tree 12 := .close 33 0x42b3426343b24321431042966481645164804081403143b2b3724251549695869286b2635182b3728632813286738173b263b37276326532713251327283b2635382
private theorem box12112_28_gram1017_checked : box12112_28_gram1017.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1016_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1017_run (by decide +kernel)

private def box12112_28_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1016_right.bind (run row12112Orientation.signs 1 0x6382))).map Grid.toRows)
private def box12112_28_gram1018_run0 : Option (Grid 12) := box12112_28_gram1018_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1018_run0_eq : (box12112_28_gram1016_right.bind (run row12112Orientation.signs 1 0x6382)) = box12112_28_gram1018_run0 := by decide +kernel

private theorem box12112_28_gram1018_run : box12112_28_gram1016_right.bind (run row12112Orientation.signs 1 0x6382) = box12112_28_gram1018_run0 :=
  box12112_28_gram1018_run0_eq

def box12112_28_gram1018 : Tree 12 := .close 1 0x6382
private theorem box12112_28_gram1018_checked : box12112_28_gram1018.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1016_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1018_run (by decide +kernel)

def box12112_28_gram1016 : Tree 12 := .split 8 0x72857563726376838163865265326132 2 8 (-107688636678230) box12112_28_gram1017 box12112_28_gram1018
private theorem box12112_28_gram1016_checked : box12112_28_gram1016.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1010_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1016_run box12112_28_gram1016_left_eq box12112_28_gram1016_right_eq box12112_28_gram1017_checked box12112_28_gram1018_checked

def box12112_28_gram1010 : Tree 12 := .split 3 0xb16261322130 3 6 (56241106166754) box12112_28_gram1011 box12112_28_gram1016
private theorem box12112_28_gram1010_checked : box12112_28_gram1010.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1009_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1010_run box12112_28_gram1010_left_eq box12112_28_gram1010_right_eq box12112_28_gram1011_checked box12112_28_gram1016_checked

private def box12112_28_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1009_right.bind (run row12112Orientation.signs 9 0x9271752172834253b1626132513272302130))).map Grid.toRows)
private def box12112_28_gram1019_run0 : Option (Grid 12) := box12112_28_gram1019_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1019_run0_eq : (box12112_28_gram1009_right.bind (run row12112Orientation.signs 9 0x9271752172834253b1626132513272302130)) = box12112_28_gram1019_run0 := by decide +kernel

private theorem box12112_28_gram1019_run : box12112_28_gram1009_right.bind (run row12112Orientation.signs 9 0x9271752172834253b1626132513272302130) = box12112_28_gram1019_run0 :=
  box12112_28_gram1019_run0_eq

private def box12112_28_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1019_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram1019_left : Option (Grid 12) := box12112_28_gram1019_leftRows.map Grid.ofRows
private theorem box12112_28_gram1019_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1019_run0 0 0 3 6 (56241106166754) false = box12112_28_gram1019_left := by decide +kernel

private def box12112_28_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1019_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram1019_right : Option (Grid 12) := box12112_28_gram1019_rightRows.map Grid.ofRows
private theorem box12112_28_gram1019_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1019_run0 0 0 3 6 (56241106166754) true = box12112_28_gram1019_right := by decide +kernel

private def box12112_28_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1019_left.bind (run row12112Orientation.signs 2 0x91639362))).map Grid.toRows)
private def box12112_28_gram1020_run0 : Option (Grid 12) := box12112_28_gram1020_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1020_run0_eq : (box12112_28_gram1019_left.bind (run row12112Orientation.signs 2 0x91639362)) = box12112_28_gram1020_run0 := by decide +kernel

private theorem box12112_28_gram1020_run : box12112_28_gram1019_left.bind (run row12112Orientation.signs 2 0x91639362) = box12112_28_gram1020_run0 :=
  box12112_28_gram1020_run0_eq

private def box12112_28_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1020_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1020_left : Option (Grid 12) := box12112_28_gram1020_leftRows.map Grid.ofRows
private theorem box12112_28_gram1020_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1020_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1020_left := by decide +kernel

private def box12112_28_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1020_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1020_right : Option (Grid 12) := box12112_28_gram1020_rightRows.map Grid.ofRows
private theorem box12112_28_gram1020_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1020_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1020_right := by decide +kernel

private def box12112_28_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1020_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_28_gram1021_run0 : Option (Grid 12) := box12112_28_gram1021_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1021_run0_eq : (box12112_28_gram1020_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_28_gram1021_run0 := by decide +kernel

private theorem box12112_28_gram1021_run : box12112_28_gram1020_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_28_gram1021_run0 :=
  box12112_28_gram1021_run0_eq

private def box12112_28_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1021_run0 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram1021_left : Option (Grid 12) := box12112_28_gram1021_leftRows.map Grid.ofRows
private theorem box12112_28_gram1021_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1021_run0 0 0 2 3 (84265780424182) false = box12112_28_gram1021_left := by decide +kernel

private def box12112_28_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1021_run0 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram1021_right : Option (Grid 12) := box12112_28_gram1021_rightRows.map Grid.ofRows
private theorem box12112_28_gram1021_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1021_run0 0 0 2 3 (84265780424182) true = box12112_28_gram1021_right := by decide +kernel

private def box12112_28_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1021_left.bind (run row12112Orientation.signs 32 0x21838173816371b28652b1426532b4324261326163214321643042306194b2634263b3724031432164304210b2634063b372b172403143217285b263b372439175214210728572839183b263936281528132613251326032927175212130))).map Grid.toRows)
private def box12112_28_gram1022_run0 : Option (Grid 12) := box12112_28_gram1022_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1022_run0_eq : (box12112_28_gram1021_left.bind (run row12112Orientation.signs 32 0x21838173816371b28652b1426532b4324261326163214321643042306194b2634263b3724031432164304210b2634063b372b172403143217285b263b372439175214210728572839183b263936281528132613251326032927175212130)) = box12112_28_gram1022_run0 := by decide +kernel

private def box12112_28_gram1022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1022_run0.bind (run row12112Orientation.signs 15 0x21838173816371b28652b1426532b4324261326163214321643042306194))).map Grid.toRows)
private def box12112_28_gram1022_run32 : Option (Grid 12) := box12112_28_gram1022_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1022_run32_eq : (box12112_28_gram1022_run0.bind (run row12112Orientation.signs 15 0x21838173816371b28652b1426532b4324261326163214321643042306194)) = box12112_28_gram1022_run32 := by decide +kernel

private theorem box12112_28_gram1022_run : box12112_28_gram1021_left.bind (run row12112Orientation.signs 47 0x21838173816371b28652b1426532b4324261326163214321643042306194b2634263b3724031432164304210b2634063b372b172403143217285b263b372439175214210728572839183b263936281528132613251326032927175212130) = box12112_28_gram1022_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x21838173816371b28652b1426532b4324261326163214321643042306194b2634263b3724031432164304210b2634063b372b172403143217285b263b372439175214210728572839183b263936281528132613251326032927175212130 box12112_28_gram1022_run0_eq (box12112_28_gram1022_run32_eq)

def box12112_28_gram1022 : Tree 12 := .close 47 0x21838173816371b28652b1426532b4324261326163214321643042306194b2634263b3724031432164304210b2634063b372b172403143217285b263b372439175214210728572839183b263936281528132613251326032927175212130
private theorem box12112_28_gram1022_checked : box12112_28_gram1022.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1021_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1022_run (by decide +kernel)

private def box12112_28_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1021_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342538132613260322130))).map Grid.toRows)
private def box12112_28_gram1023_run0 : Option (Grid 12) := box12112_28_gram1023_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1023_run0_eq : (box12112_28_gram1021_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342538132613260322130)) = box12112_28_gram1023_run0 := by decide +kernel

private theorem box12112_28_gram1023_run : box12112_28_gram1021_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342538132613260322130) = box12112_28_gram1023_run0 :=
  box12112_28_gram1023_run0_eq

def box12112_28_gram1023 : Tree 12 := .close 12 0x619464304031432143914210918342538132613260322130
private theorem box12112_28_gram1023_checked : box12112_28_gram1023.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1021_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1023_run (by decide +kernel)

def box12112_28_gram1021 : Tree 12 := .split 1 0x7283 2 3 (84265780424182) box12112_28_gram1022 box12112_28_gram1023
private theorem box12112_28_gram1021_checked : box12112_28_gram1021.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1020_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1021_run box12112_28_gram1021_left_eq box12112_28_gram1021_right_eq box12112_28_gram1022_checked box12112_28_gram1023_checked

private def box12112_28_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1020_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_28_gram1024_run0 : Option (Grid 12) := box12112_28_gram1024_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1024_run0_eq : (box12112_28_gram1020_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_28_gram1024_run0 := by decide +kernel

private theorem box12112_28_gram1024_run : box12112_28_gram1020_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_28_gram1024_run0 :=
  box12112_28_gram1024_run0_eq

private def box12112_28_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1024_run0 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram1024_left : Option (Grid 12) := box12112_28_gram1024_leftRows.map Grid.ofRows
private theorem box12112_28_gram1024_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1024_run0 0 0 2 3 (84265780424182) false = box12112_28_gram1024_left := by decide +kernel

private def box12112_28_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1024_run0 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram1024_right : Option (Grid 12) := box12112_28_gram1024_rightRows.map Grid.ofRows
private theorem box12112_28_gram1024_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1024_run0 0 0 2 3 (84265780424182) true = box12112_28_gram1024_right := by decide +kernel

private def box12112_28_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1024_left.bind (run row12112Orientation.signs 22 0xb372b362b271b1a5b563b2635182b372b172653281327132a1947283b2635382916281526132513292712130))).map Grid.toRows)
private def box12112_28_gram1025_run0 : Option (Grid 12) := box12112_28_gram1025_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1025_run0_eq : (box12112_28_gram1024_left.bind (run row12112Orientation.signs 22 0xb372b362b271b1a5b563b2635182b372b172653281327132a1947283b2635382916281526132513292712130)) = box12112_28_gram1025_run0 := by decide +kernel

private theorem box12112_28_gram1025_run : box12112_28_gram1024_left.bind (run row12112Orientation.signs 22 0xb372b362b271b1a5b563b2635182b372b172653281327132a1947283b2635382916281526132513292712130) = box12112_28_gram1025_run0 :=
  box12112_28_gram1025_run0_eq

def box12112_28_gram1025 : Tree 12 := .close 22 0xb372b362b271b1a5b563b2635182b372b172653281327132a1947283b2635382916281526132513292712130
private theorem box12112_28_gram1025_checked : box12112_28_gram1025.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1024_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1025_run (by decide +kernel)

private def box12112_28_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1024_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130))).map Grid.toRows)
private def box12112_28_gram1026_run0 : Option (Grid 12) := box12112_28_gram1026_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1026_run0_eq : (box12112_28_gram1024_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130)) = box12112_28_gram1026_run0 := by decide +kernel

private theorem box12112_28_gram1026_run : box12112_28_gram1024_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130) = box12112_28_gram1026_run0 :=
  box12112_28_gram1026_run0_eq

private def box12112_28_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1026_run0 0 0 3 6 (50360198565897) false).map Grid.toRows)
private def box12112_28_gram1026_left : Option (Grid 12) := box12112_28_gram1026_leftRows.map Grid.ofRows
private theorem box12112_28_gram1026_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1026_run0 0 0 3 6 (50360198565897) false = box12112_28_gram1026_left := by decide +kernel

private def box12112_28_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1026_run0 0 0 3 6 (50360198565897) true).map Grid.toRows)
private def box12112_28_gram1026_right : Option (Grid 12) := box12112_28_gram1026_rightRows.map Grid.ofRows
private theorem box12112_28_gram1026_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1026_run0 0 0 3 6 (50360198565897) true = box12112_28_gram1026_right := by decide +kernel

private def box12112_28_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1026_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032))).map Grid.toRows)
private def box12112_28_gram1027_run0 : Option (Grid 12) := box12112_28_gram1027_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1027_run0_eq : (box12112_28_gram1026_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032)) = box12112_28_gram1027_run0 := by decide +kernel

private theorem box12112_28_gram1027_run : box12112_28_gram1026_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032) = box12112_28_gram1027_run0 :=
  box12112_28_gram1027_run0_eq

def box12112_28_gram1027 : Tree 12 := .close 9 0x619464304031432143919362916261326032
private theorem box12112_28_gram1027_checked : box12112_28_gram1027.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1026_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1027_run (by decide +kernel)

private def box12112_28_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1026_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032))).map Grid.toRows)
private def box12112_28_gram1028_run0 : Option (Grid 12) := box12112_28_gram1028_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1028_run0_eq : (box12112_28_gram1026_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032)) = box12112_28_gram1028_run0 := by decide +kernel

private theorem box12112_28_gram1028_run : box12112_28_gram1026_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032) = box12112_28_gram1028_run0 :=
  box12112_28_gram1028_run0_eq

def box12112_28_gram1028 : Tree 12 := .close 7 0x6194643040314321439193626032
private theorem box12112_28_gram1028_checked : box12112_28_gram1028.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1026_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1028_run (by decide +kernel)

def box12112_28_gram1026 : Tree 12 := .split 8 0x92614251421091626132513292712130 3 6 (50360198565897) box12112_28_gram1027 box12112_28_gram1028
private theorem box12112_28_gram1026_checked : box12112_28_gram1026.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1024_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1026_run box12112_28_gram1026_left_eq box12112_28_gram1026_right_eq box12112_28_gram1027_checked box12112_28_gram1028_checked

def box12112_28_gram1024 : Tree 12 := .split 1 0x7285 2 3 (84265780424182) box12112_28_gram1025 box12112_28_gram1026
private theorem box12112_28_gram1024_checked : box12112_28_gram1024.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1020_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1024_run box12112_28_gram1024_left_eq box12112_28_gram1024_right_eq box12112_28_gram1025_checked box12112_28_gram1026_checked

def box12112_28_gram1020 : Tree 12 := .split 2 0x91639362 2 8 (-107688636678230) box12112_28_gram1021 box12112_28_gram1024
private theorem box12112_28_gram1020_checked : box12112_28_gram1020.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1019_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1020_run box12112_28_gram1020_left_eq box12112_28_gram1020_right_eq box12112_28_gram1021_checked box12112_28_gram1024_checked

private def box12112_28_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1019_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_28_gram1029_run0 : Option (Grid 12) := box12112_28_gram1029_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1029_run0_eq : (box12112_28_gram1019_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_28_gram1029_run0 := by decide +kernel

private theorem box12112_28_gram1029_run : box12112_28_gram1019_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_28_gram1029_run0 :=
  box12112_28_gram1029_run0_eq

private def box12112_28_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1029_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1029_left : Option (Grid 12) := box12112_28_gram1029_leftRows.map Grid.ofRows
private theorem box12112_28_gram1029_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1029_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1029_left := by decide +kernel

private def box12112_28_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1029_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1029_right : Option (Grid 12) := box12112_28_gram1029_rightRows.map Grid.ofRows
private theorem box12112_28_gram1029_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1029_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1029_right := by decide +kernel

private theorem box12112_28_gram1030_run : box12112_28_gram1029_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1029_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1029_left

private def box12112_28_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1029_left 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram1030_left : Option (Grid 12) := box12112_28_gram1030_leftRows.map Grid.ofRows
private theorem box12112_28_gram1030_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1029_left 0 0 2 3 (84265780424182) false = box12112_28_gram1030_left := by decide +kernel

private def box12112_28_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1029_left 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram1030_right : Option (Grid 12) := box12112_28_gram1030_rightRows.map Grid.ofRows
private theorem box12112_28_gram1030_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1029_left 0 0 2 3 (84265780424182) true = box12112_28_gram1030_right := by decide +kernel

private def box12112_28_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1030_left.bind (run row12112Orientation.signs 32 0xb241b42142304263b172b432403143214296b263b3726430b263b372403143217285b26343919261752142107283718393629162815281326132513260322130))).map Grid.toRows)
private def box12112_28_gram1031_run0 : Option (Grid 12) := box12112_28_gram1031_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1031_run0_eq : (box12112_28_gram1030_left.bind (run row12112Orientation.signs 32 0xb241b42142304263b172b432403143214296b263b3726430b263b372403143217285b26343919261752142107283718393629162815281326132513260322130)) = box12112_28_gram1031_run0 := by decide +kernel

private theorem box12112_28_gram1031_run : box12112_28_gram1030_left.bind (run row12112Orientation.signs 32 0xb241b42142304263b172b432403143214296b263b3726430b263b372403143217285b26343919261752142107283718393629162815281326132513260322130) = box12112_28_gram1031_run0 :=
  box12112_28_gram1031_run0_eq

def box12112_28_gram1031 : Tree 12 := .close 32 0xb241b42142304263b172b432403143214296b263b3726430b263b372403143217285b26343919261752142107283718393629162815281326132513260322130
private theorem box12112_28_gram1031_checked : box12112_28_gram1031.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1030_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1031_run (by decide +kernel)

private def box12112_28_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1030_right.bind (run row12112Orientation.signs 16 0x3061619464304063403143214391425142109362916261325132603292712130))).map Grid.toRows)
private def box12112_28_gram1032_run0 : Option (Grid 12) := box12112_28_gram1032_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1032_run0_eq : (box12112_28_gram1030_right.bind (run row12112Orientation.signs 16 0x3061619464304063403143214391425142109362916261325132603292712130)) = box12112_28_gram1032_run0 := by decide +kernel

private theorem box12112_28_gram1032_run : box12112_28_gram1030_right.bind (run row12112Orientation.signs 16 0x3061619464304063403143214391425142109362916261325132603292712130) = box12112_28_gram1032_run0 :=
  box12112_28_gram1032_run0_eq

def box12112_28_gram1032 : Tree 12 := .close 16 0x3061619464304063403143214391425142109362916261325132603292712130
private theorem box12112_28_gram1032_checked : box12112_28_gram1032.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1030_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1032_run (by decide +kernel)

def box12112_28_gram1030 : Tree 12 := .split 0 0x0 2 3 (84265780424182) box12112_28_gram1031 box12112_28_gram1032
private theorem box12112_28_gram1030_checked : box12112_28_gram1030.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1029_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1030_run box12112_28_gram1030_left_eq box12112_28_gram1030_right_eq box12112_28_gram1031_checked box12112_28_gram1032_checked

private def box12112_28_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1029_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_28_gram1033_run0 : Option (Grid 12) := box12112_28_gram1033_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1033_run0_eq : (box12112_28_gram1029_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_28_gram1033_run0 := by decide +kernel

private theorem box12112_28_gram1033_run : box12112_28_gram1029_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_28_gram1033_run0 :=
  box12112_28_gram1033_run0_eq

private def box12112_28_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1033_run0 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram1033_left : Option (Grid 12) := box12112_28_gram1033_leftRows.map Grid.ofRows
private theorem box12112_28_gram1033_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1033_run0 0 0 2 3 (84265780424182) false = box12112_28_gram1033_left := by decide +kernel

private def box12112_28_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1033_run0 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram1033_right : Option (Grid 12) := box12112_28_gram1033_rightRows.map Grid.ofRows
private theorem box12112_28_gram1033_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1033_run0 0 0 2 3 (84265780424182) true = box12112_28_gram1033_right := by decide +kernel

private def box12112_28_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1033_left.bind (run row12112Orientation.signs 21 0x71b6b1a5b5635182b372b1727632653281327132a1947283b26372635382916281526132513292712130))).map Grid.toRows)
private def box12112_28_gram1034_run0 : Option (Grid 12) := box12112_28_gram1034_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1034_run0_eq : (box12112_28_gram1033_left.bind (run row12112Orientation.signs 21 0x71b6b1a5b5635182b372b1727632653281327132a1947283b26372635382916281526132513292712130)) = box12112_28_gram1034_run0 := by decide +kernel

private theorem box12112_28_gram1034_run : box12112_28_gram1033_left.bind (run row12112Orientation.signs 21 0x71b6b1a5b5635182b372b1727632653281327132a1947283b26372635382916281526132513292712130) = box12112_28_gram1034_run0 :=
  box12112_28_gram1034_run0_eq

def box12112_28_gram1034 : Tree 12 := .close 21 0x71b6b1a5b5635182b372b1727632653281327132a1947283b26372635382916281526132513292712130
private theorem box12112_28_gram1034_checked : box12112_28_gram1034.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1033_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1034_run (by decide +kernel)

private def box12112_28_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1033_right.bind (run row12112Orientation.signs 16 0x3061619464304063403143214391425142109362916261325132603292712130))).map Grid.toRows)
private def box12112_28_gram1035_run0 : Option (Grid 12) := box12112_28_gram1035_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1035_run0_eq : (box12112_28_gram1033_right.bind (run row12112Orientation.signs 16 0x3061619464304063403143214391425142109362916261325132603292712130)) = box12112_28_gram1035_run0 := by decide +kernel

private theorem box12112_28_gram1035_run : box12112_28_gram1033_right.bind (run row12112Orientation.signs 16 0x3061619464304063403143214391425142109362916261325132603292712130) = box12112_28_gram1035_run0 :=
  box12112_28_gram1035_run0_eq

def box12112_28_gram1035 : Tree 12 := .close 16 0x3061619464304063403143214391425142109362916261325132603292712130
private theorem box12112_28_gram1035_checked : box12112_28_gram1035.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1033_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1035_run (by decide +kernel)

def box12112_28_gram1033 : Tree 12 := .split 1 0x7285 2 3 (84265780424182) box12112_28_gram1034 box12112_28_gram1035
private theorem box12112_28_gram1033_checked : box12112_28_gram1033.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1029_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1033_run box12112_28_gram1033_left_eq box12112_28_gram1033_right_eq box12112_28_gram1034_checked box12112_28_gram1035_checked

def box12112_28_gram1029 : Tree 12 := .split 1 0x7683 2 8 (-107688636678230) box12112_28_gram1030 box12112_28_gram1033
private theorem box12112_28_gram1029_checked : box12112_28_gram1029.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1019_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1029_run box12112_28_gram1029_left_eq box12112_28_gram1029_right_eq box12112_28_gram1030_checked box12112_28_gram1033_checked

def box12112_28_gram1019 : Tree 12 := .split 9 0x9271752172834253b1626132513272302130 3 6 (56241106166754) box12112_28_gram1020 box12112_28_gram1029
private theorem box12112_28_gram1019_checked : box12112_28_gram1019.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1009_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1019_run box12112_28_gram1019_left_eq box12112_28_gram1019_right_eq box12112_28_gram1020_checked box12112_28_gram1029_checked

def box12112_28_gram1009 : Tree 12 := .split 0 0x0 2 3 (76339006400543) box12112_28_gram1010 box12112_28_gram1019
private theorem box12112_28_gram1009_checked : box12112_28_gram1009.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1008_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1009_run box12112_28_gram1009_left_eq box12112_28_gram1009_right_eq box12112_28_gram1010_checked box12112_28_gram1019_checked

private def box12112_28_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1008_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram1036_run0 : Option (Grid 12) := box12112_28_gram1036_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1036_run0_eq : (box12112_28_gram1008_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram1036_run0 := by decide +kernel

private theorem box12112_28_gram1036_run : box12112_28_gram1008_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram1036_run0 :=
  box12112_28_gram1036_run0_eq

private def box12112_28_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1036_run0 0 0 2 3 (76339006400543) false).map Grid.toRows)
private def box12112_28_gram1036_left : Option (Grid 12) := box12112_28_gram1036_leftRows.map Grid.ofRows
private theorem box12112_28_gram1036_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1036_run0 0 0 2 3 (76339006400543) false = box12112_28_gram1036_left := by decide +kernel

private def box12112_28_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1036_run0 0 0 2 3 (76339006400543) true).map Grid.toRows)
private def box12112_28_gram1036_right : Option (Grid 12) := box12112_28_gram1036_rightRows.map Grid.ofRows
private theorem box12112_28_gram1036_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1036_run0 0 0 2 3 (76339006400543) true = box12112_28_gram1036_right := by decide +kernel

private def box12112_28_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1036_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_28_gram1037_run0 : Option (Grid 12) := box12112_28_gram1037_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1037_run0_eq : (box12112_28_gram1036_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_28_gram1037_run0 := by decide +kernel

private theorem box12112_28_gram1037_run : box12112_28_gram1036_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_28_gram1037_run0 :=
  box12112_28_gram1037_run0_eq

def box12112_28_gram1037 : Tree 12 := .close 3 0x865286326532
private theorem box12112_28_gram1037_checked : box12112_28_gram1037.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1036_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1037_run (by decide +kernel)

private def box12112_28_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1036_right.bind (run row12112Orientation.signs 4 0x8652653251322130))).map Grid.toRows)
private def box12112_28_gram1038_run0 : Option (Grid 12) := box12112_28_gram1038_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1038_run0_eq : (box12112_28_gram1036_right.bind (run row12112Orientation.signs 4 0x8652653251322130)) = box12112_28_gram1038_run0 := by decide +kernel

private theorem box12112_28_gram1038_run : box12112_28_gram1036_right.bind (run row12112Orientation.signs 4 0x8652653251322130) = box12112_28_gram1038_run0 :=
  box12112_28_gram1038_run0_eq

private def box12112_28_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1038_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram1038_left : Option (Grid 12) := box12112_28_gram1038_leftRows.map Grid.ofRows
private theorem box12112_28_gram1038_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1038_run0 0 0 3 6 (56241106166754) false = box12112_28_gram1038_left := by decide +kernel

private def box12112_28_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1038_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram1038_right : Option (Grid 12) := box12112_28_gram1038_rightRows.map Grid.ofRows
private theorem box12112_28_gram1038_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1038_run0 0 0 3 6 (56241106166754) true = box12112_28_gram1038_right := by decide +kernel

private def box12112_28_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1038_left.bind (run row12112Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12112_28_gram1039_run0 : Option (Grid 12) := box12112_28_gram1039_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1039_run0_eq : (box12112_28_gram1038_left.bind (run row12112Orientation.signs 2 0x61326032)) = box12112_28_gram1039_run0 := by decide +kernel

private theorem box12112_28_gram1039_run : box12112_28_gram1038_left.bind (run row12112Orientation.signs 2 0x61326032) = box12112_28_gram1039_run0 :=
  box12112_28_gram1039_run0_eq

private def box12112_28_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1039_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram1039_left : Option (Grid 12) := box12112_28_gram1039_leftRows.map Grid.ofRows
private theorem box12112_28_gram1039_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1039_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram1039_left := by decide +kernel

private def box12112_28_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1039_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram1039_right : Option (Grid 12) := box12112_28_gram1039_rightRows.map Grid.ofRows
private theorem box12112_28_gram1039_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1039_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram1039_right := by decide +kernel

private def box12112_28_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1039_left.bind (run row12112Orientation.signs 32 0xb4212130321042962186b1a46194a154b263b45343b254829182b372b1724352a1426481428142515386846572837183b563b263726361825182653281326480b1205496958653869286b376846576838163b063806365828632))).map Grid.toRows)
private def box12112_28_gram1040_run0 : Option (Grid 12) := box12112_28_gram1040_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1040_run0_eq : (box12112_28_gram1039_left.bind (run row12112Orientation.signs 32 0xb4212130321042962186b1a46194a154b263b45343b254829182b372b1724352a1426481428142515386846572837183b563b263726361825182653281326480b1205496958653869286b376846576838163b063806365828632)) = box12112_28_gram1040_run0 := by decide +kernel

private def box12112_28_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1040_run0.bind (run row12112Orientation.signs 13 0xb4212130321042962186b1a46194a154b263b45343b254829182))).map Grid.toRows)
private def box12112_28_gram1040_run32 : Option (Grid 12) := box12112_28_gram1040_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1040_run32_eq : (box12112_28_gram1040_run0.bind (run row12112Orientation.signs 13 0xb4212130321042962186b1a46194a154b263b45343b254829182)) = box12112_28_gram1040_run32 := by decide +kernel

private theorem box12112_28_gram1040_run : box12112_28_gram1039_left.bind (run row12112Orientation.signs 45 0xb4212130321042962186b1a46194a154b263b45343b254829182b372b1724352a1426481428142515386846572837183b563b263726361825182653281326480b1205496958653869286b376846576838163b063806365828632) = box12112_28_gram1040_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb4212130321042962186b1a46194a154b263b45343b254829182b372b1724352a1426481428142515386846572837183b563b263726361825182653281326480b1205496958653869286b376846576838163b063806365828632 box12112_28_gram1040_run0_eq (box12112_28_gram1040_run32_eq)

def box12112_28_gram1040 : Tree 12 := .close 45 0xb4212130321042962186b1a46194a154b263b45343b254829182b372b1724352a1426481428142515386846572837183b563b263726361825182653281326480b1205496958653869286b376846576838163b063806365828632
private theorem box12112_28_gram1040_checked : box12112_28_gram1040.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1039_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1040_run (by decide +kernel)

private def box12112_28_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1039_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_28_gram1041_run0 : Option (Grid 12) := box12112_28_gram1041_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1041_run0_eq : (box12112_28_gram1039_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_28_gram1041_run0 := by decide +kernel

private theorem box12112_28_gram1041_run : box12112_28_gram1039_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_28_gram1041_run0 :=
  box12112_28_gram1041_run0_eq

def box12112_28_gram1041 : Tree 12 := .close 1 0x8632
private theorem box12112_28_gram1041_checked : box12112_28_gram1041.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1039_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1041_run (by decide +kernel)

def box12112_28_gram1039 : Tree 12 := .split 2 0x61326032 2 8 (-85142843986939) box12112_28_gram1040 box12112_28_gram1041
private theorem box12112_28_gram1039_checked : box12112_28_gram1039.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1038_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1039_run box12112_28_gram1039_left_eq box12112_28_gram1039_right_eq box12112_28_gram1040_checked box12112_28_gram1041_checked

private def box12112_28_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1038_right.bind (run row12112Orientation.signs 4 0x7683865265326132))).map Grid.toRows)
private def box12112_28_gram1042_run0 : Option (Grid 12) := box12112_28_gram1042_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1042_run0_eq : (box12112_28_gram1038_right.bind (run row12112Orientation.signs 4 0x7683865265326132)) = box12112_28_gram1042_run0 := by decide +kernel

private theorem box12112_28_gram1042_run : box12112_28_gram1038_right.bind (run row12112Orientation.signs 4 0x7683865265326132) = box12112_28_gram1042_run0 :=
  box12112_28_gram1042_run0_eq

private def box12112_28_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1042_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram1042_left : Option (Grid 12) := box12112_28_gram1042_leftRows.map Grid.ofRows
private theorem box12112_28_gram1042_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1042_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram1042_left := by decide +kernel

private def box12112_28_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1042_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram1042_right : Option (Grid 12) := box12112_28_gram1042_rightRows.map Grid.ofRows
private theorem box12112_28_gram1042_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1042_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram1042_right := by decide +kernel

private def box12112_28_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1042_left.bind (run row12112Orientation.signs 32 0xb194b963b45343b25482b17293629162b5327132438142814251213084965496958693865386928632865186b976b376b276b1768465768372837183826372638163658263828632))).map Grid.toRows)
private def box12112_28_gram1043_run0 : Option (Grid 12) := box12112_28_gram1043_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1043_run0_eq : (box12112_28_gram1042_left.bind (run row12112Orientation.signs 32 0xb194b963b45343b25482b17293629162b5327132438142814251213084965496958693865386928632865186b976b376b276b1768465768372837183826372638163658263828632)) = box12112_28_gram1043_run0 := by decide +kernel

private def box12112_28_gram1043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1043_run0.bind (run row12112Orientation.signs 4 0xb194b963b45343b2))).map Grid.toRows)
private def box12112_28_gram1043_run32 : Option (Grid 12) := box12112_28_gram1043_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1043_run32_eq : (box12112_28_gram1043_run0.bind (run row12112Orientation.signs 4 0xb194b963b45343b2)) = box12112_28_gram1043_run32 := by decide +kernel

private theorem box12112_28_gram1043_run : box12112_28_gram1042_left.bind (run row12112Orientation.signs 36 0xb194b963b45343b25482b17293629162b5327132438142814251213084965496958693865386928632865186b976b376b276b1768465768372837183826372638163658263828632) = box12112_28_gram1043_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb194b963b45343b25482b17293629162b5327132438142814251213084965496958693865386928632865186b976b376b276b1768465768372837183826372638163658263828632 box12112_28_gram1043_run0_eq (box12112_28_gram1043_run32_eq)

def box12112_28_gram1043 : Tree 12 := .close 36 0xb194b963b45343b25482b17293629162b5327132438142814251213084965496958693865386928632865186b976b376b276b1768465768372837183826372638163658263828632
private theorem box12112_28_gram1043_checked : box12112_28_gram1043.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1042_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1043_run (by decide +kernel)

private def box12112_28_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1042_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_28_gram1044_run0 : Option (Grid 12) := box12112_28_gram1044_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1044_run0_eq : (box12112_28_gram1042_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_28_gram1044_run0 := by decide +kernel

private theorem box12112_28_gram1044_run : box12112_28_gram1042_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_28_gram1044_run0 :=
  box12112_28_gram1044_run0_eq

def box12112_28_gram1044 : Tree 12 := .close 1 0x8632
private theorem box12112_28_gram1044_checked : box12112_28_gram1044.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1042_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1044_run (by decide +kernel)

def box12112_28_gram1042 : Tree 12 := .split 4 0x7683865265326132 2 8 (-85142843986939) box12112_28_gram1043 box12112_28_gram1044
private theorem box12112_28_gram1042_checked : box12112_28_gram1042.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1038_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1042_run box12112_28_gram1042_left_eq box12112_28_gram1042_right_eq box12112_28_gram1043_checked box12112_28_gram1044_checked

def box12112_28_gram1038 : Tree 12 := .split 4 0x8652653251322130 3 6 (56241106166754) box12112_28_gram1039 box12112_28_gram1042
private theorem box12112_28_gram1038_checked : box12112_28_gram1038.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1036_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1038_run box12112_28_gram1038_left_eq box12112_28_gram1038_right_eq box12112_28_gram1039_checked box12112_28_gram1042_checked

def box12112_28_gram1036 : Tree 12 := .split 1 0x4285 2 3 (76339006400543) box12112_28_gram1037 box12112_28_gram1038
private theorem box12112_28_gram1036_checked : box12112_28_gram1036.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1008_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1036_run box12112_28_gram1036_left_eq box12112_28_gram1036_right_eq box12112_28_gram1037_checked box12112_28_gram1038_checked

def box12112_28_gram1008 : Tree 12 := .split 4 0x5120506365326032 2 8 (-96415740332584) box12112_28_gram1009 box12112_28_gram1036
theorem box12112_28_gram1008_checked : box12112_28_gram1008.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram960_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1008_run box12112_28_gram1008_left_eq box12112_28_gram1008_right_eq box12112_28_gram1009_checked box12112_28_gram1036_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
