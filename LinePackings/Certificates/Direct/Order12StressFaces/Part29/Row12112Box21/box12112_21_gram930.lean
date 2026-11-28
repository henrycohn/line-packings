module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_21_gram930_run : box12112_21_gram910_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram910_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram910_right

private def box12112_21_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram910_right 0 0 2 3 (89319599567400) false).map Grid.toRows)
private def box12112_21_gram930_left : Option (Grid 12) := box12112_21_gram930_leftRows.map Grid.ofRows
private theorem box12112_21_gram930_left_eq : splitChild? row12112Orientation.signs box12112_21_gram910_right 0 0 2 3 (89319599567400) false = box12112_21_gram930_left := by decide +kernel

private def box12112_21_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram910_right 0 0 2 3 (89319599567400) true).map Grid.toRows)
private def box12112_21_gram930_right : Option (Grid 12) := box12112_21_gram930_rightRows.map Grid.ofRows
private theorem box12112_21_gram930_right_eq : splitChild? row12112Orientation.signs box12112_21_gram910_right 0 0 2 3 (89319599567400) true = box12112_21_gram930_right := by decide +kernel

private def box12112_21_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram930_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_21_gram931_run0 : Option (Grid 12) := box12112_21_gram931_run0Rows.map Grid.ofRows
private theorem box12112_21_gram931_run0_eq : (box12112_21_gram930_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_21_gram931_run0 := by decide +kernel

private theorem box12112_21_gram931_run : box12112_21_gram930_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_21_gram931_run0 :=
  box12112_21_gram931_run0_eq

private def box12112_21_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram931_run0 0 0 3 6 (160389876897558) false).map Grid.toRows)
private def box12112_21_gram931_left : Option (Grid 12) := box12112_21_gram931_leftRows.map Grid.ofRows
private theorem box12112_21_gram931_left_eq : splitChild? row12112Orientation.signs box12112_21_gram931_run0 0 0 3 6 (160389876897558) false = box12112_21_gram931_left := by decide +kernel

private def box12112_21_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram931_run0 0 0 3 6 (160389876897558) true).map Grid.toRows)
private def box12112_21_gram931_right : Option (Grid 12) := box12112_21_gram931_rightRows.map Grid.ofRows
private theorem box12112_21_gram931_right_eq : splitChild? row12112Orientation.signs box12112_21_gram931_run0 0 0 3 6 (160389876897558) true = box12112_21_gram931_right := by decide +kernel

private def box12112_21_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram931_left.bind (run row12112Orientation.signs 18 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130))).map Grid.toRows)
private def box12112_21_gram932_run0 : Option (Grid 12) := box12112_21_gram932_run0Rows.map Grid.ofRows
private theorem box12112_21_gram932_run0_eq : (box12112_21_gram931_left.bind (run row12112Orientation.signs 18 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130)) = box12112_21_gram932_run0 := by decide +kernel

private theorem box12112_21_gram932_run : box12112_21_gram931_left.bind (run row12112Orientation.signs 18 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130) = box12112_21_gram932_run0 :=
  box12112_21_gram932_run0_eq

private def box12112_21_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram932_run0 0 0 2 8 (-70675871172964) false).map Grid.toRows)
private def box12112_21_gram932_left : Option (Grid 12) := box12112_21_gram932_leftRows.map Grid.ofRows
private theorem box12112_21_gram932_left_eq : splitChild? row12112Orientation.signs box12112_21_gram932_run0 0 0 2 8 (-70675871172964) false = box12112_21_gram932_left := by decide +kernel

private def box12112_21_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram932_run0 0 0 2 8 (-70675871172964) true).map Grid.toRows)
private def box12112_21_gram932_right : Option (Grid 12) := box12112_21_gram932_rightRows.map Grid.ofRows
private theorem box12112_21_gram932_right_eq : splitChild? row12112Orientation.signs box12112_21_gram932_run0 0 0 2 8 (-70675871172964) true = box12112_21_gram932_right := by decide +kernel

private def box12112_21_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram932_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_21_gram933_run0 : Option (Grid 12) := box12112_21_gram933_run0Rows.map Grid.ofRows
private theorem box12112_21_gram933_run0_eq : (box12112_21_gram932_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_21_gram933_run0 := by decide +kernel

private theorem box12112_21_gram933_run : box12112_21_gram932_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_21_gram933_run0 :=
  box12112_21_gram933_run0_eq

private def box12112_21_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram933_run0 0 0 2 3 (57135100879880) false).map Grid.toRows)
private def box12112_21_gram933_left : Option (Grid 12) := box12112_21_gram933_leftRows.map Grid.ofRows
private theorem box12112_21_gram933_left_eq : splitChild? row12112Orientation.signs box12112_21_gram933_run0 0 0 2 3 (57135100879880) false = box12112_21_gram933_left := by decide +kernel

private def box12112_21_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram933_run0 0 0 2 3 (57135100879880) true).map Grid.toRows)
private def box12112_21_gram933_right : Option (Grid 12) := box12112_21_gram933_rightRows.map Grid.ofRows
private theorem box12112_21_gram933_right_eq : splitChild? row12112Orientation.signs box12112_21_gram933_run0 0 0 2 3 (57135100879880) true = box12112_21_gram933_right := by decide +kernel

private def box12112_21_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram933_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362))).map Grid.toRows)
private def box12112_21_gram934_run0 : Option (Grid 12) := box12112_21_gram934_run0Rows.map Grid.ofRows
private theorem box12112_21_gram934_run0_eq : (box12112_21_gram933_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362)) = box12112_21_gram934_run0 := by decide +kernel

private theorem box12112_21_gram934_run : box12112_21_gram933_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362) = box12112_21_gram934_run0 :=
  box12112_21_gram934_run0_eq

def box12112_21_gram934 : Tree 12 := .close 8 0x32b6b283b873b362b387b873b263b362
private theorem box12112_21_gram934_checked : box12112_21_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram933_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram934_run (by decide +kernel)

private def box12112_21_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram933_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b173b2638653b3628162b062653261322130))).map Grid.toRows)
private def box12112_21_gram935_run0 : Option (Grid 12) := box12112_21_gram935_run0Rows.map Grid.ofRows
private theorem box12112_21_gram935_run0_eq : (box12112_21_gram933_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b173b2638653b3628162b062653261322130)) = box12112_21_gram935_run0 := by decide +kernel

private def box12112_21_gram935_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram935_run0.bind (run row12112Orientation.signs 3 0xb387b873b263))).map Grid.toRows)
private def box12112_21_gram935_run32 : Option (Grid 12) := box12112_21_gram935_run32Rows.map Grid.ofRows
private theorem box12112_21_gram935_run32_eq : (box12112_21_gram935_run0.bind (run row12112Orientation.signs 3 0xb387b873b263)) = box12112_21_gram935_run32 := by decide +kernel

private theorem box12112_21_gram935_run : box12112_21_gram933_right.bind (run row12112Orientation.signs 35 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b173b2638653b3628162b062653261322130) = box12112_21_gram935_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b173b2638653b3628162b062653261322130 box12112_21_gram935_run0_eq (box12112_21_gram935_run32_eq)

private def box12112_21_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram935_run32 0 0 3 6 (136658976288950) false).map Grid.toRows)
private def box12112_21_gram935_left : Option (Grid 12) := box12112_21_gram935_leftRows.map Grid.ofRows
private theorem box12112_21_gram935_left_eq : splitChild? row12112Orientation.signs box12112_21_gram935_run32 0 0 3 6 (136658976288950) false = box12112_21_gram935_left := by decide +kernel

private def box12112_21_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram935_run32 0 0 3 6 (136658976288950) true).map Grid.toRows)
private def box12112_21_gram935_right : Option (Grid 12) := box12112_21_gram935_rightRows.map Grid.ofRows
private theorem box12112_21_gram935_right_eq : splitChild? row12112Orientation.signs box12112_21_gram935_run32 0 0 3 6 (136658976288950) true = box12112_21_gram935_right := by decide +kernel

private def box12112_21_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram935_left.bind (run row12112Orientation.signs 24 0x70636082b8738673b263b3627632b38751867285b8737563b2637263b362b3877683b873b263b3625162653261326032))).map Grid.toRows)
private def box12112_21_gram936_run0 : Option (Grid 12) := box12112_21_gram936_run0Rows.map Grid.ofRows
private theorem box12112_21_gram936_run0_eq : (box12112_21_gram935_left.bind (run row12112Orientation.signs 24 0x70636082b8738673b263b3627632b38751867285b8737563b2637263b362b3877683b873b263b3625162653261326032)) = box12112_21_gram936_run0 := by decide +kernel

private theorem box12112_21_gram936_run : box12112_21_gram935_left.bind (run row12112Orientation.signs 24 0x70636082b8738673b263b3627632b38751867285b8737563b2637263b362b3877683b873b263b3625162653261326032) = box12112_21_gram936_run0 :=
  box12112_21_gram936_run0_eq

private def box12112_21_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram936_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram936_left : Option (Grid 12) := box12112_21_gram936_leftRows.map Grid.ofRows
private theorem box12112_21_gram936_left_eq : splitChild? row12112Orientation.signs box12112_21_gram936_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram936_left := by decide +kernel

private def box12112_21_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram936_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram936_right : Option (Grid 12) := box12112_21_gram936_rightRows.map Grid.ofRows
private theorem box12112_21_gram936_right_eq : splitChild? row12112Orientation.signs box12112_21_gram936_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram936_right := by decide +kernel

private def box12112_21_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram936_left.bind (run row12112Orientation.signs 16 0xb263b063b372b362b873b263b372b362b263b372b362b263b372906292717285))).map Grid.toRows)
private def box12112_21_gram937_run0 : Option (Grid 12) := box12112_21_gram937_run0Rows.map Grid.ofRows
private theorem box12112_21_gram937_run0_eq : (box12112_21_gram936_left.bind (run row12112Orientation.signs 16 0xb263b063b372b362b873b263b372b362b263b372b362b263b372906292717285)) = box12112_21_gram937_run0 := by decide +kernel

private theorem box12112_21_gram937_run : box12112_21_gram936_left.bind (run row12112Orientation.signs 16 0xb263b063b372b362b873b263b372b362b263b372b362b263b372906292717285) = box12112_21_gram937_run0 :=
  box12112_21_gram937_run0_eq

private def box12112_21_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram937_run0 0 0 2 3 (73227350223640) false).map Grid.toRows)
private def box12112_21_gram937_left : Option (Grid 12) := box12112_21_gram937_leftRows.map Grid.ofRows
private theorem box12112_21_gram937_left_eq : splitChild? row12112Orientation.signs box12112_21_gram937_run0 0 0 2 3 (73227350223640) false = box12112_21_gram937_left := by decide +kernel

private def box12112_21_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram937_run0 0 0 2 3 (73227350223640) true).map Grid.toRows)
private def box12112_21_gram937_right : Option (Grid 12) := box12112_21_gram937_rightRows.map Grid.ofRows
private theorem box12112_21_gram937_right_eq : splitChild? row12112Orientation.signs box12112_21_gram937_run0 0 0 2 3 (73227350223640) true = box12112_21_gram937_right := by decide +kernel

private def box12112_21_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram937_left.bind (run row12112Orientation.signs 4 0xb273b263b382b362))).map Grid.toRows)
private def box12112_21_gram938_run0 : Option (Grid 12) := box12112_21_gram938_run0Rows.map Grid.ofRows
private theorem box12112_21_gram938_run0_eq : (box12112_21_gram937_left.bind (run row12112Orientation.signs 4 0xb273b263b382b362)) = box12112_21_gram938_run0 := by decide +kernel

private theorem box12112_21_gram938_run : box12112_21_gram937_left.bind (run row12112Orientation.signs 4 0xb273b263b382b362) = box12112_21_gram938_run0 :=
  box12112_21_gram938_run0_eq

def box12112_21_gram938 : Tree 12 := .close 4 0xb273b263b382b362
private theorem box12112_21_gram938_checked : box12112_21_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram937_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram938_run (by decide +kernel)

private def box12112_21_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram937_right.bind (run row12112Orientation.signs 32 0xb1a4a194a982a152b432a2b142514321421051ba42a5b1a4b563b372b172b362a152b432403143214210a2b8a8b572b3b873b563b263b582b372b36243919271a2514251652193b67285a19472b37183b8737563b2635182b372b36291628162653261325132b9802130))).map Grid.toRows)
private def box12112_21_gram939_run0 : Option (Grid 12) := box12112_21_gram939_run0Rows.map Grid.ofRows
private theorem box12112_21_gram939_run0_eq : (box12112_21_gram937_right.bind (run row12112Orientation.signs 32 0xb1a4a194a982a152b432a2b142514321421051ba42a5b1a4b563b372b172b362a152b432403143214210a2b8a8b572b3b873b563b263b582b372b36243919271a2514251652193b67285a19472b37183b8737563b2635182b372b36291628162653261325132b9802130)) = box12112_21_gram939_run0 := by decide +kernel

private def box12112_21_gram939_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram939_run0.bind (run row12112Orientation.signs 21 0xb1a4a194a982a152b432a2b142514321421051ba42a5b1a4b563b372b172b362a152b432403143214210))).map Grid.toRows)
private def box12112_21_gram939_run32 : Option (Grid 12) := box12112_21_gram939_run32Rows.map Grid.ofRows
private theorem box12112_21_gram939_run32_eq : (box12112_21_gram939_run0.bind (run row12112Orientation.signs 21 0xb1a4a194a982a152b432a2b142514321421051ba42a5b1a4b563b372b172b362a152b432403143214210)) = box12112_21_gram939_run32 := by decide +kernel

private theorem box12112_21_gram939_run : box12112_21_gram937_right.bind (run row12112Orientation.signs 53 0xb1a4a194a982a152b432a2b142514321421051ba42a5b1a4b563b372b172b362a152b432403143214210a2b8a8b572b3b873b563b263b582b372b36243919271a2514251652193b67285a19472b37183b8737563b2635182b372b36291628162653261325132b9802130) = box12112_21_gram939_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb1a4a194a982a152b432a2b142514321421051ba42a5b1a4b563b372b172b362a152b432403143214210a2b8a8b572b3b873b563b263b582b372b36243919271a2514251652193b67285a19472b37183b8737563b2635182b372b36291628162653261325132b9802130 box12112_21_gram939_run0_eq (box12112_21_gram939_run32_eq)

def box12112_21_gram939 : Tree 12 := .close 53 0xb1a4a194a982a152b432a2b142514321421051ba42a5b1a4b563b372b172b362a152b432403143214210a2b8a8b572b3b873b563b263b582b372b36243919271a2514251652193b67285a19472b37183b8737563b2635182b372b36291628162653261325132b9802130
private theorem box12112_21_gram939_checked : box12112_21_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram937_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram939_run (by decide +kernel)

def box12112_21_gram937 : Tree 12 := .split 16 0xb263b063b372b362b873b263b372b362b263b372b362b263b372906292717285 2 3 (73227350223640) box12112_21_gram938 box12112_21_gram939
private theorem box12112_21_gram937_checked : box12112_21_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram936_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram937_run box12112_21_gram937_left_eq box12112_21_gram937_right_eq box12112_21_gram938_checked box12112_21_gram939_checked

private def box12112_21_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram936_right.bind (run row12112Orientation.signs 3 0xb382b3727280))).map Grid.toRows)
private def box12112_21_gram940_run0 : Option (Grid 12) := box12112_21_gram940_run0Rows.map Grid.ofRows
private theorem box12112_21_gram940_run0_eq : (box12112_21_gram936_right.bind (run row12112Orientation.signs 3 0xb382b3727280)) = box12112_21_gram940_run0 := by decide +kernel

private theorem box12112_21_gram940_run : box12112_21_gram936_right.bind (run row12112Orientation.signs 3 0xb382b3727280) = box12112_21_gram940_run0 :=
  box12112_21_gram940_run0_eq

def box12112_21_gram940 : Tree 12 := .close 3 0xb382b3727280
private theorem box12112_21_gram940_checked : box12112_21_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram936_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram940_run (by decide +kernel)

def box12112_21_gram936 : Tree 12 := .split 24 0x70636082b8738673b263b3627632b38751867285b8737563b2637263b362b3877683b873b263b3625162653261326032 2 8 (-93538505663266) box12112_21_gram937 box12112_21_gram940
private theorem box12112_21_gram936_checked : box12112_21_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram935_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram936_run box12112_21_gram936_left_eq box12112_21_gram936_right_eq box12112_21_gram937_checked box12112_21_gram940_checked

private def box12112_21_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram935_right.bind (run row12112Orientation.signs 32 0xb28686b5b86565b382b3b583b873b273b563b263b372b36286526521213032b65386b28651867285b873867375636182b3626532613251328231762172808230723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032))).map Grid.toRows)
private def box12112_21_gram941_run0 : Option (Grid 12) := box12112_21_gram941_run0Rows.map Grid.ofRows
private theorem box12112_21_gram941_run0_eq : (box12112_21_gram935_right.bind (run row12112Orientation.signs 32 0xb28686b5b86565b382b3b583b873b273b563b263b372b36286526521213032b65386b28651867285b873867375636182b3626532613251328231762172808230723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032)) = box12112_21_gram941_run0 := by decide +kernel

private def box12112_21_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram941_run0.bind (run row12112Orientation.signs 19 0xb28686b5b86565b382b3b583b873b273b563b263b372b36286526521213032b65386b2865186))).map Grid.toRows)
private def box12112_21_gram941_run32 : Option (Grid 12) := box12112_21_gram941_run32Rows.map Grid.ofRows
private theorem box12112_21_gram941_run32_eq : (box12112_21_gram941_run0.bind (run row12112Orientation.signs 19 0xb28686b5b86565b382b3b583b873b273b563b263b372b36286526521213032b65386b2865186)) = box12112_21_gram941_run32 := by decide +kernel

private theorem box12112_21_gram941_run : box12112_21_gram935_right.bind (run row12112Orientation.signs 51 0xb28686b5b86565b382b3b583b873b273b563b263b372b36286526521213032b65386b28651867285b873867375636182b3626532613251328231762172808230723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032) = box12112_21_gram941_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb28686b5b86565b382b3b583b873b273b563b263b372b36286526521213032b65386b28651867285b873867375636182b3626532613251328231762172808230723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032 box12112_21_gram941_run0_eq (box12112_21_gram941_run32_eq)

def box12112_21_gram941 : Tree 12 := .close 51 0xb28686b5b86565b382b3b583b873b273b563b263b372b36286526521213032b65386b28651867285b873867375636182b3626532613251328231762172808230723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032
private theorem box12112_21_gram941_checked : box12112_21_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram935_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram941_run (by decide +kernel)

def box12112_21_gram935 : Tree 12 := .split 35 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b173b2638653b3628162b062653261322130 3 6 (136658976288950) box12112_21_gram936 box12112_21_gram941
private theorem box12112_21_gram935_checked : box12112_21_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram933_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram935_run box12112_21_gram935_left_eq box12112_21_gram935_right_eq box12112_21_gram936_checked box12112_21_gram941_checked

def box12112_21_gram933 : Tree 12 := .split 1 0x6582 2 3 (57135100879880) box12112_21_gram934 box12112_21_gram935
private theorem box12112_21_gram933_checked : box12112_21_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram932_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram933_run box12112_21_gram933_left_eq box12112_21_gram933_right_eq box12112_21_gram934_checked box12112_21_gram935_checked

private def box12112_21_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram932_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620))).map Grid.toRows)
private def box12112_21_gram942_run0 : Option (Grid 12) := box12112_21_gram942_run0Rows.map Grid.ofRows
private theorem box12112_21_gram942_run0_eq : (box12112_21_gram932_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620)) = box12112_21_gram942_run0 := by decide +kernel

private theorem box12112_21_gram942_run : box12112_21_gram932_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620) = box12112_21_gram942_run0 :=
  box12112_21_gram942_run0_eq

def box12112_21_gram942 : Tree 12 := .close 4 0x32b6b283b8638620
private theorem box12112_21_gram942_checked : box12112_21_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram932_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram942_run (by decide +kernel)

def box12112_21_gram932 : Tree 12 := .split 18 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130 2 8 (-70675871172964) box12112_21_gram933 box12112_21_gram942
private theorem box12112_21_gram932_checked : box12112_21_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram931_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram932_run box12112_21_gram932_left_eq box12112_21_gram932_right_eq box12112_21_gram933_checked box12112_21_gram942_checked

private def box12112_21_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram931_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_21_gram943_run0 : Option (Grid 12) := box12112_21_gram943_run0Rows.map Grid.ofRows
private theorem box12112_21_gram943_run0_eq : (box12112_21_gram931_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_21_gram943_run0 := by decide +kernel

private theorem box12112_21_gram943_run : box12112_21_gram931_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_21_gram943_run0 :=
  box12112_21_gram943_run0_eq

def box12112_21_gram943 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_21_gram943_checked : box12112_21_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram931_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram943_run (by decide +kernel)

def box12112_21_gram931 : Tree 12 := .split 1 0x6032 3 6 (160389876897558) box12112_21_gram932 box12112_21_gram943
private theorem box12112_21_gram931_checked : box12112_21_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram930_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram931_run box12112_21_gram931_left_eq box12112_21_gram931_right_eq box12112_21_gram932_checked box12112_21_gram943_checked

private def box12112_21_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram930_right.bind (run row12112Orientation.signs 32 0x72837183916281629271823191628162927182312130321072838673816282317621213032107283867381626132823176212130321072838673816276326132213032107283867321306120321021303210425372302130))).map Grid.toRows)
private def box12112_21_gram944_run0 : Option (Grid 12) := box12112_21_gram944_run0Rows.map Grid.ofRows
private theorem box12112_21_gram944_run0_eq : (box12112_21_gram930_right.bind (run row12112Orientation.signs 32 0x72837183916281629271823191628162927182312130321072838673816282317621213032107283867381626132823176212130321072838673816276326132213032107283867321306120321021303210425372302130)) = box12112_21_gram944_run0 := by decide +kernel

private def box12112_21_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram944_run0.bind (run row12112Orientation.signs 12 0x728371839162816292718231916281629271823121303210))).map Grid.toRows)
private def box12112_21_gram944_run32 : Option (Grid 12) := box12112_21_gram944_run32Rows.map Grid.ofRows
private theorem box12112_21_gram944_run32_eq : (box12112_21_gram944_run0.bind (run row12112Orientation.signs 12 0x728371839162816292718231916281629271823121303210)) = box12112_21_gram944_run32 := by decide +kernel

private theorem box12112_21_gram944_run : box12112_21_gram930_right.bind (run row12112Orientation.signs 44 0x72837183916281629271823191628162927182312130321072838673816282317621213032107283867381626132823176212130321072838673816276326132213032107283867321306120321021303210425372302130) = box12112_21_gram944_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x72837183916281629271823191628162927182312130321072838673816282317621213032107283867381626132823176212130321072838673816276326132213032107283867321306120321021303210425372302130 box12112_21_gram944_run0_eq (box12112_21_gram944_run32_eq)

private def box12112_21_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram944_run32 0 0 3 6 (160389876897558) false).map Grid.toRows)
private def box12112_21_gram944_left : Option (Grid 12) := box12112_21_gram944_leftRows.map Grid.ofRows
private theorem box12112_21_gram944_left_eq : splitChild? row12112Orientation.signs box12112_21_gram944_run32 0 0 3 6 (160389876897558) false = box12112_21_gram944_left := by decide +kernel

private def box12112_21_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram944_run32 0 0 3 6 (160389876897558) true).map Grid.toRows)
private def box12112_21_gram944_right : Option (Grid 12) := box12112_21_gram944_rightRows.map Grid.ofRows
private theorem box12112_21_gram944_right_eq : splitChild? row12112Orientation.signs box12112_21_gram944_run32 0 0 3 6 (160389876897558) true = box12112_21_gram944_right := by decide +kernel

private def box12112_21_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram944_left.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142b4326432b132403143214230b387b873b2638453b36242514031752143214230b387b873b263b3625132403143214230b3875186a194b873b263b36291625162653240314321b1204210b387b873b263b063658261824391823172314031b3877183b873b362936291628162439192718673b263726393629162613260329271))).map Grid.toRows)
private def box12112_21_gram945_run0 : Option (Grid 12) := box12112_21_gram945_run0Rows.map Grid.ofRows
private theorem box12112_21_gram945_run0_eq : (box12112_21_gram944_left.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142b4326432b132403143214230b387b873b2638453b36242514031752143214230b387b873b263b3625132403143214230b3875186a194b873b263b36291625162653240314321b1204210b387b873b263b063658261824391823172314031b3877183b873b362936291628162439192718673b263726393629162613260329271)) = box12112_21_gram945_run0 := by decide +kernel

private def box12112_21_gram945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram945_run0.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142b4326432b132403143214230b387b873b2638453b36242514031752143214230b387b873b263b3625132403143214230b3875186a194b873b263b36291625162))).map Grid.toRows)
private def box12112_21_gram945_run32 : Option (Grid 12) := box12112_21_gram945_run32Rows.map Grid.ofRows
private theorem box12112_21_gram945_run32_eq : (box12112_21_gram945_run0.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142b4326432b132403143214230b387b873b2638453b36242514031752143214230b387b873b263b3625132403143214230b3875186a194b873b263b36291625162)) = box12112_21_gram945_run32 := by decide +kernel

private def box12112_21_gram945_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram945_run32.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142))).map Grid.toRows)
private def box12112_21_gram945_run64 : Option (Grid 12) := box12112_21_gram945_run64Rows.map Grid.ofRows
private theorem box12112_21_gram945_run64_eq : (box12112_21_gram945_run32.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142)) = box12112_21_gram945_run64 := by decide +kernel

private def box12112_21_gram945_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram945_run64.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b4214321))).map Grid.toRows)
private def box12112_21_gram945_run96 : Option (Grid 12) := box12112_21_gram945_run96Rows.map Grid.ofRows
private theorem box12112_21_gram945_run96_eq : (box12112_21_gram945_run64.bind (run row12112Orientation.signs 32 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b4214321)) = box12112_21_gram945_run96 := by decide +kernel

private def box12112_21_gram945_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram945_run96.bind (run row12112Orientation.signs 6 0xb3874296b1a4b873b172b362))).map Grid.toRows)
private def box12112_21_gram945_run128 : Option (Grid 12) := box12112_21_gram945_run128Rows.map Grid.ofRows
private theorem box12112_21_gram945_run128_eq : (box12112_21_gram945_run96.bind (run row12112Orientation.signs 6 0xb3874296b1a4b873b172b362)) = box12112_21_gram945_run128 := by decide +kernel

private theorem box12112_21_gram945_run : box12112_21_gram944_left.bind (run row12112Orientation.signs 134 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142b4326432b132403143214230b387b873b2638453b36242514031752143214230b387b873b263b3625132403143214230b3875186a194b873b263b36291625162653240314321b1204210b387b873b263b063658261824391823172314031b3877183b873b362936291628162439192718673b263726393629162613260329271) = box12112_21_gram945_run128 :=
  run_from_eq row12112Orientation.signs 32 102 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142b4326432b132403143214230b387b873b2638453b36242514031752143214230b387b873b263b3625132403143214230b3875186a194b873b263b36291625162653240314321b1204210b387b873b263b063658261824391823172314031b3877183b873b362936291628162439192718673b263726393629162613260329271 box12112_21_gram945_run0_eq (run_from_eq row12112Orientation.signs 32 70 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142b4326432b132403143214230b387b873b2638453b36242514031752143214230b387b873b263b3625132403143214230b3875186a194b873b263b36291625162 box12112_21_gram945_run32_eq (run_from_eq row12112Orientation.signs 32 38 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142 box12112_21_gram945_run64_eq (run_from_eq row12112Orientation.signs 32 6 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b4214321 box12112_21_gram945_run96_eq (box12112_21_gram945_run128_eq))))

private def box12112_21_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram945_run128 0 0 2 8 (-87878706243560) false).map Grid.toRows)
private def box12112_21_gram945_left : Option (Grid 12) := box12112_21_gram945_leftRows.map Grid.ofRows
private theorem box12112_21_gram945_left_eq : splitChild? row12112Orientation.signs box12112_21_gram945_run128 0 0 2 8 (-87878706243560) false = box12112_21_gram945_left := by decide +kernel

private def box12112_21_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram945_run128 0 0 2 8 (-87878706243560) true).map Grid.toRows)
private def box12112_21_gram945_right : Option (Grid 12) := box12112_21_gram945_rightRows.map Grid.ofRows
private theorem box12112_21_gram945_right_eq : splitChild? row12112Orientation.signs box12112_21_gram945_run128 0 0 2 8 (-87878706243560) true = box12112_21_gram945_right := by decide +kernel

private def box12112_21_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram945_left.bind (run row12112Orientation.signs 27 0xb362b271b261b387b873b172b342b142b261b42143214230b38742967285b1a4b8736182b172b362a1426432b2614031b42143214230))).map Grid.toRows)
private def box12112_21_gram946_run0 : Option (Grid 12) := box12112_21_gram946_run0Rows.map Grid.ofRows
private theorem box12112_21_gram946_run0_eq : (box12112_21_gram945_left.bind (run row12112Orientation.signs 27 0xb362b271b261b387b873b172b342b142b261b42143214230b38742967285b1a4b8736182b172b362a1426432b2614031b42143214230)) = box12112_21_gram946_run0 := by decide +kernel

private theorem box12112_21_gram946_run : box12112_21_gram945_left.bind (run row12112Orientation.signs 27 0xb362b271b261b387b873b172b342b142b261b42143214230b38742967285b1a4b8736182b172b362a1426432b2614031b42143214230) = box12112_21_gram946_run0 :=
  box12112_21_gram946_run0_eq

def box12112_21_gram946 : Tree 12 := .close 27 0xb362b271b261b387b873b172b342b142b261b42143214230b38742967285b1a4b8736182b172b362a1426432b2614031b42143214230
private theorem box12112_21_gram946_checked : box12112_21_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram945_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram946_run (by decide +kernel)

private def box12112_21_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram945_right.bind (run row12112Orientation.signs 2 0x81628132))).map Grid.toRows)
private def box12112_21_gram947_run0 : Option (Grid 12) := box12112_21_gram947_run0Rows.map Grid.ofRows
private theorem box12112_21_gram947_run0_eq : (box12112_21_gram945_right.bind (run row12112Orientation.signs 2 0x81628132)) = box12112_21_gram947_run0 := by decide +kernel

private theorem box12112_21_gram947_run : box12112_21_gram945_right.bind (run row12112Orientation.signs 2 0x81628132) = box12112_21_gram947_run0 :=
  box12112_21_gram947_run0_eq

def box12112_21_gram947 : Tree 12 := .close 2 0x81628132
private theorem box12112_21_gram947_checked : box12112_21_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram945_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram947_run (by decide +kernel)

def box12112_21_gram945 : Tree 12 := .split 134 0xb3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b421432142304296b1a46482a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b362a142b4326432b132403143214230b387b873b2638453b36242514031752143214230b387b873b263b3625132403143214230b3875186a194b873b263b36291625162653240314321b1204210b387b873b263b063658261824391823172314031b3877183b873b362936291628162439192718673b263726393629162613260329271 2 8 (-87878706243560) box12112_21_gram946 box12112_21_gram947
private theorem box12112_21_gram945_checked : box12112_21_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram944_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram945_run box12112_21_gram945_left_eq box12112_21_gram945_right_eq box12112_21_gram946_checked box12112_21_gram947_checked

private def box12112_21_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram944_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_21_gram948_run0 : Option (Grid 12) := box12112_21_gram948_run0Rows.map Grid.ofRows
private theorem box12112_21_gram948_run0_eq : (box12112_21_gram944_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_21_gram948_run0 := by decide +kernel

private theorem box12112_21_gram948_run : box12112_21_gram944_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_21_gram948_run0 :=
  box12112_21_gram948_run0_eq

def box12112_21_gram948 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_21_gram948_checked : box12112_21_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram944_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram948_run (by decide +kernel)

def box12112_21_gram944 : Tree 12 := .split 44 0x72837183916281629271823191628162927182312130321072838673816282317621213032107283867381626132823176212130321072838673816276326132213032107283867321306120321021303210425372302130 3 6 (160389876897558) box12112_21_gram945 box12112_21_gram948
private theorem box12112_21_gram944_checked : box12112_21_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram930_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram944_run box12112_21_gram944_left_eq box12112_21_gram944_right_eq box12112_21_gram945_checked box12112_21_gram948_checked

def box12112_21_gram930 : Tree 12 := .split 0 0x0 2 3 (89319599567400) box12112_21_gram931 box12112_21_gram944
theorem box12112_21_gram930_checked : box12112_21_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram910_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram930_run box12112_21_gram930_left_eq box12112_21_gram930_right_eq box12112_21_gram931_checked box12112_21_gram944_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
