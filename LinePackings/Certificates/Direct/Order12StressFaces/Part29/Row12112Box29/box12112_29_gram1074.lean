module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1073_left.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_29_gram1074_run0 : Option (Grid 12) := box12112_29_gram1074_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1074_run0_eq : (box12112_29_gram1073_left.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_29_gram1074_run0 := by decide +kernel

private theorem box12112_29_gram1074_run : box12112_29_gram1073_left.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_29_gram1074_run0 :=
  box12112_29_gram1074_run0_eq

private def box12112_29_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1074_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram1074_left : Option (Grid 12) := box12112_29_gram1074_leftRows.map Grid.ofRows
private theorem box12112_29_gram1074_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1074_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram1074_left := by decide +kernel

private def box12112_29_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1074_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram1074_right : Option (Grid 12) := box12112_29_gram1074_rightRows.map Grid.ofRows
private theorem box12112_29_gram1074_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1074_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram1074_right := by decide +kernel

private theorem box12112_29_gram1075_run : box12112_29_gram1074_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1074_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1074_left

private def box12112_29_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1074_left 0 0 2 3 (76785105136809) false).map Grid.toRows)
private def box12112_29_gram1075_left : Option (Grid 12) := box12112_29_gram1075_leftRows.map Grid.ofRows
private theorem box12112_29_gram1075_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1074_left 0 0 2 3 (76785105136809) false = box12112_29_gram1075_left := by decide +kernel

private def box12112_29_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1074_left 0 0 2 3 (76785105136809) true).map Grid.toRows)
private def box12112_29_gram1075_right : Option (Grid 12) := box12112_29_gram1075_rightRows.map Grid.ofRows
private theorem box12112_29_gram1075_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1074_left 0 0 2 3 (76785105136809) true = box12112_29_gram1075_right := by decide +kernel

private def box12112_29_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1075_left.bind (run row12112Orientation.signs 8 0x9271b160728575637263b06361322130))).map Grid.toRows)
private def box12112_29_gram1076_run0 : Option (Grid 12) := box12112_29_gram1076_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1076_run0_eq : (box12112_29_gram1075_left.bind (run row12112Orientation.signs 8 0x9271b160728575637263b06361322130)) = box12112_29_gram1076_run0 := by decide +kernel

private theorem box12112_29_gram1076_run : box12112_29_gram1075_left.bind (run row12112Orientation.signs 8 0x9271b160728575637263b06361322130) = box12112_29_gram1076_run0 :=
  box12112_29_gram1076_run0_eq

private def box12112_29_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1076_run0 0 0 3 6 (80115272322727) false).map Grid.toRows)
private def box12112_29_gram1076_left : Option (Grid 12) := box12112_29_gram1076_leftRows.map Grid.ofRows
private theorem box12112_29_gram1076_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1076_run0 0 0 3 6 (80115272322727) false = box12112_29_gram1076_left := by decide +kernel

private def box12112_29_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1076_run0 0 0 3 6 (80115272322727) true).map Grid.toRows)
private def box12112_29_gram1076_right : Option (Grid 12) := box12112_29_gram1076_rightRows.map Grid.ofRows
private theorem box12112_29_gram1076_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1076_run0 0 0 3 6 (80115272322727) true = box12112_29_gram1076_right := by decide +kernel

private def box12112_29_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1076_left.bind (run row12112Orientation.signs 7 0x72857563b2637263768365326132))).map Grid.toRows)
private def box12112_29_gram1077_run0 : Option (Grid 12) := box12112_29_gram1077_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1077_run0_eq : (box12112_29_gram1076_left.bind (run row12112Orientation.signs 7 0x72857563b2637263768365326132)) = box12112_29_gram1077_run0 := by decide +kernel

private theorem box12112_29_gram1077_run : box12112_29_gram1076_left.bind (run row12112Orientation.signs 7 0x72857563b2637263768365326132) = box12112_29_gram1077_run0 :=
  box12112_29_gram1077_run0_eq

private def box12112_29_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1077_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1077_left : Option (Grid 12) := box12112_29_gram1077_leftRows.map Grid.ofRows
private theorem box12112_29_gram1077_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1077_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1077_left := by decide +kernel

private def box12112_29_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1077_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1077_right : Option (Grid 12) := box12112_29_gram1077_rightRows.map Grid.ofRows
private theorem box12112_29_gram1077_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1077_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1077_right := by decide +kernel

private def box12112_29_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1077_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132432143104296a15264814031a2b8a8b58465b863b563b26343b2b372b8326532513264816451425154969586538692868465b2638163b37286328673b263b3727632653251327283b2635382b372))).map Grid.toRows)
private def box12112_29_gram1078_run0 : Option (Grid 12) := box12112_29_gram1078_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1078_run0_eq : (box12112_29_gram1077_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132432143104296a15264814031a2b8a8b58465b863b563b26343b2b372b8326532513264816451425154969586538692868465b2638163b37286328673b263b3727632653251327283b2635382b372)) = box12112_29_gram1078_run0 := by decide +kernel

private def box12112_29_gram1078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1078_run0.bind (run row12112Orientation.signs 10 0xb1a4b432b132432143104296a15264814031a2b8))).map Grid.toRows)
private def box12112_29_gram1078_run32 : Option (Grid 12) := box12112_29_gram1078_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1078_run32_eq : (box12112_29_gram1078_run0.bind (run row12112Orientation.signs 10 0xb1a4b432b132432143104296a15264814031a2b8)) = box12112_29_gram1078_run32 := by decide +kernel

private theorem box12112_29_gram1078_run : box12112_29_gram1077_left.bind (run row12112Orientation.signs 42 0xb1a4b432b132432143104296a15264814031a2b8a8b58465b863b563b26343b2b372b8326532513264816451425154969586538692868465b2638163b37286328673b263b3727632653251327283b2635382b372) = box12112_29_gram1078_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4b432b132432143104296a15264814031a2b8a8b58465b863b563b26343b2b372b8326532513264816451425154969586538692868465b2638163b37286328673b263b3727632653251327283b2635382b372 box12112_29_gram1078_run0_eq (box12112_29_gram1078_run32_eq)

def box12112_29_gram1078 : Tree 12 := .close 42 0xb1a4b432b132432143104296a15264814031a2b8a8b58465b863b563b26343b2b372b8326532513264816451425154969586538692868465b2638163b37286328673b263b3727632653251327283b2635382b372
private theorem box12112_29_gram1078_checked : box12112_29_gram1078.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1077_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1078_run (by decide +kernel)

private def box12112_29_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1077_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_29_gram1079_run0 : Option (Grid 12) := box12112_29_gram1079_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1079_run0_eq : (box12112_29_gram1077_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_29_gram1079_run0 := by decide +kernel

private theorem box12112_29_gram1079_run : box12112_29_gram1077_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_29_gram1079_run0 :=
  box12112_29_gram1079_run0_eq

def box12112_29_gram1079 : Tree 12 := .close 2 0x86528632
private theorem box12112_29_gram1079_checked : box12112_29_gram1079.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1077_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1079_run (by decide +kernel)

def box12112_29_gram1077 : Tree 12 := .split 7 0x72857563b2637263768365326132 2 8 (-108078129635757) box12112_29_gram1078 box12112_29_gram1079
private theorem box12112_29_gram1077_checked : box12112_29_gram1077.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1076_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1077_run box12112_29_gram1077_left_eq box12112_29_gram1077_right_eq box12112_29_gram1078_checked box12112_29_gram1079_checked

private def box12112_29_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1076_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b362b263b372b263b37272857563b2637263a1947683916265326132))).map Grid.toRows)
private def box12112_29_gram1080_run0 : Option (Grid 12) := box12112_29_gram1080_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1080_run0_eq : (box12112_29_gram1076_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b362b263b372b263b37272857563b2637263a1947683916265326132)) = box12112_29_gram1080_run0 := by decide +kernel

private theorem box12112_29_gram1080_run : box12112_29_gram1076_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b362b263b372b263b37272857563b2637263a1947683916265326132) = box12112_29_gram1080_run0 :=
  box12112_29_gram1080_run0_eq

private def box12112_29_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1080_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1080_left : Option (Grid 12) := box12112_29_gram1080_leftRows.map Grid.ofRows
private theorem box12112_29_gram1080_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1080_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1080_left := by decide +kernel

private def box12112_29_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1080_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1080_right : Option (Grid 12) := box12112_29_gram1080_rightRows.map Grid.ofRows
private theorem box12112_29_gram1080_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1080_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1080_right := by decide +kernel

private def box12112_29_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1080_left.bind (run row12112Orientation.signs 32 0x217371b2b142b432b13242b143514251b431432151ba42975496958653869286518642a5b563b2638163b58265826382b372b172b362a152b8328632b132813243916451a2b893b654969586b976a8b57465b87386738173b563b2637582b372b3629362763265327132513292717283b2635382b372b362))).map Grid.toRows)
private def box12112_29_gram1081_run0 : Option (Grid 12) := box12112_29_gram1081_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1081_run0_eq : (box12112_29_gram1080_left.bind (run row12112Orientation.signs 32 0x217371b2b142b432b13242b143514251b431432151ba42975496958653869286518642a5b563b2638163b58265826382b372b172b362a152b8328632b132813243916451a2b893b654969586b976a8b57465b87386738173b563b2637582b372b3629362763265327132513292717283b2635382b372b362)) = box12112_29_gram1081_run0 := by decide +kernel

private def box12112_29_gram1081_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1081_run0.bind (run row12112Orientation.signs 28 0x217371b2b142b432b13242b143514251b431432151ba42975496958653869286518642a5b563b2638163b58265826382b372b172b362a152))).map Grid.toRows)
private def box12112_29_gram1081_run32 : Option (Grid 12) := box12112_29_gram1081_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1081_run32_eq : (box12112_29_gram1081_run0.bind (run row12112Orientation.signs 28 0x217371b2b142b432b13242b143514251b431432151ba42975496958653869286518642a5b563b2638163b58265826382b372b172b362a152)) = box12112_29_gram1081_run32 := by decide +kernel

private theorem box12112_29_gram1081_run : box12112_29_gram1080_left.bind (run row12112Orientation.signs 60 0x217371b2b142b432b13242b143514251b431432151ba42975496958653869286518642a5b563b2638163b58265826382b372b172b362a152b8328632b132813243916451a2b893b654969586b976a8b57465b87386738173b563b2637582b372b3629362763265327132513292717283b2635382b372b362) = box12112_29_gram1081_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x217371b2b142b432b13242b143514251b431432151ba42975496958653869286518642a5b563b2638163b58265826382b372b172b362a152b8328632b132813243916451a2b893b654969586b976a8b57465b87386738173b563b2637582b372b3629362763265327132513292717283b2635382b372b362 box12112_29_gram1081_run0_eq (box12112_29_gram1081_run32_eq)

def box12112_29_gram1081 : Tree 12 := .close 60 0x217371b2b142b432b13242b143514251b431432151ba42975496958653869286518642a5b563b2638163b58265826382b372b172b362a152b8328632b132813243916451a2b893b654969586b976a8b57465b87386738173b563b2637582b372b3629362763265327132513292717283b2635382b372b362
private theorem box12112_29_gram1081_checked : box12112_29_gram1081.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1080_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1081_run (by decide +kernel)

private def box12112_29_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1080_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_29_gram1082_run0 : Option (Grid 12) := box12112_29_gram1082_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1082_run0_eq : (box12112_29_gram1080_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_29_gram1082_run0 := by decide +kernel

private theorem box12112_29_gram1082_run : box12112_29_gram1080_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_29_gram1082_run0 :=
  box12112_29_gram1082_run0_eq

def box12112_29_gram1082 : Tree 12 := .close 2 0x86528632
private theorem box12112_29_gram1082_checked : box12112_29_gram1082.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1080_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1082_run (by decide +kernel)

def box12112_29_gram1080 : Tree 12 := .split 21 0xb263b372b362b263b372b263b372b362b263b372b263b37272857563b2637263a1947683916265326132 2 8 (-108078129635757) box12112_29_gram1081 box12112_29_gram1082
private theorem box12112_29_gram1080_checked : box12112_29_gram1080.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1076_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1080_run box12112_29_gram1080_left_eq box12112_29_gram1080_right_eq box12112_29_gram1081_checked box12112_29_gram1082_checked

def box12112_29_gram1076 : Tree 12 := .split 8 0x9271b160728575637263b06361322130 3 6 (80115272322727) box12112_29_gram1077 box12112_29_gram1080
private theorem box12112_29_gram1076_checked : box12112_29_gram1076.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1075_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1076_run box12112_29_gram1076_left_eq box12112_29_gram1076_right_eq box12112_29_gram1077_checked box12112_29_gram1080_checked

private def box12112_29_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1075_right.bind (run row12112Orientation.signs 12 0x927191629271b160728575637263b0634253613251322130))).map Grid.toRows)
private def box12112_29_gram1083_run0 : Option (Grid 12) := box12112_29_gram1083_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1083_run0_eq : (box12112_29_gram1075_right.bind (run row12112Orientation.signs 12 0x927191629271b160728575637263b0634253613251322130)) = box12112_29_gram1083_run0 := by decide +kernel

private theorem box12112_29_gram1083_run : box12112_29_gram1075_right.bind (run row12112Orientation.signs 12 0x927191629271b160728575637263b0634253613251322130) = box12112_29_gram1083_run0 :=
  box12112_29_gram1083_run0_eq

private def box12112_29_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1083_run0 0 0 3 6 (80115272322727) false).map Grid.toRows)
private def box12112_29_gram1083_left : Option (Grid 12) := box12112_29_gram1083_leftRows.map Grid.ofRows
private theorem box12112_29_gram1083_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1083_run0 0 0 3 6 (80115272322727) false = box12112_29_gram1083_left := by decide +kernel

private def box12112_29_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1083_run0 0 0 3 6 (80115272322727) true).map Grid.toRows)
private def box12112_29_gram1083_right : Option (Grid 12) := box12112_29_gram1083_rightRows.map Grid.ofRows
private theorem box12112_29_gram1083_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1083_run0 0 0 3 6 (80115272322727) true = box12112_29_gram1083_right := by decide +kernel

private def box12112_29_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1083_left.bind (run row12112Orientation.signs 18 0xb387b863b387b863b387b86340317521b3877263439172857683b8637563936291626132))).map Grid.toRows)
private def box12112_29_gram1084_run0 : Option (Grid 12) := box12112_29_gram1084_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1084_run0_eq : (box12112_29_gram1083_left.bind (run row12112Orientation.signs 18 0xb387b863b387b863b387b86340317521b3877263439172857683b8637563936291626132)) = box12112_29_gram1084_run0 := by decide +kernel

private theorem box12112_29_gram1084_run : box12112_29_gram1083_left.bind (run row12112Orientation.signs 18 0xb387b863b387b863b387b86340317521b3877263439172857683b8637563936291626132) = box12112_29_gram1084_run0 :=
  box12112_29_gram1084_run0_eq

private def box12112_29_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1084_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1084_left : Option (Grid 12) := box12112_29_gram1084_leftRows.map Grid.ofRows
private theorem box12112_29_gram1084_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1084_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1084_left := by decide +kernel

private def box12112_29_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1084_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1084_right : Option (Grid 12) := box12112_29_gram1084_rightRows.map Grid.ofRows
private theorem box12112_29_gram1084_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1084_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1084_right := by decide +kernel

private def box12112_29_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1084_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857283b263))).map Grid.toRows)
private def box12112_29_gram1085_run0 : Option (Grid 12) := box12112_29_gram1085_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1085_run0_eq : (box12112_29_gram1084_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857283b263)) = box12112_29_gram1085_run0 := by decide +kernel

private theorem box12112_29_gram1085_run : box12112_29_gram1084_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857283b263) = box12112_29_gram1085_run0 :=
  box12112_29_gram1085_run0_eq

private def box12112_29_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1085_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1085_left : Option (Grid 12) := box12112_29_gram1085_leftRows.map Grid.ofRows
private theorem box12112_29_gram1085_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1085_run0 0 0 2 3 (84694768548971) false = box12112_29_gram1085_left := by decide +kernel

private def box12112_29_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1085_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1085_right : Option (Grid 12) := box12112_29_gram1085_rightRows.map Grid.ofRows
private theorem box12112_29_gram1085_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1085_run0 0 0 2 3 (84694768548971) true = box12112_29_gram1085_right := by decide +kernel

private def box12112_29_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1085_left.bind (run row12112Orientation.signs 32 0x217371b2b142b4324251b241b4214321423054ba4296b563b263b372b172b43240314321643042304210b263b372403143217285b263b3724391425175214210728572837183b263b37291628152653281325132603275212130))).map Grid.toRows)
private def box12112_29_gram1086_run0 : Option (Grid 12) := box12112_29_gram1086_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1086_run0_eq : (box12112_29_gram1085_left.bind (run row12112Orientation.signs 32 0x217371b2b142b4324251b241b4214321423054ba4296b563b263b372b172b43240314321643042304210b263b372403143217285b263b3724391425175214210728572837183b263b37291628152653281325132603275212130)) = box12112_29_gram1086_run0 := by decide +kernel

private def box12112_29_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1086_run0.bind (run row12112Orientation.signs 13 0x217371b2b142b4324251b241b4214321423054ba4296b563b263))).map Grid.toRows)
private def box12112_29_gram1086_run32 : Option (Grid 12) := box12112_29_gram1086_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1086_run32_eq : (box12112_29_gram1086_run0.bind (run row12112Orientation.signs 13 0x217371b2b142b4324251b241b4214321423054ba4296b563b263)) = box12112_29_gram1086_run32 := by decide +kernel

private theorem box12112_29_gram1086_run : box12112_29_gram1085_left.bind (run row12112Orientation.signs 45 0x217371b2b142b4324251b241b4214321423054ba4296b563b263b372b172b43240314321643042304210b263b372403143217285b263b3724391425175214210728572837183b263b37291628152653281325132603275212130) = box12112_29_gram1086_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x217371b2b142b4324251b241b4214321423054ba4296b563b263b372b172b43240314321643042304210b263b372403143217285b263b3724391425175214210728572837183b263b37291628152653281325132603275212130 box12112_29_gram1086_run0_eq (box12112_29_gram1086_run32_eq)

def box12112_29_gram1086 : Tree 12 := .close 45 0x217371b2b142b4324251b241b4214321423054ba4296b563b263b372b172b43240314321643042304210b263b372403143217285b263b3724391425175214210728572837183b263b37291628152653281325132603275212130
private theorem box12112_29_gram1086_checked : box12112_29_gram1086.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1085_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1086_run (by decide +kernel)

private def box12112_29_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1085_right.bind (run row12112Orientation.signs 29 0xb142b43242616430423061944263b1724031432164304230b263b372403143217285b263b3724391425175214210728393626132513260322130))).map Grid.toRows)
private def box12112_29_gram1087_run0 : Option (Grid 12) := box12112_29_gram1087_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1087_run0_eq : (box12112_29_gram1085_right.bind (run row12112Orientation.signs 29 0xb142b43242616430423061944263b1724031432164304230b263b372403143217285b263b3724391425175214210728393626132513260322130)) = box12112_29_gram1087_run0 := by decide +kernel

private theorem box12112_29_gram1087_run : box12112_29_gram1085_right.bind (run row12112Orientation.signs 29 0xb142b43242616430423061944263b1724031432164304230b263b372403143217285b263b3724391425175214210728393626132513260322130) = box12112_29_gram1087_run0 :=
  box12112_29_gram1087_run0_eq

def box12112_29_gram1087 : Tree 12 := .close 29 0xb142b43242616430423061944263b1724031432164304230b263b372403143217285b263b3724391425175214210728393626132513260322130
private theorem box12112_29_gram1087_checked : box12112_29_gram1087.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1085_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1087_run (by decide +kernel)

def box12112_29_gram1085 : Tree 12 := .split 17 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857283b263 2 3 (84694768548971) box12112_29_gram1086 box12112_29_gram1087
private theorem box12112_29_gram1085_checked : box12112_29_gram1085.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1084_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1085_run box12112_29_gram1085_left_eq box12112_29_gram1085_right_eq box12112_29_gram1086_checked box12112_29_gram1087_checked

private def box12112_29_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1084_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_29_gram1088_run0 : Option (Grid 12) := box12112_29_gram1088_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1088_run0_eq : (box12112_29_gram1084_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_29_gram1088_run0 := by decide +kernel

private theorem box12112_29_gram1088_run : box12112_29_gram1084_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_29_gram1088_run0 :=
  box12112_29_gram1088_run0_eq

private def box12112_29_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1088_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1088_left : Option (Grid 12) := box12112_29_gram1088_leftRows.map Grid.ofRows
private theorem box12112_29_gram1088_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1088_run0 0 0 2 3 (84694768548971) false = box12112_29_gram1088_left := by decide +kernel

private def box12112_29_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1088_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1088_right : Option (Grid 12) := box12112_29_gram1088_rightRows.map Grid.ofRows
private theorem box12112_29_gram1088_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1088_run0 0 0 2 3 (84694768548971) true = box12112_29_gram1088_right := by decide +kernel

private def box12112_29_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1088_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a98265826382b372b17286526532713251329261a2657283b26372635382b3729162653261322130))).map Grid.toRows)
private def box12112_29_gram1089_run0 : Option (Grid 12) := box12112_29_gram1089_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1089_run0_eq : (box12112_29_gram1088_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a98265826382b372b17286526532713251329261a2657283b26372635382b3729162653261322130)) = box12112_29_gram1089_run0 := by decide +kernel

private theorem box12112_29_gram1089_run : box12112_29_gram1088_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a98265826382b372b17286526532713251329261a2657283b26372635382b3729162653261322130) = box12112_29_gram1089_run0 :=
  box12112_29_gram1089_run0_eq

def box12112_29_gram1089 : Tree 12 := .close 23 0xb1a5a194b563a98265826382b372b17286526532713251329261a2657283b26372635382b3729162653261322130
private theorem box12112_29_gram1089_checked : box12112_29_gram1089.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1088_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1089_run (by decide +kernel)

private def box12112_29_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1088_right.bind (run row12112Orientation.signs 32 0x21b77285b263754374b2b342b142b4324261742143216430423054bab1a4a19461947483b563b26342638453a982b372b432a2514031432164304230a194b2634063a982b372403143217285b263b37243919261a2514251752142107285a194b2637263b372916261325132603275212130))).map Grid.toRows)
private def box12112_29_gram1090_run0 : Option (Grid 12) := box12112_29_gram1090_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1090_run0_eq : (box12112_29_gram1088_right.bind (run row12112Orientation.signs 32 0x21b77285b263754374b2b342b142b4324261742143216430423054bab1a4a19461947483b563b26342638453a982b372b432a2514031432164304230a194b2634063a982b372403143217285b263b37243919261a2514251752142107285a194b2637263b372916261325132603275212130)) = box12112_29_gram1090_run0 := by decide +kernel

private def box12112_29_gram1090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1090_run0.bind (run row12112Orientation.signs 25 0x21b77285b263754374b2b342b142b4324261742143216430423054bab1a4a19461947483b563b26342638453a982b372b432))).map Grid.toRows)
private def box12112_29_gram1090_run32 : Option (Grid 12) := box12112_29_gram1090_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1090_run32_eq : (box12112_29_gram1090_run0.bind (run row12112Orientation.signs 25 0x21b77285b263754374b2b342b142b4324261742143216430423054bab1a4a19461947483b563b26342638453a982b372b432)) = box12112_29_gram1090_run32 := by decide +kernel

private theorem box12112_29_gram1090_run : box12112_29_gram1088_right.bind (run row12112Orientation.signs 57 0x21b77285b263754374b2b342b142b4324261742143216430423054bab1a4a19461947483b563b26342638453a982b372b432a2514031432164304230a194b2634063a982b372403143217285b263b37243919261a2514251752142107285a194b2637263b372916261325132603275212130) = box12112_29_gram1090_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x21b77285b263754374b2b342b142b4324261742143216430423054bab1a4a19461947483b563b26342638453a982b372b432a2514031432164304230a194b2634063a982b372403143217285b263b37243919261a2514251752142107285a194b2637263b372916261325132603275212130 box12112_29_gram1090_run0_eq (box12112_29_gram1090_run32_eq)

def box12112_29_gram1090 : Tree 12 := .close 57 0x21b77285b263754374b2b342b142b4324261742143216430423054bab1a4a19461947483b563b26342638453a982b372b432a2514031432164304230a194b2634063a982b372403143217285b263b37243919261a2514251752142107285a194b2637263b372916261325132603275212130
private theorem box12112_29_gram1090_checked : box12112_29_gram1090.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1088_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1090_run (by decide +kernel)

def box12112_29_gram1088 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (84694768548971) box12112_29_gram1089 box12112_29_gram1090
private theorem box12112_29_gram1088_checked : box12112_29_gram1088.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1084_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1088_run box12112_29_gram1088_left_eq box12112_29_gram1088_right_eq box12112_29_gram1089_checked box12112_29_gram1090_checked

def box12112_29_gram1084 : Tree 12 := .split 18 0xb387b863b387b863b387b86340317521b3877263439172857683b8637563936291626132 2 8 (-108078129635757) box12112_29_gram1085 box12112_29_gram1088
private theorem box12112_29_gram1084_checked : box12112_29_gram1084.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1083_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1084_run box12112_29_gram1084_left_eq box12112_29_gram1084_right_eq box12112_29_gram1085_checked box12112_29_gram1088_checked

private def box12112_29_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1083_right.bind (run row12112Orientation.signs 18 0x4031421043914031936243919271752172857563b2637263936276839162653261326032))).map Grid.toRows)
private def box12112_29_gram1091_run0 : Option (Grid 12) := box12112_29_gram1091_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1091_run0_eq : (box12112_29_gram1083_right.bind (run row12112Orientation.signs 18 0x4031421043914031936243919271752172857563b2637263936276839162653261326032)) = box12112_29_gram1091_run0 := by decide +kernel

private theorem box12112_29_gram1091_run : box12112_29_gram1083_right.bind (run row12112Orientation.signs 18 0x4031421043914031936243919271752172857563b2637263936276839162653261326032) = box12112_29_gram1091_run0 :=
  box12112_29_gram1091_run0_eq

private def box12112_29_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1091_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1091_left : Option (Grid 12) := box12112_29_gram1091_leftRows.map Grid.ofRows
private theorem box12112_29_gram1091_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1091_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1091_left := by decide +kernel

private def box12112_29_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1091_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1091_right : Option (Grid 12) := box12112_29_gram1091_rightRows.map Grid.ofRows
private theorem box12112_29_gram1091_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1091_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1091_right := by decide +kernel

private def box12112_29_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1091_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b3727285b263b372))).map Grid.toRows)
private def box12112_29_gram1092_run0 : Option (Grid 12) := box12112_29_gram1092_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1092_run0_eq : (box12112_29_gram1091_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b3727285b263b372)) = box12112_29_gram1092_run0 := by decide +kernel

private theorem box12112_29_gram1092_run : box12112_29_gram1091_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b3727285b263b372) = box12112_29_gram1092_run0 :=
  box12112_29_gram1092_run0_eq

private def box12112_29_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1092_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1092_left : Option (Grid 12) := box12112_29_gram1092_leftRows.map Grid.ofRows
private theorem box12112_29_gram1092_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1092_run0 0 0 2 3 (84694768548971) false = box12112_29_gram1092_left := by decide +kernel

private def box12112_29_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1092_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1092_right : Option (Grid 12) := box12112_29_gram1092_rightRows.map Grid.ofRows
private theorem box12112_29_gram1092_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1092_run0 0 0 2 3 (84694768548971) true = box12112_29_gram1092_right := by decide +kernel

private def box12112_29_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1092_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1949174b54374b2b372b172b4324251b241b42174214321423054ba42967483b563b2638453b372b172b362b4324251403143216430423042107183b2637263b3729162815265328132613251326032403143212130))).map Grid.toRows)
private def box12112_29_gram1093_run0 : Option (Grid 12) := box12112_29_gram1093_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1093_run0_eq : (box12112_29_gram1092_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1949174b54374b2b372b172b4324251b241b42174214321423054ba42967483b563b2638453b372b172b362b4324251403143216430423042107183b2637263b3729162815265328132613251326032403143212130)) = box12112_29_gram1093_run0 := by decide +kernel

private def box12112_29_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1093_run0.bind (run row12112Orientation.signs 13 0xb1a5a1b4a1949174b54374b2b372b172b4324251b241b4217421))).map Grid.toRows)
private def box12112_29_gram1093_run32 : Option (Grid 12) := box12112_29_gram1093_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1093_run32_eq : (box12112_29_gram1093_run0.bind (run row12112Orientation.signs 13 0xb1a5a1b4a1949174b54374b2b372b172b4324251b241b4217421)) = box12112_29_gram1093_run32 := by decide +kernel

private theorem box12112_29_gram1093_run : box12112_29_gram1092_left.bind (run row12112Orientation.signs 45 0xb1a5a1b4a1949174b54374b2b372b172b4324251b241b42174214321423054ba42967483b563b2638453b372b172b362b4324251403143216430423042107183b2637263b3729162815265328132613251326032403143212130) = box12112_29_gram1093_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a5a1b4a1949174b54374b2b372b172b4324251b241b42174214321423054ba42967483b563b2638453b372b172b362b4324251403143216430423042107183b2637263b3729162815265328132613251326032403143212130 box12112_29_gram1093_run0_eq (box12112_29_gram1093_run32_eq)

def box12112_29_gram1093 : Tree 12 := .close 45 0xb1a5a1b4a1949174b54374b2b372b172b4324251b241b42174214321423054ba42967483b563b2638453b372b172b362b4324251403143216430423042107183b2637263b3729162815265328132613251326032403143212130
private theorem box12112_29_gram1093_checked : box12112_29_gram1093.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1092_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1093_run (by decide +kernel)

private def box12112_29_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1092_right.bind (run row12112Orientation.signs 25 0xb172b142b241b42142304296b172b4324031432164304230b263b37242514031432142107283b2634253b372513260322130))).map Grid.toRows)
private def box12112_29_gram1094_run0 : Option (Grid 12) := box12112_29_gram1094_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1094_run0_eq : (box12112_29_gram1092_right.bind (run row12112Orientation.signs 25 0xb172b142b241b42142304296b172b4324031432164304230b263b37242514031432142107283b2634253b372513260322130)) = box12112_29_gram1094_run0 := by decide +kernel

private theorem box12112_29_gram1094_run : box12112_29_gram1092_right.bind (run row12112Orientation.signs 25 0xb172b142b241b42142304296b172b4324031432164304230b263b37242514031432142107283b2634253b372513260322130) = box12112_29_gram1094_run0 :=
  box12112_29_gram1094_run0_eq

def box12112_29_gram1094 : Tree 12 := .close 25 0xb172b142b241b42142304296b172b4324031432164304230b263b37242514031432142107283b2634253b372513260322130
private theorem box12112_29_gram1094_checked : box12112_29_gram1094.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1092_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1094_run (by decide +kernel)

def box12112_29_gram1092 : Tree 12 := .split 11 0xb263b372b263b372b263b372b263b3727285b263b372 2 3 (84694768548971) box12112_29_gram1093 box12112_29_gram1094
private theorem box12112_29_gram1092_checked : box12112_29_gram1092.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1091_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1092_run box12112_29_gram1092_left_eq box12112_29_gram1092_right_eq box12112_29_gram1093_checked box12112_29_gram1094_checked

private def box12112_29_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1091_right.bind (run row12112Orientation.signs 32 0xb172b142b432b241b4214230b2634263b372b172b342b432403143214230b2634263b3724031432142304296b263b37240314321643042304210b263b3724031432172854285b263b372))).map Grid.toRows)
private def box12112_29_gram1095_run0 : Option (Grid 12) := box12112_29_gram1095_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1095_run0_eq : (box12112_29_gram1091_right.bind (run row12112Orientation.signs 32 0xb172b142b432b241b4214230b2634263b372b172b342b432403143214230b2634263b3724031432142304296b263b37240314321643042304210b263b3724031432172854285b263b372)) = box12112_29_gram1095_run0 := by decide +kernel

private def box12112_29_gram1095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1095_run0.bind (run row12112Orientation.signs 5 0xb172b142b432b241b421))).map Grid.toRows)
private def box12112_29_gram1095_run32 : Option (Grid 12) := box12112_29_gram1095_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1095_run32_eq : (box12112_29_gram1095_run0.bind (run row12112Orientation.signs 5 0xb172b142b432b241b421)) = box12112_29_gram1095_run32 := by decide +kernel

private theorem box12112_29_gram1095_run : box12112_29_gram1091_right.bind (run row12112Orientation.signs 37 0xb172b142b432b241b4214230b2634263b372b172b342b432403143214230b2634263b3724031432142304296b263b37240314321643042304210b263b3724031432172854285b263b372) = box12112_29_gram1095_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb172b142b432b241b4214230b2634263b372b172b342b432403143214230b2634263b3724031432142304296b263b37240314321643042304210b263b3724031432172854285b263b372 box12112_29_gram1095_run0_eq (box12112_29_gram1095_run32_eq)

def box12112_29_gram1095 : Tree 12 := .close 37 0xb172b142b432b241b4214230b2634263b372b172b342b432403143214230b2634263b3724031432142304296b263b37240314321643042304210b263b3724031432172854285b263b372
private theorem box12112_29_gram1095_checked : box12112_29_gram1095.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1091_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1095_run (by decide +kernel)

def box12112_29_gram1091 : Tree 12 := .split 18 0x4031421043914031936243919271752172857563b2637263936276839162653261326032 2 8 (-108078129635757) box12112_29_gram1092 box12112_29_gram1095
private theorem box12112_29_gram1091_checked : box12112_29_gram1091.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1083_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1091_run box12112_29_gram1091_left_eq box12112_29_gram1091_right_eq box12112_29_gram1092_checked box12112_29_gram1095_checked

def box12112_29_gram1083 : Tree 12 := .split 12 0x927191629271b160728575637263b0634253613251322130 3 6 (80115272322727) box12112_29_gram1084 box12112_29_gram1091
private theorem box12112_29_gram1083_checked : box12112_29_gram1083.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1075_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1083_run box12112_29_gram1083_left_eq box12112_29_gram1083_right_eq box12112_29_gram1084_checked box12112_29_gram1091_checked

def box12112_29_gram1075 : Tree 12 := .split 0 0x0 2 3 (76785105136809) box12112_29_gram1076 box12112_29_gram1083
private theorem box12112_29_gram1075_checked : box12112_29_gram1075.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1074_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1075_run box12112_29_gram1075_left_eq box12112_29_gram1075_right_eq box12112_29_gram1076_checked box12112_29_gram1083_checked

private theorem box12112_29_gram1096_run : box12112_29_gram1074_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1074_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1074_right

private def box12112_29_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1074_right 0 0 2 3 (76785105136809) false).map Grid.toRows)
private def box12112_29_gram1096_left : Option (Grid 12) := box12112_29_gram1096_leftRows.map Grid.ofRows
private theorem box12112_29_gram1096_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1074_right 0 0 2 3 (76785105136809) false = box12112_29_gram1096_left := by decide +kernel

private def box12112_29_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1074_right 0 0 2 3 (76785105136809) true).map Grid.toRows)
private def box12112_29_gram1096_right : Option (Grid 12) := box12112_29_gram1096_rightRows.map Grid.ofRows
private theorem box12112_29_gram1096_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1074_right 0 0 2 3 (76785105136809) true = box12112_29_gram1096_right := by decide +kernel

private def box12112_29_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1096_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_29_gram1097_run0 : Option (Grid 12) := box12112_29_gram1097_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1097_run0_eq : (box12112_29_gram1096_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_29_gram1097_run0 := by decide +kernel

private theorem box12112_29_gram1097_run : box12112_29_gram1096_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_29_gram1097_run0 :=
  box12112_29_gram1097_run0_eq

def box12112_29_gram1097 : Tree 12 := .close 3 0x865286326532
private theorem box12112_29_gram1097_checked : box12112_29_gram1097.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1096_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1097_run (by decide +kernel)

private def box12112_29_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1096_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_29_gram1098_run0 : Option (Grid 12) := box12112_29_gram1098_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1098_run0_eq : (box12112_29_gram1096_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_29_gram1098_run0 := by decide +kernel

private theorem box12112_29_gram1098_run : box12112_29_gram1096_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_29_gram1098_run0 :=
  box12112_29_gram1098_run0_eq

private def box12112_29_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1098_run0 0 0 3 6 (80115272322727) false).map Grid.toRows)
private def box12112_29_gram1098_left : Option (Grid 12) := box12112_29_gram1098_leftRows.map Grid.ofRows
private theorem box12112_29_gram1098_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1098_run0 0 0 3 6 (80115272322727) false = box12112_29_gram1098_left := by decide +kernel

private def box12112_29_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1098_run0 0 0 3 6 (80115272322727) true).map Grid.toRows)
private def box12112_29_gram1098_right : Option (Grid 12) := box12112_29_gram1098_rightRows.map Grid.ofRows
private theorem box12112_29_gram1098_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1098_run0 0 0 3 6 (80115272322727) true = box12112_29_gram1098_right := by decide +kernel

private def box12112_29_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1098_left.bind (run row12112Orientation.signs 4 0x2183816286326132))).map Grid.toRows)
private def box12112_29_gram1099_run0 : Option (Grid 12) := box12112_29_gram1099_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1099_run0_eq : (box12112_29_gram1098_left.bind (run row12112Orientation.signs 4 0x2183816286326132)) = box12112_29_gram1099_run0 := by decide +kernel

private theorem box12112_29_gram1099_run : box12112_29_gram1098_left.bind (run row12112Orientation.signs 4 0x2183816286326132) = box12112_29_gram1099_run0 :=
  box12112_29_gram1099_run0_eq

def box12112_29_gram1099 : Tree 12 := .close 4 0x2183816286326132
private theorem box12112_29_gram1099_checked : box12112_29_gram1099.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1098_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1099_run (by decide +kernel)

private def box12112_29_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1098_right.bind (run row12112Orientation.signs 4 0x2183816286326132))).map Grid.toRows)
private def box12112_29_gram1100_run0 : Option (Grid 12) := box12112_29_gram1100_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1100_run0_eq : (box12112_29_gram1098_right.bind (run row12112Orientation.signs 4 0x2183816286326132)) = box12112_29_gram1100_run0 := by decide +kernel

private theorem box12112_29_gram1100_run : box12112_29_gram1098_right.bind (run row12112Orientation.signs 4 0x2183816286326132) = box12112_29_gram1100_run0 :=
  box12112_29_gram1100_run0_eq

def box12112_29_gram1100 : Tree 12 := .close 4 0x2183816286326132
private theorem box12112_29_gram1100_checked : box12112_29_gram1100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1098_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1100_run (by decide +kernel)

def box12112_29_gram1098 : Tree 12 := .split 1 0x2130 3 6 (80115272322727) box12112_29_gram1099 box12112_29_gram1100
private theorem box12112_29_gram1098_checked : box12112_29_gram1098.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1096_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1098_run box12112_29_gram1098_left_eq box12112_29_gram1098_right_eq box12112_29_gram1099_checked box12112_29_gram1100_checked

def box12112_29_gram1096 : Tree 12 := .split 0 0x0 2 3 (76785105136809) box12112_29_gram1097 box12112_29_gram1098
private theorem box12112_29_gram1096_checked : box12112_29_gram1096.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1074_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1096_run box12112_29_gram1096_left_eq box12112_29_gram1096_right_eq box12112_29_gram1097_checked box12112_29_gram1098_checked

def box12112_29_gram1074 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-96827986068340) box12112_29_gram1075 box12112_29_gram1096
theorem box12112_29_gram1074_checked : box12112_29_gram1074.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1073_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1074_run box12112_29_gram1074_left_eq box12112_29_gram1074_right_eq box12112_29_gram1075_checked box12112_29_gram1096_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
