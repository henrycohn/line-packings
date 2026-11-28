module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_4_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram268_right.bind (run row12112Orientation.signs 19 0x7283823121303210917221303210213032106130213032107283658281325132603282312130))).map Grid.toRows)
private def box12112_4_gram350_run0 : Option (Grid 12) := box12112_4_gram350_run0Rows.map Grid.ofRows
private theorem box12112_4_gram350_run0_eq : (box12112_4_gram268_right.bind (run row12112Orientation.signs 19 0x7283823121303210917221303210213032106130213032107283658281325132603282312130)) = box12112_4_gram350_run0 := by decide +kernel

private theorem box12112_4_gram350_run : box12112_4_gram268_right.bind (run row12112Orientation.signs 19 0x7283823121303210917221303210213032106130213032107283658281325132603282312130) = box12112_4_gram350_run0 :=
  box12112_4_gram350_run0_eq

private def box12112_4_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram350_run0 0 0 3 6 (59469459804884) false).map Grid.toRows)
private def box12112_4_gram350_left : Option (Grid 12) := box12112_4_gram350_leftRows.map Grid.ofRows
private theorem box12112_4_gram350_left_eq : splitChild? row12112Orientation.signs box12112_4_gram350_run0 0 0 3 6 (59469459804884) false = box12112_4_gram350_left := by decide +kernel

private def box12112_4_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram350_run0 0 0 3 6 (59469459804884) true).map Grid.toRows)
private def box12112_4_gram350_right : Option (Grid 12) := box12112_4_gram350_rightRows.map Grid.ofRows
private theorem box12112_4_gram350_right_eq : splitChild? row12112Orientation.signs box12112_4_gram350_run0 0 0 3 6 (59469459804884) true = box12112_4_gram350_right := by decide +kernel

private def box12112_4_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram350_left.bind (run row12112Orientation.signs 9 0x927175217285513275215120506365326032))).map Grid.toRows)
private def box12112_4_gram351_run0 : Option (Grid 12) := box12112_4_gram351_run0Rows.map Grid.ofRows
private theorem box12112_4_gram351_run0_eq : (box12112_4_gram350_left.bind (run row12112Orientation.signs 9 0x927175217285513275215120506365326032)) = box12112_4_gram351_run0 := by decide +kernel

private theorem box12112_4_gram351_run : box12112_4_gram350_left.bind (run row12112Orientation.signs 9 0x927175217285513275215120506365326032) = box12112_4_gram351_run0 :=
  box12112_4_gram351_run0_eq

private def box12112_4_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram351_run0 0 0 3 6 (35262457621391) false).map Grid.toRows)
private def box12112_4_gram351_left : Option (Grid 12) := box12112_4_gram351_leftRows.map Grid.ofRows
private theorem box12112_4_gram351_left_eq : splitChild? row12112Orientation.signs box12112_4_gram351_run0 0 0 3 6 (35262457621391) false = box12112_4_gram351_left := by decide +kernel

private def box12112_4_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram351_run0 0 0 3 6 (35262457621391) true).map Grid.toRows)
private def box12112_4_gram351_right : Option (Grid 12) := box12112_4_gram351_rightRows.map Grid.ofRows
private theorem box12112_4_gram351_right_eq : splitChild? row12112Orientation.signs box12112_4_gram351_run0 0 0 3 6 (35262457621391) true = box12112_4_gram351_right := by decide +kernel

private def box12112_4_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram351_left.bind (run row12112Orientation.signs 6 0x869292719183936286326032))).map Grid.toRows)
private def box12112_4_gram352_run0 : Option (Grid 12) := box12112_4_gram352_run0Rows.map Grid.ofRows
private theorem box12112_4_gram352_run0_eq : (box12112_4_gram351_left.bind (run row12112Orientation.signs 6 0x869292719183936286326032)) = box12112_4_gram352_run0 := by decide +kernel

private theorem box12112_4_gram352_run : box12112_4_gram351_left.bind (run row12112Orientation.signs 6 0x869292719183936286326032) = box12112_4_gram352_run0 :=
  box12112_4_gram352_run0_eq

private def box12112_4_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram352_run0 0 0 2 8 (-131999506031528) false).map Grid.toRows)
private def box12112_4_gram352_left : Option (Grid 12) := box12112_4_gram352_leftRows.map Grid.ofRows
private theorem box12112_4_gram352_left_eq : splitChild? row12112Orientation.signs box12112_4_gram352_run0 0 0 2 8 (-131999506031528) false = box12112_4_gram352_left := by decide +kernel

private def box12112_4_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram352_run0 0 0 2 8 (-131999506031528) true).map Grid.toRows)
private def box12112_4_gram352_right : Option (Grid 12) := box12112_4_gram352_rightRows.map Grid.ofRows
private theorem box12112_4_gram352_right_eq : splitChild? row12112Orientation.signs box12112_4_gram352_run0 0 0 2 8 (-131999506031528) true = box12112_4_gram352_right := by decide +kernel

private def box12112_4_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram352_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_4_gram353_run0 : Option (Grid 12) := box12112_4_gram353_run0Rows.map Grid.ofRows
private theorem box12112_4_gram353_run0_eq : (box12112_4_gram352_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_4_gram353_run0 := by decide +kernel

private theorem box12112_4_gram353_run : box12112_4_gram352_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_4_gram353_run0 :=
  box12112_4_gram353_run0_eq

def box12112_4_gram353 : Tree 12 := .close 1 0x8032
private theorem box12112_4_gram353_checked : box12112_4_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram352_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram353_run (by decide +kernel)

private def box12112_4_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram352_right.bind (run row12112Orientation.signs 9 0x768386909071703290317285918395828132))).map Grid.toRows)
private def box12112_4_gram354_run0 : Option (Grid 12) := box12112_4_gram354_run0Rows.map Grid.ofRows
private theorem box12112_4_gram354_run0_eq : (box12112_4_gram352_right.bind (run row12112Orientation.signs 9 0x768386909071703290317285918395828132)) = box12112_4_gram354_run0 := by decide +kernel

private theorem box12112_4_gram354_run : box12112_4_gram352_right.bind (run row12112Orientation.signs 9 0x768386909071703290317285918395828132) = box12112_4_gram354_run0 :=
  box12112_4_gram354_run0_eq

private def box12112_4_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram354_run0 0 0 3 6 (23158956529644) false).map Grid.toRows)
private def box12112_4_gram354_left : Option (Grid 12) := box12112_4_gram354_leftRows.map Grid.ofRows
private theorem box12112_4_gram354_left_eq : splitChild? row12112Orientation.signs box12112_4_gram354_run0 0 0 3 6 (23158956529644) false = box12112_4_gram354_left := by decide +kernel

private def box12112_4_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram354_run0 0 0 3 6 (23158956529644) true).map Grid.toRows)
private def box12112_4_gram354_right : Option (Grid 12) := box12112_4_gram354_rightRows.map Grid.ofRows
private theorem box12112_4_gram354_right_eq : splitChild? row12112Orientation.signs box12112_4_gram354_run0 0 0 3 6 (23158956529644) true = box12112_4_gram354_right := by decide +kernel

private def box12112_4_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram354_left.bind (run row12112Orientation.signs 32 0x632060988096908680636082905290718690928680637063506395826582956290529271907186909286768391838063706350636582956293628632763265326032))).map Grid.toRows)
private def box12112_4_gram355_run0 : Option (Grid 12) := box12112_4_gram355_run0Rows.map Grid.ofRows
private theorem box12112_4_gram355_run0_eq : (box12112_4_gram354_left.bind (run row12112Orientation.signs 32 0x632060988096908680636082905290718690928680637063506395826582956290529271907186909286768391838063706350636582956293628632763265326032)) = box12112_4_gram355_run0 := by decide +kernel

private def box12112_4_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram355_run0.bind (run row12112Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12112_4_gram355_run32 : Option (Grid 12) := box12112_4_gram355_run32Rows.map Grid.ofRows
private theorem box12112_4_gram355_run32_eq : (box12112_4_gram355_run0.bind (run row12112Orientation.signs 1 0x6320)) = box12112_4_gram355_run32 := by decide +kernel

private theorem box12112_4_gram355_run : box12112_4_gram354_left.bind (run row12112Orientation.signs 33 0x632060988096908680636082905290718690928680637063506395826582956290529271907186909286768391838063706350636582956293628632763265326032) = box12112_4_gram355_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x632060988096908680636082905290718690928680637063506395826582956290529271907186909286768391838063706350636582956293628632763265326032 box12112_4_gram355_run0_eq (box12112_4_gram355_run32_eq)

def box12112_4_gram355 : Tree 12 := .close 33 0x632060988096908680636082905290718690928680637063506395826582956290529271907186909286768391838063706350636582956293628632763265326032
private theorem box12112_4_gram355_checked : box12112_4_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram354_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram355_run (by decide +kernel)

private def box12112_4_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram354_right.bind (run row12112Orientation.signs 32 0x916464b3b463b372b342b4324321643042304210b2637263406340314321421042969286b3767683869064808063439190714031869080637063936243919271907186907683918370639362906261326032))).map Grid.toRows)
private def box12112_4_gram356_run0 : Option (Grid 12) := box12112_4_gram356_run0Rows.map Grid.ofRows
private theorem box12112_4_gram356_run0_eq : (box12112_4_gram354_right.bind (run row12112Orientation.signs 32 0x916464b3b463b372b342b4324321643042304210b2637263406340314321421042969286b3767683869064808063439190714031869080637063936243919271907186907683918370639362906261326032)) = box12112_4_gram356_run0 := by decide +kernel

private def box12112_4_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram356_run0.bind (run row12112Orientation.signs 9 0x916464b3b463b372b342b432432164304230))).map Grid.toRows)
private def box12112_4_gram356_run32 : Option (Grid 12) := box12112_4_gram356_run32Rows.map Grid.ofRows
private theorem box12112_4_gram356_run32_eq : (box12112_4_gram356_run0.bind (run row12112Orientation.signs 9 0x916464b3b463b372b342b432432164304230)) = box12112_4_gram356_run32 := by decide +kernel

private theorem box12112_4_gram356_run : box12112_4_gram354_right.bind (run row12112Orientation.signs 41 0x916464b3b463b372b342b4324321643042304210b2637263406340314321421042969286b3767683869064808063439190714031869080637063936243919271907186907683918370639362906261326032) = box12112_4_gram356_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x916464b3b463b372b342b4324321643042304210b2637263406340314321421042969286b3767683869064808063439190714031869080637063936243919271907186907683918370639362906261326032 box12112_4_gram356_run0_eq (box12112_4_gram356_run32_eq)

def box12112_4_gram356 : Tree 12 := .close 41 0x916464b3b463b372b342b4324321643042304210b2637263406340314321421042969286b3767683869064808063439190714031869080637063936243919271907186907683918370639362906261326032
private theorem box12112_4_gram356_checked : box12112_4_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram354_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram356_run (by decide +kernel)

def box12112_4_gram354 : Tree 12 := .split 9 0x768386909071703290317285918395828132 3 6 (23158956529644) box12112_4_gram355 box12112_4_gram356
private theorem box12112_4_gram354_checked : box12112_4_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram354_run box12112_4_gram354_left_eq box12112_4_gram354_right_eq box12112_4_gram355_checked box12112_4_gram356_checked

def box12112_4_gram352 : Tree 12 := .split 6 0x869292719183936286326032 2 8 (-131999506031528) box12112_4_gram353 box12112_4_gram354
private theorem box12112_4_gram352_checked : box12112_4_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram352_run box12112_4_gram352_left_eq box12112_4_gram352_right_eq box12112_4_gram353_checked box12112_4_gram354_checked

private def box12112_4_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram351_right.bind (run row12112Orientation.signs 3 0xb16286536132))).map Grid.toRows)
private def box12112_4_gram357_run0 : Option (Grid 12) := box12112_4_gram357_run0Rows.map Grid.ofRows
private theorem box12112_4_gram357_run0_eq : (box12112_4_gram351_right.bind (run row12112Orientation.signs 3 0xb16286536132)) = box12112_4_gram357_run0 := by decide +kernel

private theorem box12112_4_gram357_run : box12112_4_gram351_right.bind (run row12112Orientation.signs 3 0xb16286536132) = box12112_4_gram357_run0 :=
  box12112_4_gram357_run0_eq

private def box12112_4_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram357_run0 0 0 2 8 (-131999506031528) false).map Grid.toRows)
private def box12112_4_gram357_left : Option (Grid 12) := box12112_4_gram357_leftRows.map Grid.ofRows
private theorem box12112_4_gram357_left_eq : splitChild? row12112Orientation.signs box12112_4_gram357_run0 0 0 2 8 (-131999506031528) false = box12112_4_gram357_left := by decide +kernel

private def box12112_4_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram357_run0 0 0 2 8 (-131999506031528) true).map Grid.toRows)
private def box12112_4_gram357_right : Option (Grid 12) := box12112_4_gram357_rightRows.map Grid.ofRows
private theorem box12112_4_gram357_right_eq : splitChild? row12112Orientation.signs box12112_4_gram357_run0 0 0 2 8 (-131999506031528) true = box12112_4_gram357_right := by decide +kernel

private def box12112_4_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram357_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_4_gram358_run0 : Option (Grid 12) := box12112_4_gram358_run0Rows.map Grid.ofRows
private theorem box12112_4_gram358_run0_eq : (box12112_4_gram357_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_4_gram358_run0 := by decide +kernel

private theorem box12112_4_gram358_run : box12112_4_gram357_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_4_gram358_run0 :=
  box12112_4_gram358_run0_eq

def box12112_4_gram358 : Tree 12 := .close 1 0x8032
private theorem box12112_4_gram358_checked : box12112_4_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram358_run (by decide +kernel)

private def box12112_4_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram357_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292719183b263936272858132))).map Grid.toRows)
private def box12112_4_gram359_run0 : Option (Grid 12) := box12112_4_gram359_run0Rows.map Grid.ofRows
private theorem box12112_4_gram359_run0_eq : (box12112_4_gram357_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292719183b263936272858132)) = box12112_4_gram359_run0 := by decide +kernel

private theorem box12112_4_gram359_run : box12112_4_gram357_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292719183b263936272858132) = box12112_4_gram359_run0 :=
  box12112_4_gram359_run0_eq

private def box12112_4_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram359_run0 0 0 3 6 (47365958713137) false).map Grid.toRows)
private def box12112_4_gram359_left : Option (Grid 12) := box12112_4_gram359_leftRows.map Grid.ofRows
private theorem box12112_4_gram359_left_eq : splitChild? row12112Orientation.signs box12112_4_gram359_run0 0 0 3 6 (47365958713137) false = box12112_4_gram359_left := by decide +kernel

private def box12112_4_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram359_run0 0 0 3 6 (47365958713137) true).map Grid.toRows)
private def box12112_4_gram359_right : Option (Grid 12) := box12112_4_gram359_rightRows.map Grid.ofRows
private theorem box12112_4_gram359_right_eq : splitChild? row12112Orientation.signs box12112_4_gram359_run0 0 0 3 6 (47365958713137) true = box12112_4_gram359_right := by decide +kernel

private def box12112_4_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram359_left.bind (run row12112Orientation.signs 32 0x916464b3b463b372b342b43243216430423043104210b26372634063b37240314321421042967683b263b372403186906480b2638063b3724391907140318690b2637063b372936243919271907176839183b2637063b372936290628632763261326032))).map Grid.toRows)
private def box12112_4_gram360_run0 : Option (Grid 12) := box12112_4_gram360_run0Rows.map Grid.ofRows
private theorem box12112_4_gram360_run0_eq : (box12112_4_gram359_left.bind (run row12112Orientation.signs 32 0x916464b3b463b372b342b43243216430423043104210b26372634063b37240314321421042967683b263b372403186906480b2638063b3724391907140318690b2637063b372936243919271907176839183b2637063b372936290628632763261326032)) = box12112_4_gram360_run0 := by decide +kernel

private def box12112_4_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram360_run0.bind (run row12112Orientation.signs 18 0x916464b3b463b372b342b43243216430423043104210b26372634063b372403143214210))).map Grid.toRows)
private def box12112_4_gram360_run32 : Option (Grid 12) := box12112_4_gram360_run32Rows.map Grid.ofRows
private theorem box12112_4_gram360_run32_eq : (box12112_4_gram360_run0.bind (run row12112Orientation.signs 18 0x916464b3b463b372b342b43243216430423043104210b26372634063b372403143214210)) = box12112_4_gram360_run32 := by decide +kernel

private theorem box12112_4_gram360_run : box12112_4_gram359_left.bind (run row12112Orientation.signs 50 0x916464b3b463b372b342b43243216430423043104210b26372634063b37240314321421042967683b263b372403186906480b2638063b3724391907140318690b2637063b372936243919271907176839183b2637063b372936290628632763261326032) = box12112_4_gram360_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x916464b3b463b372b342b43243216430423043104210b26372634063b37240314321421042967683b263b372403186906480b2638063b3724391907140318690b2637063b372936243919271907176839183b2637063b372936290628632763261326032 box12112_4_gram360_run0_eq (box12112_4_gram360_run32_eq)

def box12112_4_gram360 : Tree 12 := .close 50 0x916464b3b463b372b342b43243216430423043104210b26372634063b37240314321421042967683b263b372403186906480b2638063b3724391907140318690b2637063b372936243919271907176839183b2637063b372936290628632763261326032
private theorem box12112_4_gram360_checked : box12112_4_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram359_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram360_run (by decide +kernel)

private def box12112_4_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram359_right.bind (run row12112Orientation.signs 20 0xb263b372b263b37264804210b26340318690b37243919071b2637063a19476839183936290626032))).map Grid.toRows)
private def box12112_4_gram361_run0 : Option (Grid 12) := box12112_4_gram361_run0Rows.map Grid.ofRows
private theorem box12112_4_gram361_run0_eq : (box12112_4_gram359_right.bind (run row12112Orientation.signs 20 0xb263b372b263b37264804210b26340318690b37243919071b2637063a19476839183936290626032)) = box12112_4_gram361_run0 := by decide +kernel

private theorem box12112_4_gram361_run : box12112_4_gram359_right.bind (run row12112Orientation.signs 20 0xb263b372b263b37264804210b26340318690b37243919071b2637063a19476839183936290626032) = box12112_4_gram361_run0 :=
  box12112_4_gram361_run0_eq

private def box12112_4_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram361_run0 0 0 2 8 (-121116003723197) false).map Grid.toRows)
private def box12112_4_gram361_left : Option (Grid 12) := box12112_4_gram361_leftRows.map Grid.ofRows
private theorem box12112_4_gram361_left_eq : splitChild? row12112Orientation.signs box12112_4_gram361_run0 0 0 2 8 (-121116003723197) false = box12112_4_gram361_left := by decide +kernel

private def box12112_4_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram361_run0 0 0 2 8 (-121116003723197) true).map Grid.toRows)
private def box12112_4_gram361_right : Option (Grid 12) := box12112_4_gram361_rightRows.map Grid.ofRows
private theorem box12112_4_gram361_right_eq : splitChild? row12112Orientation.signs box12112_4_gram361_run0 0 0 2 8 (-121116003723197) true = box12112_4_gram361_right := by decide +kernel

private def box12112_4_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram361_left.bind (run row12112Orientation.signs 25 0x61b771b6b19461947683b4638692b972b372b172b962b432643292714321429692867285728391837183b263b37286328132))).map Grid.toRows)
private def box12112_4_gram362_run0 : Option (Grid 12) := box12112_4_gram362_run0Rows.map Grid.ofRows
private theorem box12112_4_gram362_run0_eq : (box12112_4_gram361_left.bind (run row12112Orientation.signs 25 0x61b771b6b19461947683b4638692b972b372b172b962b432643292714321429692867285728391837183b263b37286328132)) = box12112_4_gram362_run0 := by decide +kernel

private theorem box12112_4_gram362_run : box12112_4_gram361_left.bind (run row12112Orientation.signs 25 0x61b771b6b19461947683b4638692b972b372b172b962b432643292714321429692867285728391837183b263b37286328132) = box12112_4_gram362_run0 :=
  box12112_4_gram362_run0_eq

def box12112_4_gram362 : Tree 12 := .close 25 0x61b771b6b19461947683b4638692b972b372b172b962b432643292714321429692867285728391837183b263b37286328132
private theorem box12112_4_gram362_checked : box12112_4_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram361_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram362_run (by decide +kernel)

private def box12112_4_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram361_right.bind (run row12112Orientation.signs 6 0x429664804031439191838132))).map Grid.toRows)
private def box12112_4_gram363_run0 : Option (Grid 12) := box12112_4_gram363_run0Rows.map Grid.ofRows
private theorem box12112_4_gram363_run0_eq : (box12112_4_gram361_right.bind (run row12112Orientation.signs 6 0x429664804031439191838132)) = box12112_4_gram363_run0 := by decide +kernel

private theorem box12112_4_gram363_run : box12112_4_gram361_right.bind (run row12112Orientation.signs 6 0x429664804031439191838132) = box12112_4_gram363_run0 :=
  box12112_4_gram363_run0_eq

private def box12112_4_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram363_run0 0 0 2 3 (87598791273421) false).map Grid.toRows)
private def box12112_4_gram363_left : Option (Grid 12) := box12112_4_gram363_leftRows.map Grid.ofRows
private theorem box12112_4_gram363_left_eq : splitChild? row12112Orientation.signs box12112_4_gram363_run0 0 0 2 3 (87598791273421) false = box12112_4_gram363_left := by decide +kernel

private def box12112_4_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram363_run0 0 0 2 3 (87598791273421) true).map Grid.toRows)
private def box12112_4_gram363_right : Option (Grid 12) := box12112_4_gram363_rightRows.map Grid.ofRows
private theorem box12112_4_gram363_right_eq : splitChild? row12112Orientation.signs box12112_4_gram363_run0 0 0 2 3 (87598791273421) true = box12112_4_gram363_right := by decide +kernel

private def box12112_4_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram363_left.bind (run row12112Orientation.signs 11 0xb241b4214210b1a44063b172b4326032403143212130))).map Grid.toRows)
private def box12112_4_gram364_run0 : Option (Grid 12) := box12112_4_gram364_run0Rows.map Grid.ofRows
private theorem box12112_4_gram364_run0_eq : (box12112_4_gram363_left.bind (run row12112Orientation.signs 11 0xb241b4214210b1a44063b172b4326032403143212130)) = box12112_4_gram364_run0 := by decide +kernel

private theorem box12112_4_gram364_run : box12112_4_gram363_left.bind (run row12112Orientation.signs 11 0xb241b4214210b1a44063b172b4326032403143212130) = box12112_4_gram364_run0 :=
  box12112_4_gram364_run0_eq

def box12112_4_gram364 : Tree 12 := .close 11 0xb241b4214210b1a44063b172b4326032403143212130
private theorem box12112_4_gram364_checked : box12112_4_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram363_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram364_run (by decide +kernel)

private def box12112_4_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram363_right.bind (run row12112Orientation.signs 12 0xb241b421421042969286b1a4b1728632b432643243212130))).map Grid.toRows)
private def box12112_4_gram365_run0 : Option (Grid 12) := box12112_4_gram365_run0Rows.map Grid.ofRows
private theorem box12112_4_gram365_run0_eq : (box12112_4_gram363_right.bind (run row12112Orientation.signs 12 0xb241b421421042969286b1a4b1728632b432643243212130)) = box12112_4_gram365_run0 := by decide +kernel

private theorem box12112_4_gram365_run : box12112_4_gram363_right.bind (run row12112Orientation.signs 12 0xb241b421421042969286b1a4b1728632b432643243212130) = box12112_4_gram365_run0 :=
  box12112_4_gram365_run0_eq

def box12112_4_gram365 : Tree 12 := .close 12 0xb241b421421042969286b1a4b1728632b432643243212130
private theorem box12112_4_gram365_checked : box12112_4_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram363_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram365_run (by decide +kernel)

def box12112_4_gram363 : Tree 12 := .split 6 0x429664804031439191838132 2 3 (87598791273421) box12112_4_gram364 box12112_4_gram365
private theorem box12112_4_gram363_checked : box12112_4_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram361_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram363_run box12112_4_gram363_left_eq box12112_4_gram363_right_eq box12112_4_gram364_checked box12112_4_gram365_checked

def box12112_4_gram361 : Tree 12 := .split 20 0xb263b372b263b37264804210b26340318690b37243919071b2637063a19476839183936290626032 2 8 (-121116003723197) box12112_4_gram362 box12112_4_gram363
private theorem box12112_4_gram361_checked : box12112_4_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram359_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram361_run box12112_4_gram361_left_eq box12112_4_gram361_right_eq box12112_4_gram362_checked box12112_4_gram363_checked

def box12112_4_gram359 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292719183b263936272858132 3 6 (47365958713137) box12112_4_gram360 box12112_4_gram361
private theorem box12112_4_gram359_checked : box12112_4_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram357_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram359_run box12112_4_gram359_left_eq box12112_4_gram359_right_eq box12112_4_gram360_checked box12112_4_gram361_checked

def box12112_4_gram357 : Tree 12 := .split 3 0xb16286536132 2 8 (-131999506031528) box12112_4_gram358 box12112_4_gram359
private theorem box12112_4_gram357_checked : box12112_4_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram351_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram357_run box12112_4_gram357_left_eq box12112_4_gram357_right_eq box12112_4_gram358_checked box12112_4_gram359_checked

def box12112_4_gram351 : Tree 12 := .split 9 0x927175217285513275215120506365326032 3 6 (35262457621391) box12112_4_gram352 box12112_4_gram357
private theorem box12112_4_gram351_checked : box12112_4_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram351_run box12112_4_gram351_left_eq box12112_4_gram351_right_eq box12112_4_gram352_checked box12112_4_gram357_checked

private def box12112_4_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram350_right.bind (run row12112Orientation.signs 9 0x728575217285513292717521516265326132))).map Grid.toRows)
private def box12112_4_gram366_run0 : Option (Grid 12) := box12112_4_gram366_run0Rows.map Grid.ofRows
private theorem box12112_4_gram366_run0_eq : (box12112_4_gram350_right.bind (run row12112Orientation.signs 9 0x728575217285513292717521516265326132)) = box12112_4_gram366_run0 := by decide +kernel

private theorem box12112_4_gram366_run : box12112_4_gram350_right.bind (run row12112Orientation.signs 9 0x728575217285513292717521516265326132) = box12112_4_gram366_run0 :=
  box12112_4_gram366_run0_eq

private def box12112_4_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram366_run0 0 0 3 6 (83676461988377) false).map Grid.toRows)
private def box12112_4_gram366_left : Option (Grid 12) := box12112_4_gram366_leftRows.map Grid.ofRows
private theorem box12112_4_gram366_left_eq : splitChild? row12112Orientation.signs box12112_4_gram366_run0 0 0 3 6 (83676461988377) false = box12112_4_gram366_left := by decide +kernel

private def box12112_4_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram366_run0 0 0 3 6 (83676461988377) true).map Grid.toRows)
private def box12112_4_gram366_right : Option (Grid 12) := box12112_4_gram366_rightRows.map Grid.ofRows
private theorem box12112_4_gram366_right_eq : splitChild? row12112Orientation.signs box12112_4_gram366_run0 0 0 3 6 (83676461988377) true = box12112_4_gram366_right := by decide +kernel

private def box12112_4_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram366_left.bind (run row12112Orientation.signs 8 0x40314391936292718653b16291626132))).map Grid.toRows)
private def box12112_4_gram367_run0 : Option (Grid 12) := box12112_4_gram367_run0Rows.map Grid.ofRows
private theorem box12112_4_gram367_run0_eq : (box12112_4_gram366_left.bind (run row12112Orientation.signs 8 0x40314391936292718653b16291626132)) = box12112_4_gram367_run0 := by decide +kernel

private theorem box12112_4_gram367_run : box12112_4_gram366_left.bind (run row12112Orientation.signs 8 0x40314391936292718653b16291626132) = box12112_4_gram367_run0 :=
  box12112_4_gram367_run0_eq

private def box12112_4_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram367_run0 0 0 2 8 (-131999506031528) false).map Grid.toRows)
private def box12112_4_gram367_left : Option (Grid 12) := box12112_4_gram367_leftRows.map Grid.ofRows
private theorem box12112_4_gram367_left_eq : splitChild? row12112Orientation.signs box12112_4_gram367_run0 0 0 2 8 (-131999506031528) false = box12112_4_gram367_left := by decide +kernel

private def box12112_4_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram367_run0 0 0 2 8 (-131999506031528) true).map Grid.toRows)
private def box12112_4_gram367_right : Option (Grid 12) := box12112_4_gram367_rightRows.map Grid.ofRows
private theorem box12112_4_gram367_right_eq : splitChild? row12112Orientation.signs box12112_4_gram367_run0 0 0 2 8 (-131999506031528) true = box12112_4_gram367_right := by decide +kernel

private def box12112_4_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram367_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_4_gram368_run0 : Option (Grid 12) := box12112_4_gram368_run0Rows.map Grid.ofRows
private theorem box12112_4_gram368_run0_eq : (box12112_4_gram367_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_4_gram368_run0 := by decide +kernel

private theorem box12112_4_gram368_run : box12112_4_gram367_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_4_gram368_run0 :=
  box12112_4_gram368_run0_eq

def box12112_4_gram368 : Tree 12 := .close 1 0x8032
private theorem box12112_4_gram368_checked : box12112_4_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram367_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram368_run (by decide +kernel)

private def box12112_4_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram367_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_4_gram369_run0 : Option (Grid 12) := box12112_4_gram369_run0Rows.map Grid.ofRows
private theorem box12112_4_gram369_run0_eq : (box12112_4_gram367_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263)) = box12112_4_gram369_run0 := by decide +kernel

private theorem box12112_4_gram369_run : box12112_4_gram367_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263) = box12112_4_gram369_run0 :=
  box12112_4_gram369_run0_eq

private def box12112_4_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram369_run0 0 0 3 6 (71572960896630) false).map Grid.toRows)
private def box12112_4_gram369_left : Option (Grid 12) := box12112_4_gram369_leftRows.map Grid.ofRows
private theorem box12112_4_gram369_left_eq : splitChild? row12112Orientation.signs box12112_4_gram369_run0 0 0 3 6 (71572960896630) false = box12112_4_gram369_left := by decide +kernel

private def box12112_4_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram369_run0 0 0 3 6 (71572960896630) true).map Grid.toRows)
private def box12112_4_gram369_right : Option (Grid 12) := box12112_4_gram369_rightRows.map Grid.ofRows
private theorem box12112_4_gram369_right_eq : splitChild? row12112Orientation.signs box12112_4_gram369_run0 0 0 3 6 (71572960896630) true = box12112_4_gram369_right := by decide +kernel

private def box12112_4_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram369_left.bind (run row12112Orientation.signs 23 0x6194645354bab432432142104296b563648040318690b37243919071b2637063b372936291629062653261326032))).map Grid.toRows)
private def box12112_4_gram370_run0 : Option (Grid 12) := box12112_4_gram370_run0Rows.map Grid.ofRows
private theorem box12112_4_gram370_run0_eq : (box12112_4_gram369_left.bind (run row12112Orientation.signs 23 0x6194645354bab432432142104296b563648040318690b37243919071b2637063b372936291629062653261326032)) = box12112_4_gram370_run0 := by decide +kernel

private theorem box12112_4_gram370_run : box12112_4_gram369_left.bind (run row12112Orientation.signs 23 0x6194645354bab432432142104296b563648040318690b37243919071b2637063b372936291629062653261326032) = box12112_4_gram370_run0 :=
  box12112_4_gram370_run0_eq

def box12112_4_gram370 : Tree 12 := .close 23 0x6194645354bab432432142104296b563648040318690b37243919071b2637063b372936291629062653261326032
private theorem box12112_4_gram370_checked : box12112_4_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram369_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram370_run (by decide +kernel)

private def box12112_4_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram369_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4b172a142b4326432a2b142b1425143214230421054ba4296b1a4b43240314321643042104296b563b263b372b17240316430b263b3724391a194b263b37293629162653261326032))).map Grid.toRows)
private def box12112_4_gram371_run0 : Option (Grid 12) := box12112_4_gram371_run0Rows.map Grid.ofRows
private theorem box12112_4_gram371_run0_eq : (box12112_4_gram369_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4b172a142b4326432a2b142b1425143214230421054ba4296b1a4b43240314321643042104296b563b263b372b17240316430b263b3724391a194b263b37293629162653261326032)) = box12112_4_gram371_run0 := by decide +kernel

private def box12112_4_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram371_run0.bind (run row12112Orientation.signs 7 0xb4214296b1a4b172a142b4326432))).map Grid.toRows)
private def box12112_4_gram371_run32 : Option (Grid 12) := box12112_4_gram371_run32Rows.map Grid.ofRows
private theorem box12112_4_gram371_run32_eq : (box12112_4_gram371_run0.bind (run row12112Orientation.signs 7 0xb4214296b1a4b172a142b4326432)) = box12112_4_gram371_run32 := by decide +kernel

private theorem box12112_4_gram371_run : box12112_4_gram369_right.bind (run row12112Orientation.signs 39 0xb4214296b1a4b172a142b4326432a2b142b1425143214230421054ba4296b1a4b43240314321643042104296b563b263b372b17240316430b263b3724391a194b263b37293629162653261326032) = box12112_4_gram371_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb4214296b1a4b172a142b4326432a2b142b1425143214230421054ba4296b1a4b43240314321643042104296b563b263b372b17240316430b263b3724391a194b263b37293629162653261326032 box12112_4_gram371_run0_eq (box12112_4_gram371_run32_eq)

def box12112_4_gram371 : Tree 12 := .close 39 0xb4214296b1a4b172a142b4326432a2b142b1425143214230421054ba4296b1a4b43240314321643042104296b563b263b372b17240316430b263b3724391a194b263b37293629162653261326032
private theorem box12112_4_gram371_checked : box12112_4_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram369_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram371_run (by decide +kernel)

def box12112_4_gram369 : Tree 12 := .split 8 0xb263b372b263b372b263b3727285b263 3 6 (71572960896630) box12112_4_gram370 box12112_4_gram371
private theorem box12112_4_gram369_checked : box12112_4_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram369_run box12112_4_gram369_left_eq box12112_4_gram369_right_eq box12112_4_gram370_checked box12112_4_gram371_checked

def box12112_4_gram367 : Tree 12 := .split 8 0x40314391936292718653b16291626132 2 8 (-131999506031528) box12112_4_gram368 box12112_4_gram369
private theorem box12112_4_gram367_checked : box12112_4_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram367_run box12112_4_gram367_left_eq box12112_4_gram367_right_eq box12112_4_gram368_checked box12112_4_gram369_checked

private def box12112_4_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram366_right.bind (run row12112Orientation.signs 9 0x4031439193629271b120a194b06391626132))).map Grid.toRows)
private def box12112_4_gram372_run0 : Option (Grid 12) := box12112_4_gram372_run0Rows.map Grid.ofRows
private theorem box12112_4_gram372_run0_eq : (box12112_4_gram366_right.bind (run row12112Orientation.signs 9 0x4031439193629271b120a194b06391626132)) = box12112_4_gram372_run0 := by decide +kernel

private theorem box12112_4_gram372_run : box12112_4_gram366_right.bind (run row12112Orientation.signs 9 0x4031439193629271b120a194b06391626132) = box12112_4_gram372_run0 :=
  box12112_4_gram372_run0_eq

private def box12112_4_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram372_run0 0 0 2 8 (-131999506031528) false).map Grid.toRows)
private def box12112_4_gram372_left : Option (Grid 12) := box12112_4_gram372_leftRows.map Grid.ofRows
private theorem box12112_4_gram372_left_eq : splitChild? row12112Orientation.signs box12112_4_gram372_run0 0 0 2 8 (-131999506031528) false = box12112_4_gram372_left := by decide +kernel

private def box12112_4_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram372_run0 0 0 2 8 (-131999506031528) true).map Grid.toRows)
private def box12112_4_gram372_right : Option (Grid 12) := box12112_4_gram372_rightRows.map Grid.ofRows
private theorem box12112_4_gram372_right_eq : splitChild? row12112Orientation.signs box12112_4_gram372_run0 0 0 2 8 (-131999506031528) true = box12112_4_gram372_right := by decide +kernel

private def box12112_4_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram372_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_4_gram373_run0 : Option (Grid 12) := box12112_4_gram373_run0Rows.map Grid.ofRows
private theorem box12112_4_gram373_run0_eq : (box12112_4_gram372_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_4_gram373_run0 := by decide +kernel

private theorem box12112_4_gram373_run : box12112_4_gram372_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_4_gram373_run0 :=
  box12112_4_gram373_run0_eq

def box12112_4_gram373 : Tree 12 := .close 1 0x8032
private theorem box12112_4_gram373_checked : box12112_4_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram372_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram373_run (by decide +kernel)

private def box12112_4_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram372_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727285b263))).map Grid.toRows)
private def box12112_4_gram374_run0 : Option (Grid 12) := box12112_4_gram374_run0Rows.map Grid.ofRows
private theorem box12112_4_gram374_run0_eq : (box12112_4_gram372_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727285b263)) = box12112_4_gram374_run0 := by decide +kernel

private theorem box12112_4_gram374_run : box12112_4_gram372_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727285b263) = box12112_4_gram374_run0 :=
  box12112_4_gram374_run0_eq

private def box12112_4_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram374_run0 0 0 3 6 (95779963080124) false).map Grid.toRows)
private def box12112_4_gram374_left : Option (Grid 12) := box12112_4_gram374_leftRows.map Grid.ofRows
private theorem box12112_4_gram374_left_eq : splitChild? row12112Orientation.signs box12112_4_gram374_run0 0 0 3 6 (95779963080124) false = box12112_4_gram374_left := by decide +kernel

private def box12112_4_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram374_run0 0 0 3 6 (95779963080124) true).map Grid.toRows)
private def box12112_4_gram374_right : Option (Grid 12) := box12112_4_gram374_rightRows.map Grid.ofRows
private theorem box12112_4_gram374_right_eq : splitChild? row12112Orientation.signs box12112_4_gram374_run0 0 0 3 6 (95779963080124) true = box12112_4_gram374_right := by decide +kernel

private def box12112_4_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram374_left.bind (run row12112Orientation.signs 32 0xb1a4a194a954b46364539543b172a152b432a2b14321423054ba4296b1a4b563b263b372b172b362b432403143216430421042967285b263b37240317521643072857563b2637263b372b36243917683b263b37293629162653261326032))).map Grid.toRows)
private def box12112_4_gram375_run0 : Option (Grid 12) := box12112_4_gram375_run0Rows.map Grid.ofRows
private theorem box12112_4_gram375_run0_eq : (box12112_4_gram374_left.bind (run row12112Orientation.signs 32 0xb1a4a194a954b46364539543b172a152b432a2b14321423054ba4296b1a4b563b263b372b172b362b432403143216430421042967285b263b37240317521643072857563b2637263b372b36243917683b263b37293629162653261326032)) = box12112_4_gram375_run0 := by decide +kernel

private def box12112_4_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram375_run0.bind (run row12112Orientation.signs 15 0xb1a4a194a954b46364539543b172a152b432a2b14321423054ba4296b1a4))).map Grid.toRows)
private def box12112_4_gram375_run32 : Option (Grid 12) := box12112_4_gram375_run32Rows.map Grid.ofRows
private theorem box12112_4_gram375_run32_eq : (box12112_4_gram375_run0.bind (run row12112Orientation.signs 15 0xb1a4a194a954b46364539543b172a152b432a2b14321423054ba4296b1a4)) = box12112_4_gram375_run32 := by decide +kernel

private theorem box12112_4_gram375_run : box12112_4_gram374_left.bind (run row12112Orientation.signs 47 0xb1a4a194a954b46364539543b172a152b432a2b14321423054ba4296b1a4b563b263b372b172b362b432403143216430421042967285b263b37240317521643072857563b2637263b372b36243917683b263b37293629162653261326032) = box12112_4_gram375_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4a194a954b46364539543b172a152b432a2b14321423054ba4296b1a4b563b263b372b172b362b432403143216430421042967285b263b37240317521643072857563b2637263b372b36243917683b263b37293629162653261326032 box12112_4_gram375_run0_eq (box12112_4_gram375_run32_eq)

def box12112_4_gram375 : Tree 12 := .close 47 0xb1a4a194a954b46364539543b172a152b432a2b14321423054ba4296b1a4b563b263b372b172b362b432403143216430421042967285b263b37240317521643072857563b2637263b372b36243917683b263b37293629162653261326032
private theorem box12112_4_gram375_checked : box12112_4_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram374_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram375_run (by decide +kernel)

private def box12112_4_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram374_right.bind (run row12112Orientation.signs 32 0xb1a4b453a152b4324321421054baa2b84296a8b5b873b563b263b372b172b3624031b48064307285b8737563b2637263b0638453b372b36243917683b263b372b36293629162b062653261326032))).map Grid.toRows)
private def box12112_4_gram376_run0 : Option (Grid 12) := box12112_4_gram376_run0Rows.map Grid.ofRows
private theorem box12112_4_gram376_run0_eq : (box12112_4_gram374_right.bind (run row12112Orientation.signs 32 0xb1a4b453a152b4324321421054baa2b84296a8b5b873b563b263b372b172b3624031b48064307285b8737563b2637263b0638453b372b36243917683b263b372b36293629162b062653261326032)) = box12112_4_gram376_run0 := by decide +kernel

private def box12112_4_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram376_run0.bind (run row12112Orientation.signs 7 0xb1a4b453a152b4324321421054ba))).map Grid.toRows)
private def box12112_4_gram376_run32 : Option (Grid 12) := box12112_4_gram376_run32Rows.map Grid.ofRows
private theorem box12112_4_gram376_run32_eq : (box12112_4_gram376_run0.bind (run row12112Orientation.signs 7 0xb1a4b453a152b4324321421054ba)) = box12112_4_gram376_run32 := by decide +kernel

private theorem box12112_4_gram376_run : box12112_4_gram374_right.bind (run row12112Orientation.signs 39 0xb1a4b453a152b4324321421054baa2b84296a8b5b873b563b263b372b172b3624031b48064307285b8737563b2637263b0638453b372b36243917683b263b372b36293629162b062653261326032) = box12112_4_gram376_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a4b453a152b4324321421054baa2b84296a8b5b873b563b263b372b172b3624031b48064307285b8737563b2637263b0638453b372b36243917683b263b372b36293629162b062653261326032 box12112_4_gram376_run0_eq (box12112_4_gram376_run32_eq)

def box12112_4_gram376 : Tree 12 := .close 39 0xb1a4b453a152b4324321421054baa2b84296a8b5b873b563b263b372b172b3624031b48064307285b8737563b2637263b0638453b372b36243917683b263b372b36293629162b062653261326032
private theorem box12112_4_gram376_checked : box12112_4_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram374_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram376_run (by decide +kernel)

def box12112_4_gram374 : Tree 12 := .split 6 0xb263b372b263b3727285b263 3 6 (95779963080124) box12112_4_gram375 box12112_4_gram376
private theorem box12112_4_gram374_checked : box12112_4_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram372_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram374_run box12112_4_gram374_left_eq box12112_4_gram374_right_eq box12112_4_gram375_checked box12112_4_gram376_checked

def box12112_4_gram372 : Tree 12 := .split 9 0x4031439193629271b120a194b06391626132 2 8 (-131999506031528) box12112_4_gram373 box12112_4_gram374
private theorem box12112_4_gram372_checked : box12112_4_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram366_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram372_run box12112_4_gram372_left_eq box12112_4_gram372_right_eq box12112_4_gram373_checked box12112_4_gram374_checked

def box12112_4_gram366 : Tree 12 := .split 9 0x728575217285513292717521516265326132 3 6 (83676461988377) box12112_4_gram367 box12112_4_gram372
private theorem box12112_4_gram366_checked : box12112_4_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram366_run box12112_4_gram366_left_eq box12112_4_gram366_right_eq box12112_4_gram367_checked box12112_4_gram372_checked

def box12112_4_gram350 : Tree 12 := .split 19 0x7283823121303210917221303210213032106130213032107283658281325132603282312130 3 6 (59469459804884) box12112_4_gram351 box12112_4_gram366
theorem box12112_4_gram350_checked : box12112_4_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram268_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram350_run box12112_4_gram350_left_eq box12112_4_gram350_right_eq box12112_4_gram351_checked box12112_4_gram366_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
