module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram322_right.bind (run row27686Orientation.signs 13 0x21732130321087a32173a3712130321021733210213032102173))).map Grid.toRows)
private def box27686_19_gram332_run0 : Option (Grid 12) := box27686_19_gram332_run0Rows.map Grid.ofRows
private theorem box27686_19_gram332_run0_eq : (box27686_19_gram322_right.bind (run row27686Orientation.signs 13 0x21732130321087a32173a3712130321021733210213032102173)) = box27686_19_gram332_run0 := by decide +kernel

private theorem box27686_19_gram332_run : box27686_19_gram322_right.bind (run row27686Orientation.signs 13 0x21732130321087a32173a3712130321021733210213032102173) = box27686_19_gram332_run0 :=
  box27686_19_gram332_run0_eq

private def box27686_19_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram332_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram332_left : Option (Grid 12) := box27686_19_gram332_leftRows.map Grid.ofRows
private theorem box27686_19_gram332_left_eq : splitChild? row27686Orientation.signs box27686_19_gram332_run0 0 0 1 10 (92719166090920) false = box27686_19_gram332_left := by decide +kernel

private def box27686_19_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram332_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram332_right : Option (Grid 12) := box27686_19_gram332_rightRows.map Grid.ofRows
private theorem box27686_19_gram332_right_eq : splitChild? row27686Orientation.signs box27686_19_gram332_run0 0 0 1 10 (92719166090920) true = box27686_19_gram332_right := by decide +kernel

private def box27686_19_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram332_left.bind (run row27686Orientation.signs 5 0x817387a1817387a175a1))).map Grid.toRows)
private def box27686_19_gram333_run0 : Option (Grid 12) := box27686_19_gram333_run0Rows.map Grid.ofRows
private theorem box27686_19_gram333_run0_eq : (box27686_19_gram332_left.bind (run row27686Orientation.signs 5 0x817387a1817387a175a1)) = box27686_19_gram333_run0 := by decide +kernel

private theorem box27686_19_gram333_run : box27686_19_gram332_left.bind (run row27686Orientation.signs 5 0x817387a1817387a175a1) = box27686_19_gram333_run0 :=
  box27686_19_gram333_run0_eq

private def box27686_19_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram333_run0 0 0 1 7 (-48485705021444) false).map Grid.toRows)
private def box27686_19_gram333_left : Option (Grid 12) := box27686_19_gram333_leftRows.map Grid.ofRows
private theorem box27686_19_gram333_left_eq : splitChild? row27686Orientation.signs box27686_19_gram333_run0 0 0 1 7 (-48485705021444) false = box27686_19_gram333_left := by decide +kernel

private def box27686_19_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram333_run0 0 0 1 7 (-48485705021444) true).map Grid.toRows)
private def box27686_19_gram333_right : Option (Grid 12) := box27686_19_gram333_rightRows.map Grid.ofRows
private theorem box27686_19_gram333_right_eq : splitChild? row27686Orientation.signs box27686_19_gram333_run0 0 0 1 7 (-48485705021444) true = box27686_19_gram333_right := by decide +kernel

private def box27686_19_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram333_left.bind (run row27686Orientation.signs 32 0x87a180918621b3989174978382739173817387a19840847197319174978381738073615287a184909840527381738073765387a184a1537184a743a7817387a175a1a471))).map Grid.toRows)
private def box27686_19_gram334_run0 : Option (Grid 12) := box27686_19_gram334_run0Rows.map Grid.ofRows
private theorem box27686_19_gram334_run0_eq : (box27686_19_gram333_left.bind (run row27686Orientation.signs 32 0x87a180918621b3989174978382739173817387a19840847197319174978381738073615287a184909840527381738073765387a184a1537184a743a7817387a175a1a471)) = box27686_19_gram334_run0 := by decide +kernel

private def box27686_19_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram334_run0.bind (run row27686Orientation.signs 2 0x87a18091))).map Grid.toRows)
private def box27686_19_gram334_run32 : Option (Grid 12) := box27686_19_gram334_run32Rows.map Grid.ofRows
private theorem box27686_19_gram334_run32_eq : (box27686_19_gram334_run0.bind (run row27686Orientation.signs 2 0x87a18091)) = box27686_19_gram334_run32 := by decide +kernel

private theorem box27686_19_gram334_run : box27686_19_gram333_left.bind (run row27686Orientation.signs 34 0x87a180918621b3989174978382739173817387a19840847197319174978381738073615287a184909840527381738073765387a184a1537184a743a7817387a175a1a471) = box27686_19_gram334_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x87a180918621b3989174978382739173817387a19840847197319174978381738073615287a184909840527381738073765387a184a1537184a743a7817387a175a1a471 box27686_19_gram334_run0_eq (box27686_19_gram334_run32_eq)

private def box27686_19_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram334_run32 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram334_left : Option (Grid 12) := box27686_19_gram334_leftRows.map Grid.ofRows
private theorem box27686_19_gram334_left_eq : splitChild? row27686Orientation.signs box27686_19_gram334_run32 0 0 3 7 (5276488015076) false = box27686_19_gram334_left := by decide +kernel

private def box27686_19_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram334_run32 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram334_right : Option (Grid 12) := box27686_19_gram334_rightRows.map Grid.ofRows
private theorem box27686_19_gram334_right_eq : splitChild? row27686Orientation.signs box27686_19_gram334_run32 0 0 3 7 (5276488015076) true = box27686_19_gram334_right := by decide +kernel

private def box27686_19_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram334_left.bind (run row27686Orientation.signs 29 0xb265b573b273b763526363527632b78163b996b8b398b198b7949174978352739173637287a18621981032109174b19397838173217380737032))).map Grid.toRows)
private def box27686_19_gram335_run0 : Option (Grid 12) := box27686_19_gram335_run0Rows.map Grid.ofRows
private theorem box27686_19_gram335_run0_eq : (box27686_19_gram334_left.bind (run row27686Orientation.signs 29 0xb265b573b273b763526363527632b78163b996b8b398b198b7949174978352739173637287a18621981032109174b19397838173217380737032)) = box27686_19_gram335_run0 := by decide +kernel

private theorem box27686_19_gram335_run : box27686_19_gram334_left.bind (run row27686Orientation.signs 29 0xb265b573b273b763526363527632b78163b996b8b398b198b7949174978352739173637287a18621981032109174b19397838173217380737032) = box27686_19_gram335_run0 :=
  box27686_19_gram335_run0_eq

def box27686_19_gram335 : Tree 12 := .close 29 0xb265b573b273b763526363527632b78163b996b8b398b198b7949174978352739173637287a18621981032109174b19397838173217380737032
private theorem box27686_19_gram335_checked : box27686_19_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram334_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram335_run (by decide +kernel)

private def box27686_19_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram334_right.bind (run row27686Orientation.signs 32 0xb273b76376536352763275a1b7815371874184909810321063b996b8b398b198b79471949174978390838673527391738173217380736352763287a18091403121309810321063b996b8b3989174b193978398735273817321738073637243719731))).map Grid.toRows)
private def box27686_19_gram336_run0 : Option (Grid 12) := box27686_19_gram336_run0Rows.map Grid.ofRows
private theorem box27686_19_gram336_run0_eq : (box27686_19_gram334_right.bind (run row27686Orientation.signs 32 0xb273b76376536352763275a1b7815371874184909810321063b996b8b398b198b79471949174978390838673527391738173217380736352763287a18091403121309810321063b996b8b3989174b193978398735273817321738073637243719731)) = box27686_19_gram336_run0 := by decide +kernel

private def box27686_19_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram336_run0.bind (run row27686Orientation.signs 17 0xb273b76376536352763275a1b7815371874184909810321063b996b8b398b198b794))).map Grid.toRows)
private def box27686_19_gram336_run32 : Option (Grid 12) := box27686_19_gram336_run32Rows.map Grid.ofRows
private theorem box27686_19_gram336_run32_eq : (box27686_19_gram336_run0.bind (run row27686Orientation.signs 17 0xb273b76376536352763275a1b7815371874184909810321063b996b8b398b198b794)) = box27686_19_gram336_run32 := by decide +kernel

private theorem box27686_19_gram336_run : box27686_19_gram334_right.bind (run row27686Orientation.signs 49 0xb273b76376536352763275a1b7815371874184909810321063b996b8b398b198b79471949174978390838673527391738173217380736352763287a18091403121309810321063b996b8b3989174b193978398735273817321738073637243719731) = box27686_19_gram336_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb273b76376536352763275a1b7815371874184909810321063b996b8b398b198b79471949174978390838673527391738173217380736352763287a18091403121309810321063b996b8b3989174b193978398735273817321738073637243719731 box27686_19_gram336_run0_eq (box27686_19_gram336_run32_eq)

def box27686_19_gram336 : Tree 12 := .close 49 0xb273b76376536352763275a1b7815371874184909810321063b996b8b398b198b79471949174978390838673527391738173217380736352763287a18091403121309810321063b996b8b3989174b193978398735273817321738073637243719731
private theorem box27686_19_gram336_checked : box27686_19_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram334_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram336_run (by decide +kernel)

def box27686_19_gram334 : Tree 12 := .split 34 0x87a180918621b3989174978382739173817387a19840847197319174978381738073615287a184909840527381738073765387a184a1537184a743a7817387a175a1a471 3 7 (5276488015076) box27686_19_gram335 box27686_19_gram336
private theorem box27686_19_gram334_checked : box27686_19_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram333_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram334_run box27686_19_gram334_left_eq box27686_19_gram334_right_eq box27686_19_gram335_checked box27686_19_gram336_checked

private def box27686_19_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram333_right.bind (run row27686Orientation.signs 32 0x2186617586738273618263527632713232106387618782735273817387a186217621732163212130321082738173217361527632713287a175a1732163212130712032105273817321737653637287a175a1537132717031))).map Grid.toRows)
private def box27686_19_gram337_run0 : Option (Grid 12) := box27686_19_gram337_run0Rows.map Grid.ofRows
private theorem box27686_19_gram337_run0_eq : (box27686_19_gram333_right.bind (run row27686Orientation.signs 32 0x2186617586738273618263527632713232106387618782735273817387a186217621732163212130321082738173217361527632713287a175a1732163212130712032105273817321737653637287a175a1537132717031)) = box27686_19_gram337_run0 := by decide +kernel

private def box27686_19_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram337_run0.bind (run row27686Orientation.signs 12 0x218661758673827361826352763271323210638761878273))).map Grid.toRows)
private def box27686_19_gram337_run32 : Option (Grid 12) := box27686_19_gram337_run32Rows.map Grid.ofRows
private theorem box27686_19_gram337_run32_eq : (box27686_19_gram337_run0.bind (run row27686Orientation.signs 12 0x218661758673827361826352763271323210638761878273)) = box27686_19_gram337_run32 := by decide +kernel

private theorem box27686_19_gram337_run : box27686_19_gram333_right.bind (run row27686Orientation.signs 44 0x2186617586738273618263527632713232106387618782735273817387a186217621732163212130321082738173217361527632713287a175a1732163212130712032105273817321737653637287a175a1537132717031) = box27686_19_gram337_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x2186617586738273618263527632713232106387618782735273817387a186217621732163212130321082738173217361527632713287a175a1732163212130712032105273817321737653637287a175a1537132717031 box27686_19_gram337_run0_eq (box27686_19_gram337_run32_eq)

def box27686_19_gram337 : Tree 12 := .close 44 0x2186617586738273618263527632713232106387618782735273817387a186217621732163212130321082738173217361527632713287a175a1732163212130712032105273817321737653637287a175a1537132717031
private theorem box27686_19_gram337_checked : box27686_19_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram333_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram337_run (by decide +kernel)

def box27686_19_gram333 : Tree 12 := .split 5 0x817387a1817387a175a1 1 7 (-48485705021444) box27686_19_gram334 box27686_19_gram337
private theorem box27686_19_gram333_checked : box27686_19_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram332_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram333_run box27686_19_gram333_left_eq box27686_19_gram333_right_eq box27686_19_gram334_checked box27686_19_gram337_checked

private def box27686_19_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram332_right.bind (run row27686Orientation.signs 10 0x6372713275a12130321087a32173a37121303210))).map Grid.toRows)
private def box27686_19_gram338_run0 : Option (Grid 12) := box27686_19_gram338_run0Rows.map Grid.ofRows
private theorem box27686_19_gram338_run0_eq : (box27686_19_gram332_right.bind (run row27686Orientation.signs 10 0x6372713275a12130321087a32173a37121303210)) = box27686_19_gram338_run0 := by decide +kernel

private theorem box27686_19_gram338_run : box27686_19_gram332_right.bind (run row27686Orientation.signs 10 0x6372713275a12130321087a32173a37121303210) = box27686_19_gram338_run0 :=
  box27686_19_gram338_run0_eq

private def box27686_19_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram338_run0 0 0 1 7 (-48485705021444) false).map Grid.toRows)
private def box27686_19_gram338_left : Option (Grid 12) := box27686_19_gram338_leftRows.map Grid.ofRows
private theorem box27686_19_gram338_left_eq : splitChild? row27686Orientation.signs box27686_19_gram338_run0 0 0 1 7 (-48485705021444) false = box27686_19_gram338_left := by decide +kernel

private def box27686_19_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram338_run0 0 0 1 7 (-48485705021444) true).map Grid.toRows)
private def box27686_19_gram338_right : Option (Grid 12) := box27686_19_gram338_rightRows.map Grid.ofRows
private theorem box27686_19_gram338_right_eq : splitChild? row27686Orientation.signs box27686_19_gram338_run0 0 0 1 7 (-48485705021444) true = box27686_19_gram338_right := by decide +kernel

private def box27686_19_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram338_left.bind (run row27686Orientation.signs 4 0x43a787a175a1a471))).map Grid.toRows)
private def box27686_19_gram339_run0 : Option (Grid 12) := box27686_19_gram339_run0Rows.map Grid.ofRows
private theorem box27686_19_gram339_run0_eq : (box27686_19_gram338_left.bind (run row27686Orientation.signs 4 0x43a787a175a1a471)) = box27686_19_gram339_run0 := by decide +kernel

private theorem box27686_19_gram339_run : box27686_19_gram338_left.bind (run row27686Orientation.signs 4 0x43a787a175a1a471) = box27686_19_gram339_run0 :=
  box27686_19_gram339_run0_eq

private def box27686_19_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram339_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram339_left : Option (Grid 12) := box27686_19_gram339_leftRows.map Grid.ofRows
private theorem box27686_19_gram339_left_eq : splitChild? row27686Orientation.signs box27686_19_gram339_run0 0 0 3 7 (5276488015076) false = box27686_19_gram339_left := by decide +kernel

private def box27686_19_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram339_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram339_right : Option (Grid 12) := box27686_19_gram339_rightRows.map Grid.ofRows
private theorem box27686_19_gram339_right_eq : splitChild? row27686Orientation.signs box27686_19_gram339_run0 0 0 3 7 (5276488015076) true = box27686_19_gram339_right := by decide +kernel

private def box27686_19_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram339_left.bind (run row27686Orientation.signs 32 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a62198402130321061a581732173843287a1a6212130321061a5a27382738173217387a14231a6212130321061a5a2738173217387a1a6212130321061a5a2738173217387a1a62121303210a273817380737653703287a181732173615287a1547153712130321075a35273817387a18471537175a38173217387a140318173a371537143717031))).map Grid.toRows)
private def box27686_19_gram340_run0 : Option (Grid 12) := box27686_19_gram340_run0Rows.map Grid.ofRows
private theorem box27686_19_gram340_run0_eq : (box27686_19_gram339_left.bind (run row27686Orientation.signs 32 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a62198402130321061a581732173843287a1a6212130321061a5a27382738173217387a14231a6212130321061a5a2738173217387a1a6212130321061a5a2738173217387a1a62121303210a273817380737653703287a181732173615287a1547153712130321075a35273817387a18471537175a38173217387a140318173a371537143717031)) = box27686_19_gram340_run0 := by decide +kernel

private def box27686_19_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram340_run0.bind (run row27686Orientation.signs 32 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a62198402130321061a581732173843287a1a6212130321061a5a27382738173217387a14231a6212130321061a5a2738173217387a1a6212130321061a5a2738173217387a1a621))).map Grid.toRows)
private def box27686_19_gram340_run32 : Option (Grid 12) := box27686_19_gram340_run32Rows.map Grid.ofRows
private theorem box27686_19_gram340_run32_eq : (box27686_19_gram340_run0.bind (run row27686Orientation.signs 32 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a62198402130321061a581732173843287a1a6212130321061a5a27382738173217387a14231a6212130321061a5a2738173217387a1a6212130321061a5a2738173217387a1a621)) = box27686_19_gram340_run32 := by decide +kernel

private def box27686_19_gram340_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram340_run32.bind (run row27686Orientation.signs 32 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a621984021303210))).map Grid.toRows)
private def box27686_19_gram340_run64 : Option (Grid 12) := box27686_19_gram340_run64Rows.map Grid.ofRows
private theorem box27686_19_gram340_run64_eq : (box27686_19_gram340_run32.bind (run row27686Orientation.signs 32 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a621984021303210)) = box27686_19_gram340_run64 := by decide +kernel

private def box27686_19_gram340_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram340_run64.bind (run row27686Orientation.signs 2 0x61a5a273))).map Grid.toRows)
private def box27686_19_gram340_run96 : Option (Grid 12) := box27686_19_gram340_run96Rows.map Grid.ofRows
private theorem box27686_19_gram340_run96_eq : (box27686_19_gram340_run64.bind (run row27686Orientation.signs 2 0x61a5a273)) = box27686_19_gram340_run96 := by decide +kernel

private theorem box27686_19_gram340_run : box27686_19_gram339_left.bind (run row27686Orientation.signs 98 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a62198402130321061a581732173843287a1a6212130321061a5a27382738173217387a14231a6212130321061a5a2738173217387a1a6212130321061a5a2738173217387a1a62121303210a273817380737653703287a181732173615287a1547153712130321075a35273817387a18471537175a38173217387a140318173a371537143717031) = box27686_19_gram340_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a62198402130321061a581732173843287a1a6212130321061a5a27382738173217387a14231a6212130321061a5a2738173217387a1a6212130321061a5a2738173217387a1a62121303210a273817380737653703287a181732173615287a1547153712130321075a35273817387a18471537175a38173217387a140318173a371537143717031 box27686_19_gram340_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a62198402130321061a581732173843287a1a6212130321061a5a27382738173217387a14231a6212130321061a5a2738173217387a1a6212130321061a5a2738173217387a1a621 box27686_19_gram340_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a621984021303210 box27686_19_gram340_run64_eq (box27686_19_gram340_run96_eq)))

private def box27686_19_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram340_run96 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram340_left : Option (Grid 12) := box27686_19_gram340_leftRows.map Grid.ofRows
private theorem box27686_19_gram340_left_eq : splitChild? row27686Orientation.signs box27686_19_gram340_run96 0 0 1 10 (104195473702612) false = box27686_19_gram340_left := by decide +kernel

private def box27686_19_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram340_run96 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram340_right : Option (Grid 12) := box27686_19_gram340_rightRows.map Grid.ofRows
private theorem box27686_19_gram340_right_eq : splitChild? row27686Orientation.signs box27686_19_gram340_run96 0 0 1 10 (104195473702612) true = box27686_19_gram340_right := by decide +kernel

private def box27686_19_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram340_left.bind (run row27686Orientation.signs 20 0x98b69671973186217621984096b861a591749783827381738073975387a184a1a471a62186219840))).map Grid.toRows)
private def box27686_19_gram341_run0 : Option (Grid 12) := box27686_19_gram341_run0Rows.map Grid.ofRows
private theorem box27686_19_gram341_run0_eq : (box27686_19_gram340_left.bind (run row27686Orientation.signs 20 0x98b69671973186217621984096b861a591749783827381738073975387a184a1a471a62186219840)) = box27686_19_gram341_run0 := by decide +kernel

private theorem box27686_19_gram341_run : box27686_19_gram340_left.bind (run row27686Orientation.signs 20 0x98b69671973186217621984096b861a591749783827381738073975387a184a1a471a62186219840) = box27686_19_gram341_run0 :=
  box27686_19_gram341_run0_eq

def box27686_19_gram341 : Tree 12 := .close 20 0x98b69671973186217621984096b861a591749783827381738073975387a184a1a471a62186219840
private theorem box27686_19_gram341_checked : box27686_19_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram340_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram341_run (by decide +kernel)

private def box27686_19_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram340_right.bind (run row27686Orientation.signs 32 0x8261619086b996b898b661a59174978382738173607287a19671a621862176216021984096b861a591749783a27382738173807397539543763287a154a1a4718471a371a62186216321984021303210))).map Grid.toRows)
private def box27686_19_gram342_run0 : Option (Grid 12) := box27686_19_gram342_run0Rows.map Grid.ofRows
private theorem box27686_19_gram342_run0_eq : (box27686_19_gram340_right.bind (run row27686Orientation.signs 32 0x8261619086b996b898b661a59174978382738173607287a19671a621862176216021984096b861a591749783a27382738173807397539543763287a154a1a4718471a371a62186216321984021303210)) = box27686_19_gram342_run0 := by decide +kernel

private def box27686_19_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram342_run0.bind (run row27686Orientation.signs 8 0x8261619086b996b898b661a591749783))).map Grid.toRows)
private def box27686_19_gram342_run32 : Option (Grid 12) := box27686_19_gram342_run32Rows.map Grid.ofRows
private theorem box27686_19_gram342_run32_eq : (box27686_19_gram342_run0.bind (run row27686Orientation.signs 8 0x8261619086b996b898b661a591749783)) = box27686_19_gram342_run32 := by decide +kernel

private theorem box27686_19_gram342_run : box27686_19_gram340_right.bind (run row27686Orientation.signs 40 0x8261619086b996b898b661a59174978382738173607287a19671a621862176216021984096b861a591749783a27382738173807397539543763287a154a1a4718471a371a62186216321984021303210) = box27686_19_gram342_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8261619086b996b898b661a59174978382738173607287a19671a621862176216021984096b861a591749783a27382738173807397539543763287a154a1a4718471a371a62186216321984021303210 box27686_19_gram342_run0_eq (box27686_19_gram342_run32_eq)

def box27686_19_gram342 : Tree 12 := .close 40 0x8261619086b996b898b661a59174978382738173607287a19671a621862176216021984096b861a591749783a27382738173807397539543763287a154a1a4718471a371a62186216321984021303210
private theorem box27686_19_gram342_checked : box27686_19_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram340_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram342_run (by decide +kernel)

def box27686_19_gram340 : Tree 12 := .split 98 0x61a5a273827381732173807387a18471a6212130321061a5957484939783a2738173703287a1a62198402130321061a58493a2738173217387a18471a62198402130321061a581732173843287a1a6212130321061a5a27382738173217387a14231a6212130321061a5a2738173217387a1a6212130321061a5a2738173217387a1a62121303210a273817380737653703287a181732173615287a1547153712130321075a35273817387a18471537175a38173217387a140318173a371537143717031 1 10 (104195473702612) box27686_19_gram341 box27686_19_gram342
private theorem box27686_19_gram340_checked : box27686_19_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram339_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram340_run box27686_19_gram340_left_eq box27686_19_gram340_right_eq box27686_19_gram341_checked box27686_19_gram342_checked

private def box27686_19_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram339_right.bind (run row27686Orientation.signs 32 0x61a584938173a6536352843287a198402130321082735273817321738073843287a121303210817387a1a27382738173217387a1817387a12130817387a1321075a3817387a1537142312130321075a3817387a18471537181732173703287a140312130321081732173a37143717031))).map Grid.toRows)
private def box27686_19_gram343_run0 : Option (Grid 12) := box27686_19_gram343_run0Rows.map Grid.ofRows
private theorem box27686_19_gram343_run0_eq : (box27686_19_gram339_right.bind (run row27686Orientation.signs 32 0x61a584938173a6536352843287a198402130321082735273817321738073843287a121303210817387a1a27382738173217387a1817387a12130817387a1321075a3817387a1537142312130321075a3817387a18471537181732173703287a140312130321081732173a37143717031)) = box27686_19_gram343_run0 := by decide +kernel

private def box27686_19_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram343_run0.bind (run row27686Orientation.signs 24 0x61a584938173a6536352843287a198402130321082735273817321738073843287a121303210817387a1a27382738173))).map Grid.toRows)
private def box27686_19_gram343_run32 : Option (Grid 12) := box27686_19_gram343_run32Rows.map Grid.ofRows
private theorem box27686_19_gram343_run32_eq : (box27686_19_gram343_run0.bind (run row27686Orientation.signs 24 0x61a584938173a6536352843287a198402130321082735273817321738073843287a121303210817387a1a27382738173)) = box27686_19_gram343_run32 := by decide +kernel

private theorem box27686_19_gram343_run : box27686_19_gram339_right.bind (run row27686Orientation.signs 56 0x61a584938173a6536352843287a198402130321082735273817321738073843287a121303210817387a1a27382738173217387a1817387a12130817387a1321075a3817387a1537142312130321075a3817387a18471537181732173703287a140312130321081732173a37143717031) = box27686_19_gram343_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x61a584938173a6536352843287a198402130321082735273817321738073843287a121303210817387a1a27382738173217387a1817387a12130817387a1321075a3817387a1537142312130321075a3817387a18471537181732173703287a140312130321081732173a37143717031 box27686_19_gram343_run0_eq (box27686_19_gram343_run32_eq)

private def box27686_19_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram343_run32 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram343_left : Option (Grid 12) := box27686_19_gram343_leftRows.map Grid.ofRows
private theorem box27686_19_gram343_left_eq : splitChild? row27686Orientation.signs box27686_19_gram343_run32 0 0 1 10 (104195473702612) false = box27686_19_gram343_left := by decide +kernel

private def box27686_19_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram343_run32 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram343_right : Option (Grid 12) := box27686_19_gram343_rightRows.map Grid.ofRows
private theorem box27686_19_gram343_right_eq : splitChild? row27686Orientation.signs box27686_19_gram343_run32 0 0 1 10 (104195473702612) true = box27686_19_gram343_right := by decide +kernel

private def box27686_19_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram343_left.bind (run row27686Orientation.signs 32 0xa965a974956296a1a691a9819731a62161a996b8a685a9749574927491749783857352739173615287a185a153719731a6218621984061a59174a9839783827352738173807387a175a184a154a1a471a371a6219840))).map Grid.toRows)
private def box27686_19_gram344_run0 : Option (Grid 12) := box27686_19_gram344_run0Rows.map Grid.ofRows
private theorem box27686_19_gram344_run0_eq : (box27686_19_gram343_left.bind (run row27686Orientation.signs 32 0xa965a974956296a1a691a9819731a62161a996b8a685a9749574927491749783857352739173615287a185a153719731a6218621984061a59174a9839783827352738173807387a175a184a154a1a471a371a6219840)) = box27686_19_gram344_run0 := by decide +kernel

private def box27686_19_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram344_run0.bind (run row27686Orientation.signs 11 0xa965a974956296a1a691a9819731a62161a996b8a685))).map Grid.toRows)
private def box27686_19_gram344_run32 : Option (Grid 12) := box27686_19_gram344_run32Rows.map Grid.ofRows
private theorem box27686_19_gram344_run32_eq : (box27686_19_gram344_run0.bind (run row27686Orientation.signs 11 0xa965a974956296a1a691a9819731a62161a996b8a685)) = box27686_19_gram344_run32 := by decide +kernel

private theorem box27686_19_gram344_run : box27686_19_gram343_left.bind (run row27686Orientation.signs 43 0xa965a974956296a1a691a9819731a62161a996b8a685a9749574927491749783857352739173615287a185a153719731a6218621984061a59174a9839783827352738173807387a175a184a154a1a471a371a6219840) = box27686_19_gram344_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa965a974956296a1a691a9819731a62161a996b8a685a9749574927491749783857352739173615287a185a153719731a6218621984061a59174a9839783827352738173807387a175a184a154a1a471a371a6219840 box27686_19_gram344_run0_eq (box27686_19_gram344_run32_eq)

def box27686_19_gram344 : Tree 12 := .close 43 0xa965a974956296a1a691a9819731a62161a996b8a685a9749574927491749783857352739173615287a185a153719731a6218621984061a59174a9839783827352738173807387a175a184a154a1a471a371a6219840
private theorem box27686_19_gram344_checked : box27686_19_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram343_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram344_run (by decide +kernel)

private def box27686_19_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram343_right.bind (run row27686Orientation.signs 32 0x86216190918086b996b898b661a582738173605287a1967197315031a62186217621984096b861a59174978382738173807350737653635287a184715371a6218621984061a5a273827352738173807387a175a18471a371))).map Grid.toRows)
private def box27686_19_gram345_run0 : Option (Grid 12) := box27686_19_gram345_run0Rows.map Grid.ofRows
private theorem box27686_19_gram345_run0_eq : (box27686_19_gram343_right.bind (run row27686Orientation.signs 32 0x86216190918086b996b898b661a582738173605287a1967197315031a62186217621984096b861a59174978382738173807350737653635287a184715371a6218621984061a5a273827352738173807387a175a18471a371)) = box27686_19_gram345_run0 := by decide +kernel

private def box27686_19_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram345_run0.bind (run row27686Orientation.signs 12 0x86216190918086b996b898b661a582738173605287a19671))).map Grid.toRows)
private def box27686_19_gram345_run32 : Option (Grid 12) := box27686_19_gram345_run32Rows.map Grid.ofRows
private theorem box27686_19_gram345_run32_eq : (box27686_19_gram345_run0.bind (run row27686Orientation.signs 12 0x86216190918086b996b898b661a582738173605287a19671)) = box27686_19_gram345_run32 := by decide +kernel

private theorem box27686_19_gram345_run : box27686_19_gram343_right.bind (run row27686Orientation.signs 44 0x86216190918086b996b898b661a582738173605287a1967197315031a62186217621984096b861a59174978382738173807350737653635287a184715371a6218621984061a5a273827352738173807387a175a18471a371) = box27686_19_gram345_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86216190918086b996b898b661a582738173605287a1967197315031a62186217621984096b861a59174978382738173807350737653635287a184715371a6218621984061a5a273827352738173807387a175a18471a371 box27686_19_gram345_run0_eq (box27686_19_gram345_run32_eq)

def box27686_19_gram345 : Tree 12 := .close 44 0x86216190918086b996b898b661a582738173605287a1967197315031a62186217621984096b861a59174978382738173807350737653635287a184715371a6218621984061a5a273827352738173807387a175a18471a371
private theorem box27686_19_gram345_checked : box27686_19_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram343_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram345_run (by decide +kernel)

def box27686_19_gram343 : Tree 12 := .split 56 0x61a584938173a6536352843287a198402130321082735273817321738073843287a121303210817387a1a27382738173217387a1817387a12130817387a1321075a3817387a1537142312130321075a3817387a18471537181732173703287a140312130321081732173a37143717031 1 10 (104195473702612) box27686_19_gram344 box27686_19_gram345
private theorem box27686_19_gram343_checked : box27686_19_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram339_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram343_run box27686_19_gram343_left_eq box27686_19_gram343_right_eq box27686_19_gram344_checked box27686_19_gram345_checked

def box27686_19_gram339 : Tree 12 := .split 4 0x43a787a175a1a471 3 7 (5276488015076) box27686_19_gram340 box27686_19_gram343
private theorem box27686_19_gram339_checked : box27686_19_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram338_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram339_run box27686_19_gram339_left_eq box27686_19_gram339_right_eq box27686_19_gram340_checked box27686_19_gram343_checked

private def box27686_19_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram338_right.bind (run row27686Orientation.signs 32 0x8761764164316490619086b963b996b8b39898b661a587a3817391439043607276326432713287a196716471a37143719741973170314031a62186217621732163219840914021303210617575a382a3a2738273817321738073914384327132703287a175a182a18471a37153714371a2714271423170314031762173212130321043a7a2738273817321736152713287a1a471a37143717321213071203210527321737653703275a1537132717031))).map Grid.toRows)
private def box27686_19_gram346_run0 : Option (Grid 12) := box27686_19_gram346_run0Rows.map Grid.ofRows
private theorem box27686_19_gram346_run0_eq : (box27686_19_gram338_right.bind (run row27686Orientation.signs 32 0x8761764164316490619086b963b996b8b39898b661a587a3817391439043607276326432713287a196716471a37143719741973170314031a62186217621732163219840914021303210617575a382a3a2738273817321738073914384327132703287a175a182a18471a37153714371a2714271423170314031762173212130321043a7a2738273817321736152713287a1a471a37143717321213071203210527321737653703275a1537132717031)) = box27686_19_gram346_run0 := by decide +kernel

private def box27686_19_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram346_run0.bind (run row27686Orientation.signs 32 0x8761764164316490619086b963b996b8b39898b661a587a3817391439043607276326432713287a196716471a37143719741973170314031a62186217621732163219840914021303210617575a382a3a2738273817321738073914384327132703287a175a182a18471a37153714371))).map Grid.toRows)
private def box27686_19_gram346_run32 : Option (Grid 12) := box27686_19_gram346_run32Rows.map Grid.ofRows
private theorem box27686_19_gram346_run32_eq : (box27686_19_gram346_run0.bind (run row27686Orientation.signs 32 0x8761764164316490619086b963b996b8b39898b661a587a3817391439043607276326432713287a196716471a37143719741973170314031a62186217621732163219840914021303210617575a382a3a2738273817321738073914384327132703287a175a182a18471a37153714371)) = box27686_19_gram346_run32 := by decide +kernel

private def box27686_19_gram346_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram346_run32.bind (run row27686Orientation.signs 24 0x8761764164316490619086b963b996b8b39898b661a587a3817391439043607276326432713287a196716471a3714371))).map Grid.toRows)
private def box27686_19_gram346_run64 : Option (Grid 12) := box27686_19_gram346_run64Rows.map Grid.ofRows
private theorem box27686_19_gram346_run64_eq : (box27686_19_gram346_run32.bind (run row27686Orientation.signs 24 0x8761764164316490619086b963b996b8b39898b661a587a3817391439043607276326432713287a196716471a3714371)) = box27686_19_gram346_run64 := by decide +kernel

private theorem box27686_19_gram346_run : box27686_19_gram338_right.bind (run row27686Orientation.signs 88 0x8761764164316490619086b963b996b8b39898b661a587a3817391439043607276326432713287a196716471a37143719741973170314031a62186217621732163219840914021303210617575a382a3a2738273817321738073914384327132703287a175a182a18471a37153714371a2714271423170314031762173212130321043a7a2738273817321736152713287a1a471a37143717321213071203210527321737653703275a1537132717031) = box27686_19_gram346_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x8761764164316490619086b963b996b8b39898b661a587a3817391439043607276326432713287a196716471a37143719741973170314031a62186217621732163219840914021303210617575a382a3a2738273817321738073914384327132703287a175a182a18471a37153714371a2714271423170314031762173212130321043a7a2738273817321736152713287a1a471a37143717321213071203210527321737653703275a1537132717031 box27686_19_gram346_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x8761764164316490619086b963b996b8b39898b661a587a3817391439043607276326432713287a196716471a37143719741973170314031a62186217621732163219840914021303210617575a382a3a2738273817321738073914384327132703287a175a182a18471a37153714371 box27686_19_gram346_run32_eq (box27686_19_gram346_run64_eq))

def box27686_19_gram346 : Tree 12 := .close 88 0x8761764164316490619086b963b996b8b39898b661a587a3817391439043607276326432713287a196716471a37143719741973170314031a62186217621732163219840914021303210617575a382a3a2738273817321738073914384327132703287a175a182a18471a37153714371a2714271423170314031762173212130321043a7a2738273817321736152713287a1a471a37143717321213071203210527321737653703275a1537132717031
private theorem box27686_19_gram346_checked : box27686_19_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram338_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram346_run (by decide +kernel)

def box27686_19_gram338 : Tree 12 := .split 10 0x6372713275a12130321087a32173a37121303210 1 7 (-48485705021444) box27686_19_gram339 box27686_19_gram346
private theorem box27686_19_gram338_checked : box27686_19_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram332_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram338_run box27686_19_gram338_left_eq box27686_19_gram338_right_eq box27686_19_gram339_checked box27686_19_gram346_checked

def box27686_19_gram332 : Tree 12 := .split 13 0x21732130321087a32173a3712130321021733210213032102173 1 10 (92719166090920) box27686_19_gram333 box27686_19_gram338
theorem box27686_19_gram332_checked : box27686_19_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram322_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram332_run box27686_19_gram332_left_eq box27686_19_gram332_right_eq box27686_19_gram333_checked box27686_19_gram338_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
