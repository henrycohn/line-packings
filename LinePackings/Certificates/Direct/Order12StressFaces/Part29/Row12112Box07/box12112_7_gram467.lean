module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_7_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram433_right.bind (run row12112Orientation.signs 16 0x3210213042103210213032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_7_gram467_run0 : Option (Grid 12) := box12112_7_gram467_run0Rows.map Grid.ofRows
private theorem box12112_7_gram467_run0_eq : (box12112_7_gram433_right.bind (run row12112Orientation.signs 16 0x3210213042103210213032102130321021303210213061203210425372302130)) = box12112_7_gram467_run0 := by decide +kernel

private theorem box12112_7_gram467_run : box12112_7_gram433_right.bind (run row12112Orientation.signs 16 0x3210213042103210213032102130321021303210213061203210425372302130) = box12112_7_gram467_run0 :=
  box12112_7_gram467_run0_eq

private def box12112_7_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram467_run0 0 0 3 6 (60510983868484) false).map Grid.toRows)
private def box12112_7_gram467_left : Option (Grid 12) := box12112_7_gram467_leftRows.map Grid.ofRows
private theorem box12112_7_gram467_left_eq : splitChild? row12112Orientation.signs box12112_7_gram467_run0 0 0 3 6 (60510983868484) false = box12112_7_gram467_left := by decide +kernel

private def box12112_7_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram467_run0 0 0 3 6 (60510983868484) true).map Grid.toRows)
private def box12112_7_gram467_right : Option (Grid 12) := box12112_7_gram467_rightRows.map Grid.ofRows
private theorem box12112_7_gram467_right_eq : splitChild? row12112Orientation.signs box12112_7_gram467_run0 0 0 3 6 (60510983868484) true = box12112_7_gram467_right := by decide +kernel

private def box12112_7_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram467_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032))).map Grid.toRows)
private def box12112_7_gram468_run0 : Option (Grid 12) := box12112_7_gram468_run0Rows.map Grid.ofRows
private theorem box12112_7_gram468_run0_eq : (box12112_7_gram467_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032)) = box12112_7_gram468_run0 := by decide +kernel

private theorem box12112_7_gram468_run : box12112_7_gram467_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032) = box12112_7_gram468_run0 :=
  box12112_7_gram468_run0_eq

private def box12112_7_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram468_run0 0 0 2 8 (-64341176766532) false).map Grid.toRows)
private def box12112_7_gram468_left : Option (Grid 12) := box12112_7_gram468_leftRows.map Grid.ofRows
private theorem box12112_7_gram468_left_eq : splitChild? row12112Orientation.signs box12112_7_gram468_run0 0 0 2 8 (-64341176766532) false = box12112_7_gram468_left := by decide +kernel

private def box12112_7_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram468_run0 0 0 2 8 (-64341176766532) true).map Grid.toRows)
private def box12112_7_gram468_right : Option (Grid 12) := box12112_7_gram468_rightRows.map Grid.ofRows
private theorem box12112_7_gram468_right_eq : splitChild? row12112Orientation.signs box12112_7_gram468_run0 0 0 2 8 (-64341176766532) true = box12112_7_gram468_right := by decide +kernel

private def box12112_7_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram468_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_7_gram469_run0 : Option (Grid 12) := box12112_7_gram469_run0Rows.map Grid.ofRows
private theorem box12112_7_gram469_run0_eq : (box12112_7_gram468_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_7_gram469_run0 := by decide +kernel

private theorem box12112_7_gram469_run : box12112_7_gram468_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_7_gram469_run0 :=
  box12112_7_gram469_run0_eq

private def box12112_7_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram469_run0 0 0 3 6 (36385210052191) false).map Grid.toRows)
private def box12112_7_gram469_left : Option (Grid 12) := box12112_7_gram469_leftRows.map Grid.ofRows
private theorem box12112_7_gram469_left_eq : splitChild? row12112Orientation.signs box12112_7_gram469_run0 0 0 3 6 (36385210052191) false = box12112_7_gram469_left := by decide +kernel

private def box12112_7_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram469_run0 0 0 3 6 (36385210052191) true).map Grid.toRows)
private def box12112_7_gram469_right : Option (Grid 12) := box12112_7_gram469_rightRows.map Grid.ofRows
private theorem box12112_7_gram469_right_eq : splitChild? row12112Orientation.signs box12112_7_gram469_run0 0 0 3 6 (36385210052191) true = box12112_7_gram469_right := by decide +kernel

private def box12112_7_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram469_left.bind (run row12112Orientation.signs 4 0xb263b16260326130))).map Grid.toRows)
private def box12112_7_gram470_run0 : Option (Grid 12) := box12112_7_gram470_run0Rows.map Grid.ofRows
private theorem box12112_7_gram470_run0_eq : (box12112_7_gram469_left.bind (run row12112Orientation.signs 4 0xb263b16260326130)) = box12112_7_gram470_run0 := by decide +kernel

private theorem box12112_7_gram470_run : box12112_7_gram469_left.bind (run row12112Orientation.signs 4 0xb263b16260326130) = box12112_7_gram470_run0 :=
  box12112_7_gram470_run0_eq

private def box12112_7_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram470_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram470_left : Option (Grid 12) := box12112_7_gram470_leftRows.map Grid.ofRows
private theorem box12112_7_gram470_left_eq : splitChild? row12112Orientation.signs box12112_7_gram470_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram470_left := by decide +kernel

private def box12112_7_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram470_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram470_right : Option (Grid 12) := box12112_7_gram470_rightRows.map Grid.ofRows
private theorem box12112_7_gram470_right_eq : splitChild? row12112Orientation.signs box12112_7_gram470_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram470_right := by decide +kernel

private def box12112_7_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram470_left.bind (run row12112Orientation.signs 3 0x768372838132))).map Grid.toRows)
private def box12112_7_gram471_run0 : Option (Grid 12) := box12112_7_gram471_run0Rows.map Grid.ofRows
private theorem box12112_7_gram471_run0_eq : (box12112_7_gram470_left.bind (run row12112Orientation.signs 3 0x768372838132)) = box12112_7_gram471_run0 := by decide +kernel

private theorem box12112_7_gram471_run : box12112_7_gram470_left.bind (run row12112Orientation.signs 3 0x768372838132) = box12112_7_gram471_run0 :=
  box12112_7_gram471_run0_eq

private def box12112_7_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram471_run0 0 0 3 6 (24322323144044) false).map Grid.toRows)
private def box12112_7_gram471_left : Option (Grid 12) := box12112_7_gram471_leftRows.map Grid.ofRows
private theorem box12112_7_gram471_left_eq : splitChild? row12112Orientation.signs box12112_7_gram471_run0 0 0 3 6 (24322323144044) false = box12112_7_gram471_left := by decide +kernel

private def box12112_7_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram471_run0 0 0 3 6 (24322323144044) true).map Grid.toRows)
private def box12112_7_gram471_right : Option (Grid 12) := box12112_7_gram471_rightRows.map Grid.ofRows
private theorem box12112_7_gram471_right_eq : splitChild? row12112Orientation.signs box12112_7_gram471_run0 0 0 3 6 (24322323144044) true = box12112_7_gram471_right := by decide +kernel

private def box12112_7_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram471_left.bind (run row12112Orientation.signs 32 0x7683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b263726380638690b37676838063869080639071869090637063936292719071768391837063936290628632763265326032))).map Grid.toRows)
private def box12112_7_gram472_run0 : Option (Grid 12) := box12112_7_gram472_run0Rows.map Grid.ofRows
private theorem box12112_7_gram472_run0_eq : (box12112_7_gram471_left.bind (run row12112Orientation.signs 32 0x7683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b263726380638690b37676838063869080639071869090637063936292719071768391837063936290628632763265326032)) = box12112_7_gram472_run0 := by decide +kernel

private def box12112_7_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram472_run0.bind (run row12112Orientation.signs 32 0x7683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683))).map Grid.toRows)
private def box12112_7_gram472_run32 : Option (Grid 12) := box12112_7_gram472_run32Rows.map Grid.ofRows
private theorem box12112_7_gram472_run32_eq : (box12112_7_gram472_run0.bind (run row12112Orientation.signs 32 0x7683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683)) = box12112_7_gram472_run32 := by decide +kernel

private def box12112_7_gram472_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram472_run32.bind (run row12112Orientation.signs 10 0x7683b26372638063b3727132907186907683b263))).map Grid.toRows)
private def box12112_7_gram472_run64 : Option (Grid 12) := box12112_7_gram472_run64Rows.map Grid.ofRows
private theorem box12112_7_gram472_run64_eq : (box12112_7_gram472_run32.bind (run row12112Orientation.signs 10 0x7683b26372638063b3727132907186907683b263)) = box12112_7_gram472_run64 := by decide +kernel

private theorem box12112_7_gram472_run : box12112_7_gram471_left.bind (run row12112Orientation.signs 74 0x7683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b263726380638690b37676838063869080639071869090637063936292719071768391837063936290628632763265326032) = box12112_7_gram472_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x7683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b263726380638690b37676838063869080639071869090637063936292719071768391837063936290628632763265326032 box12112_7_gram472_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x7683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683 box12112_7_gram472_run32_eq (box12112_7_gram472_run64_eq))

private def box12112_7_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram472_run64 0 0 2 8 (-99572289266461) false).map Grid.toRows)
private def box12112_7_gram472_left : Option (Grid 12) := box12112_7_gram472_leftRows.map Grid.ofRows
private theorem box12112_7_gram472_left_eq : splitChild? row12112Orientation.signs box12112_7_gram472_run64 0 0 2 8 (-99572289266461) false = box12112_7_gram472_left := by decide +kernel

private def box12112_7_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram472_run64 0 0 2 8 (-99572289266461) true).map Grid.toRows)
private def box12112_7_gram472_right : Option (Grid 12) := box12112_7_gram472_rightRows.map Grid.ofRows
private theorem box12112_7_gram472_right_eq : splitChild? row12112Orientation.signs box12112_7_gram472_run64 0 0 2 8 (-99572289266461) true = box12112_7_gram472_right := by decide +kernel

private def box12112_7_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram472_left.bind (run row12112Orientation.signs 32 0x918381639382618293628152869051ba9286b1a5b563869265829082b372b17292718690512053869286a194728391837183b26372639063806365825082b3729362863281329271907186908130))).map Grid.toRows)
private def box12112_7_gram473_run0 : Option (Grid 12) := box12112_7_gram473_run0Rows.map Grid.ofRows
private theorem box12112_7_gram473_run0_eq : (box12112_7_gram472_left.bind (run row12112Orientation.signs 32 0x918381639382618293628152869051ba9286b1a5b563869265829082b372b17292718690512053869286a194728391837183b26372639063806365825082b3729362863281329271907186908130)) = box12112_7_gram473_run0 := by decide +kernel

private def box12112_7_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram473_run0.bind (run row12112Orientation.signs 7 0x9183816393826182936281528690))).map Grid.toRows)
private def box12112_7_gram473_run32 : Option (Grid 12) := box12112_7_gram473_run32Rows.map Grid.ofRows
private theorem box12112_7_gram473_run32_eq : (box12112_7_gram473_run0.bind (run row12112Orientation.signs 7 0x9183816393826182936281528690)) = box12112_7_gram473_run32 := by decide +kernel

private theorem box12112_7_gram473_run : box12112_7_gram472_left.bind (run row12112Orientation.signs 39 0x918381639382618293628152869051ba9286b1a5b563869265829082b372b17292718690512053869286a194728391837183b26372639063806365825082b3729362863281329271907186908130) = box12112_7_gram473_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x918381639382618293628152869051ba9286b1a5b563869265829082b372b17292718690512053869286a194728391837183b26372639063806365825082b3729362863281329271907186908130 box12112_7_gram473_run0_eq (box12112_7_gram473_run32_eq)

def box12112_7_gram473 : Tree 12 := .close 39 0x918381639382618293628152869051ba9286b1a5b563869265829082b372b17292718690512053869286a194728391837183b26372639063806365825082b3729362863281329271907186908130
private theorem box12112_7_gram473_checked : box12112_7_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram472_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram473_run (by decide +kernel)

private def box12112_7_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram472_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b5636582538251828132))).map Grid.toRows)
private def box12112_7_gram474_run0 : Option (Grid 12) := box12112_7_gram474_run0Rows.map Grid.ofRows
private theorem box12112_7_gram474_run0_eq : (box12112_7_gram472_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b5636582538251828132)) = box12112_7_gram474_run0 := by decide +kernel

private theorem box12112_7_gram474_run : box12112_7_gram472_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b5636582538251828132) = box12112_7_gram474_run0 :=
  box12112_7_gram474_run0_eq

def box12112_7_gram474 : Tree 12 := .close 10 0x21b7b1a5a19472837183b5636582538251828132
private theorem box12112_7_gram474_checked : box12112_7_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram472_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram474_run (by decide +kernel)

def box12112_7_gram472 : Tree 12 := .split 74 0x7683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b263726380638690b37676838063869080639071869090637063936292719071768391837063936290628632763265326032 2 8 (-99572289266461) box12112_7_gram473 box12112_7_gram474
private theorem box12112_7_gram472_checked : box12112_7_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram471_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram472_run box12112_7_gram472_left_eq box12112_7_gram472_right_eq box12112_7_gram473_checked box12112_7_gram474_checked

private def box12112_7_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram471_right.bind (run row12112Orientation.signs 32 0x7683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063713290718690b3767683718372638063869081307683806386908063907186907063907176839183706393629062653261326032))).map Grid.toRows)
private def box12112_7_gram475_run0 : Option (Grid 12) := box12112_7_gram475_run0Rows.map Grid.ofRows
private theorem box12112_7_gram475_run0_eq : (box12112_7_gram471_right.bind (run row12112Orientation.signs 32 0x7683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063713290718690b3767683718372638063869081307683806386908063907186907063907176839183706393629062653261326032)) = box12112_7_gram475_run0 := by decide +kernel

private def box12112_7_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram475_run0.bind (run row12112Orientation.signs 32 0x7683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132))).map Grid.toRows)
private def box12112_7_gram475_run32 : Option (Grid 12) := box12112_7_gram475_run32Rows.map Grid.ofRows
private theorem box12112_7_gram475_run32_eq : (box12112_7_gram475_run0.bind (run row12112Orientation.signs 32 0x7683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132)) = box12112_7_gram475_run32 := by decide +kernel

private def box12112_7_gram475_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram475_run32.bind (run row12112Orientation.signs 14 0x7683b26372638063b3727132907186907683b26372638063b3727132))).map Grid.toRows)
private def box12112_7_gram475_run64 : Option (Grid 12) := box12112_7_gram475_run64Rows.map Grid.ofRows
private theorem box12112_7_gram475_run64_eq : (box12112_7_gram475_run32.bind (run row12112Orientation.signs 14 0x7683b26372638063b3727132907186907683b26372638063b3727132)) = box12112_7_gram475_run64 := by decide +kernel

private theorem box12112_7_gram475_run : box12112_7_gram471_right.bind (run row12112Orientation.signs 78 0x7683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063713290718690b3767683718372638063869081307683806386908063907186907063907176839183706393629062653261326032) = box12112_7_gram475_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x7683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063713290718690b3767683718372638063869081307683806386908063907186907063907176839183706393629062653261326032 box12112_7_gram475_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x7683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132 box12112_7_gram475_run32_eq (box12112_7_gram475_run64_eq))

private def box12112_7_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram475_run64 0 0 2 8 (-99572289266461) false).map Grid.toRows)
private def box12112_7_gram475_left : Option (Grid 12) := box12112_7_gram475_leftRows.map Grid.ofRows
private theorem box12112_7_gram475_left_eq : splitChild? row12112Orientation.signs box12112_7_gram475_run64 0 0 2 8 (-99572289266461) false = box12112_7_gram475_left := by decide +kernel

private def box12112_7_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram475_run64 0 0 2 8 (-99572289266461) true).map Grid.toRows)
private def box12112_7_gram475_right : Option (Grid 12) := box12112_7_gram475_rightRows.map Grid.ofRows
private theorem box12112_7_gram475_right_eq : splitChild? row12112Orientation.signs box12112_7_gram475_run64 0 0 2 8 (-99572289266461) true = box12112_7_gram475_right := by decide +kernel

private def box12112_7_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram475_left.bind (run row12112Orientation.signs 32 0x321021b7b1a5a1947183b563b26372638163a9826582b372a2b19271a251b321869051205386b1a576837183b563b26372638063658290825082b372b172927190718690813051205386a1947683728391837183b2637263806365825082b37286328132907186908130))).map Grid.toRows)
private def box12112_7_gram476_run0 : Option (Grid 12) := box12112_7_gram476_run0Rows.map Grid.ofRows
private theorem box12112_7_gram476_run0_eq : (box12112_7_gram475_left.bind (run row12112Orientation.signs 32 0x321021b7b1a5a1947183b563b26372638163a9826582b372a2b19271a251b321869051205386b1a576837183b563b26372638063658290825082b372b172927190718690813051205386a1947683728391837183b2637263806365825082b37286328132907186908130)) = box12112_7_gram476_run0 := by decide +kernel

private def box12112_7_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram476_run0.bind (run row12112Orientation.signs 21 0x321021b7b1a5a1947183b563b26372638163a9826582b372a2b19271a251b321869051205386b1a57683))).map Grid.toRows)
private def box12112_7_gram476_run32 : Option (Grid 12) := box12112_7_gram476_run32Rows.map Grid.ofRows
private theorem box12112_7_gram476_run32_eq : (box12112_7_gram476_run0.bind (run row12112Orientation.signs 21 0x321021b7b1a5a1947183b563b26372638163a9826582b372a2b19271a251b321869051205386b1a57683)) = box12112_7_gram476_run32 := by decide +kernel

private theorem box12112_7_gram476_run : box12112_7_gram475_left.bind (run row12112Orientation.signs 53 0x321021b7b1a5a1947183b563b26372638163a9826582b372a2b19271a251b321869051205386b1a576837183b563b26372638063658290825082b372b172927190718690813051205386a1947683728391837183b2637263806365825082b37286328132907186908130) = box12112_7_gram476_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x321021b7b1a5a1947183b563b26372638163a9826582b372a2b19271a251b321869051205386b1a576837183b563b26372638063658290825082b372b172927190718690813051205386a1947683728391837183b2637263806365825082b37286328132907186908130 box12112_7_gram476_run0_eq (box12112_7_gram476_run32_eq)

def box12112_7_gram476 : Tree 12 := .close 53 0x321021b7b1a5a1947183b563b26372638163a9826582b372a2b19271a251b321869051205386b1a576837183b563b26372638063658290825082b372b172927190718690813051205386a1947683728391837183b2637263806365825082b37286328132907186908130
private theorem box12112_7_gram476_checked : box12112_7_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram475_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram476_run (by decide +kernel)

private def box12112_7_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram475_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a1947183b563918251828132))).map Grid.toRows)
private def box12112_7_gram477_run0 : Option (Grid 12) := box12112_7_gram477_run0Rows.map Grid.ofRows
private theorem box12112_7_gram477_run0_eq : (box12112_7_gram475_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a1947183b563918251828132)) = box12112_7_gram477_run0 := by decide +kernel

private theorem box12112_7_gram477_run : box12112_7_gram475_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a1947183b563918251828132) = box12112_7_gram477_run0 :=
  box12112_7_gram477_run0_eq

def box12112_7_gram477 : Tree 12 := .close 8 0x21b7b1a5a1947183b563918251828132
private theorem box12112_7_gram477_checked : box12112_7_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram475_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram477_run (by decide +kernel)

def box12112_7_gram475 : Tree 12 := .split 78 0x7683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b26372638063713290718690b3767683718372638063869081307683806386908063907186907063907176839183706393629062653261326032 2 8 (-99572289266461) box12112_7_gram476 box12112_7_gram477
private theorem box12112_7_gram475_checked : box12112_7_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram471_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram475_run box12112_7_gram475_left_eq box12112_7_gram475_right_eq box12112_7_gram476_checked box12112_7_gram477_checked

def box12112_7_gram471 : Tree 12 := .split 3 0x768372838132 3 6 (24322323144044) box12112_7_gram472 box12112_7_gram475
private theorem box12112_7_gram471_checked : box12112_7_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram470_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram471_run box12112_7_gram471_left_eq box12112_7_gram471_right_eq box12112_7_gram472_checked box12112_7_gram475_checked

private def box12112_7_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram470_right.bind (run row12112Orientation.signs 32 0x84318421432184604310421042a540814031a2b8a8b5b873b563b26343b2b832b3875386b873b863b2636532b3875386b873b863b387b873b8638063b37286324285728386528132))).map Grid.toRows)
private def box12112_7_gram478_run0 : Option (Grid 12) := box12112_7_gram478_run0Rows.map Grid.ofRows
private theorem box12112_7_gram478_run0_eq : (box12112_7_gram470_right.bind (run row12112Orientation.signs 32 0x84318421432184604310421042a540814031a2b8a8b5b873b563b26343b2b832b3875386b873b863b2636532b3875386b873b863b387b873b8638063b37286324285728386528132)) = box12112_7_gram478_run0 := by decide +kernel

private def box12112_7_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram478_run0.bind (run row12112Orientation.signs 4 0x8431842143218460))).map Grid.toRows)
private def box12112_7_gram478_run32 : Option (Grid 12) := box12112_7_gram478_run32Rows.map Grid.ofRows
private theorem box12112_7_gram478_run32_eq : (box12112_7_gram478_run0.bind (run row12112Orientation.signs 4 0x8431842143218460)) = box12112_7_gram478_run32 := by decide +kernel

private theorem box12112_7_gram478_run : box12112_7_gram470_right.bind (run row12112Orientation.signs 36 0x84318421432184604310421042a540814031a2b8a8b5b873b563b26343b2b832b3875386b873b863b2636532b3875386b873b863b387b873b8638063b37286324285728386528132) = box12112_7_gram478_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x84318421432184604310421042a540814031a2b8a8b5b873b563b26343b2b832b3875386b873b863b2636532b3875386b873b863b387b873b8638063b37286324285728386528132 box12112_7_gram478_run0_eq (box12112_7_gram478_run32_eq)

def box12112_7_gram478 : Tree 12 := .close 36 0x84318421432184604310421042a540814031a2b8a8b5b873b563b26343b2b832b3875386b873b863b2636532b3875386b873b863b387b873b8638063b37286324285728386528132
private theorem box12112_7_gram478_checked : box12112_7_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram470_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram478_run (by decide +kernel)

def box12112_7_gram470 : Tree 12 := .split 4 0xb263b16260326130 2 8 (-87828585099818) box12112_7_gram471 box12112_7_gram478
private theorem box12112_7_gram470_checked : box12112_7_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram469_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram470_run box12112_7_gram470_left_eq box12112_7_gram470_right_eq box12112_7_gram471_checked box12112_7_gram478_checked

private def box12112_7_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram469_right.bind (run row12112Orientation.signs 7 0xb16076839163b063936265326130))).map Grid.toRows)
private def box12112_7_gram479_run0 : Option (Grid 12) := box12112_7_gram479_run0Rows.map Grid.ofRows
private theorem box12112_7_gram479_run0_eq : (box12112_7_gram469_right.bind (run row12112Orientation.signs 7 0xb16076839163b063936265326130)) = box12112_7_gram479_run0 := by decide +kernel

private theorem box12112_7_gram479_run : box12112_7_gram469_right.bind (run row12112Orientation.signs 7 0xb16076839163b063936265326130) = box12112_7_gram479_run0 :=
  box12112_7_gram479_run0_eq

private def box12112_7_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram479_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram479_left : Option (Grid 12) := box12112_7_gram479_leftRows.map Grid.ofRows
private theorem box12112_7_gram479_left_eq : splitChild? row12112Orientation.signs box12112_7_gram479_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram479_left := by decide +kernel

private def box12112_7_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram479_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram479_right : Option (Grid 12) := box12112_7_gram479_rightRows.map Grid.ofRows
private theorem box12112_7_gram479_right_eq : splitChild? row12112Orientation.signs box12112_7_gram479_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram479_right := by decide +kernel

private def box12112_7_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram479_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_7_gram480_run0 : Option (Grid 12) := box12112_7_gram480_run0Rows.map Grid.ofRows
private theorem box12112_7_gram480_run0_eq : (box12112_7_gram479_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_7_gram480_run0 := by decide +kernel

private theorem box12112_7_gram480_run : box12112_7_gram479_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_7_gram480_run0 :=
  box12112_7_gram480_run0_eq

private def box12112_7_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram480_run0 0 0 3 6 (48448096960337) false).map Grid.toRows)
private def box12112_7_gram480_left : Option (Grid 12) := box12112_7_gram480_leftRows.map Grid.ofRows
private theorem box12112_7_gram480_left_eq : splitChild? row12112Orientation.signs box12112_7_gram480_run0 0 0 3 6 (48448096960337) false = box12112_7_gram480_left := by decide +kernel

private def box12112_7_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram480_run0 0 0 3 6 (48448096960337) true).map Grid.toRows)
private def box12112_7_gram480_right : Option (Grid 12) := box12112_7_gram480_rightRows.map Grid.ofRows
private theorem box12112_7_gram480_right_eq : splitChild? row12112Orientation.signs box12112_7_gram480_run0 0 0 3 6 (48448096960337) true = box12112_7_gram480_right := by decide +kernel

private def box12112_7_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram480_left.bind (run row12112Orientation.signs 15 0x8063b2638690b37676838063869090717063768391629062653261326032))).map Grid.toRows)
private def box12112_7_gram481_run0 : Option (Grid 12) := box12112_7_gram481_run0Rows.map Grid.ofRows
private theorem box12112_7_gram481_run0_eq : (box12112_7_gram480_left.bind (run row12112Orientation.signs 15 0x8063b2638690b37676838063869090717063768391629062653261326032)) = box12112_7_gram481_run0 := by decide +kernel

private theorem box12112_7_gram481_run : box12112_7_gram480_left.bind (run row12112Orientation.signs 15 0x8063b2638690b37676838063869090717063768391629062653261326032) = box12112_7_gram481_run0 :=
  box12112_7_gram481_run0_eq

private def box12112_7_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram481_run0 0 0 2 8 (-99572289266461) false).map Grid.toRows)
private def box12112_7_gram481_left : Option (Grid 12) := box12112_7_gram481_leftRows.map Grid.ofRows
private theorem box12112_7_gram481_left_eq : splitChild? row12112Orientation.signs box12112_7_gram481_run0 0 0 2 8 (-99572289266461) false = box12112_7_gram481_left := by decide +kernel

private def box12112_7_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram481_run0 0 0 2 8 (-99572289266461) true).map Grid.toRows)
private def box12112_7_gram481_right : Option (Grid 12) := box12112_7_gram481_rightRows.map Grid.ofRows
private theorem box12112_7_gram481_right_eq : splitChild? row12112Orientation.signs box12112_7_gram481_run0 0 0 2 8 (-99572289266461) true = box12112_7_gram481_right := by decide +kernel

private def box12112_7_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram481_left.bind (run row12112Orientation.signs 17 0x61946432432142104296403164804391403193624391927172839183936281328130))).map Grid.toRows)
private def box12112_7_gram482_run0 : Option (Grid 12) := box12112_7_gram482_run0Rows.map Grid.ofRows
private theorem box12112_7_gram482_run0_eq : (box12112_7_gram481_left.bind (run row12112Orientation.signs 17 0x61946432432142104296403164804391403193624391927172839183936281328130)) = box12112_7_gram482_run0 := by decide +kernel

private theorem box12112_7_gram482_run : box12112_7_gram481_left.bind (run row12112Orientation.signs 17 0x61946432432142104296403164804391403193624391927172839183936281328130) = box12112_7_gram482_run0 :=
  box12112_7_gram482_run0_eq

def box12112_7_gram482 : Tree 12 := .close 17 0x61946432432142104296403164804391403193624391927172839183936281328130
private theorem box12112_7_gram482_checked : box12112_7_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram481_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram482_run (by decide +kernel)

private def box12112_7_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram481_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281327280))).map Grid.toRows)
private def box12112_7_gram483_run0 : Option (Grid 12) := box12112_7_gram483_run0Rows.map Grid.ofRows
private theorem box12112_7_gram483_run0_eq : (box12112_7_gram481_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281327280)) = box12112_7_gram483_run0 := by decide +kernel

private theorem box12112_7_gram483_run : box12112_7_gram481_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281327280) = box12112_7_gram483_run0 :=
  box12112_7_gram483_run0_eq

def box12112_7_gram483 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281327280
private theorem box12112_7_gram483_checked : box12112_7_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram483_run (by decide +kernel)

def box12112_7_gram481 : Tree 12 := .split 15 0x8063b2638690b37676838063869090717063768391629062653261326032 2 8 (-99572289266461) box12112_7_gram482 box12112_7_gram483
private theorem box12112_7_gram481_checked : box12112_7_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram481_run box12112_7_gram481_left_eq box12112_7_gram481_right_eq box12112_7_gram482_checked box12112_7_gram483_checked

private def box12112_7_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram480_right.bind (run row12112Orientation.signs 15 0x619464304321429664804031869043919071706393629162906261326032))).map Grid.toRows)
private def box12112_7_gram484_run0 : Option (Grid 12) := box12112_7_gram484_run0Rows.map Grid.ofRows
private theorem box12112_7_gram484_run0_eq : (box12112_7_gram480_right.bind (run row12112Orientation.signs 15 0x619464304321429664804031869043919071706393629162906261326032)) = box12112_7_gram484_run0 := by decide +kernel

private theorem box12112_7_gram484_run : box12112_7_gram480_right.bind (run row12112Orientation.signs 15 0x619464304321429664804031869043919071706393629162906261326032) = box12112_7_gram484_run0 :=
  box12112_7_gram484_run0_eq

def box12112_7_gram484 : Tree 12 := .close 15 0x619464304321429664804031869043919071706393629162906261326032
private theorem box12112_7_gram484_checked : box12112_7_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram480_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram484_run (by decide +kernel)

def box12112_7_gram480 : Tree 12 := .split 2 0x92717283 3 6 (48448096960337) box12112_7_gram481 box12112_7_gram484
private theorem box12112_7_gram480_checked : box12112_7_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram479_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram480_run box12112_7_gram480_left_eq box12112_7_gram480_right_eq box12112_7_gram481_checked box12112_7_gram484_checked

private def box12112_7_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram479_right.bind (run row12112Orientation.signs 27 0xb273b263b321b387b1a5a194b873b863b563b2636382b372b1729162863265326132927172837183b263726353826182518286528132))).map Grid.toRows)
private def box12112_7_gram485_run0 : Option (Grid 12) := box12112_7_gram485_run0Rows.map Grid.ofRows
private theorem box12112_7_gram485_run0_eq : (box12112_7_gram479_right.bind (run row12112Orientation.signs 27 0xb273b263b321b387b1a5a194b873b863b563b2636382b372b1729162863265326132927172837183b263726353826182518286528132)) = box12112_7_gram485_run0 := by decide +kernel

private theorem box12112_7_gram485_run : box12112_7_gram479_right.bind (run row12112Orientation.signs 27 0xb273b263b321b387b1a5a194b873b863b563b2636382b372b1729162863265326132927172837183b263726353826182518286528132) = box12112_7_gram485_run0 :=
  box12112_7_gram485_run0_eq

def box12112_7_gram485 : Tree 12 := .close 27 0xb273b263b321b387b1a5a194b873b863b563b2636382b372b1729162863265326132927172837183b263726353826182518286528132
private theorem box12112_7_gram485_checked : box12112_7_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram479_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram485_run (by decide +kernel)

def box12112_7_gram479 : Tree 12 := .split 7 0xb16076839163b063936265326130 2 8 (-87828585099818) box12112_7_gram480 box12112_7_gram485
private theorem box12112_7_gram479_checked : box12112_7_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram469_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram479_run box12112_7_gram479_left_eq box12112_7_gram479_right_eq box12112_7_gram480_checked box12112_7_gram485_checked

def box12112_7_gram469 : Tree 12 := .split 2 0x92717283 3 6 (36385210052191) box12112_7_gram470 box12112_7_gram479
private theorem box12112_7_gram469_checked : box12112_7_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram468_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram469_run box12112_7_gram469_left_eq box12112_7_gram469_right_eq box12112_7_gram470_checked box12112_7_gram479_checked

private def box12112_7_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram468_right.bind (run row12112Orientation.signs 16 0x7154748354827481438175218421518642857283718361838163618286528132))).map Grid.toRows)
private def box12112_7_gram486_run0 : Option (Grid 12) := box12112_7_gram486_run0Rows.map Grid.ofRows
private theorem box12112_7_gram486_run0_eq : (box12112_7_gram468_right.bind (run row12112Orientation.signs 16 0x7154748354827481438175218421518642857283718361838163618286528132)) = box12112_7_gram486_run0 := by decide +kernel

private theorem box12112_7_gram486_run : box12112_7_gram468_right.bind (run row12112Orientation.signs 16 0x7154748354827481438175218421518642857283718361838163618286528132) = box12112_7_gram486_run0 :=
  box12112_7_gram486_run0_eq

def box12112_7_gram486 : Tree 12 := .close 16 0x7154748354827481438175218421518642857283718361838163618286528132
private theorem box12112_7_gram486_checked : box12112_7_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram468_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram486_run (by decide +kernel)

def box12112_7_gram468 : Tree 12 := .split 6 0x513251205063865265326032 2 8 (-64341176766532) box12112_7_gram469 box12112_7_gram486
private theorem box12112_7_gram468_checked : box12112_7_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram467_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram468_run box12112_7_gram468_left_eq box12112_7_gram468_right_eq box12112_7_gram469_checked box12112_7_gram486_checked

private def box12112_7_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram467_right.bind (run row12112Orientation.signs 10 0x9162917090218673906292717263706361326032))).map Grid.toRows)
private def box12112_7_gram487_run0 : Option (Grid 12) := box12112_7_gram487_run0Rows.map Grid.ofRows
private theorem box12112_7_gram487_run0_eq : (box12112_7_gram467_right.bind (run row12112Orientation.signs 10 0x9162917090218673906292717263706361326032)) = box12112_7_gram487_run0 := by decide +kernel

private theorem box12112_7_gram487_run : box12112_7_gram467_right.bind (run row12112Orientation.signs 10 0x9162917090218673906292717263706361326032) = box12112_7_gram487_run0 :=
  box12112_7_gram487_run0_eq

private def box12112_7_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram487_run0 0 0 2 8 (-64341176766532) false).map Grid.toRows)
private def box12112_7_gram487_left : Option (Grid 12) := box12112_7_gram487_leftRows.map Grid.ofRows
private theorem box12112_7_gram487_left_eq : splitChild? row12112Orientation.signs box12112_7_gram487_run0 0 0 2 8 (-64341176766532) false = box12112_7_gram487_left := by decide +kernel

private def box12112_7_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram487_run0 0 0 2 8 (-64341176766532) true).map Grid.toRows)
private def box12112_7_gram487_right : Option (Grid 12) := box12112_7_gram487_rightRows.map Grid.ofRows
private theorem box12112_7_gram487_right_eq : splitChild? row12112Orientation.signs box12112_7_gram487_run0 0 0 2 8 (-64341176766532) true = box12112_7_gram487_right := by decide +kernel

private def box12112_7_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram487_left.bind (run row12112Orientation.signs 4 0x4210403143919362))).map Grid.toRows)
private def box12112_7_gram488_run0 : Option (Grid 12) := box12112_7_gram488_run0Rows.map Grid.ofRows
private theorem box12112_7_gram488_run0_eq : (box12112_7_gram487_left.bind (run row12112Orientation.signs 4 0x4210403143919362)) = box12112_7_gram488_run0 := by decide +kernel

private theorem box12112_7_gram488_run : box12112_7_gram487_left.bind (run row12112Orientation.signs 4 0x4210403143919362) = box12112_7_gram488_run0 :=
  box12112_7_gram488_run0_eq

private def box12112_7_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram488_run0 0 0 3 6 (84636757684777) false).map Grid.toRows)
private def box12112_7_gram488_left : Option (Grid 12) := box12112_7_gram488_leftRows.map Grid.ofRows
private theorem box12112_7_gram488_left_eq : splitChild? row12112Orientation.signs box12112_7_gram488_run0 0 0 3 6 (84636757684777) false = box12112_7_gram488_left := by decide +kernel

private def box12112_7_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram488_run0 0 0 3 6 (84636757684777) true).map Grid.toRows)
private def box12112_7_gram488_right : Option (Grid 12) := box12112_7_gram488_rightRows.map Grid.ofRows
private theorem box12112_7_gram488_right_eq : splitChild? row12112Orientation.signs box12112_7_gram488_run0 0 0 3 6 (84636757684777) true = box12112_7_gram488_right := by decide +kernel

private def box12112_7_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram488_left.bind (run row12112Orientation.signs 32 0x71b2b142b432b26142614321643042304296409661944031432164304230403143214210b1724391403172639362b132439192719071b120b1a4a1947683b2637263b06370639162906261326032))).map Grid.toRows)
private def box12112_7_gram489_run0 : Option (Grid 12) := box12112_7_gram489_run0Rows.map Grid.ofRows
private theorem box12112_7_gram489_run0_eq : (box12112_7_gram488_left.bind (run row12112Orientation.signs 32 0x71b2b142b432b26142614321643042304296409661944031432164304230403143214210b1724391403172639362b132439192719071b120b1a4a1947683b2637263b06370639162906261326032)) = box12112_7_gram489_run0 := by decide +kernel

private def box12112_7_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram489_run0.bind (run row12112Orientation.signs 7 0x71b2b142b432b261426143216430))).map Grid.toRows)
private def box12112_7_gram489_run32 : Option (Grid 12) := box12112_7_gram489_run32Rows.map Grid.ofRows
private theorem box12112_7_gram489_run32_eq : (box12112_7_gram489_run0.bind (run row12112Orientation.signs 7 0x71b2b142b432b261426143216430)) = box12112_7_gram489_run32 := by decide +kernel

private theorem box12112_7_gram489_run : box12112_7_gram488_left.bind (run row12112Orientation.signs 39 0x71b2b142b432b26142614321643042304296409661944031432164304230403143214210b1724391403172639362b132439192719071b120b1a4a1947683b2637263b06370639162906261326032) = box12112_7_gram489_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x71b2b142b432b26142614321643042304296409661944031432164304230403143214210b1724391403172639362b132439192719071b120b1a4a1947683b2637263b06370639162906261326032 box12112_7_gram489_run0_eq (box12112_7_gram489_run32_eq)

def box12112_7_gram489 : Tree 12 := .close 39 0x71b2b142b432b26142614321643042304296409661944031432164304230403143214210b1724391403172639362b132439192719071b120b1a4a1947683b2637263b06370639162906261326032
private theorem box12112_7_gram489_checked : box12112_7_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram488_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram489_run (by decide +kernel)

private def box12112_7_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram488_right.bind (run row12112Orientation.signs 32 0xb172b142b432b26142616421432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032))).map Grid.toRows)
private def box12112_7_gram490_run0 : Option (Grid 12) := box12112_7_gram490_run0Rows.map Grid.ofRows
private theorem box12112_7_gram490_run0_eq : (box12112_7_gram488_right.bind (run row12112Orientation.signs 32 0xb172b142b432b26142616421432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032)) = box12112_7_gram490_run0 := by decide +kernel

private def box12112_7_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram490_run0.bind (run row12112Orientation.signs 4 0xb172b142b432b261))).map Grid.toRows)
private def box12112_7_gram490_run32 : Option (Grid 12) := box12112_7_gram490_run32Rows.map Grid.ofRows
private theorem box12112_7_gram490_run32_eq : (box12112_7_gram490_run0.bind (run row12112Orientation.signs 4 0xb172b142b432b261)) = box12112_7_gram490_run32 := by decide +kernel

private theorem box12112_7_gram490_run : box12112_7_gram488_right.bind (run row12112Orientation.signs 36 0xb172b142b432b26142616421432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032) = box12112_7_gram490_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb172b142b432b26142616421432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032 box12112_7_gram490_run0_eq (box12112_7_gram490_run32_eq)

def box12112_7_gram490 : Tree 12 := .close 36 0xb172b142b432b26142616421432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032
private theorem box12112_7_gram490_checked : box12112_7_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram490_run (by decide +kernel)

def box12112_7_gram488 : Tree 12 := .split 4 0x4210403143919362 3 6 (84636757684777) box12112_7_gram489 box12112_7_gram490
private theorem box12112_7_gram488_checked : box12112_7_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram487_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram488_run box12112_7_gram488_left_eq box12112_7_gram488_right_eq box12112_7_gram489_checked box12112_7_gram490_checked

private def box12112_7_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram487_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_7_gram491_run0 : Option (Grid 12) := box12112_7_gram491_run0Rows.map Grid.ofRows
private theorem box12112_7_gram491_run0_eq : (box12112_7_gram487_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_7_gram491_run0 := by decide +kernel

private theorem box12112_7_gram491_run : box12112_7_gram487_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_7_gram491_run0 :=
  box12112_7_gram491_run0_eq

def box12112_7_gram491 : Tree 12 := .close 3 0x816286328132
private theorem box12112_7_gram491_checked : box12112_7_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram487_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram491_run (by decide +kernel)

def box12112_7_gram487 : Tree 12 := .split 10 0x9162917090218673906292717263706361326032 2 8 (-64341176766532) box12112_7_gram488 box12112_7_gram491
private theorem box12112_7_gram487_checked : box12112_7_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram467_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram487_run box12112_7_gram487_left_eq box12112_7_gram487_right_eq box12112_7_gram488_checked box12112_7_gram491_checked

def box12112_7_gram467 : Tree 12 := .split 16 0x3210213042103210213032102130321021303210213061203210425372302130 3 6 (60510983868484) box12112_7_gram468 box12112_7_gram487
theorem box12112_7_gram467_checked : box12112_7_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram433_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram467_run box12112_7_gram467_left_eq box12112_7_gram467_right_eq box12112_7_gram468_checked box12112_7_gram487_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
