module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35120 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35120_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35120Pattern row35120Cuts (197226789392319, 197656654458315)))).map Grid.toRows)
private def box35120_7_start : Option (Grid 11) := box35120_7_startRows.map Grid.ofRows
private theorem box35120_7_start_eq : (some (angleStart row35120Pattern row35120Cuts (197226789392319, 197656654458315))) = box35120_7_start := by decide +kernel

private def box35120_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_start.bind (run row35120Orientation.signs 8 0x928382533250528121303210738563857185618595839183845143518031503121303210))).map Grid.toRows)
private def box35120_7_gram0_run0 : Option (Grid 11) := box35120_7_gram0_run0Rows.map Grid.ofRows
private theorem box35120_7_gram0_run0_eq : (box35120_7_start.bind (run row35120Orientation.signs 8 0x928382533250528121303210738563857185618595839183845143518031503121303210)) = box35120_7_gram0_run0 := by decide +kernel

private def box35120_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram0_run0.bind (run row35120Orientation.signs 8 0x9283825332505281213032107385638571856185))).map Grid.toRows)
private def box35120_7_gram0_run8 : Option (Grid 11) := box35120_7_gram0_run8Rows.map Grid.ofRows
private theorem box35120_7_gram0_run8_eq : (box35120_7_gram0_run0.bind (run row35120Orientation.signs 8 0x9283825332505281213032107385638571856185)) = box35120_7_gram0_run8 := by decide +kernel

private def box35120_7_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram0_run8.bind (run row35120Orientation.signs 2 0x92838253))).map Grid.toRows)
private def box35120_7_gram0_run16 : Option (Grid 11) := box35120_7_gram0_run16Rows.map Grid.ofRows
private theorem box35120_7_gram0_run16_eq : (box35120_7_gram0_run8.bind (run row35120Orientation.signs 2 0x92838253)) = box35120_7_gram0_run16 := by decide +kernel

private theorem box35120_7_gram0_run : box35120_7_start.bind (run row35120Orientation.signs 18 0x928382533250528121303210738563857185618595839183845143518031503121303210) = box35120_7_gram0_run16 :=
  run_from_eq row35120Orientation.signs 8 10 0x928382533250528121303210738563857185618595839183845143518031503121303210 box35120_7_gram0_run0_eq (run_from_eq row35120Orientation.signs 8 2 0x9283825332505281213032107385638571856185 box35120_7_gram0_run8_eq (box35120_7_gram0_run16_eq))

private def box35120_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram0_run16 0 0 0 7 (96285739566504) false).map Grid.toRows)
private def box35120_7_gram0_left : Option (Grid 11) := box35120_7_gram0_leftRows.map Grid.ofRows
private theorem box35120_7_gram0_left_eq : splitChild? row35120Orientation.signs box35120_7_gram0_run16 0 0 0 7 (96285739566504) false = box35120_7_gram0_left := by decide +kernel

private def box35120_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram0_run16 0 0 0 7 (96285739566504) true).map Grid.toRows)
private def box35120_7_gram0_right : Option (Grid 11) := box35120_7_gram0_rightRows.map Grid.ofRows
private theorem box35120_7_gram0_right_eq : splitChild? row35120Orientation.signs box35120_7_gram0_run16 0 0 0 7 (96285739566504) true = box35120_7_gram0_right := by decide +kernel

private def box35120_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram0_left.bind (run row35120Orientation.signs 8 0x637252812180825332505097a19476537581738152817190218094706320))).map Grid.toRows)
private def box35120_7_gram1_run0 : Option (Grid 11) := box35120_7_gram1_run0Rows.map Grid.ofRows
private theorem box35120_7_gram1_run0_eq : (box35120_7_gram0_left.bind (run row35120Orientation.signs 8 0x637252812180825332505097a19476537581738152817190218094706320)) = box35120_7_gram1_run0 := by decide +kernel

private def box35120_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram1_run0.bind (run row35120Orientation.signs 7 0x637252812180825332505097a194))).map Grid.toRows)
private def box35120_7_gram1_run8 : Option (Grid 11) := box35120_7_gram1_run8Rows.map Grid.ofRows
private theorem box35120_7_gram1_run8_eq : (box35120_7_gram1_run0.bind (run row35120Orientation.signs 7 0x637252812180825332505097a194)) = box35120_7_gram1_run8 := by decide +kernel

private theorem box35120_7_gram1_run : box35120_7_gram0_left.bind (run row35120Orientation.signs 15 0x637252812180825332505097a19476537581738152817190218094706320) = box35120_7_gram1_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x637252812180825332505097a19476537581738152817190218094706320 box35120_7_gram1_run0_eq (box35120_7_gram1_run8_eq)

private def box35120_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram1_run8 0 0 3 7 (87163261563198) false).map Grid.toRows)
private def box35120_7_gram1_left : Option (Grid 11) := box35120_7_gram1_leftRows.map Grid.ofRows
private theorem box35120_7_gram1_left_eq : splitChild? row35120Orientation.signs box35120_7_gram1_run8 0 0 3 7 (87163261563198) false = box35120_7_gram1_left := by decide +kernel

private def box35120_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram1_run8 0 0 3 7 (87163261563198) true).map Grid.toRows)
private def box35120_7_gram1_right : Option (Grid 11) := box35120_7_gram1_rightRows.map Grid.ofRows
private theorem box35120_7_gram1_right_eq : splitChild? row35120Orientation.signs box35120_7_gram1_run8 0 0 3 7 (87163261563198) true = box35120_7_gram1_right := by decide +kernel

private def box35120_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram1_left.bind (run row35120Orientation.signs 8 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097a194527376537581947063703250713060979573907350737653705375817130))).map Grid.toRows)
private def box35120_7_gram2_run0 : Option (Grid 11) := box35120_7_gram2_run0Rows.map Grid.ofRows
private theorem box35120_7_gram2_run0_eq : (box35120_7_gram1_left.bind (run row35120Orientation.signs 8 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097a194527376537581947063703250713060979573907350737653705375817130)) = box35120_7_gram2_run0 := by decide +kernel

private def box35120_7_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram2_run0.bind (run row35120Orientation.signs 8 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097a1945273765375819470637032507130))).map Grid.toRows)
private def box35120_7_gram2_run8 : Option (Grid 11) := box35120_7_gram2_run8Rows.map Grid.ofRows
private theorem box35120_7_gram2_run8_eq : (box35120_7_gram2_run0.bind (run row35120Orientation.signs 8 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097a1945273765375819470637032507130)) = box35120_7_gram2_run8 := by decide +kernel

private def box35120_7_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram2_run8.bind (run row35120Orientation.signs 8 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097))).map Grid.toRows)
private def box35120_7_gram2_run16 : Option (Grid 11) := box35120_7_gram2_run16Rows.map Grid.ofRows
private theorem box35120_7_gram2_run16_eq : (box35120_7_gram2_run8.bind (run row35120Orientation.signs 8 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097)) = box35120_7_gram2_run16 := by decide +kernel

private def box35120_7_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram2_run16.bind (run row35120Orientation.signs 7 0x90a4a062a29121303297609792a6))).map Grid.toRows)
private def box35120_7_gram2_run24 : Option (Grid 11) := box35120_7_gram2_run24Rows.map Grid.ofRows
private theorem box35120_7_gram2_run24_eq : (box35120_7_gram2_run16.bind (run row35120Orientation.signs 7 0x90a4a062a29121303297609792a6)) = box35120_7_gram2_run24 := by decide +kernel

private theorem box35120_7_gram2_run : box35120_7_gram1_left.bind (run row35120Orientation.signs 31 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097a194527376537581947063703250713060979573907350737653705375817130) = box35120_7_gram2_run24 :=
  run_from_eq row35120Orientation.signs 8 23 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097a194527376537581947063703250713060979573907350737653705375817130 box35120_7_gram2_run0_eq (run_from_eq row35120Orientation.signs 8 15 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097a1945273765375819470637032507130 box35120_7_gram2_run8_eq (run_from_eq row35120Orientation.signs 8 7 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097 box35120_7_gram2_run16_eq (box35120_7_gram2_run24_eq)))

def box35120_7_gram2 : Tree 11 := .close 31 0x90a4a062a29121303297609792a6a2539670a59676539253967063706097a194527376537581947063703250713060979573907350737653705375817130
private theorem box35120_7_gram2_checked : box35120_7_gram2.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box35120_7_gram2_run (by decide +kernel)

private def box35120_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram1_right.bind (run row35120Orientation.signs 8 0x918291328291827132502130329792a6a2749783507392537153a791758173814281827191807180967084703250213060979783908370838073507376537153637270323270))).map Grid.toRows)
private def box35120_7_gram3_run0 : Option (Grid 11) := box35120_7_gram3_run0Rows.map Grid.ofRows
private theorem box35120_7_gram3_run0_eq : (box35120_7_gram1_right.bind (run row35120Orientation.signs 8 0x918291328291827132502130329792a6a2749783507392537153a791758173814281827191807180967084703250213060979783908370838073507376537153637270323270)) = box35120_7_gram3_run0 := by decide +kernel

private def box35120_7_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram3_run0.bind (run row35120Orientation.signs 8 0x918291328291827132502130329792a6a2749783507392537153a7917581738142818271918071809670847032502130609797839083))).map Grid.toRows)
private def box35120_7_gram3_run8 : Option (Grid 11) := box35120_7_gram3_run8Rows.map Grid.ofRows
private theorem box35120_7_gram3_run8_eq : (box35120_7_gram3_run0.bind (run row35120Orientation.signs 8 0x918291328291827132502130329792a6a2749783507392537153a7917581738142818271918071809670847032502130609797839083)) = box35120_7_gram3_run8 := by decide +kernel

private def box35120_7_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram3_run8.bind (run row35120Orientation.signs 8 0x918291328291827132502130329792a6a2749783507392537153a79175817381428182719180))).map Grid.toRows)
private def box35120_7_gram3_run16 : Option (Grid 11) := box35120_7_gram3_run16Rows.map Grid.ofRows
private theorem box35120_7_gram3_run16_eq : (box35120_7_gram3_run8.bind (run row35120Orientation.signs 8 0x918291328291827132502130329792a6a2749783507392537153a79175817381428182719180)) = box35120_7_gram3_run16 := by decide +kernel

private def box35120_7_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram3_run16.bind (run row35120Orientation.signs 8 0x918291328291827132502130329792a6a27497835073))).map Grid.toRows)
private def box35120_7_gram3_run24 : Option (Grid 11) := box35120_7_gram3_run24Rows.map Grid.ofRows
private theorem box35120_7_gram3_run24_eq : (box35120_7_gram3_run16.bind (run row35120Orientation.signs 8 0x918291328291827132502130329792a6a27497835073)) = box35120_7_gram3_run24 := by decide +kernel

private def box35120_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram3_run24.bind (run row35120Orientation.signs 3 0x918291328291))).map Grid.toRows)
private def box35120_7_gram3_run32 : Option (Grid 11) := box35120_7_gram3_run32Rows.map Grid.ofRows
private theorem box35120_7_gram3_run32_eq : (box35120_7_gram3_run24.bind (run row35120Orientation.signs 3 0x918291328291)) = box35120_7_gram3_run32 := by decide +kernel

private theorem box35120_7_gram3_run : box35120_7_gram1_right.bind (run row35120Orientation.signs 35 0x918291328291827132502130329792a6a2749783507392537153a791758173814281827191807180967084703250213060979783908370838073507376537153637270323270) = box35120_7_gram3_run32 :=
  run_from_eq row35120Orientation.signs 8 27 0x918291328291827132502130329792a6a2749783507392537153a791758173814281827191807180967084703250213060979783908370838073507376537153637270323270 box35120_7_gram3_run0_eq (run_from_eq row35120Orientation.signs 8 19 0x918291328291827132502130329792a6a2749783507392537153a7917581738142818271918071809670847032502130609797839083 box35120_7_gram3_run8_eq (run_from_eq row35120Orientation.signs 8 11 0x918291328291827132502130329792a6a2749783507392537153a79175817381428182719180 box35120_7_gram3_run16_eq (run_from_eq row35120Orientation.signs 8 3 0x918291328291827132502130329792a6a27497835073 box35120_7_gram3_run24_eq (box35120_7_gram3_run32_eq))))

def box35120_7_gram3 : Tree 11 := .close 35 0x918291328291827132502130329792a6a2749783507392537153a791758173814281827191807180967084703250213060979783908370838073507376537153637270323270
private theorem box35120_7_gram3_checked : box35120_7_gram3.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box35120_7_gram3_run (by decide +kernel)

def box35120_7_gram1 : Tree 11 := .split 15 0x637252812180825332505097a19476537581738152817190218094706320 3 7 (87163261563198) box35120_7_gram2 box35120_7_gram3
private theorem box35120_7_gram1_checked : box35120_7_gram1.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box35120_7_gram1_run box35120_7_gram1_left_eq box35120_7_gram1_right_eq box35120_7_gram2_checked box35120_7_gram3_checked

private def box35120_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram0_right.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_7_gram4_run0 : Option (Grid 11) := box35120_7_gram4_run0Rows.map Grid.ofRows
private theorem box35120_7_gram4_run0_eq : (box35120_7_gram0_right.bind (run row35120Orientation.signs 1 0x6072)) = box35120_7_gram4_run0 := by decide +kernel

private theorem box35120_7_gram4_run : box35120_7_gram0_right.bind (run row35120Orientation.signs 1 0x6072) = box35120_7_gram4_run0 :=
  box35120_7_gram4_run0_eq

private def box35120_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram4_run0 0 0 3 7 (103514867159833) false).map Grid.toRows)
private def box35120_7_gram4_left : Option (Grid 11) := box35120_7_gram4_leftRows.map Grid.ofRows
private theorem box35120_7_gram4_left_eq : splitChild? row35120Orientation.signs box35120_7_gram4_run0 0 0 3 7 (103514867159833) false = box35120_7_gram4_left := by decide +kernel

private def box35120_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram4_run0 0 0 3 7 (103514867159833) true).map Grid.toRows)
private def box35120_7_gram4_right : Option (Grid 11) := box35120_7_gram4_rightRows.map Grid.ofRows
private theorem box35120_7_gram4_right_eq : splitChild? row35120Orientation.signs box35120_7_gram4_run0 0 0 3 7 (103514867159833) true = box35120_7_gram4_right := by decide +kernel

private def box35120_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram4_left.bind (run row35120Orientation.signs 2 0x76537583))).map Grid.toRows)
private def box35120_7_gram5_run0 : Option (Grid 11) := box35120_7_gram5_run0Rows.map Grid.ofRows
private theorem box35120_7_gram5_run0_eq : (box35120_7_gram4_left.bind (run row35120Orientation.signs 2 0x76537583)) = box35120_7_gram5_run0 := by decide +kernel

private theorem box35120_7_gram5_run : box35120_7_gram4_left.bind (run row35120Orientation.signs 2 0x76537583) = box35120_7_gram5_run0 :=
  box35120_7_gram5_run0_eq

private def box35120_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram5_run0 0 0 0 7 (146971197012409) false).map Grid.toRows)
private def box35120_7_gram5_left : Option (Grid 11) := box35120_7_gram5_leftRows.map Grid.ofRows
private theorem box35120_7_gram5_left_eq : splitChild? row35120Orientation.signs box35120_7_gram5_run0 0 0 0 7 (146971197012409) false = box35120_7_gram5_left := by decide +kernel

private def box35120_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram5_run0 0 0 0 7 (146971197012409) true).map Grid.toRows)
private def box35120_7_gram5_right : Option (Grid 11) := box35120_7_gram5_rightRows.map Grid.ofRows
private theorem box35120_7_gram5_right_eq : splitChild? row35120Orientation.signs box35120_7_gram5_run0 0 0 0 7 (146971197012409) true = box35120_7_gram5_right := by decide +kernel

private theorem box35120_7_gram6_run : box35120_7_gram5_left.bind (run row35120Orientation.signs 0 0x0) = box35120_7_gram5_left :=
  run_from_zero row35120Orientation.signs 0 box35120_7_gram5_left

private def box35120_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram5_left 0 0 3 7 (62948544345365) false).map Grid.toRows)
private def box35120_7_gram6_left : Option (Grid 11) := box35120_7_gram6_leftRows.map Grid.ofRows
private theorem box35120_7_gram6_left_eq : splitChild? row35120Orientation.signs box35120_7_gram5_left 0 0 3 7 (62948544345365) false = box35120_7_gram6_left := by decide +kernel

private def box35120_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram5_left 0 0 3 7 (62948544345365) true).map Grid.toRows)
private def box35120_7_gram6_right : Option (Grid 11) := box35120_7_gram6_rightRows.map Grid.ofRows
private theorem box35120_7_gram6_right_eq : splitChild? row35120Orientation.signs box35120_7_gram5_left 0 0 3 7 (62948544345365) true = box35120_7_gram6_right := by decide +kernel

private def box35120_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram6_left.bind (run row35120Orientation.signs 8 0xa265a5935263a3526397a596957352737653967063707620609775839083807376536372758132707130))).map Grid.toRows)
private def box35120_7_gram7_run0 : Option (Grid 11) := box35120_7_gram7_run0Rows.map Grid.ofRows
private theorem box35120_7_gram7_run0_eq : (box35120_7_gram6_left.bind (run row35120Orientation.signs 8 0xa265a5935263a3526397a596957352737653967063707620609775839083807376536372758132707130)) = box35120_7_gram7_run0 := by decide +kernel

private def box35120_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram7_run0.bind (run row35120Orientation.signs 8 0xa265a5935263a3526397a5969573527376539670637076206097))).map Grid.toRows)
private def box35120_7_gram7_run8 : Option (Grid 11) := box35120_7_gram7_run8Rows.map Grid.ofRows
private theorem box35120_7_gram7_run8_eq : (box35120_7_gram7_run0.bind (run row35120Orientation.signs 8 0xa265a5935263a3526397a5969573527376539670637076206097)) = box35120_7_gram7_run8 := by decide +kernel

private def box35120_7_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram7_run8.bind (run row35120Orientation.signs 5 0xa265a5935263a3526397))).map Grid.toRows)
private def box35120_7_gram7_run16 : Option (Grid 11) := box35120_7_gram7_run16Rows.map Grid.ofRows
private theorem box35120_7_gram7_run16_eq : (box35120_7_gram7_run8.bind (run row35120Orientation.signs 5 0xa265a5935263a3526397)) = box35120_7_gram7_run16 := by decide +kernel

private theorem box35120_7_gram7_run : box35120_7_gram6_left.bind (run row35120Orientation.signs 21 0xa265a5935263a3526397a596957352737653967063707620609775839083807376536372758132707130) = box35120_7_gram7_run16 :=
  run_from_eq row35120Orientation.signs 8 13 0xa265a5935263a3526397a596957352737653967063707620609775839083807376536372758132707130 box35120_7_gram7_run0_eq (run_from_eq row35120Orientation.signs 8 5 0xa265a5935263a3526397a5969573527376539670637076206097 box35120_7_gram7_run8_eq (box35120_7_gram7_run16_eq))

def box35120_7_gram7 : Tree 11 := .close 21 0xa265a5935263a3526397a596957352737653967063707620609775839083807376536372758132707130
private theorem box35120_7_gram7_checked : box35120_7_gram7.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box35120_7_gram7_run (by decide +kernel)

private def box35120_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram6_right.bind (run row35120Orientation.signs 8 0x7320329792a6a25396709270a59690739670762060979783765363723270))).map Grid.toRows)
private def box35120_7_gram8_run0 : Option (Grid 11) := box35120_7_gram8_run0Rows.map Grid.ofRows
private theorem box35120_7_gram8_run0_eq : (box35120_7_gram6_right.bind (run row35120Orientation.signs 8 0x7320329792a6a25396709270a59690739670762060979783765363723270)) = box35120_7_gram8_run0 := by decide +kernel

private def box35120_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram8_run0.bind (run row35120Orientation.signs 7 0x7320329792a6a25396709270a596))).map Grid.toRows)
private def box35120_7_gram8_run8 : Option (Grid 11) := box35120_7_gram8_run8Rows.map Grid.ofRows
private theorem box35120_7_gram8_run8_eq : (box35120_7_gram8_run0.bind (run row35120Orientation.signs 7 0x7320329792a6a25396709270a596)) = box35120_7_gram8_run8 := by decide +kernel

private theorem box35120_7_gram8_run : box35120_7_gram6_right.bind (run row35120Orientation.signs 15 0x7320329792a6a25396709270a59690739670762060979783765363723270) = box35120_7_gram8_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x7320329792a6a25396709270a59690739670762060979783765363723270 box35120_7_gram8_run0_eq (box35120_7_gram8_run8_eq)

def box35120_7_gram8 : Tree 11 := .close 15 0x7320329792a6a25396709270a59690739670762060979783765363723270
private theorem box35120_7_gram8_checked : box35120_7_gram8.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box35120_7_gram8_run (by decide +kernel)

def box35120_7_gram6 : Tree 11 := .split 0 0x0 3 7 (62948544345365) box35120_7_gram7 box35120_7_gram8
private theorem box35120_7_gram6_checked : box35120_7_gram6.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box35120_7_gram6_run box35120_7_gram6_left_eq box35120_7_gram6_right_eq box35120_7_gram7_checked box35120_7_gram8_checked

private def box35120_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram5_right.bind (run row35120Orientation.signs 8 0x972092a6a253a59632709650607273815281719021809670908395738073765363726072738171903270))).map Grid.toRows)
private def box35120_7_gram9_run0 : Option (Grid 11) := box35120_7_gram9_run0Rows.map Grid.ofRows
private theorem box35120_7_gram9_run0_eq : (box35120_7_gram5_right.bind (run row35120Orientation.signs 8 0x972092a6a253a59632709650607273815281719021809670908395738073765363726072738171903270)) = box35120_7_gram9_run0 := by decide +kernel

private def box35120_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram9_run0.bind (run row35120Orientation.signs 8 0x972092a6a253a596327096506072738152817190218096709083))).map Grid.toRows)
private def box35120_7_gram9_run8 : Option (Grid 11) := box35120_7_gram9_run8Rows.map Grid.ofRows
private theorem box35120_7_gram9_run8_eq : (box35120_7_gram9_run0.bind (run row35120Orientation.signs 8 0x972092a6a253a596327096506072738152817190218096709083)) = box35120_7_gram9_run8 := by decide +kernel

private def box35120_7_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram9_run8.bind (run row35120Orientation.signs 5 0x972092a6a253a5963270))).map Grid.toRows)
private def box35120_7_gram9_run16 : Option (Grid 11) := box35120_7_gram9_run16Rows.map Grid.ofRows
private theorem box35120_7_gram9_run16_eq : (box35120_7_gram9_run8.bind (run row35120Orientation.signs 5 0x972092a6a253a5963270)) = box35120_7_gram9_run16 := by decide +kernel

private theorem box35120_7_gram9_run : box35120_7_gram5_right.bind (run row35120Orientation.signs 21 0x972092a6a253a59632709650607273815281719021809670908395738073765363726072738171903270) = box35120_7_gram9_run16 :=
  run_from_eq row35120Orientation.signs 8 13 0x972092a6a253a59632709650607273815281719021809670908395738073765363726072738171903270 box35120_7_gram9_run0_eq (run_from_eq row35120Orientation.signs 8 5 0x972092a6a253a596327096506072738152817190218096709083 box35120_7_gram9_run8_eq (box35120_7_gram9_run16_eq))

def box35120_7_gram9 : Tree 11 := .close 21 0x972092a6a253a59632709650607273815281719021809670908395738073765363726072738171903270
private theorem box35120_7_gram9_checked : box35120_7_gram9.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box35120_7_gram9_run (by decide +kernel)

def box35120_7_gram5 : Tree 11 := .split 2 0x76537583 0 7 (146971197012409) box35120_7_gram6 box35120_7_gram9
private theorem box35120_7_gram5_checked : box35120_7_gram5.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box35120_7_gram5_run box35120_7_gram5_left_eq box35120_7_gram5_right_eq box35120_7_gram6_checked box35120_7_gram9_checked

private theorem box35120_7_gram10_run : box35120_7_gram4_right.bind (run row35120Orientation.signs 0 0x0) = box35120_7_gram4_right :=
  run_from_zero row35120Orientation.signs 0 box35120_7_gram4_right

private def box35120_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram4_right 0 0 0 7 (146971197012409) false).map Grid.toRows)
private def box35120_7_gram10_left : Option (Grid 11) := box35120_7_gram10_leftRows.map Grid.ofRows
private theorem box35120_7_gram10_left_eq : splitChild? row35120Orientation.signs box35120_7_gram4_right 0 0 0 7 (146971197012409) false = box35120_7_gram10_left := by decide +kernel

private def box35120_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram4_right 0 0 0 7 (146971197012409) true).map Grid.toRows)
private def box35120_7_gram10_right : Option (Grid 11) := box35120_7_gram10_rightRows.map Grid.ofRows
private theorem box35120_7_gram10_right_eq : splitChild? row35120Orientation.signs box35120_7_gram4_right 0 0 0 7 (146971197012409) true = box35120_7_gram10_right := by decide +kernel

private def box35120_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram10_left.bind (run row35120Orientation.signs 8 0x528121806320825332505281218080737381))).map Grid.toRows)
private def box35120_7_gram11_run0 : Option (Grid 11) := box35120_7_gram11_run0Rows.map Grid.ofRows
private theorem box35120_7_gram11_run0_eq : (box35120_7_gram10_left.bind (run row35120Orientation.signs 8 0x528121806320825332505281218080737381)) = box35120_7_gram11_run0 := by decide +kernel

private def box35120_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram11_run0.bind (run row35120Orientation.signs 1 0x5281))).map Grid.toRows)
private def box35120_7_gram11_run8 : Option (Grid 11) := box35120_7_gram11_run8Rows.map Grid.ofRows
private theorem box35120_7_gram11_run8_eq : (box35120_7_gram11_run0.bind (run row35120Orientation.signs 1 0x5281)) = box35120_7_gram11_run8 := by decide +kernel

private theorem box35120_7_gram11_run : box35120_7_gram10_left.bind (run row35120Orientation.signs 9 0x528121806320825332505281218080737381) = box35120_7_gram11_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x528121806320825332505281218080737381 box35120_7_gram11_run0_eq (box35120_7_gram11_run8_eq)

private def box35120_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram11_run8 0 0 3 7 (143862253072370) false).map Grid.toRows)
private def box35120_7_gram11_left : Option (Grid 11) := box35120_7_gram11_leftRows.map Grid.ofRows
private theorem box35120_7_gram11_left_eq : splitChild? row35120Orientation.signs box35120_7_gram11_run8 0 0 3 7 (143862253072370) false = box35120_7_gram11_left := by decide +kernel

private def box35120_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram11_run8 0 0 3 7 (143862253072370) true).map Grid.toRows)
private def box35120_7_gram11_right : Option (Grid 11) := box35120_7_gram11_rightRows.map Grid.ofRows
private theorem box35120_7_gram11_right_eq : splitChild? row35120Orientation.signs box35120_7_gram11_run8 0 0 3 7 (143862253072370) true = box35120_7_gram11_right := by decide +kernel

private def box35120_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram11_left.bind (run row35120Orientation.signs 8 0x92818271713021307320329792a6a25396706097a5969670762060977653637232507620609776536372528160212180927082709783908380737653758132507130))).map Grid.toRows)
private def box35120_7_gram12_run0 : Option (Grid 11) := box35120_7_gram12_run0Rows.map Grid.ofRows
private theorem box35120_7_gram12_run0_eq : (box35120_7_gram11_left.bind (run row35120Orientation.signs 8 0x92818271713021307320329792a6a25396706097a5969670762060977653637232507620609776536372528160212180927082709783908380737653758132507130)) = box35120_7_gram12_run0 := by decide +kernel

private def box35120_7_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram12_run0.bind (run row35120Orientation.signs 8 0x92818271713021307320329792a6a25396706097a59696707620609776536372325076206097765363725281602121809270))).map Grid.toRows)
private def box35120_7_gram12_run8 : Option (Grid 11) := box35120_7_gram12_run8Rows.map Grid.ofRows
private theorem box35120_7_gram12_run8_eq : (box35120_7_gram12_run0.bind (run row35120Orientation.signs 8 0x92818271713021307320329792a6a25396706097a59696707620609776536372325076206097765363725281602121809270)) = box35120_7_gram12_run8 := by decide +kernel

private def box35120_7_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram12_run8.bind (run row35120Orientation.signs 8 0x92818271713021307320329792a6a25396706097a596967076206097765363723250))).map Grid.toRows)
private def box35120_7_gram12_run16 : Option (Grid 11) := box35120_7_gram12_run16Rows.map Grid.ofRows
private theorem box35120_7_gram12_run16_eq : (box35120_7_gram12_run8.bind (run row35120Orientation.signs 8 0x92818271713021307320329792a6a25396706097a596967076206097765363723250)) = box35120_7_gram12_run16 := by decide +kernel

private def box35120_7_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram12_run16.bind (run row35120Orientation.signs 8 0x92818271713021307320329792a6a2539670))).map Grid.toRows)
private def box35120_7_gram12_run24 : Option (Grid 11) := box35120_7_gram12_run24Rows.map Grid.ofRows
private theorem box35120_7_gram12_run24_eq : (box35120_7_gram12_run16.bind (run row35120Orientation.signs 8 0x92818271713021307320329792a6a2539670)) = box35120_7_gram12_run24 := by decide +kernel

private def box35120_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram12_run24.bind (run row35120Orientation.signs 1 0x9281))).map Grid.toRows)
private def box35120_7_gram12_run32 : Option (Grid 11) := box35120_7_gram12_run32Rows.map Grid.ofRows
private theorem box35120_7_gram12_run32_eq : (box35120_7_gram12_run24.bind (run row35120Orientation.signs 1 0x9281)) = box35120_7_gram12_run32 := by decide +kernel

private theorem box35120_7_gram12_run : box35120_7_gram11_left.bind (run row35120Orientation.signs 33 0x92818271713021307320329792a6a25396706097a5969670762060977653637232507620609776536372528160212180927082709783908380737653758132507130) = box35120_7_gram12_run32 :=
  run_from_eq row35120Orientation.signs 8 25 0x92818271713021307320329792a6a25396706097a5969670762060977653637232507620609776536372528160212180927082709783908380737653758132507130 box35120_7_gram12_run0_eq (run_from_eq row35120Orientation.signs 8 17 0x92818271713021307320329792a6a25396706097a59696707620609776536372325076206097765363725281602121809270 box35120_7_gram12_run8_eq (run_from_eq row35120Orientation.signs 8 9 0x92818271713021307320329792a6a25396706097a596967076206097765363723250 box35120_7_gram12_run16_eq (run_from_eq row35120Orientation.signs 8 1 0x92818271713021307320329792a6a2539670 box35120_7_gram12_run24_eq (box35120_7_gram12_run32_eq))))

def box35120_7_gram12 : Tree 11 := .close 33 0x92818271713021307320329792a6a25396706097a5969670762060977653637232507620609776536372528160212180927082709783908380737653758132507130
private theorem box35120_7_gram12_checked : box35120_7_gram12.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box35120_7_gram12_run (by decide +kernel)

private def box35120_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram11_right.bind (run row35120Orientation.signs 8 0x92a6a274a7919281428182719180967060212180827071837083807376537581))).map Grid.toRows)
private def box35120_7_gram13_run0 : Option (Grid 11) := box35120_7_gram13_run0Rows.map Grid.ofRows
private theorem box35120_7_gram13_run0_eq : (box35120_7_gram11_right.bind (run row35120Orientation.signs 8 0x92a6a274a7919281428182719180967060212180827071837083807376537581)) = box35120_7_gram13_run0 := by decide +kernel

private def box35120_7_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram13_run0.bind (run row35120Orientation.signs 8 0x92a6a274a79192814281827191809670))).map Grid.toRows)
private def box35120_7_gram13_run8 : Option (Grid 11) := box35120_7_gram13_run8Rows.map Grid.ofRows
private theorem box35120_7_gram13_run8_eq : (box35120_7_gram13_run0.bind (run row35120Orientation.signs 8 0x92a6a274a79192814281827191809670)) = box35120_7_gram13_run8 := by decide +kernel

private theorem box35120_7_gram13_run : box35120_7_gram11_right.bind (run row35120Orientation.signs 16 0x92a6a274a7919281428182719180967060212180827071837083807376537581) = box35120_7_gram13_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x92a6a274a7919281428182719180967060212180827071837083807376537581 box35120_7_gram13_run0_eq (box35120_7_gram13_run8_eq)

def box35120_7_gram13 : Tree 11 := .close 16 0x92a6a274a7919281428182719180967060212180827071837083807376537581
private theorem box35120_7_gram13_checked : box35120_7_gram13.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box35120_7_gram13_run (by decide +kernel)

def box35120_7_gram11 : Tree 11 := .split 9 0x528121806320825332505281218080737381 3 7 (143862253072370) box35120_7_gram12 box35120_7_gram13
private theorem box35120_7_gram11_checked : box35120_7_gram11.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box35120_7_gram11_run box35120_7_gram11_left_eq box35120_7_gram11_right_eq box35120_7_gram12_checked box35120_7_gram13_checked

private def box35120_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram10_right.bind (run row35120Orientation.signs 8 0x7653632060723250528176512180758173817130))).map Grid.toRows)
private def box35120_7_gram14_run0 : Option (Grid 11) := box35120_7_gram14_run0Rows.map Grid.ofRows
private theorem box35120_7_gram14_run0_eq : (box35120_7_gram10_right.bind (run row35120Orientation.signs 8 0x7653632060723250528176512180758173817130)) = box35120_7_gram14_run0 := by decide +kernel

private def box35120_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram14_run0.bind (run row35120Orientation.signs 2 0x76536320))).map Grid.toRows)
private def box35120_7_gram14_run8 : Option (Grid 11) := box35120_7_gram14_run8Rows.map Grid.ofRows
private theorem box35120_7_gram14_run8_eq : (box35120_7_gram14_run0.bind (run row35120Orientation.signs 2 0x76536320)) = box35120_7_gram14_run8 := by decide +kernel

private theorem box35120_7_gram14_run : box35120_7_gram10_right.bind (run row35120Orientation.signs 10 0x7653632060723250528176512180758173817130) = box35120_7_gram14_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x7653632060723250528176512180758173817130 box35120_7_gram14_run0_eq (box35120_7_gram14_run8_eq)

private def box35120_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram14_run8 0 0 3 7 (143636966559267) false).map Grid.toRows)
private def box35120_7_gram14_left : Option (Grid 11) := box35120_7_gram14_leftRows.map Grid.ofRows
private theorem box35120_7_gram14_left_eq : splitChild? row35120Orientation.signs box35120_7_gram14_run8 0 0 3 7 (143636966559267) false = box35120_7_gram14_left := by decide +kernel

private def box35120_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram14_run8 0 0 3 7 (143636966559267) true).map Grid.toRows)
private def box35120_7_gram14_right : Option (Grid 11) := box35120_7_gram14_rightRows.map Grid.ofRows
private theorem box35120_7_gram14_right_eq : splitChild? row35120Orientation.signs box35120_7_gram14_run8 0 0 3 7 (143636966559267) true = box35120_7_gram14_right := by decide +kernel

private def box35120_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram14_left.bind (run row35120Orientation.signs 8 0x765360726320765360726320978376533270))).map Grid.toRows)
private def box35120_7_gram15_run0 : Option (Grid 11) := box35120_7_gram15_run0Rows.map Grid.ofRows
private theorem box35120_7_gram15_run0_eq : (box35120_7_gram14_left.bind (run row35120Orientation.signs 8 0x765360726320765360726320978376533270)) = box35120_7_gram15_run0 := by decide +kernel

private def box35120_7_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram15_run0.bind (run row35120Orientation.signs 1 0x7653))).map Grid.toRows)
private def box35120_7_gram15_run8 : Option (Grid 11) := box35120_7_gram15_run8Rows.map Grid.ofRows
private theorem box35120_7_gram15_run8_eq : (box35120_7_gram15_run0.bind (run row35120Orientation.signs 1 0x7653)) = box35120_7_gram15_run8 := by decide +kernel

private theorem box35120_7_gram15_run : box35120_7_gram14_left.bind (run row35120Orientation.signs 9 0x765360726320765360726320978376533270) = box35120_7_gram15_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x765360726320765360726320978376533270 box35120_7_gram15_run0_eq (box35120_7_gram15_run8_eq)

private def box35120_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram15_run8 0 0 0 7 (172313925735362) false).map Grid.toRows)
private def box35120_7_gram15_left : Option (Grid 11) := box35120_7_gram15_leftRows.map Grid.ofRows
private theorem box35120_7_gram15_left_eq : splitChild? row35120Orientation.signs box35120_7_gram15_run8 0 0 0 7 (172313925735362) false = box35120_7_gram15_left := by decide +kernel

private def box35120_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_7_gram15_run8 0 0 0 7 (172313925735362) true).map Grid.toRows)
private def box35120_7_gram15_right : Option (Grid 11) := box35120_7_gram15_rightRows.map Grid.ofRows
private theorem box35120_7_gram15_right_eq : splitChild? row35120Orientation.signs box35120_7_gram15_run8 0 0 0 7 (172313925735362) true = box35120_7_gram15_right := by decide +kernel

private def box35120_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram15_left.bind (run row35120Orientation.signs 8 0x92a6a27676909670762060977653607275816370927071306320))).map Grid.toRows)
private def box35120_7_gram16_run0 : Option (Grid 11) := box35120_7_gram16_run0Rows.map Grid.ofRows
private theorem box35120_7_gram16_run0_eq : (box35120_7_gram15_left.bind (run row35120Orientation.signs 8 0x92a6a27676909670762060977653607275816370927071306320)) = box35120_7_gram16_run0 := by decide +kernel

private def box35120_7_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram16_run0.bind (run row35120Orientation.signs 5 0x92a6a276769096707620))).map Grid.toRows)
private def box35120_7_gram16_run8 : Option (Grid 11) := box35120_7_gram16_run8Rows.map Grid.ofRows
private theorem box35120_7_gram16_run8_eq : (box35120_7_gram16_run0.bind (run row35120Orientation.signs 5 0x92a6a276769096707620)) = box35120_7_gram16_run8 := by decide +kernel

private theorem box35120_7_gram16_run : box35120_7_gram15_left.bind (run row35120Orientation.signs 13 0x92a6a27676909670762060977653607275816370927071306320) = box35120_7_gram16_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x92a6a27676909670762060977653607275816370927071306320 box35120_7_gram16_run0_eq (box35120_7_gram16_run8_eq)

def box35120_7_gram16 : Tree 11 := .close 13 0x92a6a27676909670762060977653607275816370927071306320
private theorem box35120_7_gram16_checked : box35120_7_gram16.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box35120_7_gram16_run (by decide +kernel)

private def box35120_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram15_right.bind (run row35120Orientation.signs 8 0x92a69283a2535281a541218096406485865354818471827132707130))).map Grid.toRows)
private def box35120_7_gram17_run0 : Option (Grid 11) := box35120_7_gram17_run0Rows.map Grid.ofRows
private theorem box35120_7_gram17_run0_eq : (box35120_7_gram15_right.bind (run row35120Orientation.signs 8 0x92a69283a2535281a541218096406485865354818471827132707130)) = box35120_7_gram17_run0 := by decide +kernel

private def box35120_7_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram17_run0.bind (run row35120Orientation.signs 6 0x92a69283a2535281a5412180))).map Grid.toRows)
private def box35120_7_gram17_run8 : Option (Grid 11) := box35120_7_gram17_run8Rows.map Grid.ofRows
private theorem box35120_7_gram17_run8_eq : (box35120_7_gram17_run0.bind (run row35120Orientation.signs 6 0x92a69283a2535281a5412180)) = box35120_7_gram17_run8 := by decide +kernel

private theorem box35120_7_gram17_run : box35120_7_gram15_right.bind (run row35120Orientation.signs 14 0x92a69283a2535281a541218096406485865354818471827132707130) = box35120_7_gram17_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x92a69283a2535281a541218096406485865354818471827132707130 box35120_7_gram17_run0_eq (box35120_7_gram17_run8_eq)

def box35120_7_gram17 : Tree 11 := .close 14 0x92a69283a2535281a541218096406485865354818471827132707130
private theorem box35120_7_gram17_checked : box35120_7_gram17.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box35120_7_gram17_run (by decide +kernel)

def box35120_7_gram15 : Tree 11 := .split 9 0x765360726320765360726320978376533270 0 7 (172313925735362) box35120_7_gram16 box35120_7_gram17
private theorem box35120_7_gram15_checked : box35120_7_gram15.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box35120_7_gram15_run box35120_7_gram15_left_eq box35120_7_gram15_right_eq box35120_7_gram16_checked box35120_7_gram17_checked

private def box35120_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram14_right.bind (run row35120Orientation.signs 8 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a5436072978175815481528184716371437182712180632071838073765360727581738182717130))).map Grid.toRows)
private def box35120_7_gram18_run0 : Option (Grid 11) := box35120_7_gram18_run0Rows.map Grid.ofRows
private theorem box35120_7_gram18_run0_eq : (box35120_7_gram14_right.bind (run row35120Orientation.signs 8 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a5436072978175815481528184716371437182712180632071838073765360727581738182717130)) = box35120_7_gram18_run0 := by decide +kernel

private def box35120_7_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram18_run0.bind (run row35120Orientation.signs 8 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a54360729781758154815281847163714371827121806320))).map Grid.toRows)
private def box35120_7_gram18_run8 : Option (Grid 11) := box35120_7_gram18_run8Rows.map Grid.ofRows
private theorem box35120_7_gram18_run8_eq : (box35120_7_gram18_run0.bind (run row35120Orientation.signs 8 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a54360729781758154815281847163714371827121806320)) = box35120_7_gram18_run8 := by decide +kernel

private def box35120_7_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram18_run8.bind (run row35120Orientation.signs 8 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a543607297817581))).map Grid.toRows)
private def box35120_7_gram18_run16 : Option (Grid 11) := box35120_7_gram18_run16Rows.map Grid.ofRows
private theorem box35120_7_gram18_run16_eq : (box35120_7_gram18_run8.bind (run row35120Orientation.signs 8 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a543607297817581)) = box35120_7_gram18_run16 := by decide +kernel

private def box35120_7_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram18_run16.bind (run row35120Orientation.signs 8 0x109391829072928182712130329892a69640a2536072967032506485))).map Grid.toRows)
private def box35120_7_gram18_run24 : Option (Grid 11) := box35120_7_gram18_run24Rows.map Grid.ofRows
private theorem box35120_7_gram18_run24_eq : (box35120_7_gram18_run16.bind (run row35120Orientation.signs 8 0x109391829072928182712130329892a69640a2536072967032506485)) = box35120_7_gram18_run24 := by decide +kernel

private def box35120_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_7_gram18_run24.bind (run row35120Orientation.signs 6 0x109391829072928182712130))).map Grid.toRows)
private def box35120_7_gram18_run32 : Option (Grid 11) := box35120_7_gram18_run32Rows.map Grid.ofRows
private theorem box35120_7_gram18_run32_eq : (box35120_7_gram18_run24.bind (run row35120Orientation.signs 6 0x109391829072928182712130)) = box35120_7_gram18_run32 := by decide +kernel

private theorem box35120_7_gram18_run : box35120_7_gram14_right.bind (run row35120Orientation.signs 38 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a5436072978175815481528184716371437182712180632071838073765360727581738182717130) = box35120_7_gram18_run32 :=
  run_from_eq row35120Orientation.signs 8 30 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a5436072978175815481528184716371437182712180632071838073765360727581738182717130 box35120_7_gram18_run0_eq (run_from_eq row35120Orientation.signs 8 22 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a54360729781758154815281847163714371827121806320 box35120_7_gram18_run8_eq (run_from_eq row35120Orientation.signs 8 14 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a543607297817581 box35120_7_gram18_run16_eq (run_from_eq row35120Orientation.signs 8 6 0x109391829072928182712130329892a69640a2536072967032506485 box35120_7_gram18_run24_eq (box35120_7_gram18_run32_eq))))

def box35120_7_gram18 : Tree 11 := .close 38 0x109391829072928182712130329892a69640a25360729670325064859783865376539453a5436072978175815481528184716371437182712180632071838073765360727581738182717130
private theorem box35120_7_gram18_checked : box35120_7_gram18.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box35120_7_gram18_run (by decide +kernel)

def box35120_7_gram14 : Tree 11 := .split 10 0x7653632060723250528176512180758173817130 3 7 (143636966559267) box35120_7_gram15 box35120_7_gram18
private theorem box35120_7_gram14_checked : box35120_7_gram14.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box35120_7_gram14_run box35120_7_gram14_left_eq box35120_7_gram14_right_eq box35120_7_gram15_checked box35120_7_gram18_checked

def box35120_7_gram10 : Tree 11 := .split 0 0x0 0 7 (146971197012409) box35120_7_gram11 box35120_7_gram14
private theorem box35120_7_gram10_checked : box35120_7_gram10.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box35120_7_gram10_run box35120_7_gram10_left_eq box35120_7_gram10_right_eq box35120_7_gram11_checked box35120_7_gram14_checked

def box35120_7_gram4 : Tree 11 := .split 1 0x6072 3 7 (103514867159833) box35120_7_gram5 box35120_7_gram10
private theorem box35120_7_gram4_checked : box35120_7_gram4.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box35120_7_gram4_run box35120_7_gram4_left_eq box35120_7_gram4_right_eq box35120_7_gram5_checked box35120_7_gram10_checked

def box35120_7_gram0 : Tree 11 := .split 18 0x928382533250528121303210738563857185618595839183845143518031503121303210 0 7 (96285739566504) box35120_7_gram1 box35120_7_gram4
private theorem box35120_7_gram0_checked : box35120_7_gram0.checkToFrom row35120Orientation.signs (fun _ => false) box35120_7_start = true :=
  Tree.checkToFrom_split_eq box35120_7_gram0_run box35120_7_gram0_left_eq box35120_7_gram0_right_eq box35120_7_gram1_checked box35120_7_gram4_checked

def box35120_7 : CoherenceTree 11 := .box box35120_7_gram0

theorem box35120_7_checked : box35120_7.withAngles row35120Pattern row35120Orientation.signs row35120Cuts
    (fun _ _ => false) (197226789392319, 197656654458315) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35120Pattern) (s := row35120Orientation.signs) (cuts := row35120Cuts)
    (finish := (fun _ _ => false)) (b := (197226789392319, 197656654458315)) (t := box35120_7_gram0)
    box35120_7_start_eq box35120_7_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
