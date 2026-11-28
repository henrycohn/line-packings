module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27773_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27773_0_start : Option (Grid 12) := box27773_0_startRows.map Grid.ofRows
private theorem box27773_0_start_eq : (some (angleStart row27773Pattern row27773Cuts (203787883138514, 204157319045446))) = box27773_0_start := by decide +kernel

private def box27773_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_start.bind (run row27773Orientation.signs 3 0xa78192402130))).map Grid.toRows)
private def box27773_0_gram0_run0 : Option (Grid 12) := box27773_0_gram0_run0Rows.map Grid.ofRows
private theorem box27773_0_gram0_run0_eq : (box27773_0_start.bind (run row27773Orientation.signs 3 0xa78192402130)) = box27773_0_gram0_run0 := by decide +kernel

private theorem box27773_0_gram0_run : box27773_0_start.bind (run row27773Orientation.signs 3 0xa78192402130) = box27773_0_gram0_run0 :=
  box27773_0_gram0_run0_eq

private def box27773_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram0_run0 0 0 0 5 (111320701832466) false).map Grid.toRows)
private def box27773_0_gram0_left : Option (Grid 12) := box27773_0_gram0_leftRows.map Grid.ofRows
private theorem box27773_0_gram0_left_eq : splitChild? row27773Orientation.signs box27773_0_gram0_run0 0 0 0 5 (111320701832466) false = box27773_0_gram0_left := by decide +kernel

private def box27773_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram0_run0 0 0 0 5 (111320701832466) true).map Grid.toRows)
private def box27773_0_gram0_right : Option (Grid 12) := box27773_0_gram0_rightRows.map Grid.ofRows
private theorem box27773_0_gram0_right_eq : splitChild? row27773Orientation.signs box27773_0_gram0_run0 0 0 0 5 (111320701832466) true = box27773_0_gram0_right := by decide +kernel

private theorem box27773_0_gram1_run : box27773_0_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_0_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_0_gram0_left

private def box27773_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram0_left 0 0 1 2 (81041265027343) false).map Grid.toRows)
private def box27773_0_gram1_left : Option (Grid 12) := box27773_0_gram1_leftRows.map Grid.ofRows
private theorem box27773_0_gram1_left_eq : splitChild? row27773Orientation.signs box27773_0_gram0_left 0 0 1 2 (81041265027343) false = box27773_0_gram1_left := by decide +kernel

private def box27773_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram0_left 0 0 1 2 (81041265027343) true).map Grid.toRows)
private def box27773_0_gram1_right : Option (Grid 12) := box27773_0_gram1_rightRows.map Grid.ofRows
private theorem box27773_0_gram1_right_eq : splitChild? row27773Orientation.signs box27773_0_gram0_left 0 0 1 2 (81041265027343) true = box27773_0_gram1_right := by decide +kernel

private def box27773_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_0_gram2_run0 : Option (Grid 12) := box27773_0_gram2_run0Rows.map Grid.ofRows
private theorem box27773_0_gram2_run0_eq : (box27773_0_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_0_gram2_run0 := by decide +kernel

private theorem box27773_0_gram2_run : box27773_0_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_0_gram2_run0 :=
  box27773_0_gram2_run0_eq

private def box27773_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram2_run0 0 0 0 5 (64902393225976) false).map Grid.toRows)
private def box27773_0_gram2_left : Option (Grid 12) := box27773_0_gram2_leftRows.map Grid.ofRows
private theorem box27773_0_gram2_left_eq : splitChild? row27773Orientation.signs box27773_0_gram2_run0 0 0 0 5 (64902393225976) false = box27773_0_gram2_left := by decide +kernel

private def box27773_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram2_run0 0 0 0 5 (64902393225976) true).map Grid.toRows)
private def box27773_0_gram2_right : Option (Grid 12) := box27773_0_gram2_rightRows.map Grid.ofRows
private theorem box27773_0_gram2_right_eq : splitChild? row27773Orientation.signs box27773_0_gram2_run0 0 0 0 5 (64902393225976) true = box27773_0_gram2_right := by decide +kernel

private def box27773_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram2_left.bind (run row27773Orientation.signs 32 0x965363a2637273216390954096baa6b9a2b9a9b660a4a67471549053647276327532a781a2714231a721a9509650a45043509640954060a57364b2647154a083925390536372a652a3526352605276327532803242314031a321732153214350325021509540a2659053637263527642a27182714351a051532150213250215095405210))).map Grid.toRows)
private def box27773_0_gram3_run0 : Option (Grid 12) := box27773_0_gram3_run0Rows.map Grid.ofRows
private theorem box27773_0_gram3_run0_eq : (box27773_0_gram2_left.bind (run row27773Orientation.signs 32 0x965363a2637273216390954096baa6b9a2b9a9b660a4a67471549053647276327532a781a2714231a721a9509650a45043509640954060a57364b2647154a083925390536372a652a3526352605276327532803242314031a321732153214350325021509540a2659053637263527642a27182714351a051532150213250215095405210)) = box27773_0_gram3_run0 := by decide +kernel

private def box27773_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram3_run0.bind (run row27773Orientation.signs 32 0x965363a2637273216390954096baa6b9a2b9a9b660a4a67471549053647276327532a781a2714231a721a9509650a45043509640954060a57364b2647154a08392539053))).map Grid.toRows)
private def box27773_0_gram3_run32 : Option (Grid 12) := box27773_0_gram3_run32Rows.map Grid.ofRows
private theorem box27773_0_gram3_run32_eq : (box27773_0_gram3_run0.bind (run row27773Orientation.signs 32 0x965363a2637273216390954096baa6b9a2b9a9b660a4a67471549053647276327532a781a2714231a721a9509650a45043509640954060a57364b2647154a08392539053)) = box27773_0_gram3_run32 := by decide +kernel

private def box27773_0_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram3_run32.bind (run row27773Orientation.signs 2 0x965363a2))).map Grid.toRows)
private def box27773_0_gram3_run64 : Option (Grid 12) := box27773_0_gram3_run64Rows.map Grid.ofRows
private theorem box27773_0_gram3_run64_eq : (box27773_0_gram3_run32.bind (run row27773Orientation.signs 2 0x965363a2)) = box27773_0_gram3_run64 := by decide +kernel

private theorem box27773_0_gram3_run : box27773_0_gram2_left.bind (run row27773Orientation.signs 66 0x965363a2637273216390954096baa6b9a2b9a9b660a4a67471549053647276327532a781a2714231a721a9509650a45043509640954060a57364b2647154a083925390536372a652a3526352605276327532803242314031a321732153214350325021509540a2659053637263527642a27182714351a051532150213250215095405210) = box27773_0_gram3_run64 :=
  run_from_eq row27773Orientation.signs 32 34 0x965363a2637273216390954096baa6b9a2b9a9b660a4a67471549053647276327532a781a2714231a721a9509650a45043509640954060a57364b2647154a083925390536372a652a3526352605276327532803242314031a321732153214350325021509540a2659053637263527642a27182714351a051532150213250215095405210 box27773_0_gram3_run0_eq (run_from_eq row27773Orientation.signs 32 2 0x965363a2637273216390954096baa6b9a2b9a9b660a4a67471549053647276327532a781a2714231a721a9509650a45043509640954060a57364b2647154a08392539053 box27773_0_gram3_run32_eq (box27773_0_gram3_run64_eq))

def box27773_0_gram3 : Tree 12 := .close 66 0x965363a2637273216390954096baa6b9a2b9a9b660a4a67471549053647276327532a781a2714231a721a9509650a45043509640954060a57364b2647154a083925390536372a652a3526352605276327532803242314031a321732153214350325021509540a2659053637263527642a27182714351a051532150213250215095405210
private theorem box27773_0_gram3_checked : box27773_0_gram3.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27773_0_gram3_run (by decide +kernel)

private theorem box27773_0_gram4_run : box27773_0_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_0_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_0_gram2_right

private def box27773_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram2_right 0 0 1 2 (47325571550626) false).map Grid.toRows)
private def box27773_0_gram4_left : Option (Grid 12) := box27773_0_gram4_leftRows.map Grid.ofRows
private theorem box27773_0_gram4_left_eq : splitChild? row27773Orientation.signs box27773_0_gram2_right 0 0 1 2 (47325571550626) false = box27773_0_gram4_left := by decide +kernel

private def box27773_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram2_right 0 0 1 2 (47325571550626) true).map Grid.toRows)
private def box27773_0_gram4_right : Option (Grid 12) := box27773_0_gram4_rightRows.map Grid.ofRows
private theorem box27773_0_gram4_right_eq : splitChild? row27773Orientation.signs box27773_0_gram2_right 0 0 1 2 (47325571550626) true = box27773_0_gram4_right := by decide +kernel

private def box27773_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram4_left.bind (run row27773Orientation.signs 32 0x8172813282a18271321021a8a2b6a16561a2813282a1a2818271a621a640a06561a2813282a1a281a6718271a421a021a265b264615276428132a2818271425132505210))).map Grid.toRows)
private def box27773_0_gram5_run0 : Option (Grid 12) := box27773_0_gram5_run0Rows.map Grid.ofRows
private theorem box27773_0_gram5_run0_eq : (box27773_0_gram4_left.bind (run row27773Orientation.signs 32 0x8172813282a18271321021a8a2b6a16561a2813282a1a2818271a621a640a06561a2813282a1a281a6718271a421a021a265b264615276428132a2818271425132505210)) = box27773_0_gram5_run0 := by decide +kernel

private def box27773_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram5_run0.bind (run row27773Orientation.signs 2 0x81728132))).map Grid.toRows)
private def box27773_0_gram5_run32 : Option (Grid 12) := box27773_0_gram5_run32Rows.map Grid.ofRows
private theorem box27773_0_gram5_run32_eq : (box27773_0_gram5_run0.bind (run row27773Orientation.signs 2 0x81728132)) = box27773_0_gram5_run32 := by decide +kernel

private theorem box27773_0_gram5_run : box27773_0_gram4_left.bind (run row27773Orientation.signs 34 0x8172813282a18271321021a8a2b6a16561a2813282a1a2818271a621a640a06561a2813282a1a281a6718271a421a021a265b264615276428132a2818271425132505210) = box27773_0_gram5_run32 :=
  run_from_eq row27773Orientation.signs 32 2 0x8172813282a18271321021a8a2b6a16561a2813282a1a2818271a621a640a06561a2813282a1a281a6718271a421a021a265b264615276428132a2818271425132505210 box27773_0_gram5_run0_eq (box27773_0_gram5_run32_eq)

def box27773_0_gram5 : Tree 12 := .close 34 0x8172813282a18271321021a8a2b6a16561a2813282a1a2818271a621a640a06561a2813282a1a281a6718271a421a021a265b264615276428132a2818271425132505210
private theorem box27773_0_gram5_checked : box27773_0_gram5.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27773_0_gram5_run (by decide +kernel)

private def box27773_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram4_right.bind (run row27773Orientation.signs 7 0x8021637276428032a27182713210))).map Grid.toRows)
private def box27773_0_gram6_run0 : Option (Grid 12) := box27773_0_gram6_run0Rows.map Grid.ofRows
private theorem box27773_0_gram6_run0_eq : (box27773_0_gram4_right.bind (run row27773Orientation.signs 7 0x8021637276428032a27182713210)) = box27773_0_gram6_run0 := by decide +kernel

private theorem box27773_0_gram6_run : box27773_0_gram4_right.bind (run row27773Orientation.signs 7 0x8021637276428032a27182713210) = box27773_0_gram6_run0 :=
  box27773_0_gram6_run0_eq

private def box27773_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram6_run0 0 0 0 5 (88111547529221) false).map Grid.toRows)
private def box27773_0_gram6_left : Option (Grid 12) := box27773_0_gram6_leftRows.map Grid.ofRows
private theorem box27773_0_gram6_left_eq : splitChild? row27773Orientation.signs box27773_0_gram6_run0 0 0 0 5 (88111547529221) false = box27773_0_gram6_left := by decide +kernel

private def box27773_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram6_run0 0 0 0 5 (88111547529221) true).map Grid.toRows)
private def box27773_0_gram6_right : Option (Grid 12) := box27773_0_gram6_rightRows.map Grid.ofRows
private theorem box27773_0_gram6_right_eq : splitChild? row27773Orientation.signs box27773_0_gram6_run0 0 0 0 5 (88111547529221) true = box27773_0_gram6_right := by decide +kernel

private def box27773_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram6_left.bind (run row27773Orientation.signs 15 0xa450a495a9509540a0839053a3219540a26590537032a051405153105210))).map Grid.toRows)
private def box27773_0_gram7_run0 : Option (Grid 12) := box27773_0_gram7_run0Rows.map Grid.ofRows
private theorem box27773_0_gram7_run0_eq : (box27773_0_gram6_left.bind (run row27773Orientation.signs 15 0xa450a495a9509540a0839053a3219540a26590537032a051405153105210)) = box27773_0_gram7_run0 := by decide +kernel

private theorem box27773_0_gram7_run : box27773_0_gram6_left.bind (run row27773Orientation.signs 15 0xa450a495a9509540a0839053a3219540a26590537032a051405153105210) = box27773_0_gram7_run0 :=
  box27773_0_gram7_run0_eq

private def box27773_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram7_run0 0 0 1 2 (64183418288984) false).map Grid.toRows)
private def box27773_0_gram7_left : Option (Grid 12) := box27773_0_gram7_leftRows.map Grid.ofRows
private theorem box27773_0_gram7_left_eq : splitChild? row27773Orientation.signs box27773_0_gram7_run0 0 0 1 2 (64183418288984) false = box27773_0_gram7_left := by decide +kernel

private def box27773_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram7_run0 0 0 1 2 (64183418288984) true).map Grid.toRows)
private def box27773_0_gram7_right : Option (Grid 12) := box27773_0_gram7_rightRows.map Grid.ofRows
private theorem box27773_0_gram7_right_eq : splitChild? row27773Orientation.signs box27773_0_gram7_run0 0 0 1 2 (64183418288984) true = box27773_0_gram7_right := by decide +kernel

private def box27773_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram7_left.bind (run row27773Orientation.signs 32 0x42b6b4a6b2a6a486a4768476b27686a576a4a674b76486327632853282a1a781a2818271a7216321b490a450a6b9a9b6a2b6738686a5a165a06561a2b492867263726072b062763285328132613284a182a1a2818271a6217321a0217021a950a45096409540a265a065b264b064715492539053647263726072635261526052753281327032a2818271425173215321a021a64052103210))).map Grid.toRows)
private def box27773_0_gram8_run0 : Option (Grid 12) := box27773_0_gram8_run0Rows.map Grid.ofRows
private theorem box27773_0_gram8_run0_eq : (box27773_0_gram7_left.bind (run row27773Orientation.signs 32 0x42b6b4a6b2a6a486a4768476b27686a576a4a674b76486327632853282a1a781a2818271a7216321b490a450a6b9a9b6a2b6738686a5a165a06561a2b492867263726072b062763285328132613284a182a1a2818271a6217321a0217021a950a45096409540a265a065b264b064715492539053647263726072635261526052753281327032a2818271425173215321a021a64052103210)) = box27773_0_gram8_run0 := by decide +kernel

private def box27773_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram8_run0.bind (run row27773Orientation.signs 32 0x42b6b4a6b2a6a486a4768476b27686a576a4a674b76486327632853282a1a781a2818271a7216321b490a450a6b9a9b6a2b6738686a5a165a06561a2b492867263726072b062763285328132613284a182a1a2818271a621))).map Grid.toRows)
private def box27773_0_gram8_run32 : Option (Grid 12) := box27773_0_gram8_run32Rows.map Grid.ofRows
private theorem box27773_0_gram8_run32_eq : (box27773_0_gram8_run0.bind (run row27773Orientation.signs 32 0x42b6b4a6b2a6a486a4768476b27686a576a4a674b76486327632853282a1a781a2818271a7216321b490a450a6b9a9b6a2b6738686a5a165a06561a2b492867263726072b062763285328132613284a182a1a2818271a621)) = box27773_0_gram8_run32 := by decide +kernel

private def box27773_0_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram8_run32.bind (run row27773Orientation.signs 12 0x42b6b4a6b2a6a486a4768476b27686a576a4a674b7648632))).map Grid.toRows)
private def box27773_0_gram8_run64 : Option (Grid 12) := box27773_0_gram8_run64Rows.map Grid.ofRows
private theorem box27773_0_gram8_run64_eq : (box27773_0_gram8_run32.bind (run row27773Orientation.signs 12 0x42b6b4a6b2a6a486a4768476b27686a576a4a674b7648632)) = box27773_0_gram8_run64 := by decide +kernel

private theorem box27773_0_gram8_run : box27773_0_gram7_left.bind (run row27773Orientation.signs 76 0x42b6b4a6b2a6a486a4768476b27686a576a4a674b76486327632853282a1a781a2818271a7216321b490a450a6b9a9b6a2b6738686a5a165a06561a2b492867263726072b062763285328132613284a182a1a2818271a6217321a0217021a950a45096409540a265a065b264b064715492539053647263726072635261526052753281327032a2818271425173215321a021a64052103210) = box27773_0_gram8_run64 :=
  run_from_eq row27773Orientation.signs 32 44 0x42b6b4a6b2a6a486a4768476b27686a576a4a674b76486327632853282a1a781a2818271a7216321b490a450a6b9a9b6a2b6738686a5a165a06561a2b492867263726072b062763285328132613284a182a1a2818271a6217321a0217021a950a45096409540a265a065b264b064715492539053647263726072635261526052753281327032a2818271425173215321a021a64052103210 box27773_0_gram8_run0_eq (run_from_eq row27773Orientation.signs 32 12 0x42b6b4a6b2a6a486a4768476b27686a576a4a674b76486327632853282a1a781a2818271a7216321b490a450a6b9a9b6a2b6738686a5a165a06561a2b492867263726072b062763285328132613284a182a1a2818271a621 box27773_0_gram8_run32_eq (box27773_0_gram8_run64_eq))

def box27773_0_gram8 : Tree 12 := .close 76 0x42b6b4a6b2a6a486a4768476b27686a576a4a674b76486327632853282a1a781a2818271a7216321b490a450a6b9a9b6a2b6738686a5a165a06561a2b492867263726072b062763285328132613284a182a1a2818271a6217321a0217021a950a45096409540a265a065b264b064715492539053647263726072635261526052753281327032a2818271425173215321a021a64052103210
private theorem box27773_0_gram8_checked : box27773_0_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box27773_0_gram8_run (by decide +kernel)

private def box27773_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram7_right.bind (run row27773Orientation.signs 32 0x96baa6b9a9b6a6747632a781a7216321a9509650a45096ba73a8a9b660a5a265a165a065a08361a26372a271a721a621a3217321a950965061509540a265a06560a47154a08390536072615275328032a321732153217021a64052103210))).map Grid.toRows)
private def box27773_0_gram9_run0 : Option (Grid 12) := box27773_0_gram9_run0Rows.map Grid.ofRows
private theorem box27773_0_gram9_run0_eq : (box27773_0_gram7_right.bind (run row27773Orientation.signs 32 0x96baa6b9a9b6a6747632a781a7216321a9509650a45096ba73a8a9b660a5a265a165a065a08361a26372a271a721a621a3217321a950965061509540a265a06560a47154a08390536072615275328032a321732153217021a64052103210)) = box27773_0_gram9_run0 := by decide +kernel

private def box27773_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram9_run0.bind (run row27773Orientation.signs 15 0x96baa6b9a9b6a6747632a781a7216321a9509650a45096ba73a8a9b660a5))).map Grid.toRows)
private def box27773_0_gram9_run32 : Option (Grid 12) := box27773_0_gram9_run32Rows.map Grid.ofRows
private theorem box27773_0_gram9_run32_eq : (box27773_0_gram9_run0.bind (run row27773Orientation.signs 15 0x96baa6b9a9b6a6747632a781a7216321a9509650a45096ba73a8a9b660a5)) = box27773_0_gram9_run32 := by decide +kernel

private theorem box27773_0_gram9_run : box27773_0_gram7_right.bind (run row27773Orientation.signs 47 0x96baa6b9a9b6a6747632a781a7216321a9509650a45096ba73a8a9b660a5a265a165a065a08361a26372a271a721a621a3217321a950965061509540a265a06560a47154a08390536072615275328032a321732153217021a64052103210) = box27773_0_gram9_run32 :=
  run_from_eq row27773Orientation.signs 32 15 0x96baa6b9a9b6a6747632a781a7216321a9509650a45096ba73a8a9b660a5a265a165a065a08361a26372a271a721a621a3217321a950965061509540a265a06560a47154a08390536072615275328032a321732153217021a64052103210 box27773_0_gram9_run0_eq (box27773_0_gram9_run32_eq)

def box27773_0_gram9 : Tree 12 := .close 47 0x96baa6b9a9b6a6747632a781a7216321a9509650a45096ba73a8a9b660a5a265a165a065a08361a26372a271a721a621a3217321a950965061509540a265a06560a47154a08390536072615275328032a321732153217021a64052103210
private theorem box27773_0_gram9_checked : box27773_0_gram9.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box27773_0_gram9_run (by decide +kernel)

def box27773_0_gram7 : Tree 12 := .split 15 0xa450a495a9509540a0839053a3219540a26590537032a051405153105210 1 2 (64183418288984) box27773_0_gram8 box27773_0_gram9
private theorem box27773_0_gram7_checked : box27773_0_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box27773_0_gram7_run box27773_0_gram7_left_eq box27773_0_gram7_right_eq box27773_0_gram8_checked box27773_0_gram9_checked

private def box27773_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram6_right.bind (run row27773Orientation.signs 3 0xa26553105210))).map Grid.toRows)
private def box27773_0_gram10_run0 : Option (Grid 12) := box27773_0_gram10_run0Rows.map Grid.ofRows
private theorem box27773_0_gram10_run0_eq : (box27773_0_gram6_right.bind (run row27773Orientation.signs 3 0xa26553105210)) = box27773_0_gram10_run0 := by decide +kernel

private theorem box27773_0_gram10_run : box27773_0_gram6_right.bind (run row27773Orientation.signs 3 0xa26553105210) = box27773_0_gram10_run0 :=
  box27773_0_gram10_run0_eq

private def box27773_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram10_run0 0 0 1 2 (64183418288984) false).map Grid.toRows)
private def box27773_0_gram10_left : Option (Grid 12) := box27773_0_gram10_leftRows.map Grid.ofRows
private theorem box27773_0_gram10_left_eq : splitChild? row27773Orientation.signs box27773_0_gram10_run0 0 0 1 2 (64183418288984) false = box27773_0_gram10_left := by decide +kernel

private def box27773_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram10_run0 0 0 1 2 (64183418288984) true).map Grid.toRows)
private def box27773_0_gram10_right : Option (Grid 12) := box27773_0_gram10_rightRows.map Grid.ofRows
private theorem box27773_0_gram10_right_eq : splitChild? row27773Orientation.signs box27773_0_gram10_run0 0 0 1 2 (64183418288984) true = box27773_0_gram10_right := by decide +kernel

private def box27773_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram10_left.bind (run row27773Orientation.signs 13 0x21a8a26581328271a621a265a65363726152a321732152103210))).map Grid.toRows)
private def box27773_0_gram11_run0 : Option (Grid 12) := box27773_0_gram11_run0Rows.map Grid.ofRows
private theorem box27773_0_gram11_run0_eq : (box27773_0_gram10_left.bind (run row27773Orientation.signs 13 0x21a8a26581328271a621a265a65363726152a321732152103210)) = box27773_0_gram11_run0 := by decide +kernel

private theorem box27773_0_gram11_run : box27773_0_gram10_left.bind (run row27773Orientation.signs 13 0x21a8a26581328271a621a265a65363726152a321732152103210) = box27773_0_gram11_run0 :=
  box27773_0_gram11_run0_eq

def box27773_0_gram11 : Tree 12 := .close 13 0x21a8a26581328271a621a265a65363726152a321732152103210
private theorem box27773_0_gram11_checked : box27773_0_gram11.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27773_0_gram11_run (by decide +kernel)

private def box27773_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram10_right.bind (run row27773Orientation.signs 10 0xa182a16282a1a265a65363526152a32152103210))).map Grid.toRows)
private def box27773_0_gram12_run0 : Option (Grid 12) := box27773_0_gram12_run0Rows.map Grid.ofRows
private theorem box27773_0_gram12_run0_eq : (box27773_0_gram10_right.bind (run row27773Orientation.signs 10 0xa182a16282a1a265a65363526152a32152103210)) = box27773_0_gram12_run0 := by decide +kernel

private theorem box27773_0_gram12_run : box27773_0_gram10_right.bind (run row27773Orientation.signs 10 0xa182a16282a1a265a65363526152a32152103210) = box27773_0_gram12_run0 :=
  box27773_0_gram12_run0_eq

def box27773_0_gram12 : Tree 12 := .close 10 0xa182a16282a1a265a65363526152a32152103210
private theorem box27773_0_gram12_checked : box27773_0_gram12.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27773_0_gram12_run (by decide +kernel)

def box27773_0_gram10 : Tree 12 := .split 3 0xa26553105210 1 2 (64183418288984) box27773_0_gram11 box27773_0_gram12
private theorem box27773_0_gram10_checked : box27773_0_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27773_0_gram10_run box27773_0_gram10_left_eq box27773_0_gram10_right_eq box27773_0_gram11_checked box27773_0_gram12_checked

def box27773_0_gram6 : Tree 12 := .split 7 0x8021637276428032a27182713210 0 5 (88111547529221) box27773_0_gram7 box27773_0_gram10
private theorem box27773_0_gram6_checked : box27773_0_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27773_0_gram6_run box27773_0_gram6_left_eq box27773_0_gram6_right_eq box27773_0_gram7_checked box27773_0_gram10_checked

def box27773_0_gram4 : Tree 12 := .split 0 0x0 1 2 (47325571550626) box27773_0_gram5 box27773_0_gram6
private theorem box27773_0_gram4_checked : box27773_0_gram4.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_0_gram4_run box27773_0_gram4_left_eq box27773_0_gram4_right_eq box27773_0_gram5_checked box27773_0_gram6_checked

def box27773_0_gram2 : Tree 12 := .split 2 0xa2878271 0 5 (64902393225976) box27773_0_gram3 box27773_0_gram4
private theorem box27773_0_gram2_checked : box27773_0_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_0_gram2_run box27773_0_gram2_left_eq box27773_0_gram2_right_eq box27773_0_gram3_checked box27773_0_gram4_checked

private def box27773_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram1_right.bind (run row27773Orientation.signs 29 0xa083a321a281827173213210a28363724372607276428132a3218021702121303210a28370328271425182312130521032102130321021303210))).map Grid.toRows)
private def box27773_0_gram13_run0 : Option (Grid 12) := box27773_0_gram13_run0Rows.map Grid.ofRows
private theorem box27773_0_gram13_run0_eq : (box27773_0_gram1_right.bind (run row27773Orientation.signs 29 0xa083a321a281827173213210a28363724372607276428132a3218021702121303210a28370328271425182312130521032102130321021303210)) = box27773_0_gram13_run0 := by decide +kernel

private theorem box27773_0_gram13_run : box27773_0_gram1_right.bind (run row27773Orientation.signs 29 0xa083a321a281827173213210a28363724372607276428132a3218021702121303210a28370328271425182312130521032102130321021303210) = box27773_0_gram13_run0 :=
  box27773_0_gram13_run0_eq

private def box27773_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram13_run0 0 0 0 5 (64902393225976) false).map Grid.toRows)
private def box27773_0_gram13_left : Option (Grid 12) := box27773_0_gram13_leftRows.map Grid.ofRows
private theorem box27773_0_gram13_left_eq : splitChild? row27773Orientation.signs box27773_0_gram13_run0 0 0 0 5 (64902393225976) false = box27773_0_gram13_left := by decide +kernel

private def box27773_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram13_run0 0 0 0 5 (64902393225976) true).map Grid.toRows)
private def box27773_0_gram13_right : Option (Grid 12) := box27773_0_gram13_rightRows.map Grid.ofRows
private theorem box27773_0_gram13_right_eq : splitChild? row27773Orientation.signs box27773_0_gram13_run0 0 0 0 5 (64902393225976) true = box27773_0_gram13_right := by decide +kernel

private def box27773_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram13_left.bind (run row27773Orientation.signs 32 0x40a9a9b6a476a674a764a064a0837632a3216321a950a450964096baa6b961a7a9b6a2b6a06560a4a674b264a083905360727632a7814031a3217021a9509650a450435096409540a475a2657154905363526042753243514251a05140315321435095405210))).map Grid.toRows)
private def box27773_0_gram14_run0 : Option (Grid 12) := box27773_0_gram14_run0Rows.map Grid.ofRows
private theorem box27773_0_gram14_run0_eq : (box27773_0_gram13_left.bind (run row27773Orientation.signs 32 0x40a9a9b6a476a674a764a064a0837632a3216321a950a450964096baa6b961a7a9b6a2b6a06560a4a674b264a083905360727632a7814031a3217021a9509650a450435096409540a475a2657154905363526042753243514251a05140315321435095405210)) = box27773_0_gram14_run0 := by decide +kernel

private def box27773_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram14_run0.bind (run row27773Orientation.signs 19 0x40a9a9b6a476a674a764a064a0837632a3216321a950a450964096baa6b961a7a9b6a2b6a065))).map Grid.toRows)
private def box27773_0_gram14_run32 : Option (Grid 12) := box27773_0_gram14_run32Rows.map Grid.ofRows
private theorem box27773_0_gram14_run32_eq : (box27773_0_gram14_run0.bind (run row27773Orientation.signs 19 0x40a9a9b6a476a674a764a064a0837632a3216321a950a450964096baa6b961a7a9b6a2b6a065)) = box27773_0_gram14_run32 := by decide +kernel

private theorem box27773_0_gram14_run : box27773_0_gram13_left.bind (run row27773Orientation.signs 51 0x40a9a9b6a476a674a764a064a0837632a3216321a950a450964096baa6b961a7a9b6a2b6a06560a4a674b264a083905360727632a7814031a3217021a9509650a450435096409540a475a2657154905363526042753243514251a05140315321435095405210) = box27773_0_gram14_run32 :=
  run_from_eq row27773Orientation.signs 32 19 0x40a9a9b6a476a674a764a064a0837632a3216321a950a450964096baa6b961a7a9b6a2b6a06560a4a674b264a083905360727632a7814031a3217021a9509650a450435096409540a475a2657154905363526042753243514251a05140315321435095405210 box27773_0_gram14_run0_eq (box27773_0_gram14_run32_eq)

def box27773_0_gram14 : Tree 12 := .close 51 0x40a9a9b6a476a674a764a064a0837632a3216321a950a450964096baa6b961a7a9b6a2b6a06560a4a674b264a083905360727632a7814031a3217021a9509650a450435096409540a475a2657154905363526042753243514251a05140315321435095405210
private theorem box27773_0_gram14_checked : box27773_0_gram14.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box27773_0_gram14_run (by decide +kernel)

private def box27773_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram13_right.bind (run row27773Orientation.signs 11 0xa281813282a1a265a621a265a6406042425140515210))).map Grid.toRows)
private def box27773_0_gram15_run0 : Option (Grid 12) := box27773_0_gram15_run0Rows.map Grid.ofRows
private theorem box27773_0_gram15_run0_eq : (box27773_0_gram13_right.bind (run row27773Orientation.signs 11 0xa281813282a1a265a621a265a6406042425140515210)) = box27773_0_gram15_run0 := by decide +kernel

private theorem box27773_0_gram15_run : box27773_0_gram13_right.bind (run row27773Orientation.signs 11 0xa281813282a1a265a621a265a6406042425140515210) = box27773_0_gram15_run0 :=
  box27773_0_gram15_run0_eq

private def box27773_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram15_run0 0 0 0 5 (88111547529221) false).map Grid.toRows)
private def box27773_0_gram15_left : Option (Grid 12) := box27773_0_gram15_leftRows.map Grid.ofRows
private theorem box27773_0_gram15_left_eq : splitChild? row27773Orientation.signs box27773_0_gram15_run0 0 0 0 5 (88111547529221) false = box27773_0_gram15_left := by decide +kernel

private def box27773_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram15_run0 0 0 0 5 (88111547529221) true).map Grid.toRows)
private def box27773_0_gram15_right : Option (Grid 12) := box27773_0_gram15_rightRows.map Grid.ofRows
private theorem box27773_0_gram15_right_eq : splitChild? row27773Orientation.signs box27773_0_gram15_run0 0 0 0 5 (88111547529221) true = box27773_0_gram15_right := by decide +kernel

private def box27773_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram15_left.bind (run row27773Orientation.signs 3 0x21a8a2655210))).map Grid.toRows)
private def box27773_0_gram16_run0 : Option (Grid 12) := box27773_0_gram16_run0Rows.map Grid.ofRows
private theorem box27773_0_gram16_run0_eq : (box27773_0_gram15_left.bind (run row27773Orientation.signs 3 0x21a8a2655210)) = box27773_0_gram16_run0 := by decide +kernel

private theorem box27773_0_gram16_run : box27773_0_gram15_left.bind (run row27773Orientation.signs 3 0x21a8a2655210) = box27773_0_gram16_run0 :=
  box27773_0_gram16_run0_eq

def box27773_0_gram16 : Tree 12 := .close 3 0x21a8a2655210
private theorem box27773_0_gram16_checked : box27773_0_gram16.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box27773_0_gram16_run (by decide +kernel)

private def box27773_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram15_right.bind (run row27773Orientation.signs 3 0xa16261525210))).map Grid.toRows)
private def box27773_0_gram17_run0 : Option (Grid 12) := box27773_0_gram17_run0Rows.map Grid.ofRows
private theorem box27773_0_gram17_run0_eq : (box27773_0_gram15_right.bind (run row27773Orientation.signs 3 0xa16261525210)) = box27773_0_gram17_run0 := by decide +kernel

private theorem box27773_0_gram17_run : box27773_0_gram15_right.bind (run row27773Orientation.signs 3 0xa16261525210) = box27773_0_gram17_run0 :=
  box27773_0_gram17_run0_eq

def box27773_0_gram17 : Tree 12 := .close 3 0xa16261525210
private theorem box27773_0_gram17_checked : box27773_0_gram17.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27773_0_gram17_run (by decide +kernel)

def box27773_0_gram15 : Tree 12 := .split 11 0xa281813282a1a265a621a265a6406042425140515210 0 5 (88111547529221) box27773_0_gram16 box27773_0_gram17
private theorem box27773_0_gram15_checked : box27773_0_gram15.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box27773_0_gram15_run box27773_0_gram15_left_eq box27773_0_gram15_right_eq box27773_0_gram16_checked box27773_0_gram17_checked

def box27773_0_gram13 : Tree 12 := .split 29 0xa083a321a281827173213210a28363724372607276428132a3218021702121303210a28370328271425182312130521032102130321021303210 0 5 (64902393225976) box27773_0_gram14 box27773_0_gram15
private theorem box27773_0_gram13_checked : box27773_0_gram13.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_0_gram13_run box27773_0_gram13_left_eq box27773_0_gram13_right_eq box27773_0_gram14_checked box27773_0_gram15_checked

def box27773_0_gram1 : Tree 12 := .split 0 0x0 1 2 (81041265027343) box27773_0_gram2 box27773_0_gram13
private theorem box27773_0_gram1_checked : box27773_0_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_0_gram1_run box27773_0_gram1_left_eq box27773_0_gram1_right_eq box27773_0_gram2_checked box27773_0_gram13_checked

private theorem box27773_0_gram18_run : box27773_0_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_0_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_0_gram0_right

private def box27773_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram0_right 0 0 1 2 (81041265027343) false).map Grid.toRows)
private def box27773_0_gram18_left : Option (Grid 12) := box27773_0_gram18_leftRows.map Grid.ofRows
private theorem box27773_0_gram18_left_eq : splitChild? row27773Orientation.signs box27773_0_gram0_right 0 0 1 2 (81041265027343) false = box27773_0_gram18_left := by decide +kernel

private def box27773_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram0_right 0 0 1 2 (81041265027343) true).map Grid.toRows)
private def box27773_0_gram18_right : Option (Grid 12) := box27773_0_gram18_rightRows.map Grid.ofRows
private theorem box27773_0_gram18_right_eq : splitChild? row27773Orientation.signs box27773_0_gram0_right 0 0 1 2 (81041265027343) true = box27773_0_gram18_right := by decide +kernel

private def box27773_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram18_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_0_gram19_run0 : Option (Grid 12) := box27773_0_gram19_run0Rows.map Grid.ofRows
private theorem box27773_0_gram19_run0_eq : (box27773_0_gram18_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_0_gram19_run0 := by decide +kernel

private theorem box27773_0_gram19_run : box27773_0_gram18_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_0_gram19_run0 :=
  box27773_0_gram19_run0_eq

private def box27773_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram19_run0 0 0 0 5 (157739010438956) false).map Grid.toRows)
private def box27773_0_gram19_left : Option (Grid 12) := box27773_0_gram19_leftRows.map Grid.ofRows
private theorem box27773_0_gram19_left_eq : splitChild? row27773Orientation.signs box27773_0_gram19_run0 0 0 0 5 (157739010438956) false = box27773_0_gram19_left := by decide +kernel

private def box27773_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram19_run0 0 0 0 5 (157739010438956) true).map Grid.toRows)
private def box27773_0_gram19_right : Option (Grid 12) := box27773_0_gram19_rightRows.map Grid.ofRows
private theorem box27773_0_gram19_right_eq : splitChild? row27773Orientation.signs box27773_0_gram19_run0 0 0 0 5 (157739010438956) true = box27773_0_gram19_right := by decide +kernel

private def box27773_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram19_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_0_gram20_run0 : Option (Grid 12) := box27773_0_gram20_run0Rows.map Grid.ofRows
private theorem box27773_0_gram20_run0_eq : (box27773_0_gram19_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_0_gram20_run0 := by decide +kernel

private theorem box27773_0_gram20_run : box27773_0_gram19_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_0_gram20_run0 :=
  box27773_0_gram20_run0_eq

private def box27773_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram20_run0 0 0 1 2 (47325571550626) false).map Grid.toRows)
private def box27773_0_gram20_left : Option (Grid 12) := box27773_0_gram20_leftRows.map Grid.ofRows
private theorem box27773_0_gram20_left_eq : splitChild? row27773Orientation.signs box27773_0_gram20_run0 0 0 1 2 (47325571550626) false = box27773_0_gram20_left := by decide +kernel

private def box27773_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram20_run0 0 0 1 2 (47325571550626) true).map Grid.toRows)
private def box27773_0_gram20_right : Option (Grid 12) := box27773_0_gram20_rightRows.map Grid.ofRows
private theorem box27773_0_gram20_right_eq : splitChild? row27773Orientation.signs box27773_0_gram20_run0 0 0 1 2 (47325571550626) true = box27773_0_gram20_right := by decide +kernel

private def box27773_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram20_left.bind (run row27773Orientation.signs 7 0xa021b2647642a281827160214210))).map Grid.toRows)
private def box27773_0_gram21_run0 : Option (Grid 12) := box27773_0_gram21_run0Rows.map Grid.ofRows
private theorem box27773_0_gram21_run0_eq : (box27773_0_gram20_left.bind (run row27773Orientation.signs 7 0xa021b2647642a281827160214210)) = box27773_0_gram21_run0 := by decide +kernel

private theorem box27773_0_gram21_run : box27773_0_gram20_left.bind (run row27773Orientation.signs 7 0xa021b2647642a281827160214210) = box27773_0_gram21_run0 :=
  box27773_0_gram21_run0_eq

private def box27773_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram21_run0 0 0 0 5 (134529856135711) false).map Grid.toRows)
private def box27773_0_gram21_left : Option (Grid 12) := box27773_0_gram21_leftRows.map Grid.ofRows
private theorem box27773_0_gram21_left_eq : splitChild? row27773Orientation.signs box27773_0_gram21_run0 0 0 0 5 (134529856135711) false = box27773_0_gram21_left := by decide +kernel

private def box27773_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram21_run0 0 0 0 5 (134529856135711) true).map Grid.toRows)
private def box27773_0_gram21_right : Option (Grid 12) := box27773_0_gram21_rightRows.map Grid.ofRows
private theorem box27773_0_gram21_right_eq : splitChild? row27773Orientation.signs box27773_0_gram21_run0 0 0 0 5 (134529856135711) true = box27773_0_gram21_right := by decide +kernel

private def box27773_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram21_left.bind (run row27773Orientation.signs 32 0x706276a170a1a7816051a6217621a0216150a165a06561a26072813282a170a1a781a28182716051a0216150a2b6a165a06561a26072813282a170a1a781a28182716051a721a621a0216150a2b660a5a165a06561a26072813282a170a1a781a281a621a0216150a2b660a5a06582716051a640a065b26461a28132a2818271a421a6404210a265a0658132a6714051325061505210))).map Grid.toRows)
private def box27773_0_gram22_run0 : Option (Grid 12) := box27773_0_gram22_run0Rows.map Grid.ofRows
private theorem box27773_0_gram22_run0_eq : (box27773_0_gram21_left.bind (run row27773Orientation.signs 32 0x706276a170a1a7816051a6217621a0216150a165a06561a26072813282a170a1a781a28182716051a0216150a2b6a165a06561a26072813282a170a1a781a28182716051a721a621a0216150a2b660a5a165a06561a26072813282a170a1a781a281a621a0216150a2b660a5a06582716051a640a065b26461a28132a2818271a421a6404210a265a0658132a6714051325061505210)) = box27773_0_gram22_run0 := by decide +kernel

private def box27773_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram22_run0.bind (run row27773Orientation.signs 32 0x706276a170a1a7816051a6217621a0216150a165a06561a26072813282a170a1a781a28182716051a0216150a2b6a165a06561a26072813282a170a1a781a28182716051a721a621a0216150a2b660a5a165a06561a2))).map Grid.toRows)
private def box27773_0_gram22_run32 : Option (Grid 12) := box27773_0_gram22_run32Rows.map Grid.ofRows
private theorem box27773_0_gram22_run32_eq : (box27773_0_gram22_run0.bind (run row27773Orientation.signs 32 0x706276a170a1a7816051a6217621a0216150a165a06561a26072813282a170a1a781a28182716051a0216150a2b6a165a06561a26072813282a170a1a781a28182716051a721a621a0216150a2b660a5a165a06561a2)) = box27773_0_gram22_run32 := by decide +kernel

private def box27773_0_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram22_run32.bind (run row27773Orientation.signs 11 0x706276a170a1a7816051a6217621a0216150a165a065))).map Grid.toRows)
private def box27773_0_gram22_run64 : Option (Grid 12) := box27773_0_gram22_run64Rows.map Grid.ofRows
private theorem box27773_0_gram22_run64_eq : (box27773_0_gram22_run32.bind (run row27773Orientation.signs 11 0x706276a170a1a7816051a6217621a0216150a165a065)) = box27773_0_gram22_run64 := by decide +kernel

private theorem box27773_0_gram22_run : box27773_0_gram21_left.bind (run row27773Orientation.signs 75 0x706276a170a1a7816051a6217621a0216150a165a06561a26072813282a170a1a781a28182716051a0216150a2b6a165a06561a26072813282a170a1a781a28182716051a721a621a0216150a2b660a5a165a06561a26072813282a170a1a781a281a621a0216150a2b660a5a06582716051a640a065b26461a28132a2818271a421a6404210a265a0658132a6714051325061505210) = box27773_0_gram22_run64 :=
  run_from_eq row27773Orientation.signs 32 43 0x706276a170a1a7816051a6217621a0216150a165a06561a26072813282a170a1a781a28182716051a0216150a2b6a165a06561a26072813282a170a1a781a28182716051a721a621a0216150a2b660a5a165a06561a26072813282a170a1a781a281a621a0216150a2b660a5a06582716051a640a065b26461a28132a2818271a421a6404210a265a0658132a6714051325061505210 box27773_0_gram22_run0_eq (run_from_eq row27773Orientation.signs 32 11 0x706276a170a1a7816051a6217621a0216150a165a06561a26072813282a170a1a781a28182716051a0216150a2b6a165a06561a26072813282a170a1a781a28182716051a721a621a0216150a2b660a5a165a06561a2 box27773_0_gram22_run32_eq (box27773_0_gram22_run64_eq))

def box27773_0_gram22 : Tree 12 := .close 75 0x706276a170a1a7816051a6217621a0216150a165a06561a26072813282a170a1a781a28182716051a0216150a2b6a165a06561a26072813282a170a1a781a28182716051a721a621a0216150a2b660a5a165a06561a26072813282a170a1a781a281a621a0216150a2b660a5a06582716051a640a065b26461a28132a2818271a421a6404210a265a0658132a6714051325061505210
private theorem box27773_0_gram22_checked : box27773_0_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box27773_0_gram22_run (by decide +kernel)

private def box27773_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram21_right.bind (run row27773Orientation.signs 27 0x706276a170a1a781605176216150a165a06561a2a2616051a6216150a2b661a26051a621a2b6b26461a24210a2b6a671405176216150))).map Grid.toRows)
private def box27773_0_gram23_run0 : Option (Grid 12) := box27773_0_gram23_run0Rows.map Grid.ofRows
private theorem box27773_0_gram23_run0_eq : (box27773_0_gram21_right.bind (run row27773Orientation.signs 27 0x706276a170a1a781605176216150a165a06561a2a2616051a6216150a2b661a26051a621a2b6b26461a24210a2b6a671405176216150)) = box27773_0_gram23_run0 := by decide +kernel

private theorem box27773_0_gram23_run : box27773_0_gram21_right.bind (run row27773Orientation.signs 27 0x706276a170a1a781605176216150a165a06561a2a2616051a6216150a2b661a26051a621a2b6b26461a24210a2b6a671405176216150) = box27773_0_gram23_run0 :=
  box27773_0_gram23_run0_eq

def box27773_0_gram23 : Tree 12 := .close 27 0x706276a170a1a781605176216150a165a06561a2a2616051a6216150a2b661a26051a621a2b6b26461a24210a2b6a671405176216150
private theorem box27773_0_gram23_checked : box27773_0_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box27773_0_gram23_run (by decide +kernel)

def box27773_0_gram21 : Tree 12 := .split 7 0xa021b2647642a281827160214210 0 5 (134529856135711) box27773_0_gram22 box27773_0_gram23
private theorem box27773_0_gram21_checked : box27773_0_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box27773_0_gram21_run box27773_0_gram21_left_eq box27773_0_gram21_right_eq box27773_0_gram22_checked box27773_0_gram23_checked

private def box27773_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram20_right.bind (run row27773Orientation.signs 4 0x7642a27142513210))).map Grid.toRows)
private def box27773_0_gram24_run0 : Option (Grid 12) := box27773_0_gram24_run0Rows.map Grid.ofRows
private theorem box27773_0_gram24_run0_eq : (box27773_0_gram20_right.bind (run row27773Orientation.signs 4 0x7642a27142513210)) = box27773_0_gram24_run0 := by decide +kernel

private theorem box27773_0_gram24_run : box27773_0_gram20_right.bind (run row27773Orientation.signs 4 0x7642a27142513210) = box27773_0_gram24_run0 :=
  box27773_0_gram24_run0_eq

private def box27773_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram24_run0 0 0 0 5 (134529856135711) false).map Grid.toRows)
private def box27773_0_gram24_left : Option (Grid 12) := box27773_0_gram24_leftRows.map Grid.ofRows
private theorem box27773_0_gram24_left_eq : splitChild? row27773Orientation.signs box27773_0_gram24_run0 0 0 0 5 (134529856135711) false = box27773_0_gram24_left := by decide +kernel

private def box27773_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram24_run0 0 0 0 5 (134529856135711) true).map Grid.toRows)
private def box27773_0_gram24_right : Option (Grid 12) := box27773_0_gram24_rightRows.map Grid.ofRows
private theorem box27773_0_gram24_right_eq : splitChild? row27773Orientation.signs box27773_0_gram24_run0 0 0 0 5 (134529856135711) true = box27773_0_gram24_right := by decide +kernel

private def box27773_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram24_left.bind (run row27773Orientation.signs 12 0x216561a2a27171a2a18282a1a265a6717621615060525210))).map Grid.toRows)
private def box27773_0_gram25_run0 : Option (Grid 12) := box27773_0_gram25_run0Rows.map Grid.ofRows
private theorem box27773_0_gram25_run0_eq : (box27773_0_gram24_left.bind (run row27773Orientation.signs 12 0x216561a2a27171a2a18282a1a265a6717621615060525210)) = box27773_0_gram25_run0 := by decide +kernel

private theorem box27773_0_gram25_run : box27773_0_gram24_left.bind (run row27773Orientation.signs 12 0x216561a2a27171a2a18282a1a265a6717621615060525210) = box27773_0_gram25_run0 :=
  box27773_0_gram25_run0_eq

def box27773_0_gram25 : Tree 12 := .close 12 0x216561a2a27171a2a18282a1a265a6717621615060525210
private theorem box27773_0_gram25_checked : box27773_0_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box27773_0_gram25_run (by decide +kernel)

private def box27773_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram24_right.bind (run row27773Orientation.signs 19 0xa72121a8a265524353414231a62143904310a26590536152a671405143506150954053105210))).map Grid.toRows)
private def box27773_0_gram26_run0 : Option (Grid 12) := box27773_0_gram26_run0Rows.map Grid.ofRows
private theorem box27773_0_gram26_run0_eq : (box27773_0_gram24_right.bind (run row27773Orientation.signs 19 0xa72121a8a265524353414231a62143904310a26590536152a671405143506150954053105210)) = box27773_0_gram26_run0 := by decide +kernel

private theorem box27773_0_gram26_run : box27773_0_gram24_right.bind (run row27773Orientation.signs 19 0xa72121a8a265524353414231a62143904310a26590536152a671405143506150954053105210) = box27773_0_gram26_run0 :=
  box27773_0_gram26_run0_eq

def box27773_0_gram26 : Tree 12 := .close 19 0xa72121a8a265524353414231a62143904310a26590536152a671405143506150954053105210
private theorem box27773_0_gram26_checked : box27773_0_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box27773_0_gram26_run (by decide +kernel)

def box27773_0_gram24 : Tree 12 := .split 4 0x7642a27142513210 0 5 (134529856135711) box27773_0_gram25 box27773_0_gram26
private theorem box27773_0_gram24_checked : box27773_0_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box27773_0_gram24_run box27773_0_gram24_left_eq box27773_0_gram24_right_eq box27773_0_gram25_checked box27773_0_gram26_checked

def box27773_0_gram20 : Tree 12 := .split 1 0x4051 1 2 (47325571550626) box27773_0_gram21 box27773_0_gram24
private theorem box27773_0_gram20_checked : box27773_0_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box27773_0_gram20_run box27773_0_gram20_left_eq box27773_0_gram20_right_eq box27773_0_gram21_checked box27773_0_gram24_checked

private def box27773_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram19_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_0_gram27_run0 : Option (Grid 12) := box27773_0_gram27_run0Rows.map Grid.ofRows
private theorem box27773_0_gram27_run0_eq : (box27773_0_gram19_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_0_gram27_run0 := by decide +kernel

private theorem box27773_0_gram27_run : box27773_0_gram19_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_0_gram27_run0 :=
  box27773_0_gram27_run0_eq

private def box27773_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram27_run0 0 0 1 2 (47325571550626) false).map Grid.toRows)
private def box27773_0_gram27_left : Option (Grid 12) := box27773_0_gram27_leftRows.map Grid.ofRows
private theorem box27773_0_gram27_left_eq : splitChild? row27773Orientation.signs box27773_0_gram27_run0 0 0 1 2 (47325571550626) false = box27773_0_gram27_left := by decide +kernel

private def box27773_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram27_run0 0 0 1 2 (47325571550626) true).map Grid.toRows)
private def box27773_0_gram27_right : Option (Grid 12) := box27773_0_gram27_rightRows.map Grid.ofRows
private theorem box27773_0_gram27_right_eq : splitChild? row27773Orientation.signs box27773_0_gram27_run0 0 0 1 2 (47325571550626) true = box27773_0_gram27_right := by decide +kernel

private theorem box27773_0_gram28_run : box27773_0_gram27_left.bind (run row27773Orientation.signs 0 0x0) = box27773_0_gram27_left :=
  run_from_zero row27773Orientation.signs 0 box27773_0_gram27_left

private def box27773_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram27_left 0 0 0 5 (180948164742201) false).map Grid.toRows)
private def box27773_0_gram28_left : Option (Grid 12) := box27773_0_gram28_leftRows.map Grid.ofRows
private theorem box27773_0_gram28_left_eq : splitChild? row27773Orientation.signs box27773_0_gram27_left 0 0 0 5 (180948164742201) false = box27773_0_gram28_left := by decide +kernel

private def box27773_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_0_gram27_left 0 0 0 5 (180948164742201) true).map Grid.toRows)
private def box27773_0_gram28_right : Option (Grid 12) := box27773_0_gram28_rightRows.map Grid.ofRows
private theorem box27773_0_gram28_right_eq : splitChild? row27773Orientation.signs box27773_0_gram27_left 0 0 0 5 (180948164742201) true = box27773_0_gram28_right := by decide +kernel

private def box27773_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram28_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_0_gram29_run0 : Option (Grid 12) := box27773_0_gram29_run0Rows.map Grid.ofRows
private theorem box27773_0_gram29_run0_eq : (box27773_0_gram28_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_0_gram29_run0 := by decide +kernel

private theorem box27773_0_gram29_run : box27773_0_gram28_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_0_gram29_run0 :=
  box27773_0_gram29_run0_eq

def box27773_0_gram29 : Tree 12 := .close 3 0x304143505310
private theorem box27773_0_gram29_checked : box27773_0_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box27773_0_gram29_run (by decide +kernel)

private def box27773_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram28_right.bind (run row27773Orientation.signs 3 0x543143505340))).map Grid.toRows)
private def box27773_0_gram30_run0 : Option (Grid 12) := box27773_0_gram30_run0Rows.map Grid.ofRows
private theorem box27773_0_gram30_run0_eq : (box27773_0_gram28_right.bind (run row27773Orientation.signs 3 0x543143505340)) = box27773_0_gram30_run0 := by decide +kernel

private theorem box27773_0_gram30_run : box27773_0_gram28_right.bind (run row27773Orientation.signs 3 0x543143505340) = box27773_0_gram30_run0 :=
  box27773_0_gram30_run0_eq

def box27773_0_gram30 : Tree 12 := .close 3 0x543143505340
private theorem box27773_0_gram30_checked : box27773_0_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box27773_0_gram30_run (by decide +kernel)

def box27773_0_gram28 : Tree 12 := .split 0 0x0 0 5 (180948164742201) box27773_0_gram29 box27773_0_gram30
private theorem box27773_0_gram28_checked : box27773_0_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box27773_0_gram28_run box27773_0_gram28_left_eq box27773_0_gram28_right_eq box27773_0_gram29_checked box27773_0_gram30_checked

private def box27773_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram27_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_0_gram31_run0 : Option (Grid 12) := box27773_0_gram31_run0Rows.map Grid.ofRows
private theorem box27773_0_gram31_run0_eq : (box27773_0_gram27_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_0_gram31_run0 := by decide +kernel

private theorem box27773_0_gram31_run : box27773_0_gram27_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_0_gram31_run0 :=
  box27773_0_gram31_run0_eq

def box27773_0_gram31 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_0_gram31_checked : box27773_0_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box27773_0_gram31_run (by decide +kernel)

def box27773_0_gram27 : Tree 12 := .split 2 0x43904051 1 2 (47325571550626) box27773_0_gram28 box27773_0_gram31
private theorem box27773_0_gram27_checked : box27773_0_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box27773_0_gram27_run box27773_0_gram27_left_eq box27773_0_gram27_right_eq box27773_0_gram28_checked box27773_0_gram31_checked

def box27773_0_gram19 : Tree 12 := .split 2 0xa2878271 0 5 (157739010438956) box27773_0_gram20 box27773_0_gram27
private theorem box27773_0_gram19_checked : box27773_0_gram19.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27773_0_gram19_run box27773_0_gram19_left_eq box27773_0_gram19_right_eq box27773_0_gram20_checked box27773_0_gram27_checked

private def box27773_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram18_right.bind (run row27773Orientation.signs 32 0x618286726172813286a182a18231a6212130321086a576a5a1756175a265615285327532a6718571a27152417621213052103210615276427532a25173215021213052103210))).map Grid.toRows)
private def box27773_0_gram32_run0 : Option (Grid 12) := box27773_0_gram32_run0Rows.map Grid.ofRows
private theorem box27773_0_gram32_run0_eq : (box27773_0_gram18_right.bind (run row27773Orientation.signs 32 0x618286726172813286a182a18231a6212130321086a576a5a1756175a265615285327532a6718571a27152417621213052103210615276427532a25173215021213052103210)) = box27773_0_gram32_run0 := by decide +kernel

private def box27773_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_0_gram32_run0.bind (run row27773Orientation.signs 3 0x618286726172))).map Grid.toRows)
private def box27773_0_gram32_run32 : Option (Grid 12) := box27773_0_gram32_run32Rows.map Grid.ofRows
private theorem box27773_0_gram32_run32_eq : (box27773_0_gram32_run0.bind (run row27773Orientation.signs 3 0x618286726172)) = box27773_0_gram32_run32 := by decide +kernel

private theorem box27773_0_gram32_run : box27773_0_gram18_right.bind (run row27773Orientation.signs 35 0x618286726172813286a182a18231a6212130321086a576a5a1756175a265615285327532a6718571a27152417621213052103210615276427532a25173215021213052103210) = box27773_0_gram32_run32 :=
  run_from_eq row27773Orientation.signs 32 3 0x618286726172813286a182a18231a6212130321086a576a5a1756175a265615285327532a6718571a27152417621213052103210615276427532a25173215021213052103210 box27773_0_gram32_run0_eq (box27773_0_gram32_run32_eq)

def box27773_0_gram32 : Tree 12 := .close 35 0x618286726172813286a182a18231a6212130321086a576a5a1756175a265615285327532a6718571a27152417621213052103210615276427532a25173215021213052103210
private theorem box27773_0_gram32_checked : box27773_0_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box27773_0_gram32_run (by decide +kernel)

def box27773_0_gram18 : Tree 12 := .split 0 0x0 1 2 (81041265027343) box27773_0_gram19 box27773_0_gram32
private theorem box27773_0_gram18_checked : box27773_0_gram18.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_0_gram18_run box27773_0_gram18_left_eq box27773_0_gram18_right_eq box27773_0_gram19_checked box27773_0_gram32_checked

def box27773_0_gram0 : Tree 12 := .split 3 0xa78192402130 0 5 (111320701832466) box27773_0_gram1 box27773_0_gram18
private theorem box27773_0_gram0_checked : box27773_0_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_0_start = true :=
  Tree.checkToFrom_split_eq box27773_0_gram0_run box27773_0_gram0_left_eq box27773_0_gram0_right_eq box27773_0_gram1_checked box27773_0_gram18_checked

def box27773_0 : CoherenceTree 12 := .box box27773_0_gram0

theorem box27773_0_checked : box27773_0.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27773_0_gram0)
    box27773_0_start_eq box27773_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
