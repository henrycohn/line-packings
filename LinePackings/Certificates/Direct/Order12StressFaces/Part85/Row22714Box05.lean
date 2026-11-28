module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22714 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22714_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22714Pattern row22714Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box22714_5_start : Option (Grid 12) := box22714_5_startRows.map Grid.ofRows
private theorem box22714_5_start_eq : (some (angleStart row22714Pattern row22714Cuts (208959985835573, 209329421742506))) = box22714_5_start := by decide +kernel

private def box22714_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_start.bind (run row22714Orientation.signs 2 0x73827351))).map Grid.toRows)
private def box22714_5_gram0_run0 : Option (Grid 12) := box22714_5_gram0_run0Rows.map Grid.ofRows
private theorem box22714_5_gram0_run0_eq : (box22714_5_start.bind (run row22714Orientation.signs 2 0x73827351)) = box22714_5_gram0_run0 := by decide +kernel

private theorem box22714_5_gram0_run : box22714_5_start.bind (run row22714Orientation.signs 2 0x73827351) = box22714_5_gram0_run0 :=
  box22714_5_gram0_run0_eq

private def box22714_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_5_gram0_run0 0 0 1 2 (88609596467124) false).map Grid.toRows)
private def box22714_5_gram0_left : Option (Grid 12) := box22714_5_gram0_leftRows.map Grid.ofRows
private theorem box22714_5_gram0_left_eq : splitChild? row22714Orientation.signs box22714_5_gram0_run0 0 0 1 2 (88609596467124) false = box22714_5_gram0_left := by decide +kernel

private def box22714_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_5_gram0_run0 0 0 1 2 (88609596467124) true).map Grid.toRows)
private def box22714_5_gram0_right : Option (Grid 12) := box22714_5_gram0_rightRows.map Grid.ofRows
private theorem box22714_5_gram0_right_eq : splitChild? row22714Orientation.signs box22714_5_gram0_run0 0 0 1 2 (88609596467124) true = box22714_5_gram0_right := by decide +kernel

private def box22714_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram0_left.bind (run row22714Orientation.signs 32 0xa26571a4a732a13281328261a3217321a640a26581328261a051a621a26571a4a13281328261a621a26581328261a640a73281328261a051a62161526052a13281323210b287a395b175872173215321502121606052a321502121603210a382a1526052a821502121603210))).map Grid.toRows)
private def box22714_5_gram1_run0 : Option (Grid 12) := box22714_5_gram1_run0Rows.map Grid.ofRows
private theorem box22714_5_gram1_run0_eq : (box22714_5_gram0_left.bind (run row22714Orientation.signs 32 0xa26571a4a732a13281328261a3217321a640a26581328261a051a621a26571a4a13281328261a621a26581328261a640a73281328261a051a62161526052a13281323210b287a395b175872173215321502121606052a321502121603210a382a1526052a821502121603210)) = box22714_5_gram1_run0 := by decide +kernel

private def box22714_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram1_run0.bind (run row22714Orientation.signs 22 0xa26571a4a732a13281328261a3217321a640a26581328261a051a621a26571a4a13281328261a621a2658132))).map Grid.toRows)
private def box22714_5_gram1_run32 : Option (Grid 12) := box22714_5_gram1_run32Rows.map Grid.ofRows
private theorem box22714_5_gram1_run32_eq : (box22714_5_gram1_run0.bind (run row22714Orientation.signs 22 0xa26571a4a732a13281328261a3217321a640a26581328261a051a621a26571a4a13281328261a621a2658132)) = box22714_5_gram1_run32 := by decide +kernel

private theorem box22714_5_gram1_run : box22714_5_gram0_left.bind (run row22714Orientation.signs 54 0xa26571a4a732a13281328261a3217321a640a26581328261a051a621a26571a4a13281328261a621a26581328261a640a73281328261a051a62161526052a13281323210b287a395b175872173215321502121606052a321502121603210a382a1526052a821502121603210) = box22714_5_gram1_run32 :=
  run_from_eq row22714Orientation.signs 32 22 0xa26571a4a732a13281328261a3217321a640a26581328261a051a621a26571a4a13281328261a621a26581328261a640a73281328261a051a62161526052a13281323210b287a395b175872173215321502121606052a321502121603210a382a1526052a821502121603210 box22714_5_gram1_run0_eq (box22714_5_gram1_run32_eq)

private def box22714_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_5_gram1_run32 0 0 1 2 (75859603298768) false).map Grid.toRows)
private def box22714_5_gram1_left : Option (Grid 12) := box22714_5_gram1_leftRows.map Grid.ofRows
private theorem box22714_5_gram1_left_eq : splitChild? row22714Orientation.signs box22714_5_gram1_run32 0 0 1 2 (75859603298768) false = box22714_5_gram1_left := by decide +kernel

private def box22714_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_5_gram1_run32 0 0 1 2 (75859603298768) true).map Grid.toRows)
private def box22714_5_gram1_right : Option (Grid 12) := box22714_5_gram1_rightRows.map Grid.ofRows
private theorem box22714_5_gram1_right_eq : splitChild? row22714Orientation.signs box22714_5_gram1_run32 0 0 1 2 (75859603298768) true = box22714_5_gram1_right := by decide +kernel

private def box22714_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram1_left.bind (run row22714Orientation.signs 32 0xa17571a4a7b3b382a3827382a182a832a73275328132b2718261a3217321216087baa7b8a8b7a395a765a26571a4819398639163b18263526052a832a7327532a1328132876182613251a6418721a6217621a32153215021916021606120))).map Grid.toRows)
private def box22714_5_gram2_run0 : Option (Grid 12) := box22714_5_gram2_run0Rows.map Grid.ofRows
private theorem box22714_5_gram2_run0_eq : (box22714_5_gram1_left.bind (run row22714Orientation.signs 32 0xa17571a4a7b3b382a3827382a182a832a73275328132b2718261a3217321216087baa7b8a8b7a395a765a26571a4819398639163b18263526052a832a7327532a1328132876182613251a6418721a6217621a32153215021916021606120)) = box22714_5_gram2_run0 := by decide +kernel

private def box22714_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram2_run0.bind (run row22714Orientation.signs 15 0xa17571a4a7b3b382a3827382a182a832a73275328132b2718261a3217321))).map Grid.toRows)
private def box22714_5_gram2_run32 : Option (Grid 12) := box22714_5_gram2_run32Rows.map Grid.ofRows
private theorem box22714_5_gram2_run32_eq : (box22714_5_gram2_run0.bind (run row22714Orientation.signs 15 0xa17571a4a7b3b382a3827382a182a832a73275328132b2718261a3217321)) = box22714_5_gram2_run32 := by decide +kernel

private theorem box22714_5_gram2_run : box22714_5_gram1_left.bind (run row22714Orientation.signs 47 0xa17571a4a7b3b382a3827382a182a832a73275328132b2718261a3217321216087baa7b8a8b7a395a765a26571a4819398639163b18263526052a832a7327532a1328132876182613251a6418721a6217621a32153215021916021606120) = box22714_5_gram2_run32 :=
  run_from_eq row22714Orientation.signs 32 15 0xa17571a4a7b3b382a3827382a182a832a73275328132b2718261a3217321216087baa7b8a8b7a395a765a26571a4819398639163b18263526052a832a7327532a1328132876182613251a6418721a6217621a32153215021916021606120 box22714_5_gram2_run0_eq (box22714_5_gram2_run32_eq)

def box22714_5_gram2 : Tree 12 := .close 47 0xa17571a4a7b3b382a3827382a182a832a73275328132b2718261a3217321216087baa7b8a8b7a395a765a26571a4819398639163b18263526052a832a7327532a1328132876182613251a6418721a6217621a32153215021916021606120
private theorem box22714_5_gram2_checked : box22714_5_gram2.checkToFrom row22714Orientation.signs (fun _ => false) box22714_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box22714_5_gram2_run (by decide +kernel)

private def box22714_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram1_right.bind (run row22714Orientation.signs 32 0x872187baa7b8a8b771a4a182a832a73281328761826187baa7b8a8b7a26571a4a832a732813287618261a6418721a6217621a395a26571a46152a732a13281328261a621a321732153213210))).map Grid.toRows)
private def box22714_5_gram3_run0 : Option (Grid 12) := box22714_5_gram3_run0Rows.map Grid.ofRows
private theorem box22714_5_gram3_run0_eq : (box22714_5_gram1_right.bind (run row22714Orientation.signs 32 0x872187baa7b8a8b771a4a182a832a73281328761826187baa7b8a8b7a26571a4a832a732813287618261a6418721a6217621a395a26571a46152a732a13281328261a621a321732153213210)) = box22714_5_gram3_run0 := by decide +kernel

private def box22714_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram3_run0.bind (run row22714Orientation.signs 6 0x872187baa7b8a8b771a4a182))).map Grid.toRows)
private def box22714_5_gram3_run32 : Option (Grid 12) := box22714_5_gram3_run32Rows.map Grid.ofRows
private theorem box22714_5_gram3_run32_eq : (box22714_5_gram3_run0.bind (run row22714Orientation.signs 6 0x872187baa7b8a8b771a4a182)) = box22714_5_gram3_run32 := by decide +kernel

private theorem box22714_5_gram3_run : box22714_5_gram1_right.bind (run row22714Orientation.signs 38 0x872187baa7b8a8b771a4a182a832a73281328761826187baa7b8a8b7a26571a4a832a732813287618261a6418721a6217621a395a26571a46152a732a13281328261a621a321732153213210) = box22714_5_gram3_run32 :=
  run_from_eq row22714Orientation.signs 32 6 0x872187baa7b8a8b771a4a182a832a73281328761826187baa7b8a8b7a26571a4a832a732813287618261a6418721a6217621a395a26571a46152a732a13281328261a621a321732153213210 box22714_5_gram3_run0_eq (box22714_5_gram3_run32_eq)

def box22714_5_gram3 : Tree 12 := .close 38 0x872187baa7b8a8b771a4a182a832a73281328761826187baa7b8a8b7a26571a4a832a732813287618261a6418721a6217621a395a26571a46152a732a13281328261a621a321732153213210
private theorem box22714_5_gram3_checked : box22714_5_gram3.checkToFrom row22714Orientation.signs (fun _ => false) box22714_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box22714_5_gram3_run (by decide +kernel)

def box22714_5_gram1 : Tree 12 := .split 54 0xa26571a4a732a13281328261a3217321a640a26581328261a051a621a26571a4a13281328261a621a26581328261a640a73281328261a051a62161526052a13281323210b287a395b175872173215321502121606052a321502121603210a382a1526052a821502121603210 1 2 (75859603298768) box22714_5_gram2 box22714_5_gram3
private theorem box22714_5_gram1_checked : box22714_5_gram1.checkToFrom row22714Orientation.signs (fun _ => false) box22714_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box22714_5_gram1_run box22714_5_gram1_left_eq box22714_5_gram1_right_eq box22714_5_gram2_checked box22714_5_gram3_checked

private def box22714_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram0_right.bind (run row22714Orientation.signs 32 0xb382a3826152a832a13281328261a321916021303210b287a382a1328132826121303210a3826152813221303210a395b175849398634361a821872121306310321021303210))).map Grid.toRows)
private def box22714_5_gram4_run0 : Option (Grid 12) := box22714_5_gram4_run0Rows.map Grid.ofRows
private theorem box22714_5_gram4_run0_eq : (box22714_5_gram0_right.bind (run row22714Orientation.signs 32 0xb382a3826152a832a13281328261a321916021303210b287a382a1328132826121303210a3826152813221303210a395b175849398634361a821872121306310321021303210)) = box22714_5_gram4_run0 := by decide +kernel

private def box22714_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram4_run0.bind (run row22714Orientation.signs 3 0xb382a3826152))).map Grid.toRows)
private def box22714_5_gram4_run32 : Option (Grid 12) := box22714_5_gram4_run32Rows.map Grid.ofRows
private theorem box22714_5_gram4_run32_eq : (box22714_5_gram4_run0.bind (run row22714Orientation.signs 3 0xb382a3826152)) = box22714_5_gram4_run32 := by decide +kernel

private theorem box22714_5_gram4_run : box22714_5_gram0_right.bind (run row22714Orientation.signs 35 0xb382a3826152a832a13281328261a321916021303210b287a382a1328132826121303210a3826152813221303210a395b175849398634361a821872121306310321021303210) = box22714_5_gram4_run32 :=
  run_from_eq row22714Orientation.signs 32 3 0xb382a3826152a832a13281328261a321916021303210b287a382a1328132826121303210a3826152813221303210a395b175849398634361a821872121306310321021303210 box22714_5_gram4_run0_eq (box22714_5_gram4_run32_eq)

private def box22714_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_5_gram4_run32 0 0 1 2 (97816382596333) false).map Grid.toRows)
private def box22714_5_gram4_left : Option (Grid 12) := box22714_5_gram4_leftRows.map Grid.ofRows
private theorem box22714_5_gram4_left_eq : splitChild? row22714Orientation.signs box22714_5_gram4_run32 0 0 1 2 (97816382596333) false = box22714_5_gram4_left := by decide +kernel

private def box22714_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_5_gram4_run32 0 0 1 2 (97816382596333) true).map Grid.toRows)
private def box22714_5_gram4_right : Option (Grid 12) := box22714_5_gram4_rightRows.map Grid.ofRows
private theorem box22714_5_gram4_right_eq : splitChild? row22714Orientation.signs box22714_5_gram4_run32 0 0 1 2 (97816382596333) true = box22714_5_gram4_right := by decide +kernel

private def box22714_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram4_left.bind (run row22714Orientation.signs 32 0xa753a38273827562a35276817621732187baa7b8a2b8a8b771a4b273b382a732b27187618261a82176217321a39571a4a253b182a182a832a732813282617321b2879586a39571a49863a253a382a18263526152a832a7328532813282618721a321732153213210))).map Grid.toRows)
private def box22714_5_gram5_run0 : Option (Grid 12) := box22714_5_gram5_run0Rows.map Grid.ofRows
private theorem box22714_5_gram5_run0_eq : (box22714_5_gram4_left.bind (run row22714Orientation.signs 32 0xa753a38273827562a35276817621732187baa7b8a2b8a8b771a4b273b382a732b27187618261a82176217321a39571a4a253b182a182a832a732813282617321b2879586a39571a49863a253a382a18263526152a832a7328532813282618721a321732153213210)) = box22714_5_gram5_run0 := by decide +kernel

private def box22714_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram5_run0.bind (run row22714Orientation.signs 20 0xa753a38273827562a35276817621732187baa7b8a2b8a8b771a4b273b382a732b27187618261a821))).map Grid.toRows)
private def box22714_5_gram5_run32 : Option (Grid 12) := box22714_5_gram5_run32Rows.map Grid.ofRows
private theorem box22714_5_gram5_run32_eq : (box22714_5_gram5_run0.bind (run row22714Orientation.signs 20 0xa753a38273827562a35276817621732187baa7b8a2b8a8b771a4b273b382a732b27187618261a821)) = box22714_5_gram5_run32 := by decide +kernel

private theorem box22714_5_gram5_run : box22714_5_gram4_left.bind (run row22714Orientation.signs 52 0xa753a38273827562a35276817621732187baa7b8a2b8a8b771a4b273b382a732b27187618261a82176217321a39571a4a253b182a182a832a732813282617321b2879586a39571a49863a253a382a18263526152a832a7328532813282618721a321732153213210) = box22714_5_gram5_run32 :=
  run_from_eq row22714Orientation.signs 32 20 0xa753a38273827562a35276817621732187baa7b8a2b8a8b771a4b273b382a732b27187618261a82176217321a39571a4a253b182a182a832a732813282617321b2879586a39571a49863a253a382a18263526152a832a7328532813282618721a321732153213210 box22714_5_gram5_run0_eq (box22714_5_gram5_run32_eq)

def box22714_5_gram5 : Tree 12 := .close 52 0xa753a38273827562a35276817621732187baa7b8a2b8a8b771a4b273b382a732b27187618261a82176217321a39571a4a253b182a182a832a732813282617321b2879586a39571a49863a253a382a18263526152a832a7328532813282618721a321732153213210
private theorem box22714_5_gram5_checked : box22714_5_gram5.checkToFrom row22714Orientation.signs (fun _ => false) box22714_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box22714_5_gram5_run (by decide +kernel)

private def box22714_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram4_right.bind (run row22714Orientation.signs 32 0x85b787b5b573b382853275328761826176217321532121303210b5a99586b9857194b974a9749863a7539753b482a382916263526152a8328532753281324281846182619231a321732153218490649021303210b5a9b287958691867194b9839283908398639163b9539753a253b382a382635261526052b53285327532813282618721732153218021502121303210))).map Grid.toRows)
private def box22714_5_gram6_run0 : Option (Grid 12) := box22714_5_gram6_run0Rows.map Grid.ofRows
private theorem box22714_5_gram6_run0_eq : (box22714_5_gram4_right.bind (run row22714Orientation.signs 32 0x85b787b5b573b382853275328761826176217321532121303210b5a99586b9857194b974a9749863a7539753b482a382916263526152a8328532753281324281846182619231a321732153218490649021303210b5a9b287958691867194b9839283908398639163b9539753a253b382a382635261526052b53285327532813282618721732153218021502121303210)) = box22714_5_gram6_run0 := by decide +kernel

private def box22714_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram6_run0.bind (run row22714Orientation.signs 32 0x85b787b5b573b382853275328761826176217321532121303210b5a99586b9857194b974a9749863a7539753b482a382916263526152a8328532753281324281846182619231a3217321532184906490))).map Grid.toRows)
private def box22714_5_gram6_run32 : Option (Grid 12) := box22714_5_gram6_run32Rows.map Grid.ofRows
private theorem box22714_5_gram6_run32_eq : (box22714_5_gram6_run0.bind (run row22714Orientation.signs 32 0x85b787b5b573b382853275328761826176217321532121303210b5a99586b9857194b974a9749863a7539753b482a382916263526152a8328532753281324281846182619231a3217321532184906490)) = box22714_5_gram6_run32 := by decide +kernel

private def box22714_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_5_gram6_run32.bind (run row22714Orientation.signs 8 0x85b787b5b573b3828532753287618261))).map Grid.toRows)
private def box22714_5_gram6_run64 : Option (Grid 12) := box22714_5_gram6_run64Rows.map Grid.ofRows
private theorem box22714_5_gram6_run64_eq : (box22714_5_gram6_run32.bind (run row22714Orientation.signs 8 0x85b787b5b573b3828532753287618261)) = box22714_5_gram6_run64 := by decide +kernel

private theorem box22714_5_gram6_run : box22714_5_gram4_right.bind (run row22714Orientation.signs 72 0x85b787b5b573b382853275328761826176217321532121303210b5a99586b9857194b974a9749863a7539753b482a382916263526152a8328532753281324281846182619231a321732153218490649021303210b5a9b287958691867194b9839283908398639163b9539753a253b382a382635261526052b53285327532813282618721732153218021502121303210) = box22714_5_gram6_run64 :=
  run_from_eq row22714Orientation.signs 32 40 0x85b787b5b573b382853275328761826176217321532121303210b5a99586b9857194b974a9749863a7539753b482a382916263526152a8328532753281324281846182619231a321732153218490649021303210b5a9b287958691867194b9839283908398639163b9539753a253b382a382635261526052b53285327532813282618721732153218021502121303210 box22714_5_gram6_run0_eq (run_from_eq row22714Orientation.signs 32 8 0x85b787b5b573b382853275328761826176217321532121303210b5a99586b9857194b974a9749863a7539753b482a382916263526152a8328532753281324281846182619231a3217321532184906490 box22714_5_gram6_run32_eq (box22714_5_gram6_run64_eq))

def box22714_5_gram6 : Tree 12 := .close 72 0x85b787b5b573b382853275328761826176217321532121303210b5a99586b9857194b974a9749863a7539753b482a382916263526152a8328532753281324281846182619231a321732153218490649021303210b5a9b287958691867194b9839283908398639163b9539753a253b382a382635261526052b53285327532813282618721732153218021502121303210
private theorem box22714_5_gram6_checked : box22714_5_gram6.checkToFrom row22714Orientation.signs (fun _ => false) box22714_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box22714_5_gram6_run (by decide +kernel)

def box22714_5_gram4 : Tree 12 := .split 35 0xb382a3826152a832a13281328261a321916021303210b287a382a1328132826121303210a3826152813221303210a395b175849398634361a821872121306310321021303210 1 2 (97816382596333) box22714_5_gram5 box22714_5_gram6
private theorem box22714_5_gram4_checked : box22714_5_gram4.checkToFrom row22714Orientation.signs (fun _ => false) box22714_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22714_5_gram4_run box22714_5_gram4_left_eq box22714_5_gram4_right_eq box22714_5_gram5_checked box22714_5_gram6_checked

def box22714_5_gram0 : Tree 12 := .split 2 0x73827351 1 2 (88609596467124) box22714_5_gram1 box22714_5_gram4
private theorem box22714_5_gram0_checked : box22714_5_gram0.checkToFrom row22714Orientation.signs (fun _ => false) box22714_5_start = true :=
  Tree.checkToFrom_split_eq box22714_5_gram0_run box22714_5_gram0_left_eq box22714_5_gram0_right_eq box22714_5_gram1_checked box22714_5_gram4_checked

def box22714_5 : CoherenceTree 12 := .box box22714_5_gram0

theorem box22714_5_checked : box22714_5.withAngles row22714Pattern row22714Orientation.signs row22714Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22714Pattern) (s := row22714Orientation.signs) (cuts := row22714Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22714_5_gram0)
    box22714_5_start_eq box22714_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
