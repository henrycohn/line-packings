module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22714 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22714_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22714Pattern row22714Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box22714_4_start : Option (Grid 12) := box22714_4_startRows.map Grid.ofRows
private theorem box22714_4_start_eq : (some (angleStart row22714Pattern row22714Cuts (208221114021707, 208959985835573))) = box22714_4_start := by decide +kernel

private def box22714_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_start.bind (run row22714Orientation.signs 4 0x7382735121606410))).map Grid.toRows)
private def box22714_4_gram0_run0 : Option (Grid 12) := box22714_4_gram0_run0Rows.map Grid.ofRows
private theorem box22714_4_gram0_run0_eq : (box22714_4_start.bind (run row22714Orientation.signs 4 0x7382735121606410)) = box22714_4_gram0_run0 := by decide +kernel

private theorem box22714_4_gram0_run : box22714_4_start.bind (run row22714Orientation.signs 4 0x7382735121606410) = box22714_4_gram0_run0 :=
  box22714_4_gram0_run0_eq

private def box22714_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_4_gram0_run0 0 0 1 2 (87824753877627) false).map Grid.toRows)
private def box22714_4_gram0_left : Option (Grid 12) := box22714_4_gram0_leftRows.map Grid.ofRows
private theorem box22714_4_gram0_left_eq : splitChild? row22714Orientation.signs box22714_4_gram0_run0 0 0 1 2 (87824753877627) false = box22714_4_gram0_left := by decide +kernel

private def box22714_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_4_gram0_run0 0 0 1 2 (87824753877627) true).map Grid.toRows)
private def box22714_4_gram0_right : Option (Grid 12) := box22714_4_gram0_rightRows.map Grid.ofRows
private theorem box22714_4_gram0_right_eq : splitChild? row22714Orientation.signs box22714_4_gram0_run0 0 0 1 2 (87824753877627) true = box22714_4_gram0_right := by decide +kernel

private def box22714_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram0_left.bind (run row22714Orientation.signs 16 0x81328261a1328132a3213210a3952160a382a1526052a8215321502161203210))).map Grid.toRows)
private def box22714_4_gram1_run0 : Option (Grid 12) := box22714_4_gram1_run0Rows.map Grid.ofRows
private theorem box22714_4_gram1_run0_eq : (box22714_4_gram0_left.bind (run row22714Orientation.signs 16 0x81328261a1328132a3213210a3952160a382a1526052a8215321502161203210)) = box22714_4_gram1_run0 := by decide +kernel

private theorem box22714_4_gram1_run : box22714_4_gram0_left.bind (run row22714Orientation.signs 16 0x81328261a1328132a3213210a3952160a382a1526052a8215321502161203210) = box22714_4_gram1_run0 :=
  box22714_4_gram1_run0_eq

private def box22714_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_4_gram1_run0 0 0 1 2 (73303512488414) false).map Grid.toRows)
private def box22714_4_gram1_left : Option (Grid 12) := box22714_4_gram1_leftRows.map Grid.ofRows
private theorem box22714_4_gram1_left_eq : splitChild? row22714Orientation.signs box22714_4_gram1_run0 0 0 1 2 (73303512488414) false = box22714_4_gram1_left := by decide +kernel

private def box22714_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_4_gram1_run0 0 0 1 2 (73303512488414) true).map Grid.toRows)
private def box22714_4_gram1_right : Option (Grid 12) := box22714_4_gram1_rightRows.map Grid.ofRows
private theorem box22714_4_gram1_right_eq : splitChild? row22714Orientation.signs box22714_4_gram1_run0 0 0 1 2 (73303512488414) true = box22714_4_gram1_right := by decide +kernel

private def box22714_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram1_left.bind (run row22714Orientation.signs 27 0xa7b8a8b7a832a7328761826187217621a32173212160a395a26571a46052a732a132813282613251a641a621a3217321532150216120))).map Grid.toRows)
private def box22714_4_gram2_run0 : Option (Grid 12) := box22714_4_gram2_run0Rows.map Grid.ofRows
private theorem box22714_4_gram2_run0_eq : (box22714_4_gram1_left.bind (run row22714Orientation.signs 27 0xa7b8a8b7a832a7328761826187217621a32173212160a395a26571a46052a732a132813282613251a641a621a3217321532150216120)) = box22714_4_gram2_run0 := by decide +kernel

private theorem box22714_4_gram2_run : box22714_4_gram1_left.bind (run row22714Orientation.signs 27 0xa7b8a8b7a832a7328761826187217621a32173212160a395a26571a46052a732a132813282613251a641a621a3217321532150216120) = box22714_4_gram2_run0 :=
  box22714_4_gram2_run0_eq

def box22714_4_gram2 : Tree 12 := .close 27 0xa7b8a8b7a832a7328761826187217621a32173212160a395a26571a46052a732a132813282613251a641a621a3217321532150216120
private theorem box22714_4_gram2_checked : box22714_4_gram2.checkToFrom row22714Orientation.signs (fun _ => false) box22714_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box22714_4_gram2_run (by decide +kernel)

private def box22714_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram1_right.bind (run row22714Orientation.signs 32 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621a3217321a640a26571a4b182a732a1328132b27182614061a051a621a3216490a640a26571a4b182a732a132813282614061a051a621a3216490a640b287a265a1328132876182614061a0518721a62176216490a26571a4a732a132813282614061a641a621a32173216490a395b17561526052a13281328261532150213210))).map Grid.toRows)
private def box22714_4_gram3_run0 : Option (Grid 12) := box22714_4_gram3_run0Rows.map Grid.ofRows
private theorem box22714_4_gram3_run0_eq : (box22714_4_gram1_right.bind (run row22714Orientation.signs 32 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621a3217321a640a26571a4b182a732a1328132b27182614061a051a621a3216490a640a26571a4b182a732a132813282614061a051a621a3216490a640b287a265a1328132876182614061a0518721a62176216490a26571a4a732a132813282614061a641a621a32173216490a395b17561526052a13281328261532150213210)) = box22714_4_gram3_run0 := by decide +kernel

private def box22714_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram3_run0.bind (run row22714Orientation.signs 32 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621a3217321a640a26571a4b182a732a1328132b27182614061a051a621a3216490a640a26571a4b182a732a132813282614061a051a621a3216490a640b287a265))).map Grid.toRows)
private def box22714_4_gram3_run32 : Option (Grid 12) := box22714_4_gram3_run32Rows.map Grid.ofRows
private theorem box22714_4_gram3_run32_eq : (box22714_4_gram3_run0.bind (run row22714Orientation.signs 32 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621a3217321a640a26571a4b182a732a1328132b27182614061a051a621a3216490a640a26571a4b182a732a132813282614061a051a621a3216490a640b287a265)) = box22714_4_gram3_run32 := by decide +kernel

private def box22714_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram3_run32.bind (run row22714Orientation.signs 32 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621))).map Grid.toRows)
private def box22714_4_gram3_run64 : Option (Grid 12) := box22714_4_gram3_run64Rows.map Grid.ofRows
private theorem box22714_4_gram3_run64_eq : (box22714_4_gram3_run32.bind (run row22714Orientation.signs 32 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621)) = box22714_4_gram3_run64 := by decide +kernel

private def box22714_4_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram3_run64.bind (run row22714Orientation.signs 11 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4))).map Grid.toRows)
private def box22714_4_gram3_run96 : Option (Grid 12) := box22714_4_gram3_run96Rows.map Grid.ofRows
private theorem box22714_4_gram3_run96_eq : (box22714_4_gram3_run64.bind (run row22714Orientation.signs 11 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4)) = box22714_4_gram3_run96 := by decide +kernel

private theorem box22714_4_gram3_run : box22714_4_gram1_right.bind (run row22714Orientation.signs 107 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621a3217321a640a26571a4b182a732a1328132b27182614061a051a621a3216490a640a26571a4b182a732a132813282614061a051a621a3216490a640b287a265a1328132876182614061a0518721a62176216490a26571a4a732a132813282614061a641a621a32173216490a395b17561526052a13281328261532150213210) = box22714_4_gram3_run96 :=
  run_from_eq row22714Orientation.signs 32 75 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621a3217321a640a26571a4b182a732a1328132b27182614061a051a621a3216490a640a26571a4b182a732a132813282614061a051a621a3216490a640b287a265a1328132876182614061a0518721a62176216490a26571a4a732a132813282614061a641a621a32173216490a395b17561526052a13281328261532150213210 box22714_4_gram3_run0_eq (run_from_eq row22714Orientation.signs 32 43 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621a3217321a640a26571a4b182a732a1328132b27182614061a051a621a3216490a640a26571a4b182a732a132813282614061a051a621a3216490a640b287a265 box22714_4_gram3_run32_eq (run_from_eq row22714Orientation.signs 32 11 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621 box22714_4_gram3_run64_eq (box22714_4_gram3_run96_eq)))

def box22714_4_gram3 : Tree 12 := .close 107 0xb2a3b273a253a3b273b2b3a2b382b271a321b1a571a4b5a3b2a3a253a3b2b3a2b382b182a732b532b2a3b273b3827321a26571a4b273b382a7328261a621a3217321a26571a4b273b382a732a1328132b2718261a621a3217321a640a26571a4b182a732a1328132b27182614061a051a621a3216490a640a26571a4b182a732a132813282614061a051a621a3216490a640b287a265a1328132876182614061a0518721a62176216490a26571a4a732a132813282614061a641a621a32173216490a395b17561526052a13281328261532150213210
private theorem box22714_4_gram3_checked : box22714_4_gram3.checkToFrom row22714Orientation.signs (fun _ => false) box22714_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box22714_4_gram3_run (by decide +kernel)

def box22714_4_gram1 : Tree 12 := .split 16 0x81328261a1328132a3213210a3952160a382a1526052a8215321502161203210 1 2 (73303512488414) box22714_4_gram2 box22714_4_gram3
private theorem box22714_4_gram1_checked : box22714_4_gram1.checkToFrom row22714Orientation.signs (fun _ => false) box22714_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box22714_4_gram1_run box22714_4_gram1_left_eq box22714_4_gram1_right_eq box22714_4_gram2_checked box22714_4_gram3_checked

private def box22714_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram0_right.bind (run row22714Orientation.signs 26 0xa382a13281328261a3826152a83281328261a32121303210a382615281328261a82121303210a182615281322130321021303210))).map Grid.toRows)
private def box22714_4_gram4_run0 : Option (Grid 12) := box22714_4_gram4_run0Rows.map Grid.ofRows
private theorem box22714_4_gram4_run0_eq : (box22714_4_gram0_right.bind (run row22714Orientation.signs 26 0xa382a13281328261a3826152a83281328261a32121303210a382615281328261a82121303210a182615281322130321021303210)) = box22714_4_gram4_run0 := by decide +kernel

private theorem box22714_4_gram4_run : box22714_4_gram0_right.bind (run row22714Orientation.signs 26 0xa382a13281328261a3826152a83281328261a32121303210a382615281328261a82121303210a182615281322130321021303210) = box22714_4_gram4_run0 :=
  box22714_4_gram4_run0_eq

private def box22714_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_4_gram4_run0 0 0 1 2 (97803043673747) false).map Grid.toRows)
private def box22714_4_gram4_left : Option (Grid 12) := box22714_4_gram4_leftRows.map Grid.ofRows
private theorem box22714_4_gram4_left_eq : splitChild? row22714Orientation.signs box22714_4_gram4_run0 0 0 1 2 (97803043673747) false = box22714_4_gram4_left := by decide +kernel

private def box22714_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_4_gram4_run0 0 0 1 2 (97803043673747) true).map Grid.toRows)
private def box22714_4_gram4_right : Option (Grid 12) := box22714_4_gram4_rightRows.map Grid.ofRows
private theorem box22714_4_gram4_right_eq : splitChild? row22714Orientation.signs box22714_4_gram4_run0 0 0 1 2 (97803043673747) true = box22714_4_gram4_right := by decide +kernel

private def box22714_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram4_left.bind (run row22714Orientation.signs 32 0x21a8a8b782b7a1b7b18787b5b1a5b17571a4a7b3b5a3b2a3b573a753a253b382a38273828761826176218521732187baa7b8b5a8a8b771a4b273b382a182a832a7328532753281328761826176217321b28771a4a253a382a182a832a73281328761826187217621732171a4a382a1826152a832a73281328261a321732153213210))).map Grid.toRows)
private def box22714_4_gram5_run0 : Option (Grid 12) := box22714_4_gram5_run0Rows.map Grid.ofRows
private theorem box22714_4_gram5_run0_eq : (box22714_4_gram4_left.bind (run row22714Orientation.signs 32 0x21a8a8b782b7a1b7b18787b5b1a5b17571a4a7b3b5a3b2a3b573a753a253b382a38273828761826176218521732187baa7b8b5a8a8b771a4b273b382a182a832a7328532753281328761826176217321b28771a4a253a382a182a832a73281328761826187217621732171a4a382a1826152a832a73281328261a321732153213210)) = box22714_4_gram5_run0 := by decide +kernel

private def box22714_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram5_run0.bind (run row22714Orientation.signs 32 0x21a8a8b782b7a1b7b18787b5b1a5b17571a4a7b3b5a3b2a3b573a753a253b382a38273828761826176218521732187baa7b8b5a8a8b771a4b273b382a182a832a732))).map Grid.toRows)
private def box22714_4_gram5_run32 : Option (Grid 12) := box22714_4_gram5_run32Rows.map Grid.ofRows
private theorem box22714_4_gram5_run32_eq : (box22714_4_gram5_run0.bind (run row22714Orientation.signs 32 0x21a8a8b782b7a1b7b18787b5b1a5b17571a4a7b3b5a3b2a3b573a753a253b382a38273828761826176218521732187baa7b8b5a8a8b771a4b273b382a182a832a732)) = box22714_4_gram5_run32 := by decide +kernel

private def box22714_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram5_run32.bind (run row22714Orientation.signs 1 0x21a8))).map Grid.toRows)
private def box22714_4_gram5_run64 : Option (Grid 12) := box22714_4_gram5_run64Rows.map Grid.ofRows
private theorem box22714_4_gram5_run64_eq : (box22714_4_gram5_run32.bind (run row22714Orientation.signs 1 0x21a8)) = box22714_4_gram5_run64 := by decide +kernel

private theorem box22714_4_gram5_run : box22714_4_gram4_left.bind (run row22714Orientation.signs 65 0x21a8a8b782b7a1b7b18787b5b1a5b17571a4a7b3b5a3b2a3b573a753a253b382a38273828761826176218521732187baa7b8b5a8a8b771a4b273b382a182a832a7328532753281328761826176217321b28771a4a253a382a182a832a73281328761826187217621732171a4a382a1826152a832a73281328261a321732153213210) = box22714_4_gram5_run64 :=
  run_from_eq row22714Orientation.signs 32 33 0x21a8a8b782b7a1b7b18787b5b1a5b17571a4a7b3b5a3b2a3b573a753a253b382a38273828761826176218521732187baa7b8b5a8a8b771a4b273b382a182a832a7328532753281328761826176217321b28771a4a253a382a182a832a73281328761826187217621732171a4a382a1826152a832a73281328261a321732153213210 box22714_4_gram5_run0_eq (run_from_eq row22714Orientation.signs 32 1 0x21a8a8b782b7a1b7b18787b5b1a5b17571a4a7b3b5a3b2a3b573a753a253b382a38273828761826176218521732187baa7b8b5a8a8b771a4b273b382a182a832a732 box22714_4_gram5_run32_eq (box22714_4_gram5_run64_eq))

def box22714_4_gram5 : Tree 12 := .close 65 0x21a8a8b782b7a1b7b18787b5b1a5b17571a4a7b3b5a3b2a3b573a753a253b382a38273828761826176218521732187baa7b8b5a8a8b771a4b273b382a182a832a7328532753281328761826176217321b28771a4a253a382a182a832a73281328761826187217621732171a4a382a1826152a832a73281328261a321732153213210
private theorem box22714_4_gram5_checked : box22714_4_gram5.checkToFrom row22714Orientation.signs (fun _ => false) box22714_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box22714_4_gram5_run (by decide +kernel)

private def box22714_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram4_right.bind (run row22714Orientation.signs 32 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a732876182618061406187217621a321732153215021649021303210b28771a490839863a253a382635261526052a832a7328132876182618061406187217621a32173215321502164902130321071a4a753a253a382a18261526052a832a732753281328261a3217321532121303210a253a3826152a83281328261a3215321502121303210))).map Grid.toRows)
private def box22714_4_gram6_run0 : Option (Grid 12) := box22714_4_gram6_run0Rows.map Grid.ofRows
private theorem box22714_4_gram6_run0_eq : (box22714_4_gram4_right.bind (run row22714Orientation.signs 32 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a732876182618061406187217621a321732153215021649021303210b28771a490839863a253a382635261526052a832a7328132876182618061406187217621a32173215321502164902130321071a4a753a253a382a18261526052a832a732753281328261a3217321532121303210a253a3826152a83281328261a3215321502121303210)) = box22714_4_gram6_run0 := by decide +kernel

private def box22714_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram6_run0.bind (run row22714Orientation.signs 32 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a732876182618061406187217621a321732153215021649021303210b28771a490839863a253a382635261526052a832a7328132876182618061406187217621a32173215321))).map Grid.toRows)
private def box22714_4_gram6_run32 : Option (Grid 12) := box22714_4_gram6_run32Rows.map Grid.ofRows
private theorem box22714_4_gram6_run32_eq : (box22714_4_gram6_run0.bind (run row22714Orientation.signs 32 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a732876182618061406187217621a321732153215021649021303210b28771a490839863a253a382635261526052a832a7328132876182618061406187217621a32173215321)) = box22714_4_gram6_run32 := by decide +kernel

private def box22714_4_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram6_run32.bind (run row22714Orientation.signs 32 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a73287618261))).map Grid.toRows)
private def box22714_4_gram6_run64 : Option (Grid 12) := box22714_4_gram6_run64Rows.map Grid.ofRows
private theorem box22714_4_gram6_run64_eq : (box22714_4_gram6_run32.bind (run row22714Orientation.signs 32 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a73287618261)) = box22714_4_gram6_run64 := by decide +kernel

private def box22714_4_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_4_gram6_run64.bind (run row22714Orientation.signs 10 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382))).map Grid.toRows)
private def box22714_4_gram6_run96 : Option (Grid 12) := box22714_4_gram6_run96Rows.map Grid.ofRows
private theorem box22714_4_gram6_run96_eq : (box22714_4_gram6_run64.bind (run row22714Orientation.signs 10 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382)) = box22714_4_gram6_run96 := by decide +kernel

private theorem box22714_4_gram6_run : box22714_4_gram4_right.bind (run row22714Orientation.signs 106 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a732876182618061406187217621a321732153215021649021303210b28771a490839863a253a382635261526052a832a7328132876182618061406187217621a32173215321502164902130321071a4a753a253a382a18261526052a832a732753281328261a3217321532121303210a253a3826152a83281328261a3215321502121303210) = box22714_4_gram6_run96 :=
  run_from_eq row22714Orientation.signs 32 74 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a732876182618061406187217621a321732153215021649021303210b28771a490839863a253a382635261526052a832a7328132876182618061406187217621a32173215321502164902130321071a4a753a253a382a18261526052a832a732753281328261a3217321532121303210a253a3826152a83281328261a3215321502121303210 box22714_4_gram6_run0_eq (run_from_eq row22714Orientation.signs 32 42 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a732876182618061406187217621a321732153215021649021303210b28771a490839863a253a382635261526052a832a7328132876182618061406187217621a32173215321 box22714_4_gram6_run32_eq (run_from_eq row22714Orientation.signs 32 10 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a73287618261 box22714_4_gram6_run64_eq (box22714_4_gram6_run96_eq)))

def box22714_4_gram6 : Tree 12 := .close 106 0xb186b6a5b17571a4a674a7b3b5a3b573a753b382a3827382b182a1827532813282617621a3217321532164902130321087baa7b8b2a8a8b771a49083b2739863a253b382a382635261526052a832a732876182618061406187217621a321732153215021649021303210b28771a490839863a253a382635261526052a832a7328132876182618061406187217621a32173215321502164902130321071a4a753a253a382a18261526052a832a732753281328261a3217321532121303210a253a3826152a83281328261a3215321502121303210
private theorem box22714_4_gram6_checked : box22714_4_gram6.checkToFrom row22714Orientation.signs (fun _ => false) box22714_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box22714_4_gram6_run (by decide +kernel)

def box22714_4_gram4 : Tree 12 := .split 26 0xa382a13281328261a3826152a83281328261a32121303210a382615281328261a82121303210a182615281322130321021303210 1 2 (97803043673747) box22714_4_gram5 box22714_4_gram6
private theorem box22714_4_gram4_checked : box22714_4_gram4.checkToFrom row22714Orientation.signs (fun _ => false) box22714_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box22714_4_gram4_run box22714_4_gram4_left_eq box22714_4_gram4_right_eq box22714_4_gram5_checked box22714_4_gram6_checked

def box22714_4_gram0 : Tree 12 := .split 4 0x7382735121606410 1 2 (87824753877627) box22714_4_gram1 box22714_4_gram4
private theorem box22714_4_gram0_checked : box22714_4_gram0.checkToFrom row22714Orientation.signs (fun _ => false) box22714_4_start = true :=
  Tree.checkToFrom_split_eq box22714_4_gram0_run box22714_4_gram0_left_eq box22714_4_gram0_right_eq box22714_4_gram1_checked box22714_4_gram4_checked

def box22714_4 : CoherenceTree 12 := .box box22714_4_gram0

theorem box22714_4_checked : box22714_4.withAngles row22714Pattern row22714Orientation.signs row22714Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22714Pattern) (s := row22714Orientation.signs) (cuts := row22714Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box22714_4_gram0)
    box22714_4_start_eq box22714_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
