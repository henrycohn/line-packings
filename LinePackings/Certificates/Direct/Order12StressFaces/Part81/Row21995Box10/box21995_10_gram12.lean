module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_10_gram12_run : box21995_10_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram4_right

private def box21995_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram4_right 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box21995_10_gram12_left : Option (Grid 12) := box21995_10_gram12_leftRows.map Grid.ofRows
private theorem box21995_10_gram12_left_eq : splitChild? row21995Orientation.signs box21995_10_gram4_right 0 0 0 5 (186364358596802) false = box21995_10_gram12_left := by decide +kernel

private def box21995_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram4_right 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box21995_10_gram12_right : Option (Grid 12) := box21995_10_gram12_rightRows.map Grid.ofRows
private theorem box21995_10_gram12_right_eq : splitChild? row21995Orientation.signs box21995_10_gram4_right 0 0 0 5 (186364358596802) true = box21995_10_gram12_right := by decide +kernel

private def box21995_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram12_left.bind (run row21995Orientation.signs 20 0x7120321021303210213032102130321071537053b7627032b251b690213032107385b05121505310))).map Grid.toRows)
private def box21995_10_gram13_run0 : Option (Grid 12) := box21995_10_gram13_run0Rows.map Grid.ofRows
private theorem box21995_10_gram13_run0_eq : (box21995_10_gram12_left.bind (run row21995Orientation.signs 20 0x7120321021303210213032102130321071537053b7627032b251b690213032107385b05121505310)) = box21995_10_gram13_run0 := by decide +kernel

private theorem box21995_10_gram13_run : box21995_10_gram12_left.bind (run row21995Orientation.signs 20 0x7120321021303210213032102130321071537053b7627032b251b690213032107385b05121505310) = box21995_10_gram13_run0 :=
  box21995_10_gram13_run0_eq

private def box21995_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram13_run0 0 0 1 11 (58365517893410) false).map Grid.toRows)
private def box21995_10_gram13_left : Option (Grid 12) := box21995_10_gram13_leftRows.map Grid.ofRows
private theorem box21995_10_gram13_left_eq : splitChild? row21995Orientation.signs box21995_10_gram13_run0 0 0 1 11 (58365517893410) false = box21995_10_gram13_left := by decide +kernel

private def box21995_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram13_run0 0 0 1 11 (58365517893410) true).map Grid.toRows)
private def box21995_10_gram13_right : Option (Grid 12) := box21995_10_gram13_rightRows.map Grid.ofRows
private theorem box21995_10_gram13_right_eq : splitChild? row21995Orientation.signs box21995_10_gram13_run0 0 0 1 11 (58365517893410) true = box21995_10_gram13_right := by decide +kernel

private def box21995_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram13_left.bind (run row21995Orientation.signs 32 0x84ba40b1b481b490946084ba40b1b481b490946084ba84b1405194b0b4a0b490946054b1405194b0b4a0b49054b14051b4a0b490946054b140b1b4a0b4909460a0b18451a051405184a7a1b5a532a8b1a5b174b154b1b4a0a3b8a1b8a1b5a532a8b1a0b1b4a1a05140515420a2b5a1b5a532a5b140515420a1b8a8b7a2b5a1b5a3b2a532a5b1a2b1b7814051b690b310b210a1b8a8b7a1b571b5a3b254b1b781b251b051b310))).map Grid.toRows)
private def box21995_10_gram14_run0 : Option (Grid 12) := box21995_10_gram14_run0Rows.map Grid.ofRows
private theorem box21995_10_gram14_run0_eq : (box21995_10_gram13_left.bind (run row21995Orientation.signs 32 0x84ba40b1b481b490946084ba40b1b481b490946084ba84b1405194b0b4a0b490946054b1405194b0b4a0b49054b14051b4a0b490946054b140b1b4a0b4909460a0b18451a051405184a7a1b5a532a8b1a5b174b154b1b4a0a3b8a1b8a1b5a532a8b1a0b1b4a1a05140515420a2b5a1b5a532a5b140515420a1b8a8b7a2b5a1b5a3b2a532a5b1a2b1b7814051b690b310b210a1b8a8b7a1b571b5a3b254b1b781b251b051b310)) = box21995_10_gram14_run0 := by decide +kernel

private def box21995_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram14_run0.bind (run row21995Orientation.signs 32 0x84ba40b1b481b490946084ba40b1b481b490946084ba84b1405194b0b4a0b490946054b1405194b0b4a0b49054b14051b4a0b490946054b140b1b4a0b4909460a0b18451a051405184a7a1b5a532a8b1a5b174b154b1b4a0a3b8a1b8a1b5a532a8b1a0b1b4a1))).map Grid.toRows)
private def box21995_10_gram14_run32 : Option (Grid 12) := box21995_10_gram14_run32Rows.map Grid.ofRows
private theorem box21995_10_gram14_run32_eq : (box21995_10_gram14_run0.bind (run row21995Orientation.signs 32 0x84ba40b1b481b490946084ba40b1b481b490946084ba84b1405194b0b4a0b490946054b1405194b0b4a0b49054b14051b4a0b490946054b140b1b4a0b4909460a0b18451a051405184a7a1b5a532a8b1a5b174b154b1b4a0a3b8a1b8a1b5a532a8b1a0b1b4a1)) = box21995_10_gram14_run32 := by decide +kernel

private def box21995_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram14_run32.bind (run row21995Orientation.signs 19 0x84ba40b1b481b490946084ba40b1b481b490946084ba84b1405194b0b4a0b490946054b14051))).map Grid.toRows)
private def box21995_10_gram14_run64 : Option (Grid 12) := box21995_10_gram14_run64Rows.map Grid.ofRows
private theorem box21995_10_gram14_run64_eq : (box21995_10_gram14_run32.bind (run row21995Orientation.signs 19 0x84ba40b1b481b490946084ba40b1b481b490946084ba84b1405194b0b4a0b490946054b14051)) = box21995_10_gram14_run64 := by decide +kernel

private theorem box21995_10_gram14_run : box21995_10_gram13_left.bind (run row21995Orientation.signs 83 0x84ba40b1b481b490946084ba40b1b481b490946084ba84b1405194b0b4a0b490946054b1405194b0b4a0b49054b14051b4a0b490946054b140b1b4a0b4909460a0b18451a051405184a7a1b5a532a8b1a5b174b154b1b4a0a3b8a1b8a1b5a532a8b1a0b1b4a1a05140515420a2b5a1b5a532a5b140515420a1b8a8b7a2b5a1b5a3b2a532a5b1a2b1b7814051b690b310b210a1b8a8b7a1b571b5a3b254b1b781b251b051b310) = box21995_10_gram14_run64 :=
  run_from_eq row21995Orientation.signs 32 51 0x84ba40b1b481b490946084ba40b1b481b490946084ba84b1405194b0b4a0b490946054b1405194b0b4a0b49054b14051b4a0b490946054b140b1b4a0b4909460a0b18451a051405184a7a1b5a532a8b1a5b174b154b1b4a0a3b8a1b8a1b5a532a8b1a0b1b4a1a05140515420a2b5a1b5a532a5b140515420a1b8a8b7a2b5a1b5a3b2a532a5b1a2b1b7814051b690b310b210a1b8a8b7a1b571b5a3b254b1b781b251b051b310 box21995_10_gram14_run0_eq (run_from_eq row21995Orientation.signs 32 19 0x84ba40b1b481b490946084ba40b1b481b490946084ba84b1405194b0b4a0b490946054b1405194b0b4a0b49054b14051b4a0b490946054b140b1b4a0b4909460a0b18451a051405184a7a1b5a532a8b1a5b174b154b1b4a0a3b8a1b8a1b5a532a8b1a0b1b4a1 box21995_10_gram14_run32_eq (box21995_10_gram14_run64_eq))

private def box21995_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram14_run64 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box21995_10_gram14_left : Option (Grid 12) := box21995_10_gram14_leftRows.map Grid.ofRows
private theorem box21995_10_gram14_left_eq : splitChild? row21995Orientation.signs box21995_10_gram14_run64 0 0 0 5 (175620698837816) false = box21995_10_gram14_left := by decide +kernel

private def box21995_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram14_run64 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box21995_10_gram14_right : Option (Grid 12) := box21995_10_gram14_rightRows.map Grid.ofRows
private theorem box21995_10_gram14_right_eq : splitChild? row21995Orientation.signs box21995_10_gram14_run64 0 0 0 5 (175620698837816) true = box21995_10_gram14_right := by decide +kernel

private def box21995_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram14_left.bind (run row21995Orientation.signs 7 0xb09440b1b481b05194b0b4909460))).map Grid.toRows)
private def box21995_10_gram15_run0 : Option (Grid 12) := box21995_10_gram15_run0Rows.map Grid.ofRows
private theorem box21995_10_gram15_run0_eq : (box21995_10_gram14_left.bind (run row21995Orientation.signs 7 0xb09440b1b481b05194b0b4909460)) = box21995_10_gram15_run0 := by decide +kernel

private theorem box21995_10_gram15_run : box21995_10_gram14_left.bind (run row21995Orientation.signs 7 0xb09440b1b481b05194b0b4909460) = box21995_10_gram15_run0 :=
  box21995_10_gram15_run0_eq

def box21995_10_gram15 : Tree 12 := .close 7 0xb09440b1b481b05194b0b4909460
private theorem box21995_10_gram15_checked : box21995_10_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram15_run (by decide +kernel)

private def box21995_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram14_right.bind (run row21995Orientation.signs 7 0xb094b06440b1b481b05194b09460))).map Grid.toRows)
private def box21995_10_gram16_run0 : Option (Grid 12) := box21995_10_gram16_run0Rows.map Grid.ofRows
private theorem box21995_10_gram16_run0_eq : (box21995_10_gram14_right.bind (run row21995Orientation.signs 7 0xb094b06440b1b481b05194b09460)) = box21995_10_gram16_run0 := by decide +kernel

private theorem box21995_10_gram16_run : box21995_10_gram14_right.bind (run row21995Orientation.signs 7 0xb094b06440b1b481b05194b09460) = box21995_10_gram16_run0 :=
  box21995_10_gram16_run0_eq

def box21995_10_gram16 : Tree 12 := .close 7 0xb094b06440b1b481b05194b09460
private theorem box21995_10_gram16_checked : box21995_10_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram16_run (by decide +kernel)

def box21995_10_gram14 : Tree 12 := .split 83 0x84ba40b1b481b490946084ba40b1b481b490946084ba84b1405194b0b4a0b490946054b1405194b0b4a0b49054b14051b4a0b490946054b140b1b4a0b4909460a0b18451a051405184a7a1b5a532a8b1a5b174b154b1b4a0a3b8a1b8a1b5a532a8b1a0b1b4a1a05140515420a2b5a1b5a532a5b140515420a1b8a8b7a2b5a1b5a3b2a532a5b1a2b1b7814051b690b310b210a1b8a8b7a1b571b5a3b254b1b781b251b051b310 0 5 (175620698837816) box21995_10_gram15 box21995_10_gram16
private theorem box21995_10_gram14_checked : box21995_10_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram14_run box21995_10_gram14_left_eq box21995_10_gram14_right_eq box21995_10_gram15_checked box21995_10_gram16_checked

private def box21995_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram13_right.bind (run row21995Orientation.signs 4 0x54b1b690b310b051))).map Grid.toRows)
private def box21995_10_gram17_run0 : Option (Grid 12) := box21995_10_gram17_run0Rows.map Grid.ofRows
private theorem box21995_10_gram17_run0_eq : (box21995_10_gram13_right.bind (run row21995Orientation.signs 4 0x54b1b690b310b051)) = box21995_10_gram17_run0 := by decide +kernel

private theorem box21995_10_gram17_run : box21995_10_gram13_right.bind (run row21995Orientation.signs 4 0x54b1b690b310b051) = box21995_10_gram17_run0 :=
  box21995_10_gram17_run0_eq

private def box21995_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram17_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box21995_10_gram17_left : Option (Grid 12) := box21995_10_gram17_leftRows.map Grid.ofRows
private theorem box21995_10_gram17_left_eq : splitChild? row21995Orientation.signs box21995_10_gram17_run0 0 0 0 5 (175620698837816) false = box21995_10_gram17_left := by decide +kernel

private def box21995_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram17_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box21995_10_gram17_right : Option (Grid 12) := box21995_10_gram17_rightRows.map Grid.ofRows
private theorem box21995_10_gram17_right_eq : splitChild? row21995Orientation.signs box21995_10_gram17_run0 0 0 0 5 (175620698837816) true = box21995_10_gram17_right := by decide +kernel

private def box21995_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram17_left.bind (run row21995Orientation.signs 32 0xb621b690b64061b460b440b1b481b251b49094602130321084ba40b1b481b49094602130321084ba84b1405194b0b4a0b46054b1a0b18451a0514051b4a0b460a164a5b154b1a0b1a0514051a6b0b4a0b4608475a16454b1a0b1a0514051a6b0b4a0b460a164a5b174b154b1b781a05140515421a6b0b460213071203210a1b5a0b2a5327132a5b154b1a2b1a0b1b25140515421b46021303210a3b8a1b8a8b754b1b7814051542161b0b690b4909460213032107153b0514051542121505310))).map Grid.toRows)
private def box21995_10_gram18_run0 : Option (Grid 12) := box21995_10_gram18_run0Rows.map Grid.ofRows
private theorem box21995_10_gram18_run0_eq : (box21995_10_gram17_left.bind (run row21995Orientation.signs 32 0xb621b690b64061b460b440b1b481b251b49094602130321084ba40b1b481b49094602130321084ba84b1405194b0b4a0b46054b1a0b18451a0514051b4a0b460a164a5b154b1a0b1a0514051a6b0b4a0b4608475a16454b1a0b1a0514051a6b0b4a0b460a164a5b174b154b1b781a05140515421a6b0b460213071203210a1b5a0b2a5327132a5b154b1a2b1a0b1b25140515421b46021303210a3b8a1b8a8b754b1b7814051542161b0b690b4909460213032107153b0514051542121505310)) = box21995_10_gram18_run0 := by decide +kernel

private def box21995_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram18_run0.bind (run row21995Orientation.signs 32 0xb621b690b64061b460b440b1b481b251b49094602130321084ba40b1b481b49094602130321084ba84b1405194b0b4a0b46054b1a0b18451a0514051b4a0b460a164a5b154b1a0b1a0514051a6b0b4a0b4608475a16454b1a0b1a0514051a6b0b4a0b460a164a5b174b154b1b781a05140515421a6b0b460213071203210a1b5))).map Grid.toRows)
private def box21995_10_gram18_run32 : Option (Grid 12) := box21995_10_gram18_run32Rows.map Grid.ofRows
private theorem box21995_10_gram18_run32_eq : (box21995_10_gram18_run0.bind (run row21995Orientation.signs 32 0xb621b690b64061b460b440b1b481b251b49094602130321084ba40b1b481b49094602130321084ba84b1405194b0b4a0b46054b1a0b18451a0514051b4a0b460a164a5b154b1a0b1a0514051a6b0b4a0b4608475a16454b1a0b1a0514051a6b0b4a0b460a164a5b174b154b1b781a05140515421a6b0b460213071203210a1b5)) = box21995_10_gram18_run32 := by decide +kernel

private def box21995_10_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram18_run32.bind (run row21995Orientation.signs 32 0xb621b690b64061b460b440b1b481b251b49094602130321084ba40b1b481b49094602130321084ba84b1405194b0b4a0b46054b1a0b18451a0514051b4a0b460))).map Grid.toRows)
private def box21995_10_gram18_run64 : Option (Grid 12) := box21995_10_gram18_run64Rows.map Grid.ofRows
private theorem box21995_10_gram18_run64_eq : (box21995_10_gram18_run32.bind (run row21995Orientation.signs 32 0xb621b690b64061b460b440b1b481b251b49094602130321084ba40b1b481b49094602130321084ba84b1405194b0b4a0b46054b1a0b18451a0514051b4a0b460)) = box21995_10_gram18_run64 := by decide +kernel

private theorem box21995_10_gram18_run : box21995_10_gram17_left.bind (run row21995Orientation.signs 96 0xb621b690b64061b460b440b1b481b251b49094602130321084ba40b1b481b49094602130321084ba84b1405194b0b4a0b46054b1a0b18451a0514051b4a0b460a164a5b154b1a0b1a0514051a6b0b4a0b4608475a16454b1a0b1a0514051a6b0b4a0b460a164a5b174b154b1b781a05140515421a6b0b460213071203210a1b5a0b2a5327132a5b154b1a2b1a0b1b25140515421b46021303210a3b8a1b8a8b754b1b7814051542161b0b690b4909460213032107153b0514051542121505310) = box21995_10_gram18_run64 :=
  run_from_eq row21995Orientation.signs 32 64 0xb621b690b64061b460b440b1b481b251b49094602130321084ba40b1b481b49094602130321084ba84b1405194b0b4a0b46054b1a0b18451a0514051b4a0b460a164a5b154b1a0b1a0514051a6b0b4a0b4608475a16454b1a0b1a0514051a6b0b4a0b460a164a5b174b154b1b781a05140515421a6b0b460213071203210a1b5a0b2a5327132a5b154b1a2b1a0b1b25140515421b46021303210a3b8a1b8a8b754b1b7814051542161b0b690b4909460213032107153b0514051542121505310 box21995_10_gram18_run0_eq (run_from_eq row21995Orientation.signs 32 32 0xb621b690b64061b460b440b1b481b251b49094602130321084ba40b1b481b49094602130321084ba84b1405194b0b4a0b46054b1a0b18451a0514051b4a0b460a164a5b154b1a0b1a0514051a6b0b4a0b4608475a16454b1a0b1a0514051a6b0b4a0b460a164a5b174b154b1b781a05140515421a6b0b460213071203210a1b5 box21995_10_gram18_run32_eq (box21995_10_gram18_run64_eq))

def box21995_10_gram18 : Tree 12 := .close 96 0xb621b690b64061b460b440b1b481b251b49094602130321084ba40b1b481b49094602130321084ba84b1405194b0b4a0b46054b1a0b18451a0514051b4a0b460a164a5b154b1a0b1a0514051a6b0b4a0b4608475a16454b1a0b1a0514051a6b0b4a0b460a164a5b174b154b1b781a05140515421a6b0b460213071203210a1b5a0b2a5327132a5b154b1a2b1a0b1b25140515421b46021303210a3b8a1b8a8b754b1b7814051542161b0b690b4909460213032107153b0514051542121505310
private theorem box21995_10_gram18_checked : box21995_10_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram18_run (by decide +kernel)

private def box21995_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram17_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46084a774b154b140b1b4a0b46040b1b4a0a0b1b4a1a164a6b0a0b1a1b8a8b1a164a6b0a0b1a1b8a8b7a1b5a532a2b1b781a1b8a1b5a8b2a532713261b03210738582538053a3b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram19_run0 : Option (Grid 12) := box21995_10_gram19_run0Rows.map Grid.ofRows
private theorem box21995_10_gram19_run0_eq : (box21995_10_gram17_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46084a774b154b140b1b4a0b46040b1b4a0a0b1b4a1a164a6b0a0b1a1b8a8b1a164a6b0a0b1a1b8a8b7a1b5a532a2b1b781a1b8a1b5a8b2a532713261b03210738582538053a3b2a0b2b351b251b051325021505310)) = box21995_10_gram19_run0 := by decide +kernel

private def box21995_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram19_run0.bind (run row21995Orientation.signs 13 0x40b1b4a0b46084a774b154b140b1b4a0b46040b1b4a0a0b1b4a1))).map Grid.toRows)
private def box21995_10_gram19_run32 : Option (Grid 12) := box21995_10_gram19_run32Rows.map Grid.ofRows
private theorem box21995_10_gram19_run32_eq : (box21995_10_gram19_run0.bind (run row21995Orientation.signs 13 0x40b1b4a0b46084a774b154b140b1b4a0b46040b1b4a0a0b1b4a1)) = box21995_10_gram19_run32 := by decide +kernel

private theorem box21995_10_gram19_run : box21995_10_gram17_right.bind (run row21995Orientation.signs 45 0x40b1b4a0b46084a774b154b140b1b4a0b46040b1b4a0a0b1b4a1a164a6b0a0b1a1b8a8b1a164a6b0a0b1a1b8a8b7a1b5a532a2b1b781a1b8a1b5a8b2a532713261b03210738582538053a3b2a0b2b351b251b051325021505310) = box21995_10_gram19_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x40b1b4a0b46084a774b154b140b1b4a0b46040b1b4a0a0b1b4a1a164a6b0a0b1a1b8a8b1a164a6b0a0b1a1b8a8b7a1b5a532a2b1b781a1b8a1b5a8b2a532713261b03210738582538053a3b2a0b2b351b251b051325021505310 box21995_10_gram19_run0_eq (box21995_10_gram19_run32_eq)

private def box21995_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram19_run32 0 0 1 11 (64025484398270) false).map Grid.toRows)
private def box21995_10_gram19_left : Option (Grid 12) := box21995_10_gram19_leftRows.map Grid.ofRows
private theorem box21995_10_gram19_left_eq : splitChild? row21995Orientation.signs box21995_10_gram19_run32 0 0 1 11 (64025484398270) false = box21995_10_gram19_left := by decide +kernel

private def box21995_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram19_run32 0 0 1 11 (64025484398270) true).map Grid.toRows)
private def box21995_10_gram19_right : Option (Grid 12) := box21995_10_gram19_rightRows.map Grid.ofRows
private theorem box21995_10_gram19_right_eq : splitChild? row21995Orientation.signs box21995_10_gram19_run32 0 0 1 11 (64025484398270) true = box21995_10_gram19_right := by decide +kernel

private def box21995_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram19_left.bind (run row21995Orientation.signs 18 0xb094b06440b1b48194b0b4a0946084ba40b1b4a0b690b460a0b140b18451b051b4a0b460))).map Grid.toRows)
private def box21995_10_gram20_run0 : Option (Grid 12) := box21995_10_gram20_run0Rows.map Grid.ofRows
private theorem box21995_10_gram20_run0_eq : (box21995_10_gram19_left.bind (run row21995Orientation.signs 18 0xb094b06440b1b48194b0b4a0946084ba40b1b4a0b690b460a0b140b18451b051b4a0b460)) = box21995_10_gram20_run0 := by decide +kernel

private theorem box21995_10_gram20_run : box21995_10_gram19_left.bind (run row21995Orientation.signs 18 0xb094b06440b1b48194b0b4a0946084ba40b1b4a0b690b460a0b140b18451b051b4a0b460) = box21995_10_gram20_run0 :=
  box21995_10_gram20_run0_eq

def box21995_10_gram20 : Tree 12 := .close 18 0xb094b06440b1b48194b0b4a0946084ba40b1b4a0b690b460a0b140b18451b051b4a0b460
private theorem box21995_10_gram20_checked : box21995_10_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram20_run (by decide +kernel)

private def box21995_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram19_right.bind (run row21995Orientation.signs 32 0x8641863161b0b6908640631084ba81ba63b9a1b8a1b481b460b461a4908384b140b1b481a6b0b4a0b4609840b64084ba81baa164a06498b3a0b140b1a6b094b061b0b4a0b690b4909460b310a1b8a0b140b18451b051b4a0b460))).map Grid.toRows)
private def box21995_10_gram21_run0 : Option (Grid 12) := box21995_10_gram21_run0Rows.map Grid.ofRows
private theorem box21995_10_gram21_run0_eq : (box21995_10_gram19_right.bind (run row21995Orientation.signs 32 0x8641863161b0b6908640631084ba81ba63b9a1b8a1b481b460b461a4908384b140b1b481a6b0b4a0b4609840b64084ba81baa164a06498b3a0b140b1a6b094b061b0b4a0b690b4909460b310a1b8a0b140b18451b051b4a0b460)) = box21995_10_gram21_run0 := by decide +kernel

private def box21995_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram21_run0.bind (run row21995Orientation.signs 13 0x8641863161b0b6908640631084ba81ba63b9a1b8a1b481b460b4))).map Grid.toRows)
private def box21995_10_gram21_run32 : Option (Grid 12) := box21995_10_gram21_run32Rows.map Grid.ofRows
private theorem box21995_10_gram21_run32_eq : (box21995_10_gram21_run0.bind (run row21995Orientation.signs 13 0x8641863161b0b6908640631084ba81ba63b9a1b8a1b481b460b4)) = box21995_10_gram21_run32 := by decide +kernel

private theorem box21995_10_gram21_run : box21995_10_gram19_right.bind (run row21995Orientation.signs 45 0x8641863161b0b6908640631084ba81ba63b9a1b8a1b481b460b461a4908384b140b1b481a6b0b4a0b4609840b64084ba81baa164a06498b3a0b140b1a6b094b061b0b4a0b690b4909460b310a1b8a0b140b18451b051b4a0b460) = box21995_10_gram21_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x8641863161b0b6908640631084ba81ba63b9a1b8a1b481b460b461a4908384b140b1b481a6b0b4a0b4609840b64084ba81baa164a06498b3a0b140b1a6b094b061b0b4a0b690b4909460b310a1b8a0b140b18451b051b4a0b460 box21995_10_gram21_run0_eq (box21995_10_gram21_run32_eq)

def box21995_10_gram21 : Tree 12 := .close 45 0x8641863161b0b6908640631084ba81ba63b9a1b8a1b481b460b461a4908384b140b1b481a6b0b4a0b4609840b64084ba81baa164a06498b3a0b140b1a6b094b061b0b4a0b690b4909460b310a1b8a0b140b18451b051b4a0b460
private theorem box21995_10_gram21_checked : box21995_10_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram21_run (by decide +kernel)

def box21995_10_gram19 : Tree 12 := .split 45 0x40b1b4a0b46084a774b154b140b1b4a0b46040b1b4a0a0b1b4a1a164a6b0a0b1a1b8a8b1a164a6b0a0b1a1b8a8b7a1b5a532a2b1b781a1b8a1b5a8b2a532713261b03210738582538053a3b2a0b2b351b251b051325021505310 1 11 (64025484398270) box21995_10_gram20 box21995_10_gram21
private theorem box21995_10_gram19_checked : box21995_10_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram19_run box21995_10_gram19_left_eq box21995_10_gram19_right_eq box21995_10_gram20_checked box21995_10_gram21_checked

def box21995_10_gram17 : Tree 12 := .split 4 0x54b1b690b310b051 0 5 (175620698837816) box21995_10_gram18 box21995_10_gram19
private theorem box21995_10_gram17_checked : box21995_10_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram17_run box21995_10_gram17_left_eq box21995_10_gram17_right_eq box21995_10_gram18_checked box21995_10_gram19_checked

def box21995_10_gram13 : Tree 12 := .split 20 0x7120321021303210213032102130321071537053b7627032b251b690213032107385b05121505310 1 11 (58365517893410) box21995_10_gram14 box21995_10_gram17
private theorem box21995_10_gram13_checked : box21995_10_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram13_run box21995_10_gram13_left_eq box21995_10_gram13_right_eq box21995_10_gram14_checked box21995_10_gram17_checked

private def box21995_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram12_right.bind (run row21995Orientation.signs 6 0x712070323210215321505310))).map Grid.toRows)
private def box21995_10_gram22_run0 : Option (Grid 12) := box21995_10_gram22_run0Rows.map Grid.ofRows
private theorem box21995_10_gram22_run0_eq : (box21995_10_gram12_right.bind (run row21995Orientation.signs 6 0x712070323210215321505310)) = box21995_10_gram22_run0 := by decide +kernel

private theorem box21995_10_gram22_run : box21995_10_gram12_right.bind (run row21995Orientation.signs 6 0x712070323210215321505310) = box21995_10_gram22_run0 :=
  box21995_10_gram22_run0_eq

private def box21995_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram22_run0 0 0 1 11 (58365517893410) false).map Grid.toRows)
private def box21995_10_gram22_left : Option (Grid 12) := box21995_10_gram22_leftRows.map Grid.ofRows
private theorem box21995_10_gram22_left_eq : splitChild? row21995Orientation.signs box21995_10_gram22_run0 0 0 1 11 (58365517893410) false = box21995_10_gram22_left := by decide +kernel

private def box21995_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram22_run0 0 0 1 11 (58365517893410) true).map Grid.toRows)
private def box21995_10_gram22_right : Option (Grid 12) := box21995_10_gram22_rightRows.map Grid.ofRows
private theorem box21995_10_gram22_right_eq : splitChild? row21995Orientation.signs box21995_10_gram22_run0 0 0 1 11 (58365517893410) true = box21995_10_gram22_right := by decide +kernel

private def box21995_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram22_left.bind (run row21995Orientation.signs 10 0xa0b1a3b8a1b8a8b7b781b690b31071b5b751b051))).map Grid.toRows)
private def box21995_10_gram23_run0 : Option (Grid 12) := box21995_10_gram23_run0Rows.map Grid.ofRows
private theorem box21995_10_gram23_run0_eq : (box21995_10_gram22_left.bind (run row21995Orientation.signs 10 0xa0b1a3b8a1b8a8b7b781b690b31071b5b751b051)) = box21995_10_gram23_run0 := by decide +kernel

private theorem box21995_10_gram23_run : box21995_10_gram22_left.bind (run row21995Orientation.signs 10 0xa0b1a3b8a1b8a8b7b781b690b31071b5b751b051) = box21995_10_gram23_run0 :=
  box21995_10_gram23_run0_eq

private def box21995_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram23_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box21995_10_gram23_left : Option (Grid 12) := box21995_10_gram23_leftRows.map Grid.ofRows
private theorem box21995_10_gram23_left_eq : splitChild? row21995Orientation.signs box21995_10_gram23_run0 0 0 0 5 (197108018355788) false = box21995_10_gram23_left := by decide +kernel

private def box21995_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram23_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box21995_10_gram23_right : Option (Grid 12) := box21995_10_gram23_rightRows.map Grid.ofRows
private theorem box21995_10_gram23_right_eq : splitChild? row21995Orientation.signs box21995_10_gram23_run0 0 0 0 5 (197108018355788) true = box21995_10_gram23_right := by decide +kernel

private def box21995_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram23_left.bind (run row21995Orientation.signs 32 0xb094b06490a3b69363a2a362a63240b1b481b4909460a64084ba63b9a3b840b1b48194a0b4909460b64084ba84b1a0b140b18451b4a094a0b46084a7a2b5a1b5a532a8b1a5b174b154b1a0b140b1b4a0b690b4607120b3103210a1b8a1b5a8b2a3b2a0b2a5327032a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram24_run0 : Option (Grid 12) := box21995_10_gram24_run0Rows.map Grid.ofRows
private theorem box21995_10_gram24_run0_eq : (box21995_10_gram23_left.bind (run row21995Orientation.signs 32 0xb094b06490a3b69363a2a362a63240b1b481b4909460a64084ba63b9a3b840b1b48194a0b4909460b64084ba84b1a0b140b18451b4a094a0b46084a7a2b5a1b5a532a8b1a5b174b154b1a0b140b1b4a0b690b4607120b3103210a1b8a1b5a8b2a3b2a0b2a5327032a2b1b351b251b051325021505310)) = box21995_10_gram24_run0 := by decide +kernel

private def box21995_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram24_run0.bind (run row21995Orientation.signs 27 0xb094b06490a3b69363a2a362a63240b1b481b4909460a64084ba63b9a3b840b1b48194a0b4909460b64084ba84b1a0b140b18451b4a0))).map Grid.toRows)
private def box21995_10_gram24_run32 : Option (Grid 12) := box21995_10_gram24_run32Rows.map Grid.ofRows
private theorem box21995_10_gram24_run32_eq : (box21995_10_gram24_run0.bind (run row21995Orientation.signs 27 0xb094b06490a3b69363a2a362a63240b1b481b4909460a64084ba63b9a3b840b1b48194a0b4909460b64084ba84b1a0b140b18451b4a0)) = box21995_10_gram24_run32 := by decide +kernel

private theorem box21995_10_gram24_run : box21995_10_gram23_left.bind (run row21995Orientation.signs 59 0xb094b06490a3b69363a2a362a63240b1b481b4909460a64084ba63b9a3b840b1b48194a0b4909460b64084ba84b1a0b140b18451b4a094a0b46084a7a2b5a1b5a532a8b1a5b174b154b1a0b140b1b4a0b690b4607120b3103210a1b8a1b5a8b2a3b2a0b2a5327032a2b1b351b251b051325021505310) = box21995_10_gram24_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xb094b06490a3b69363a2a362a63240b1b481b4909460a64084ba63b9a3b840b1b48194a0b4909460b64084ba84b1a0b140b18451b4a094a0b46084a7a2b5a1b5a532a8b1a5b174b154b1a0b140b1b4a0b690b4607120b3103210a1b8a1b5a8b2a3b2a0b2a5327032a2b1b351b251b051325021505310 box21995_10_gram24_run0_eq (box21995_10_gram24_run32_eq)

def box21995_10_gram24 : Tree 12 := .close 59 0xb094b06490a3b69363a2a362a63240b1b481b4909460a64084ba63b9a3b840b1b48194a0b4909460b64084ba84b1a0b140b18451b4a094a0b46084a7a2b5a1b5a532a8b1a5b174b154b1a0b140b1b4a0b690b4607120b3103210a1b8a1b5a8b2a3b2a0b2a5327032a2b1b351b251b051325021505310
private theorem box21995_10_gram24_checked : box21995_10_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram24_run (by decide +kernel)

private def box21995_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram23_right.bind (run row21995Orientation.signs 32 0xa164a693a96363a2a362a63261b0a640321063b9b693215363a240b1b4a0b640a6403210a3b8a2b52153a3b2a8b1a5b140b1b251b4a0a0b140b1b4a163b9a1b5b2a3a532b690b3103210a1b82153a8b2a3b2a0b2a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram25_run0 : Option (Grid 12) := box21995_10_gram25_run0Rows.map Grid.ofRows
private theorem box21995_10_gram25_run0_eq : (box21995_10_gram23_right.bind (run row21995Orientation.signs 32 0xa164a693a96363a2a362a63261b0a640321063b9b693215363a240b1b4a0b640a6403210a3b8a2b52153a3b2a8b1a5b140b1b251b4a0a0b140b1b4a163b9a1b5b2a3a532b690b3103210a1b82153a8b2a3b2a0b2a2b1b351b251b051325021505310)) = box21995_10_gram25_run0 := by decide +kernel

private def box21995_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram25_run0.bind (run row21995Orientation.signs 17 0xa164a693a96363a2a362a63261b0a640321063b9b693215363a240b1b4a0b640a640))).map Grid.toRows)
private def box21995_10_gram25_run32 : Option (Grid 12) := box21995_10_gram25_run32Rows.map Grid.ofRows
private theorem box21995_10_gram25_run32_eq : (box21995_10_gram25_run0.bind (run row21995Orientation.signs 17 0xa164a693a96363a2a362a63261b0a640321063b9b693215363a240b1b4a0b640a640)) = box21995_10_gram25_run32 := by decide +kernel

private theorem box21995_10_gram25_run : box21995_10_gram23_right.bind (run row21995Orientation.signs 49 0xa164a693a96363a2a362a63261b0a640321063b9b693215363a240b1b4a0b640a6403210a3b8a2b52153a3b2a8b1a5b140b1b251b4a0a0b140b1b4a163b9a1b5b2a3a532b690b3103210a1b82153a8b2a3b2a0b2a2b1b351b251b051325021505310) = box21995_10_gram25_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xa164a693a96363a2a362a63261b0a640321063b9b693215363a240b1b4a0b640a6403210a3b8a2b52153a3b2a8b1a5b140b1b251b4a0a0b140b1b4a163b9a1b5b2a3a532b690b3103210a1b82153a8b2a3b2a0b2a2b1b351b251b051325021505310 box21995_10_gram25_run0_eq (box21995_10_gram25_run32_eq)

def box21995_10_gram25 : Tree 12 := .close 49 0xa164a693a96363a2a362a63261b0a640321063b9b693215363a240b1b4a0b640a6403210a3b8a2b52153a3b2a8b1a5b140b1b251b4a0a0b140b1b4a163b9a1b5b2a3a532b690b3103210a1b82153a8b2a3b2a0b2a2b1b351b251b051325021505310
private theorem box21995_10_gram25_checked : box21995_10_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram25_run (by decide +kernel)

def box21995_10_gram23 : Tree 12 := .split 10 0xa0b1a3b8a1b8a8b7b781b690b31071b5b751b051 0 5 (197108018355788) box21995_10_gram24 box21995_10_gram25
private theorem box21995_10_gram23_checked : box21995_10_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram23_run box21995_10_gram23_left_eq box21995_10_gram23_right_eq box21995_10_gram24_checked box21995_10_gram25_checked

private def box21995_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram22_right.bind (run row21995Orientation.signs 4 0xb720b310b251b051))).map Grid.toRows)
private def box21995_10_gram26_run0 : Option (Grid 12) := box21995_10_gram26_run0Rows.map Grid.ofRows
private theorem box21995_10_gram26_run0_eq : (box21995_10_gram22_right.bind (run row21995Orientation.signs 4 0xb720b310b251b051)) = box21995_10_gram26_run0 := by decide +kernel

private theorem box21995_10_gram26_run : box21995_10_gram22_right.bind (run row21995Orientation.signs 4 0xb720b310b251b051) = box21995_10_gram26_run0 :=
  box21995_10_gram26_run0_eq

private def box21995_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram26_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box21995_10_gram26_left : Option (Grid 12) := box21995_10_gram26_leftRows.map Grid.ofRows
private theorem box21995_10_gram26_left_eq : splitChild? row21995Orientation.signs box21995_10_gram26_run0 0 0 0 5 (197108018355788) false = box21995_10_gram26_left := by decide +kernel

private def box21995_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram26_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box21995_10_gram26_right : Option (Grid 12) := box21995_10_gram26_rightRows.map Grid.ofRows
private theorem box21995_10_gram26_right_eq : splitChild? row21995Orientation.signs box21995_10_gram26_run0 0 0 0 5 (197108018355788) true = box21995_10_gram26_right := by decide +kernel

private def box21995_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram26_left.bind (run row21995Orientation.signs 14 0xb781b69071203210a1b880537053a8b2a3b2a0b2b251b05121505310))).map Grid.toRows)
private def box21995_10_gram27_run0 : Option (Grid 12) := box21995_10_gram27_run0Rows.map Grid.ofRows
private theorem box21995_10_gram27_run0_eq : (box21995_10_gram26_left.bind (run row21995Orientation.signs 14 0xb781b69071203210a1b880537053a8b2a3b2a0b2b251b05121505310)) = box21995_10_gram27_run0 := by decide +kernel

private theorem box21995_10_gram27_run : box21995_10_gram26_left.bind (run row21995Orientation.signs 14 0xb781b69071203210a1b880537053a8b2a3b2a0b2b251b05121505310) = box21995_10_gram27_run0 :=
  box21995_10_gram27_run0_eq

private def box21995_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram27_run0 0 0 1 11 (64025484398270) false).map Grid.toRows)
private def box21995_10_gram27_left : Option (Grid 12) := box21995_10_gram27_leftRows.map Grid.ofRows
private theorem box21995_10_gram27_left_eq : splitChild? row21995Orientation.signs box21995_10_gram27_run0 0 0 1 11 (64025484398270) false = box21995_10_gram27_left := by decide +kernel

private def box21995_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram27_run0 0 0 1 11 (64025484398270) true).map Grid.toRows)
private def box21995_10_gram27_right : Option (Grid 12) := box21995_10_gram27_rightRows.map Grid.ofRows
private theorem box21995_10_gram27_right_eq : splitChild? row21995Orientation.signs box21995_10_gram27_run0 0 0 1 11 (64025484398270) true = box21995_10_gram27_right := by decide +kernel

private def box21995_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram27_left.bind (run row21995Orientation.signs 32 0xa094a084a96490649083a8b184b140b1b48194b0b4a0a690b49094609840a64084baa0b4a164a0649083a0b140b18451a6b094b0b4a0b4609460a1b884a798b3a8b198b174b154b1a0b140b1a64191b061b0b4a0b690b460b310a1b8a1b5a8b2a532a0b1b251b051))).map Grid.toRows)
private def box21995_10_gram28_run0 : Option (Grid 12) := box21995_10_gram28_run0Rows.map Grid.ofRows
private theorem box21995_10_gram28_run0_eq : (box21995_10_gram27_left.bind (run row21995Orientation.signs 32 0xa094a084a96490649083a8b184b140b1b48194b0b4a0a690b49094609840a64084baa0b4a164a0649083a0b140b18451a6b094b0b4a0b4609460a1b884a798b3a8b198b174b154b1a0b140b1a64191b061b0b4a0b690b460b310a1b8a1b5a8b2a532a0b1b251b051)) = box21995_10_gram28_run0 := by decide +kernel

private def box21995_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram28_run0.bind (run row21995Orientation.signs 20 0xa094a084a96490649083a8b184b140b1b48194b0b4a0a690b49094609840a64084baa0b4a164a064))).map Grid.toRows)
private def box21995_10_gram28_run32 : Option (Grid 12) := box21995_10_gram28_run32Rows.map Grid.ofRows
private theorem box21995_10_gram28_run32_eq : (box21995_10_gram28_run0.bind (run row21995Orientation.signs 20 0xa094a084a96490649083a8b184b140b1b48194b0b4a0a690b49094609840a64084baa0b4a164a064)) = box21995_10_gram28_run32 := by decide +kernel

private theorem box21995_10_gram28_run : box21995_10_gram27_left.bind (run row21995Orientation.signs 52 0xa094a084a96490649083a8b184b140b1b48194b0b4a0a690b49094609840a64084baa0b4a164a0649083a0b140b18451a6b094b0b4a0b4609460a1b884a798b3a8b198b174b154b1a0b140b1a64191b061b0b4a0b690b460b310a1b8a1b5a8b2a532a0b1b251b051) = box21995_10_gram28_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xa094a084a96490649083a8b184b140b1b48194b0b4a0a690b49094609840a64084baa0b4a164a0649083a0b140b18451a6b094b0b4a0b4609460a1b884a798b3a8b198b174b154b1a0b140b1a64191b061b0b4a0b690b460b310a1b8a1b5a8b2a532a0b1b251b051 box21995_10_gram28_run0_eq (box21995_10_gram28_run32_eq)

def box21995_10_gram28 : Tree 12 := .close 52 0xa094a084a96490649083a8b184b140b1b48194b0b4a0a690b49094609840a64084baa0b4a164a0649083a0b140b18451a6b094b0b4a0b4609460a1b884a798b3a8b198b174b154b1a0b140b1a64191b061b0b4a0b690b460b310a1b8a1b5a8b2a532a0b1b251b051
private theorem box21995_10_gram28_checked : box21995_10_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram28_run (by decide +kernel)

private def box21995_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram27_right.bind (run row21995Orientation.signs 32 0xb481b490946084baa8b140b1b481b490946084baa164908384b140b18451a6b0b4a0b460847598b374b154b1a0b140b161b0b4a0b690b460b310a1b8a8b2a0b2a0b1b251b051))).map Grid.toRows)
private def box21995_10_gram29_run0 : Option (Grid 12) := box21995_10_gram29_run0Rows.map Grid.ofRows
private theorem box21995_10_gram29_run0_eq : (box21995_10_gram27_right.bind (run row21995Orientation.signs 32 0xb481b490946084baa8b140b1b481b490946084baa164908384b140b18451a6b0b4a0b460847598b374b154b1a0b140b161b0b4a0b690b460b310a1b8a8b2a0b2a0b1b251b051)) = box21995_10_gram29_run0 := by decide +kernel

private def box21995_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram29_run0.bind (run row21995Orientation.signs 3 0xb481b4909460))).map Grid.toRows)
private def box21995_10_gram29_run32 : Option (Grid 12) := box21995_10_gram29_run32Rows.map Grid.ofRows
private theorem box21995_10_gram29_run32_eq : (box21995_10_gram29_run0.bind (run row21995Orientation.signs 3 0xb481b4909460)) = box21995_10_gram29_run32 := by decide +kernel

private theorem box21995_10_gram29_run : box21995_10_gram27_right.bind (run row21995Orientation.signs 35 0xb481b490946084baa8b140b1b481b490946084baa164908384b140b18451a6b0b4a0b460847598b374b154b1a0b140b161b0b4a0b690b460b310a1b8a8b2a0b2a0b1b251b051) = box21995_10_gram29_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xb481b490946084baa8b140b1b481b490946084baa164908384b140b18451a6b0b4a0b460847598b374b154b1a0b140b161b0b4a0b690b460b310a1b8a8b2a0b2a0b1b251b051 box21995_10_gram29_run0_eq (box21995_10_gram29_run32_eq)

def box21995_10_gram29 : Tree 12 := .close 35 0xb481b490946084baa8b140b1b481b490946084baa164908384b140b18451a6b0b4a0b460847598b374b154b1a0b140b161b0b4a0b690b460b310a1b8a8b2a0b2a0b1b251b051
private theorem box21995_10_gram29_checked : box21995_10_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram29_run (by decide +kernel)

def box21995_10_gram27 : Tree 12 := .split 14 0xb781b69071203210a1b880537053a8b2a3b2a0b2b251b05121505310 1 11 (64025484398270) box21995_10_gram28 box21995_10_gram29
private theorem box21995_10_gram27_checked : box21995_10_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram27_run box21995_10_gram27_left_eq box21995_10_gram27_right_eq box21995_10_gram28_checked box21995_10_gram29_checked

private def box21995_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram26_right.bind (run row21995Orientation.signs 28 0xa0b271203210a1b8a1b5b2a32153a8b2a3b2a53270323210b2a32153a3b2a2b1b2513210a3b8a1b821538053a8b2b351b251325021505310))).map Grid.toRows)
private def box21995_10_gram30_run0 : Option (Grid 12) := box21995_10_gram30_run0Rows.map Grid.ofRows
private theorem box21995_10_gram30_run0_eq : (box21995_10_gram26_right.bind (run row21995Orientation.signs 28 0xa0b271203210a1b8a1b5b2a32153a8b2a3b2a53270323210b2a32153a3b2a2b1b2513210a3b8a1b821538053a8b2b351b251325021505310)) = box21995_10_gram30_run0 := by decide +kernel

private theorem box21995_10_gram30_run : box21995_10_gram26_right.bind (run row21995Orientation.signs 28 0xa0b271203210a1b8a1b5b2a32153a8b2a3b2a53270323210b2a32153a3b2a2b1b2513210a3b8a1b821538053a8b2b351b251325021505310) = box21995_10_gram30_run0 :=
  box21995_10_gram30_run0_eq

private def box21995_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram30_run0 0 0 1 11 (64025484398270) false).map Grid.toRows)
private def box21995_10_gram30_left : Option (Grid 12) := box21995_10_gram30_leftRows.map Grid.ofRows
private theorem box21995_10_gram30_left_eq : splitChild? row21995Orientation.signs box21995_10_gram30_run0 0 0 1 11 (64025484398270) false = box21995_10_gram30_left := by decide +kernel

private def box21995_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram30_run0 0 0 1 11 (64025484398270) true).map Grid.toRows)
private def box21995_10_gram30_right : Option (Grid 12) := box21995_10_gram30_rightRows.map Grid.ofRows
private theorem box21995_10_gram30_right_eq : splitChild? row21995Orientation.signs box21995_10_gram30_run0 0 0 1 11 (64025484398270) true = box21995_10_gram30_right := by decide +kernel

private def box21995_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram30_left.bind (run row21995Orientation.signs 29 0xa09690a4a094a064908340b194b0b4a0a690b4909460a64098b39083a0b140b1b4a0b460b310a1b8a1b598b3a8b2a532a2b1a0b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram31_run0 : Option (Grid 12) := box21995_10_gram31_run0Rows.map Grid.ofRows
private theorem box21995_10_gram31_run0_eq : (box21995_10_gram30_left.bind (run row21995Orientation.signs 29 0xa09690a4a094a064908340b194b0b4a0a690b4909460a64098b39083a0b140b1b4a0b460b310a1b8a1b598b3a8b2a532a2b1a0b1b351b251b051)) = box21995_10_gram31_run0 := by decide +kernel

private theorem box21995_10_gram31_run : box21995_10_gram30_left.bind (run row21995Orientation.signs 29 0xa09690a4a094a064908340b194b0b4a0a690b4909460a64098b39083a0b140b1b4a0b460b310a1b8a1b598b3a8b2a532a2b1a0b1b351b251b051) = box21995_10_gram31_run0 :=
  box21995_10_gram31_run0_eq

def box21995_10_gram31 : Tree 12 := .close 29 0xa09690a4a094a064908340b194b0b4a0a690b4909460a64098b39083a0b140b1b4a0b460b310a1b8a1b598b3a8b2a532a2b1a0b1b351b251b051
private theorem box21995_10_gram31_checked : box21995_10_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram31_run (by decide +kernel)

private def box21995_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram30_right.bind (run row21995Orientation.signs 32 0xb481b4a0b490946084ba90a4a094a06440b18451a6b094b0b4a0b690b4909460a6408475908374b154b1a0b140b1a6b0b4a0b460b720a1b898b3a8b2a0b180b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram32_run0 : Option (Grid 12) := box21995_10_gram32_run0Rows.map Grid.ofRows
private theorem box21995_10_gram32_run0_eq : (box21995_10_gram30_right.bind (run row21995Orientation.signs 32 0xb481b4a0b490946084ba90a4a094a06440b18451a6b094b0b4a0b690b4909460a6408475908374b154b1a0b140b1a6b0b4a0b460b720a1b898b3a8b2a0b180b1b351b251b051)) = box21995_10_gram32_run0 := by decide +kernel

private def box21995_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram32_run0.bind (run row21995Orientation.signs 3 0xb481b4a0b490))).map Grid.toRows)
private def box21995_10_gram32_run32 : Option (Grid 12) := box21995_10_gram32_run32Rows.map Grid.ofRows
private theorem box21995_10_gram32_run32_eq : (box21995_10_gram32_run0.bind (run row21995Orientation.signs 3 0xb481b4a0b490)) = box21995_10_gram32_run32 := by decide +kernel

private theorem box21995_10_gram32_run : box21995_10_gram30_right.bind (run row21995Orientation.signs 35 0xb481b4a0b490946084ba90a4a094a06440b18451a6b094b0b4a0b690b4909460a6408475908374b154b1a0b140b1a6b0b4a0b460b720a1b898b3a8b2a0b180b1b351b251b051) = box21995_10_gram32_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xb481b4a0b490946084ba90a4a094a06440b18451a6b094b0b4a0b690b4909460a6408475908374b154b1a0b140b1a6b0b4a0b460b720a1b898b3a8b2a0b180b1b351b251b051 box21995_10_gram32_run0_eq (box21995_10_gram32_run32_eq)

def box21995_10_gram32 : Tree 12 := .close 35 0xb481b4a0b490946084ba90a4a094a06440b18451a6b094b0b4a0b690b4909460a6408475908374b154b1a0b140b1a6b0b4a0b460b720a1b898b3a8b2a0b180b1b351b251b051
private theorem box21995_10_gram32_checked : box21995_10_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram32_run (by decide +kernel)

def box21995_10_gram30 : Tree 12 := .split 28 0xa0b271203210a1b8a1b5b2a32153a8b2a3b2a53270323210b2a32153a3b2a2b1b2513210a3b8a1b821538053a8b2b351b251325021505310 1 11 (64025484398270) box21995_10_gram31 box21995_10_gram32
private theorem box21995_10_gram30_checked : box21995_10_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram30_run box21995_10_gram30_left_eq box21995_10_gram30_right_eq box21995_10_gram31_checked box21995_10_gram32_checked

def box21995_10_gram26 : Tree 12 := .split 4 0xb720b310b251b051 0 5 (197108018355788) box21995_10_gram27 box21995_10_gram30
private theorem box21995_10_gram26_checked : box21995_10_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram26_run box21995_10_gram26_left_eq box21995_10_gram26_right_eq box21995_10_gram27_checked box21995_10_gram30_checked

def box21995_10_gram22 : Tree 12 := .split 6 0x712070323210215321505310 1 11 (58365517893410) box21995_10_gram23 box21995_10_gram26
private theorem box21995_10_gram22_checked : box21995_10_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram22_run box21995_10_gram22_left_eq box21995_10_gram22_right_eq box21995_10_gram23_checked box21995_10_gram26_checked

def box21995_10_gram12 : Tree 12 := .split 0 0x0 0 5 (186364358596802) box21995_10_gram13 box21995_10_gram22
theorem box21995_10_gram12_checked : box21995_10_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram12_run box21995_10_gram12_left_eq box21995_10_gram12_right_eq box21995_10_gram13_checked box21995_10_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
