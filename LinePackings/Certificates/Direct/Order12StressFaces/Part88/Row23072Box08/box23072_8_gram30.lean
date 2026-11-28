module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box08.Bounds

/-! # Gram checks for row 23072 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram0_right.bind (run row23072Orientation.signs 19 0x5021213032102153321021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23072_8_gram30_run0 : Option (Grid 12) := box23072_8_gram30_run0Rows.map Grid.ofRows
private theorem box23072_8_gram30_run0_eq : (box23072_8_gram0_right.bind (run row23072Orientation.signs 19 0x5021213032102153321021303210215321303210215321303210215321303210215321303210)) = box23072_8_gram30_run0 := by decide +kernel

private theorem box23072_8_gram30_run : box23072_8_gram0_right.bind (run row23072Orientation.signs 19 0x5021213032102153321021303210215321303210215321303210215321303210215321303210) = box23072_8_gram30_run0 :=
  box23072_8_gram30_run0_eq

private def box23072_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram30_run0 0 0 1 11 (160892363325204) false).map Grid.toRows)
private def box23072_8_gram30_left : Option (Grid 12) := box23072_8_gram30_leftRows.map Grid.ofRows
private theorem box23072_8_gram30_left_eq : splitChild? row23072Orientation.signs box23072_8_gram30_run0 0 0 1 11 (160892363325204) false = box23072_8_gram30_left := by decide +kernel

private def box23072_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram30_run0 0 0 1 11 (160892363325204) true).map Grid.toRows)
private def box23072_8_gram30_right : Option (Grid 12) := box23072_8_gram30_rightRows.map Grid.ofRows
private theorem box23072_8_gram30_right_eq : splitChild? row23072Orientation.signs box23072_8_gram30_run0 0 0 1 11 (160892363325204) true = box23072_8_gram30_right := by decide +kernel

private def box23072_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram30_left.bind (run row23072Orientation.signs 3 0x54b1b460b051))).map Grid.toRows)
private def box23072_8_gram31_run0 : Option (Grid 12) := box23072_8_gram31_run0Rows.map Grid.ofRows
private theorem box23072_8_gram31_run0_eq : (box23072_8_gram30_left.bind (run row23072Orientation.signs 3 0x54b1b460b051)) = box23072_8_gram31_run0 := by decide +kernel

private theorem box23072_8_gram31_run : box23072_8_gram30_left.bind (run row23072Orientation.signs 3 0x54b1b460b051) = box23072_8_gram31_run0 :=
  box23072_8_gram31_run0_eq

private def box23072_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram31_run0 0 0 0 5 (164112083742768) false).map Grid.toRows)
private def box23072_8_gram31_left : Option (Grid 12) := box23072_8_gram31_leftRows.map Grid.ofRows
private theorem box23072_8_gram31_left_eq : splitChild? row23072Orientation.signs box23072_8_gram31_run0 0 0 0 5 (164112083742768) false = box23072_8_gram31_left := by decide +kernel

private def box23072_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram31_run0 0 0 0 5 (164112083742768) true).map Grid.toRows)
private def box23072_8_gram31_right : Option (Grid 12) := box23072_8_gram31_rightRows.map Grid.ofRows
private theorem box23072_8_gram31_right_eq : splitChild? row23072Orientation.signs box23072_8_gram31_run0 0 0 0 5 (164112083742768) true = box23072_8_gram31_right := by decide +kernel

private def box23072_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram31_left.bind (run row23072Orientation.signs 32 0x754074ba54ba70baa587a087b7a4a0648053b052b732753254b1a8617461b2614061b2518621b321502161b0b4906490b960b460b1602150213053207120612032107385a164b2538253715376a26052753286b1a261b0614061b351b051502161b06490215021305320321061b57385705365b270626052b251b05180515021215065405310))).map Grid.toRows)
private def box23072_8_gram32_run0 : Option (Grid 12) := box23072_8_gram32_run0Rows.map Grid.ofRows
private theorem box23072_8_gram32_run0_eq : (box23072_8_gram31_left.bind (run row23072Orientation.signs 32 0x754074ba54ba70baa587a087b7a4a0648053b052b732753254b1a8617461b2614061b2518621b321502161b0b4906490b960b460b1602150213053207120612032107385a164b2538253715376a26052753286b1a261b0614061b351b051502161b06490215021305320321061b57385705365b270626052b251b05180515021215065405310)) = box23072_8_gram32_run0 := by decide +kernel

private def box23072_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram32_run0.bind (run row23072Orientation.signs 32 0x754074ba54ba70baa587a087b7a4a0648053b052b732753254b1a8617461b2614061b2518621b321502161b0b4906490b960b460b1602150213053207120612032107385a164))).map Grid.toRows)
private def box23072_8_gram32_run32 : Option (Grid 12) := box23072_8_gram32_run32Rows.map Grid.ofRows
private theorem box23072_8_gram32_run32_eq : (box23072_8_gram32_run0.bind (run row23072Orientation.signs 32 0x754074ba54ba70baa587a087b7a4a0648053b052b732753254b1a8617461b2614061b2518621b321502161b0b4906490b960b460b1602150213053207120612032107385a164)) = box23072_8_gram32_run32 := by decide +kernel

private def box23072_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram32_run32.bind (run row23072Orientation.signs 3 0x754074ba54ba))).map Grid.toRows)
private def box23072_8_gram32_run64 : Option (Grid 12) := box23072_8_gram32_run64Rows.map Grid.ofRows
private theorem box23072_8_gram32_run64_eq : (box23072_8_gram32_run32.bind (run row23072Orientation.signs 3 0x754074ba54ba)) = box23072_8_gram32_run64 := by decide +kernel

private theorem box23072_8_gram32_run : box23072_8_gram31_left.bind (run row23072Orientation.signs 67 0x754074ba54ba70baa587a087b7a4a0648053b052b732753254b1a8617461b2614061b2518621b321502161b0b4906490b960b460b1602150213053207120612032107385a164b2538253715376a26052753286b1a261b0614061b351b051502161b06490215021305320321061b57385705365b270626052b251b05180515021215065405310) = box23072_8_gram32_run64 :=
  run_from_eq row23072Orientation.signs 32 35 0x754074ba54ba70baa587a087b7a4a0648053b052b732753254b1a8617461b2614061b2518621b321502161b0b4906490b960b460b1602150213053207120612032107385a164b2538253715376a26052753286b1a261b0614061b351b051502161b06490215021305320321061b57385705365b270626052b251b05180515021215065405310 box23072_8_gram32_run0_eq (run_from_eq row23072Orientation.signs 32 3 0x754074ba54ba70baa587a087b7a4a0648053b052b732753254b1a8617461b2614061b2518621b321502161b0b4906490b960b460b1602150213053207120612032107385a164 box23072_8_gram32_run32_eq (box23072_8_gram32_run64_eq))

def box23072_8_gram32 : Tree 12 := .close 67 0x754074ba54ba70baa587a087b7a4a0648053b052b732753254b1a8617461b2614061b2518621b321502161b0b4906490b960b460b1602150213053207120612032107385a164b2538253715376a26052753286b1a261b0614061b351b051502161b06490215021305320321061b57385705365b270626052b251b05180515021215065405310
private theorem box23072_8_gram32_checked : box23072_8_gram32.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram32_run (by decide +kernel)

private theorem box23072_8_gram33_run : box23072_8_gram31_right.bind (run row23072Orientation.signs 0 0x0) = box23072_8_gram31_right :=
  run_from_zero row23072Orientation.signs 0 box23072_8_gram31_right

private def box23072_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram31_right 0 0 1 11 (137782141837352) false).map Grid.toRows)
private def box23072_8_gram33_left : Option (Grid 12) := box23072_8_gram33_leftRows.map Grid.ofRows
private theorem box23072_8_gram33_left_eq : splitChild? row23072Orientation.signs box23072_8_gram31_right 0 0 1 11 (137782141837352) false = box23072_8_gram33_left := by decide +kernel

private def box23072_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram31_right 0 0 1 11 (137782141837352) true).map Grid.toRows)
private def box23072_8_gram33_right : Option (Grid 12) := box23072_8_gram33_rightRows.map Grid.ofRows
private theorem box23072_8_gram33_right_eq : splitChild? row23072Orientation.signs box23072_8_gram31_right 0 0 1 11 (137782141837352) true = box23072_8_gram33_right := by decide +kernel

private def box23072_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram33_left.bind (run row23072Orientation.signs 3 0x61b061b5b051))).map Grid.toRows)
private def box23072_8_gram34_run0 : Option (Grid 12) := box23072_8_gram34_run0Rows.map Grid.ofRows
private theorem box23072_8_gram34_run0_eq : (box23072_8_gram33_left.bind (run row23072Orientation.signs 3 0x61b061b5b051)) = box23072_8_gram34_run0 := by decide +kernel

private theorem box23072_8_gram34_run : box23072_8_gram33_left.bind (run row23072Orientation.signs 3 0x61b061b5b051) = box23072_8_gram34_run0 :=
  box23072_8_gram34_run0_eq

private def box23072_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram34_run0 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box23072_8_gram34_left : Option (Grid 12) := box23072_8_gram34_leftRows.map Grid.ofRows
private theorem box23072_8_gram34_left_eq : splitChild? row23072Orientation.signs box23072_8_gram34_run0 0 0 0 5 (185612445021838) false = box23072_8_gram34_left := by decide +kernel

private def box23072_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram34_run0 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box23072_8_gram34_right : Option (Grid 12) := box23072_8_gram34_rightRows.map Grid.ofRows
private theorem box23072_8_gram34_right_eq : splitChild? row23072Orientation.signs box23072_8_gram34_run0 0 0 0 5 (185612445021838) true = box23072_8_gram34_right := by decide +kernel

private def box23072_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram34_left.bind (run row23072Orientation.signs 30 0xa875a5b1a871a187a1647164a8616490712074baa164b781406161b0b4906490b960746021307120321061b57153705370626052b051215065105310))).map Grid.toRows)
private def box23072_8_gram35_run0 : Option (Grid 12) := box23072_8_gram35_run0Rows.map Grid.ofRows
private theorem box23072_8_gram35_run0_eq : (box23072_8_gram34_left.bind (run row23072Orientation.signs 30 0xa875a5b1a871a187a1647164a8616490712074baa164b781406161b0b4906490b960746021307120321061b57153705370626052b051215065105310)) = box23072_8_gram35_run0 := by decide +kernel

private theorem box23072_8_gram35_run : box23072_8_gram34_left.bind (run row23072Orientation.signs 30 0xa875a5b1a871a187a1647164a8616490712074baa164b781406161b0b4906490b960746021307120321061b57153705370626052b051215065105310) = box23072_8_gram35_run0 :=
  box23072_8_gram35_run0_eq

def box23072_8_gram35 : Tree 12 := .close 30 0xa875a5b1a871a187a1647164a8616490712074baa164b781406161b0b4906490b960746021307120321061b57153705370626052b051215065105310
private theorem box23072_8_gram35_checked : box23072_8_gram35.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram35_run (by decide +kernel)

private def box23072_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram34_right.bind (run row23072Orientation.signs 12 0x21537032a861b4603210a16461b57385b051215065105310))).map Grid.toRows)
private def box23072_8_gram36_run0 : Option (Grid 12) := box23072_8_gram36_run0Rows.map Grid.ofRows
private theorem box23072_8_gram36_run0_eq : (box23072_8_gram34_right.bind (run row23072Orientation.signs 12 0x21537032a861b4603210a16461b57385b051215065105310)) = box23072_8_gram36_run0 := by decide +kernel

private theorem box23072_8_gram36_run : box23072_8_gram34_right.bind (run row23072Orientation.signs 12 0x21537032a861b4603210a16461b57385b051215065105310) = box23072_8_gram36_run0 :=
  box23072_8_gram36_run0_eq

private def box23072_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram36_run0 0 0 1 11 (126227031093426) false).map Grid.toRows)
private def box23072_8_gram36_left : Option (Grid 12) := box23072_8_gram36_leftRows.map Grid.ofRows
private theorem box23072_8_gram36_left_eq : splitChild? row23072Orientation.signs box23072_8_gram36_run0 0 0 1 11 (126227031093426) false = box23072_8_gram36_left := by decide +kernel

private def box23072_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram36_run0 0 0 1 11 (126227031093426) true).map Grid.toRows)
private def box23072_8_gram36_right : Option (Grid 12) := box23072_8_gram36_rightRows.map Grid.ofRows
private theorem box23072_8_gram36_right_eq : splitChild? row23072Orientation.signs box23072_8_gram36_run0 0 0 1 11 (126227031093426) true = box23072_8_gram36_right := by decide +kernel

private def box23072_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram36_left.bind (run row23072Orientation.signs 22 0xa5b1a3b0a1b5a587a0b1a861a261a16464904061649040616490b72086b1b261406161b0a3b861b5b351b051))).map Grid.toRows)
private def box23072_8_gram37_run0 : Option (Grid 12) := box23072_8_gram37_run0Rows.map Grid.ofRows
private theorem box23072_8_gram37_run0_eq : (box23072_8_gram36_left.bind (run row23072Orientation.signs 22 0xa5b1a3b0a1b5a587a0b1a861a261a16464904061649040616490b72086b1b261406161b0a3b861b5b351b051)) = box23072_8_gram37_run0 := by decide +kernel

private theorem box23072_8_gram37_run : box23072_8_gram36_left.bind (run row23072Orientation.signs 22 0xa5b1a3b0a1b5a587a0b1a861a261a16464904061649040616490b72086b1b261406161b0a3b861b5b351b051) = box23072_8_gram37_run0 :=
  box23072_8_gram37_run0_eq

private def box23072_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram37_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23072_8_gram37_left : Option (Grid 12) := box23072_8_gram37_leftRows.map Grid.ofRows
private theorem box23072_8_gram37_left_eq : splitChild? row23072Orientation.signs box23072_8_gram37_run0 0 0 0 5 (196362625661373) false = box23072_8_gram37_left := by decide +kernel

private def box23072_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram37_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23072_8_gram37_right : Option (Grid 12) := box23072_8_gram37_rightRows.map Grid.ofRows
private theorem box23072_8_gram37_right_eq : splitChild? row23072Orientation.signs box23072_8_gram37_run0 0 0 0 5 (196362625661373) true = box23072_8_gram37_right := by decide +kernel

private def box23072_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram37_left.bind (run row23072Orientation.signs 19 0xa064a672a07276a1a2614061a23161b06490712071baa375b75370536052b351b05121505310))).map Grid.toRows)
private def box23072_8_gram38_run0 : Option (Grid 12) := box23072_8_gram38_run0Rows.map Grid.ofRows
private theorem box23072_8_gram38_run0_eq : (box23072_8_gram37_left.bind (run row23072Orientation.signs 19 0xa064a672a07276a1a2614061a23161b06490712071baa375b75370536052b351b05121505310)) = box23072_8_gram38_run0 := by decide +kernel

private theorem box23072_8_gram38_run : box23072_8_gram37_left.bind (run row23072Orientation.signs 19 0xa064a672a07276a1a2614061a23161b06490712071baa375b75370536052b351b05121505310) = box23072_8_gram38_run0 :=
  box23072_8_gram38_run0_eq

def box23072_8_gram38 : Tree 12 := .close 19 0xa064a672a07276a1a2614061a23161b06490712071baa375b75370536052b351b05121505310
private theorem box23072_8_gram38_checked : box23072_8_gram38.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram38_run (by decide +kernel)

private def box23072_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram37_right.bind (run row23072Orientation.signs 26 0x41baa187a8757164a853a5b174617621b490b960712074ba71baa3b8b753a153215370537032b351a351b051a321325021505310))).map Grid.toRows)
private def box23072_8_gram39_run0 : Option (Grid 12) := box23072_8_gram39_run0Rows.map Grid.ofRows
private theorem box23072_8_gram39_run0_eq : (box23072_8_gram37_right.bind (run row23072Orientation.signs 26 0x41baa187a8757164a853a5b174617621b490b960712074ba71baa3b8b753a153215370537032b351a351b051a321325021505310)) = box23072_8_gram39_run0 := by decide +kernel

private theorem box23072_8_gram39_run : box23072_8_gram37_right.bind (run row23072Orientation.signs 26 0x41baa187a8757164a853a5b174617621b490b960712074ba71baa3b8b753a153215370537032b351a351b051a321325021505310) = box23072_8_gram39_run0 :=
  box23072_8_gram39_run0_eq

def box23072_8_gram39 : Tree 12 := .close 26 0x41baa187a8757164a853a5b174617621b490b960712074ba71baa3b8b753a153215370537032b351a351b051a321325021505310
private theorem box23072_8_gram39_checked : box23072_8_gram39.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box23072_8_gram39_run (by decide +kernel)

def box23072_8_gram37 : Tree 12 := .split 22 0xa5b1a3b0a1b5a587a0b1a861a261a16464904061649040616490b72086b1b261406161b0a3b861b5b351b051 0 5 (196362625661373) box23072_8_gram38 box23072_8_gram39
private theorem box23072_8_gram37_checked : box23072_8_gram37.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box23072_8_gram37_run box23072_8_gram37_left_eq box23072_8_gram37_right_eq box23072_8_gram38_checked box23072_8_gram39_checked

private def box23072_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram36_right.bind (run row23072Orientation.signs 32 0xa187a875a1647164a5b1a86176216490712074baa18721b5a16471647064215376a286b186717461b261a261406161b0b4906490b9607120321074ba71ba61b521b5b753b2614061b351b05161b0))).map Grid.toRows)
private def box23072_8_gram40_run0 : Option (Grid 12) := box23072_8_gram40_run0Rows.map Grid.ofRows
private theorem box23072_8_gram40_run0_eq : (box23072_8_gram36_right.bind (run row23072Orientation.signs 32 0xa187a875a1647164a5b1a86176216490712074baa18721b5a16471647064215376a286b186717461b261a261406161b0b4906490b9607120321074ba71ba61b521b5b753b2614061b351b05161b0)) = box23072_8_gram40_run0 := by decide +kernel

private def box23072_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram40_run0.bind (run row23072Orientation.signs 7 0xa187a875a1647164a5b1a8617621))).map Grid.toRows)
private def box23072_8_gram40_run32 : Option (Grid 12) := box23072_8_gram40_run32Rows.map Grid.ofRows
private theorem box23072_8_gram40_run32_eq : (box23072_8_gram40_run0.bind (run row23072Orientation.signs 7 0xa187a875a1647164a5b1a8617621)) = box23072_8_gram40_run32 := by decide +kernel

private theorem box23072_8_gram40_run : box23072_8_gram36_right.bind (run row23072Orientation.signs 39 0xa187a875a1647164a5b1a86176216490712074baa18721b5a16471647064215376a286b186717461b261a261406161b0b4906490b9607120321074ba71ba61b521b5b753b2614061b351b05161b0) = box23072_8_gram40_run32 :=
  run_from_eq row23072Orientation.signs 32 7 0xa187a875a1647164a5b1a86176216490712074baa18721b5a16471647064215376a286b186717461b261a261406161b0b4906490b9607120321074ba71ba61b521b5b753b2614061b351b05161b0 box23072_8_gram40_run0_eq (box23072_8_gram40_run32_eq)

def box23072_8_gram40 : Tree 12 := .close 39 0xa187a875a1647164a5b1a86176216490712074baa18721b5a16471647064215376a286b186717461b261a261406161b0b4906490b9607120321074ba71ba61b521b5b753b2614061b351b05161b0
private theorem box23072_8_gram40_checked : box23072_8_gram40.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box23072_8_gram40_run (by decide +kernel)

def box23072_8_gram36 : Tree 12 := .split 12 0x21537032a861b4603210a16461b57385b051215065105310 1 11 (126227031093426) box23072_8_gram37 box23072_8_gram40
private theorem box23072_8_gram36_checked : box23072_8_gram36.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram36_run box23072_8_gram36_left_eq box23072_8_gram36_right_eq box23072_8_gram37_checked box23072_8_gram40_checked

def box23072_8_gram34 : Tree 12 := .split 3 0x61b061b5b051 0 5 (185612445021838) box23072_8_gram35 box23072_8_gram36
private theorem box23072_8_gram34_checked : box23072_8_gram34.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box23072_8_gram34_run box23072_8_gram34_left_eq box23072_8_gram34_right_eq box23072_8_gram35_checked box23072_8_gram36_checked

private def box23072_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram33_right.bind (run row23072Orientation.signs 16 0x61b521b565b2b261b061406121b5b26161b565b261b0b25354b1b351b251b051))).map Grid.toRows)
private def box23072_8_gram41_run0 : Option (Grid 12) := box23072_8_gram41_run0Rows.map Grid.ofRows
private theorem box23072_8_gram41_run0_eq : (box23072_8_gram33_right.bind (run row23072Orientation.signs 16 0x61b521b565b2b261b061406121b5b26161b565b261b0b25354b1b351b251b051)) = box23072_8_gram41_run0 := by decide +kernel

private theorem box23072_8_gram41_run : box23072_8_gram33_right.bind (run row23072Orientation.signs 16 0x61b521b565b2b261b061406121b5b26161b565b261b0b25354b1b351b251b051) = box23072_8_gram41_run0 :=
  box23072_8_gram41_run0_eq

private def box23072_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram41_run0 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box23072_8_gram41_left : Option (Grid 12) := box23072_8_gram41_leftRows.map Grid.ofRows
private theorem box23072_8_gram41_left_eq : splitChild? row23072Orientation.signs box23072_8_gram41_run0 0 0 0 5 (185612445021838) false = box23072_8_gram41_left := by decide +kernel

private def box23072_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram41_run0 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box23072_8_gram41_right : Option (Grid 12) := box23072_8_gram41_rightRows.map Grid.ofRows
private theorem box23072_8_gram41_right_eq : splitChild? row23072Orientation.signs box23072_8_gram41_run0 0 0 0 5 (185612445021838) true = box23072_8_gram41_right := by decide +kernel

private def box23072_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram41_left.bind (run row23072Orientation.signs 32 0xb175b7a471647642746142614231762161b0b4906490b960b46042607120612074ba71baa1b521b5a164b753705370626052b261b0614061b3514351b051b4906490b96021505310))).map Grid.toRows)
private def box23072_8_gram42_run0 : Option (Grid 12) := box23072_8_gram42_run0Rows.map Grid.ofRows
private theorem box23072_8_gram42_run0_eq : (box23072_8_gram41_left.bind (run row23072Orientation.signs 32 0xb175b7a471647642746142614231762161b0b4906490b960b46042607120612074ba71baa1b521b5a164b753705370626052b261b0614061b3514351b051b4906490b96021505310)) = box23072_8_gram42_run0 := by decide +kernel

private def box23072_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram42_run0.bind (run row23072Orientation.signs 4 0xb175b7a471647642))).map Grid.toRows)
private def box23072_8_gram42_run32 : Option (Grid 12) := box23072_8_gram42_run32Rows.map Grid.ofRows
private theorem box23072_8_gram42_run32_eq : (box23072_8_gram42_run0.bind (run row23072Orientation.signs 4 0xb175b7a471647642)) = box23072_8_gram42_run32 := by decide +kernel

private theorem box23072_8_gram42_run : box23072_8_gram41_left.bind (run row23072Orientation.signs 36 0xb175b7a471647642746142614231762161b0b4906490b960b46042607120612074ba71baa1b521b5a164b753705370626052b261b0614061b3514351b051b4906490b96021505310) = box23072_8_gram42_run32 :=
  run_from_eq row23072Orientation.signs 32 4 0xb175b7a471647642746142614231762161b0b4906490b960b46042607120612074ba71baa1b521b5a164b753705370626052b261b0614061b3514351b051b4906490b96021505310 box23072_8_gram42_run0_eq (box23072_8_gram42_run32_eq)

def box23072_8_gram42 : Tree 12 := .close 36 0xb175b7a471647642746142614231762161b0b4906490b960b46042607120612074ba71baa1b521b5a164b753705370626052b261b0614061b3514351b051b4906490b96021505310
private theorem box23072_8_gram42_checked : box23072_8_gram42.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram42_run (by decide +kernel)

private def box23072_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram41_right.bind (run row23072Orientation.signs 32 0x764074ba7064605274614061b7517621712074ba61b521b571647064215365b27461b261b4906490b9607120321074ba71baa1b5a1647064b753b2532153b351b051b490b96053103210))).map Grid.toRows)
private def box23072_8_gram43_run0 : Option (Grid 12) := box23072_8_gram43_run0Rows.map Grid.ofRows
private theorem box23072_8_gram43_run0_eq : (box23072_8_gram41_right.bind (run row23072Orientation.signs 32 0x764074ba7064605274614061b7517621712074ba61b521b571647064215365b27461b261b4906490b9607120321074ba71baa1b5a1647064b753b2532153b351b051b490b96053103210)) = box23072_8_gram43_run0 := by decide +kernel

private def box23072_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram43_run0.bind (run row23072Orientation.signs 5 0x764074ba706460527461))).map Grid.toRows)
private def box23072_8_gram43_run32 : Option (Grid 12) := box23072_8_gram43_run32Rows.map Grid.ofRows
private theorem box23072_8_gram43_run32_eq : (box23072_8_gram43_run0.bind (run row23072Orientation.signs 5 0x764074ba706460527461)) = box23072_8_gram43_run32 := by decide +kernel

private theorem box23072_8_gram43_run : box23072_8_gram41_right.bind (run row23072Orientation.signs 37 0x764074ba7064605274614061b7517621712074ba61b521b571647064215365b27461b261b4906490b9607120321074ba71baa1b5a1647064b753b2532153b351b051b490b96053103210) = box23072_8_gram43_run32 :=
  run_from_eq row23072Orientation.signs 32 5 0x764074ba7064605274614061b7517621712074ba61b521b571647064215365b27461b261b4906490b9607120321074ba71baa1b5a1647064b753b2532153b351b051b490b96053103210 box23072_8_gram43_run0_eq (box23072_8_gram43_run32_eq)

def box23072_8_gram43 : Tree 12 := .close 37 0x764074ba7064605274614061b7517621712074ba61b521b571647064215365b27461b261b4906490b9607120321074ba71baa1b5a1647064b753b2532153b351b051b490b96053103210
private theorem box23072_8_gram43_checked : box23072_8_gram43.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box23072_8_gram43_run (by decide +kernel)

def box23072_8_gram41 : Tree 12 := .split 16 0x61b521b565b2b261b061406121b5b26161b565b261b0b25354b1b351b251b051 0 5 (185612445021838) box23072_8_gram42 box23072_8_gram43
private theorem box23072_8_gram41_checked : box23072_8_gram41.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram41_run box23072_8_gram41_left_eq box23072_8_gram41_right_eq box23072_8_gram42_checked box23072_8_gram43_checked

def box23072_8_gram33 : Tree 12 := .split 0 0x0 1 11 (137782141837352) box23072_8_gram34 box23072_8_gram41
private theorem box23072_8_gram33_checked : box23072_8_gram33.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram33_run box23072_8_gram33_left_eq box23072_8_gram33_right_eq box23072_8_gram34_checked box23072_8_gram41_checked

def box23072_8_gram31 : Tree 12 := .split 3 0x54b1b460b051 0 5 (164112083742768) box23072_8_gram32 box23072_8_gram33
private theorem box23072_8_gram31_checked : box23072_8_gram31.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box23072_8_gram31_run box23072_8_gram31_left_eq box23072_8_gram31_right_eq box23072_8_gram32_checked box23072_8_gram33_checked

private def box23072_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram30_right.bind (run row23072Orientation.signs 13 0x706486b1b46074baa1b561b565b2b062b753b253b451b351b051))).map Grid.toRows)
private def box23072_8_gram44_run0 : Option (Grid 12) := box23072_8_gram44_run0Rows.map Grid.ofRows
private theorem box23072_8_gram44_run0_eq : (box23072_8_gram30_right.bind (run row23072Orientation.signs 13 0x706486b1b46074baa1b561b565b2b062b753b253b451b351b051)) = box23072_8_gram44_run0 := by decide +kernel

private theorem box23072_8_gram44_run : box23072_8_gram30_right.bind (run row23072Orientation.signs 13 0x706486b1b46074baa1b561b565b2b062b753b253b451b351b051) = box23072_8_gram44_run0 :=
  box23072_8_gram44_run0_eq

private def box23072_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram44_run0 0 0 0 5 (164112083742768) false).map Grid.toRows)
private def box23072_8_gram44_left : Option (Grid 12) := box23072_8_gram44_leftRows.map Grid.ofRows
private theorem box23072_8_gram44_left_eq : splitChild? row23072Orientation.signs box23072_8_gram44_run0 0 0 0 5 (164112083742768) false = box23072_8_gram44_left := by decide +kernel

private def box23072_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_8_gram44_run0 0 0 0 5 (164112083742768) true).map Grid.toRows)
private def box23072_8_gram44_right : Option (Grid 12) := box23072_8_gram44_rightRows.map Grid.ofRows
private theorem box23072_8_gram44_right_eq : splitChild? row23072Orientation.signs box23072_8_gram44_run0 0 0 0 5 (164112083742768) true = box23072_8_gram44_right := by decide +kernel

private def box23072_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram44_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310))).map Grid.toRows)
private def box23072_8_gram45_run0 : Option (Grid 12) := box23072_8_gram45_run0Rows.map Grid.ofRows
private theorem box23072_8_gram45_run0_eq : (box23072_8_gram44_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310)) = box23072_8_gram45_run0 := by decide +kernel

private theorem box23072_8_gram45_run : box23072_8_gram44_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310) = box23072_8_gram45_run0 :=
  box23072_8_gram45_run0_eq

def box23072_8_gram45 : Tree 12 := .close 6 0x521021b6b253615221505310
private theorem box23072_8_gram45_checked : box23072_8_gram45.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box23072_8_gram45_run (by decide +kernel)

private def box23072_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram44_right.bind (run row23072Orientation.signs 32 0x7621764074ba7164b732768132b0b4906490b9607460712074ba61b521b5b26571a4a164706490b3b253215365b2b062b73286b1768132b0b4906490b9607460b260b130712074bab753b2536052b351b0515310))).map Grid.toRows)
private def box23072_8_gram46_run0 : Option (Grid 12) := box23072_8_gram46_run0Rows.map Grid.ofRows
private theorem box23072_8_gram46_run0_eq : (box23072_8_gram44_right.bind (run row23072Orientation.signs 32 0x7621764074ba7164b732768132b0b4906490b9607460712074ba61b521b5b26571a4a164706490b3b253215365b2b062b73286b1768132b0b4906490b9607460b260b130712074bab753b2536052b351b0515310)) = box23072_8_gram46_run0 := by decide +kernel

private def box23072_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_8_gram46_run0.bind (run row23072Orientation.signs 10 0x7621764074ba7164b732768132b0b4906490b960))).map Grid.toRows)
private def box23072_8_gram46_run32 : Option (Grid 12) := box23072_8_gram46_run32Rows.map Grid.ofRows
private theorem box23072_8_gram46_run32_eq : (box23072_8_gram46_run0.bind (run row23072Orientation.signs 10 0x7621764074ba7164b732768132b0b4906490b960)) = box23072_8_gram46_run32 := by decide +kernel

private theorem box23072_8_gram46_run : box23072_8_gram44_right.bind (run row23072Orientation.signs 42 0x7621764074ba7164b732768132b0b4906490b9607460712074ba61b521b5b26571a4a164706490b3b253215365b2b062b73286b1768132b0b4906490b9607460b260b130712074bab753b2536052b351b0515310) = box23072_8_gram46_run32 :=
  run_from_eq row23072Orientation.signs 32 10 0x7621764074ba7164b732768132b0b4906490b9607460712074ba61b521b5b26571a4a164706490b3b253215365b2b062b73286b1768132b0b4906490b9607460b260b130712074bab753b2536052b351b0515310 box23072_8_gram46_run0_eq (box23072_8_gram46_run32_eq)

def box23072_8_gram46 : Tree 12 := .close 42 0x7621764074ba7164b732768132b0b4906490b9607460712074ba61b521b5b26571a4a164706490b3b253215365b2b062b73286b1768132b0b4906490b9607460b260b130712074bab753b2536052b351b0515310
private theorem box23072_8_gram46_checked : box23072_8_gram46.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box23072_8_gram46_run (by decide +kernel)

def box23072_8_gram44 : Tree 12 := .split 13 0x706486b1b46074baa1b561b565b2b062b753b253b451b351b051 0 5 (164112083742768) box23072_8_gram45 box23072_8_gram46
private theorem box23072_8_gram44_checked : box23072_8_gram44.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram44_run box23072_8_gram44_left_eq box23072_8_gram44_right_eq box23072_8_gram45_checked box23072_8_gram46_checked

def box23072_8_gram30 : Tree 12 := .split 19 0x5021213032102153321021303210215321303210215321303210215321303210215321303210 1 11 (160892363325204) box23072_8_gram31 box23072_8_gram44
theorem box23072_8_gram30_checked : box23072_8_gram30.checkToFrom row23072Orientation.signs (fun _ => false) box23072_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_8_gram30_run box23072_8_gram30_left_eq box23072_8_gram30_right_eq box23072_8_gram31_checked box23072_8_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
