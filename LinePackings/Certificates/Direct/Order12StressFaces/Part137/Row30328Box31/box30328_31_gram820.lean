module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram802_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_31_gram820_run0 : Option (Grid 12) := box30328_31_gram820_run0Rows.map Grid.ofRows
private theorem box30328_31_gram820_run0_eq : (box30328_31_gram802_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_31_gram820_run0 := by decide +kernel

private theorem box30328_31_gram820_run : box30328_31_gram802_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_31_gram820_run0 :=
  box30328_31_gram820_run0_eq

private def box30328_31_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram820_run0 0 0 5 7 (-112572254711389) false).map Grid.toRows)
private def box30328_31_gram820_left : Option (Grid 12) := box30328_31_gram820_leftRows.map Grid.ofRows
private theorem box30328_31_gram820_left_eq : splitChild? row30328Orientation.signs box30328_31_gram820_run0 0 0 5 7 (-112572254711389) false = box30328_31_gram820_left := by decide +kernel

private def box30328_31_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram820_run0 0 0 5 7 (-112572254711389) true).map Grid.toRows)
private def box30328_31_gram820_right : Option (Grid 12) := box30328_31_gram820_rightRows.map Grid.ofRows
private theorem box30328_31_gram820_right_eq : splitChild? row30328Orientation.signs box30328_31_gram820_run0 0 0 5 7 (-112572254711389) true = box30328_31_gram820_right := by decide +kernel

private def box30328_31_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram820_left.bind (run row30328Orientation.signs 23 0x63b8b37663b8b37682a08073a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a672b5ba7586758765))).map Grid.toRows)
private def box30328_31_gram821_run0 : Option (Grid 12) := box30328_31_gram821_run0Rows.map Grid.ofRows
private theorem box30328_31_gram821_run0_eq : (box30328_31_gram820_left.bind (run row30328Orientation.signs 23 0x63b8b37663b8b37682a08073a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a672b5ba7586758765)) = box30328_31_gram821_run0 := by decide +kernel

private theorem box30328_31_gram821_run : box30328_31_gram820_left.bind (run row30328Orientation.signs 23 0x63b8b37663b8b37682a08073a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a672b5ba7586758765) = box30328_31_gram821_run0 :=
  box30328_31_gram821_run0_eq

private def box30328_31_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram821_run0 0 0 0 5 (198494310554348) false).map Grid.toRows)
private def box30328_31_gram821_left : Option (Grid 12) := box30328_31_gram821_leftRows.map Grid.ofRows
private theorem box30328_31_gram821_left_eq : splitChild? row30328Orientation.signs box30328_31_gram821_run0 0 0 0 5 (198494310554348) false = box30328_31_gram821_left := by decide +kernel

private def box30328_31_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram821_run0 0 0 0 5 (198494310554348) true).map Grid.toRows)
private def box30328_31_gram821_right : Option (Grid 12) := box30328_31_gram821_rightRows.map Grid.ofRows
private theorem box30328_31_gram821_right_eq : splitChild? row30328Orientation.signs box30328_31_gram821_run0 0 0 0 5 (198494310554348) true = box30328_31_gram821_right := by decide +kernel

private def box30328_31_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram821_left.bind (run row30328Orientation.signs 32 0x763063b8b38786758765607360528730652063b86587b38786758765807360738052605287b082a08730652063b8a8b782b6b376867580736073805287b082a0873063b8a8b782b6b37686758073805287b082a0873063b882b6b376a8758675805282a0873063b882b6a8758675805282a0873082b6a87586738052873063b882b6b3768673805263b882b6b3768673637063b8b376b0a56052))).map Grid.toRows)
private def box30328_31_gram822_run0 : Option (Grid 12) := box30328_31_gram822_run0Rows.map Grid.ofRows
private theorem box30328_31_gram822_run0_eq : (box30328_31_gram821_left.bind (run row30328Orientation.signs 32 0x763063b8b38786758765607360528730652063b86587b38786758765807360738052605287b082a08730652063b8a8b782b6b376867580736073805287b082a0873063b8a8b782b6b37686758073805287b082a0873063b882b6b376a8758675805282a0873063b882b6a8758675805282a0873082b6a87586738052873063b882b6b3768673805263b882b6b3768673637063b8b376b0a56052)) = box30328_31_gram822_run0 := by decide +kernel

private def box30328_31_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram822_run0.bind (run row30328Orientation.signs 32 0x763063b8b38786758765607360528730652063b86587b38786758765807360738052605287b082a08730652063b8a8b782b6b376867580736073805287b082a0873063b8a8b782b6b37686758073805287b082a0873063b882b6))).map Grid.toRows)
private def box30328_31_gram822_run32 : Option (Grid 12) := box30328_31_gram822_run32Rows.map Grid.ofRows
private theorem box30328_31_gram822_run32_eq : (box30328_31_gram822_run0.bind (run row30328Orientation.signs 32 0x763063b8b38786758765607360528730652063b86587b38786758765807360738052605287b082a08730652063b8a8b782b6b376867580736073805287b082a0873063b8a8b782b6b37686758073805287b082a0873063b882b6)) = box30328_31_gram822_run32 := by decide +kernel

private def box30328_31_gram822_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram822_run32.bind (run row30328Orientation.signs 13 0x763063b8b38786758765607360528730652063b86587b3878675))).map Grid.toRows)
private def box30328_31_gram822_run64 : Option (Grid 12) := box30328_31_gram822_run64Rows.map Grid.ofRows
private theorem box30328_31_gram822_run64_eq : (box30328_31_gram822_run32.bind (run row30328Orientation.signs 13 0x763063b8b38786758765607360528730652063b86587b3878675)) = box30328_31_gram822_run64 := by decide +kernel

private theorem box30328_31_gram822_run : box30328_31_gram821_left.bind (run row30328Orientation.signs 77 0x763063b8b38786758765607360528730652063b86587b38786758765807360738052605287b082a08730652063b8a8b782b6b376867580736073805287b082a0873063b8a8b782b6b37686758073805287b082a0873063b882b6b376a8758675805282a0873063b882b6a8758675805282a0873082b6a87586738052873063b882b6b3768673805263b882b6b3768673637063b8b376b0a56052) = box30328_31_gram822_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x763063b8b38786758765607360528730652063b86587b38786758765807360738052605287b082a08730652063b8a8b782b6b376867580736073805287b082a0873063b8a8b782b6b37686758073805287b082a0873063b882b6b376a8758675805282a0873063b882b6a8758675805282a0873082b6a87586738052873063b882b6b3768673805263b882b6b3768673637063b8b376b0a56052 box30328_31_gram822_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x763063b8b38786758765607360528730652063b86587b38786758765807360738052605287b082a08730652063b8a8b782b6b376867580736073805287b082a0873063b8a8b782b6b37686758073805287b082a0873063b882b6 box30328_31_gram822_run32_eq (box30328_31_gram822_run64_eq))

def box30328_31_gram822 : Tree 12 := .close 77 0x763063b8b38786758765607360528730652063b86587b38786758765807360738052605287b082a08730652063b8a8b782b6b376867580736073805287b082a0873063b8a8b782b6b37686758073805287b082a0873063b882b6b376a8758675805282a0873063b882b6a8758675805282a0873082b6a87586738052873063b882b6b3768673805263b882b6b3768673637063b8b376b0a56052
private theorem box30328_31_gram822_checked : box30328_31_gram822.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram821_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram822_run (by decide +kernel)

private def box30328_31_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram821_right.bind (run row30328Orientation.signs 32 0xa850a820852082b686758073658287b082a0a85087306520a8b782b68673807380a287b082a0873063b8a8b782b6b3768673807380a2605287b0652063b882b6b376b0a58675a85380a2a0525370))).map Grid.toRows)
private def box30328_31_gram823_run0 : Option (Grid 12) := box30328_31_gram823_run0Rows.map Grid.ofRows
private theorem box30328_31_gram823_run0_eq : (box30328_31_gram821_right.bind (run row30328Orientation.signs 32 0xa850a820852082b686758073658287b082a0a85087306520a8b782b68673807380a287b082a0873063b8a8b782b6b3768673807380a2605287b0652063b882b6b376b0a58675a85380a2a0525370)) = box30328_31_gram823_run0 := by decide +kernel

private def box30328_31_gram823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram823_run0.bind (run row30328Orientation.signs 7 0xa850a820852082b6867580736582))).map Grid.toRows)
private def box30328_31_gram823_run32 : Option (Grid 12) := box30328_31_gram823_run32Rows.map Grid.ofRows
private theorem box30328_31_gram823_run32_eq : (box30328_31_gram823_run0.bind (run row30328Orientation.signs 7 0xa850a820852082b6867580736582)) = box30328_31_gram823_run32 := by decide +kernel

private theorem box30328_31_gram823_run : box30328_31_gram821_right.bind (run row30328Orientation.signs 39 0xa850a820852082b686758073658287b082a0a85087306520a8b782b68673807380a287b082a0873063b8a8b782b6b3768673807380a2605287b0652063b882b6b376b0a58675a85380a2a0525370) = box30328_31_gram823_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xa850a820852082b686758073658287b082a0a85087306520a8b782b68673807380a287b082a0873063b8a8b782b6b3768673807380a2605287b0652063b882b6b376b0a58675a85380a2a0525370 box30328_31_gram823_run0_eq (box30328_31_gram823_run32_eq)

def box30328_31_gram823 : Tree 12 := .close 39 0xa850a820852082b686758073658287b082a0a85087306520a8b782b68673807380a287b082a0873063b8a8b782b6b3768673807380a2605287b0652063b882b6b376b0a58675a85380a2a0525370
private theorem box30328_31_gram823_checked : box30328_31_gram823.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram821_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram823_run (by decide +kernel)

def box30328_31_gram821 : Tree 12 := .split 23 0x63b8b37663b8b37682a08073a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a672b5ba7586758765 0 5 (198494310554348) box30328_31_gram822 box30328_31_gram823
private theorem box30328_31_gram821_checked : box30328_31_gram821.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram820_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram821_run box30328_31_gram821_left_eq box30328_31_gram821_right_eq box30328_31_gram822_checked box30328_31_gram823_checked

private def box30328_31_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram820_right.bind (run row30328Orientation.signs 15 0x763063b8b376637063b7b3a78675a37263726052327065b765a772b5ba75))).map Grid.toRows)
private def box30328_31_gram824_run0 : Option (Grid 12) := box30328_31_gram824_run0Rows.map Grid.ofRows
private theorem box30328_31_gram824_run0_eq : (box30328_31_gram820_right.bind (run row30328Orientation.signs 15 0x763063b8b376637063b7b3a78675a37263726052327065b765a772b5ba75)) = box30328_31_gram824_run0 := by decide +kernel

private theorem box30328_31_gram824_run : box30328_31_gram820_right.bind (run row30328Orientation.signs 15 0x763063b8b376637063b7b3a78675a37263726052327065b765a772b5ba75) = box30328_31_gram824_run0 :=
  box30328_31_gram824_run0_eq

def box30328_31_gram824 : Tree 12 := .close 15 0x763063b8b376637063b7b3a78675a37263726052327065b765a772b5ba75
private theorem box30328_31_gram824_checked : box30328_31_gram824.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram820_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram824_run (by decide +kernel)

def box30328_31_gram820 : Tree 12 := .split 2 0x72a0a073 5 7 (-112572254711389) box30328_31_gram821 box30328_31_gram824
theorem box30328_31_gram820_checked : box30328_31_gram820.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram802_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram820_run box30328_31_gram820_left_eq box30328_31_gram820_right_eq box30328_31_gram821_checked box30328_31_gram824_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
