module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

/-! # Gram checks for row 19941 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram67_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_5_gram68_run0 : Option (Grid 12) := box19941_5_gram68_run0Rows.map Grid.ofRows
private theorem box19941_5_gram68_run0_eq : (box19941_5_gram67_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_5_gram68_run0 := by decide +kernel

private theorem box19941_5_gram68_run : box19941_5_gram67_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_5_gram68_run0 :=
  box19941_5_gram68_run0_eq

private def box19941_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram68_run0 0 0 3 11 (-140117172329917) false).map Grid.toRows)
private def box19941_5_gram68_left : Option (Grid 12) := box19941_5_gram68_leftRows.map Grid.ofRows
private theorem box19941_5_gram68_left_eq : splitChild? row19941Orientation.signs box19941_5_gram68_run0 0 0 3 11 (-140117172329917) false = box19941_5_gram68_left := by decide +kernel

private def box19941_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram68_run0 0 0 3 11 (-140117172329917) true).map Grid.toRows)
private def box19941_5_gram68_right : Option (Grid 12) := box19941_5_gram68_rightRows.map Grid.ofRows
private theorem box19941_5_gram68_right_eq : splitChild? row19941Orientation.signs box19941_5_gram68_run0 0 0 3 11 (-140117172329917) true = box19941_5_gram68_right := by decide +kernel

private def box19941_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram68_left.bind (run row19941Orientation.signs 32 0x87b381b3b183718381734371b341b0318031403187b381b3b18371838173b073b253605243b150b14371b341b7319031918487b381b3b18371838173b0734371b34184b087b381b3b18371838173b0734371b341b73187b381b3b183718381734371b341b031803187b381b3b18371838173b34187b381b34371b341b18371838173708193b887b381b3))).map Grid.toRows)
private def box19941_5_gram69_run0 : Option (Grid 12) := box19941_5_gram69_run0Rows.map Grid.ofRows
private theorem box19941_5_gram69_run0_eq : (box19941_5_gram68_left.bind (run row19941Orientation.signs 32 0x87b381b3b183718381734371b341b0318031403187b381b3b18371838173b073b253605243b150b14371b341b7319031918487b381b3b18371838173b0734371b34184b087b381b3b18371838173b0734371b341b73187b381b3b183718381734371b341b031803187b381b3b18371838173b34187b381b34371b341b18371838173708193b887b381b3)) = box19941_5_gram69_run0 := by decide +kernel

private def box19941_5_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram69_run0.bind (run row19941Orientation.signs 32 0x87b381b3b183718381734371b341b0318031403187b381b3b18371838173b073b253605243b150b14371b341b7319031918487b381b3b18371838173b0734371b34184b087b381b3b183))).map Grid.toRows)
private def box19941_5_gram69_run32 : Option (Grid 12) := box19941_5_gram69_run32Rows.map Grid.ofRows
private theorem box19941_5_gram69_run32_eq : (box19941_5_gram69_run0.bind (run row19941Orientation.signs 32 0x87b381b3b183718381734371b341b0318031403187b381b3b18371838173b073b253605243b150b14371b341b7319031918487b381b3b18371838173b0734371b34184b087b381b3b183)) = box19941_5_gram69_run32 := by decide +kernel

private def box19941_5_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram69_run32.bind (run row19941Orientation.signs 5 0x87b381b3b18371838173))).map Grid.toRows)
private def box19941_5_gram69_run64 : Option (Grid 12) := box19941_5_gram69_run64Rows.map Grid.ofRows
private theorem box19941_5_gram69_run64_eq : (box19941_5_gram69_run32.bind (run row19941Orientation.signs 5 0x87b381b3b18371838173)) = box19941_5_gram69_run64 := by decide +kernel

private theorem box19941_5_gram69_run : box19941_5_gram68_left.bind (run row19941Orientation.signs 69 0x87b381b3b183718381734371b341b0318031403187b381b3b18371838173b073b253605243b150b14371b341b7319031918487b381b3b18371838173b0734371b34184b087b381b3b18371838173b0734371b341b73187b381b3b183718381734371b341b031803187b381b3b18371838173b34187b381b34371b341b18371838173708193b887b381b3) = box19941_5_gram69_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x87b381b3b183718381734371b341b0318031403187b381b3b18371838173b073b253605243b150b14371b341b7319031918487b381b3b18371838173b0734371b34184b087b381b3b18371838173b0734371b341b73187b381b3b183718381734371b341b031803187b381b3b18371838173b34187b381b34371b341b18371838173708193b887b381b3 box19941_5_gram69_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x87b381b3b183718381734371b341b0318031403187b381b3b18371838173b073b253605243b150b14371b341b7319031918487b381b3b18371838173b0734371b34184b087b381b3b183 box19941_5_gram69_run32_eq (box19941_5_gram69_run64_eq))

private def box19941_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram69_run64 0 0 4 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram69_left : Option (Grid 12) := box19941_5_gram69_leftRows.map Grid.ofRows
private theorem box19941_5_gram69_left_eq : splitChild? row19941Orientation.signs box19941_5_gram69_run64 0 0 4 11 (39866347068118) false = box19941_5_gram69_left := by decide +kernel

private def box19941_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram69_run64 0 0 4 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram69_right : Option (Grid 12) := box19941_5_gram69_rightRows.map Grid.ofRows
private theorem box19941_5_gram69_right_eq : splitChild? row19941Orientation.signs box19941_5_gram69_run64 0 0 4 11 (39866347068118) true = box19941_5_gram69_right := by decide +kernel

private def box19941_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram69_left.bind (run row19941Orientation.signs 31 0x8094906292b18490b98060949062605250b190819231403164b0b265918481b3b1838173b073b652605243b150b1b6714371b341b731b031403184b06120))).map Grid.toRows)
private def box19941_5_gram70_run0 : Option (Grid 12) := box19941_5_gram70_run0Rows.map Grid.ofRows
private theorem box19941_5_gram70_run0_eq : (box19941_5_gram69_left.bind (run row19941Orientation.signs 31 0x8094906292b18490b98060949062605250b190819231403164b0b265918481b3b1838173b073b652605243b150b1b6714371b341b731b031403184b06120)) = box19941_5_gram70_run0 := by decide +kernel

private theorem box19941_5_gram70_run : box19941_5_gram69_left.bind (run row19941Orientation.signs 31 0x8094906292b18490b98060949062605250b190819231403164b0b265918481b3b1838173b073b652605243b150b1b6714371b341b731b031403184b06120) = box19941_5_gram70_run0 :=
  box19941_5_gram70_run0_eq

def box19941_5_gram70 : Tree 12 := .close 31 0x8094906292b18490b98060949062605250b190819231403164b0b265918481b3b1838173b073b652605243b150b1b6714371b341b731b031403184b06120
private theorem box19941_5_gram70_checked : box19941_5_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram69_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram70_run (by decide +kernel)

private def box19941_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram69_right.bind (run row19941Orientation.signs 25 0x4098809480739062605250b17081847187319231403184b043b074ba918487b381b3b18371838173b073b341403184b043b0))).map Grid.toRows)
private def box19941_5_gram71_run0 : Option (Grid 12) := box19941_5_gram71_run0Rows.map Grid.ofRows
private theorem box19941_5_gram71_run0_eq : (box19941_5_gram69_right.bind (run row19941Orientation.signs 25 0x4098809480739062605250b17081847187319231403184b043b074ba918487b381b3b18371838173b073b341403184b043b0)) = box19941_5_gram71_run0 := by decide +kernel

private theorem box19941_5_gram71_run : box19941_5_gram69_right.bind (run row19941Orientation.signs 25 0x4098809480739062605250b17081847187319231403184b043b074ba918487b381b3b18371838173b073b341403184b043b0) = box19941_5_gram71_run0 :=
  box19941_5_gram71_run0_eq

def box19941_5_gram71 : Tree 12 := .close 25 0x4098809480739062605250b17081847187319231403184b043b074ba918487b381b3b18371838173b073b341403184b043b0
private theorem box19941_5_gram71_checked : box19941_5_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram69_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram71_run (by decide +kernel)

def box19941_5_gram69 : Tree 12 := .split 69 0x87b381b3b183718381734371b341b0318031403187b381b3b18371838173b073b253605243b150b14371b341b7319031918487b381b3b18371838173b0734371b34184b087b381b3b18371838173b0734371b341b73187b381b3b183718381734371b341b031803187b381b3b18371838173b34187b381b34371b341b18371838173708193b887b381b3 4 11 (39866347068118) box19941_5_gram70 box19941_5_gram71
private theorem box19941_5_gram69_checked : box19941_5_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram68_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram69_run box19941_5_gram69_left_eq box19941_5_gram69_right_eq box19941_5_gram70_checked box19941_5_gram71_checked

private theorem box19941_5_gram72_run : box19941_5_gram68_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram68_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram68_right

private def box19941_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram68_right 0 0 1 11 (87017731008459) false).map Grid.toRows)
private def box19941_5_gram72_left : Option (Grid 12) := box19941_5_gram72_leftRows.map Grid.ofRows
private theorem box19941_5_gram72_left_eq : splitChild? row19941Orientation.signs box19941_5_gram68_right 0 0 1 11 (87017731008459) false = box19941_5_gram72_left := by decide +kernel

private def box19941_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram68_right 0 0 1 11 (87017731008459) true).map Grid.toRows)
private def box19941_5_gram72_right : Option (Grid 12) := box19941_5_gram72_rightRows.map Grid.ofRows
private theorem box19941_5_gram72_right_eq : splitChild? row19941Orientation.signs box19941_5_gram68_right 0 0 1 11 (87017731008459) true = box19941_5_gram72_right := by decide +kernel

private def box19941_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram72_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_5_gram73_run0 : Option (Grid 12) := box19941_5_gram73_run0Rows.map Grid.ofRows
private theorem box19941_5_gram73_run0_eq : (box19941_5_gram72_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_5_gram73_run0 := by decide +kernel

private theorem box19941_5_gram73_run : box19941_5_gram72_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_5_gram73_run0 :=
  box19941_5_gram73_run0_eq

private def box19941_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram73_run0 0 0 4 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram73_left : Option (Grid 12) := box19941_5_gram73_leftRows.map Grid.ofRows
private theorem box19941_5_gram73_left_eq : splitChild? row19941Orientation.signs box19941_5_gram73_run0 0 0 4 11 (39866347068118) false = box19941_5_gram73_left := by decide +kernel

private def box19941_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram73_run0 0 0 4 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram73_right : Option (Grid 12) := box19941_5_gram73_rightRows.map Grid.ofRows
private theorem box19941_5_gram73_right_eq : splitChild? row19941Orientation.signs box19941_5_gram73_run0 0 0 4 11 (39866347068118) true = box19941_5_gram73_right := by decide +kernel

private def box19941_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram73_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_5_gram74_run0 : Option (Grid 12) := box19941_5_gram74_run0Rows.map Grid.ofRows
private theorem box19941_5_gram74_run0_eq : (box19941_5_gram73_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_5_gram74_run0 := by decide +kernel

private theorem box19941_5_gram74_run : box19941_5_gram73_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_5_gram74_run0 :=
  box19941_5_gram74_run0_eq

private def box19941_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram74_run0 0 0 3 11 (-125355297654274) false).map Grid.toRows)
private def box19941_5_gram74_left : Option (Grid 12) := box19941_5_gram74_leftRows.map Grid.ofRows
private theorem box19941_5_gram74_left_eq : splitChild? row19941Orientation.signs box19941_5_gram74_run0 0 0 3 11 (-125355297654274) false = box19941_5_gram74_left := by decide +kernel

private def box19941_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram74_run0 0 0 3 11 (-125355297654274) true).map Grid.toRows)
private def box19941_5_gram74_right : Option (Grid 12) := box19941_5_gram74_rightRows.map Grid.ofRows
private theorem box19941_5_gram74_right_eq : splitChild? row19941Orientation.signs box19941_5_gram74_run0 0 0 3 11 (-125355297654274) true = box19941_5_gram74_right := by decide +kernel

private def box19941_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram74_left.bind (run row19941Orientation.signs 15 0xa671615265326320605250b1708171838173b073708193b887b381b3b731))).map Grid.toRows)
private def box19941_5_gram75_run0 : Option (Grid 12) := box19941_5_gram75_run0Rows.map Grid.ofRows
private theorem box19941_5_gram75_run0_eq : (box19941_5_gram74_left.bind (run row19941Orientation.signs 15 0xa671615265326320605250b1708171838173b073708193b887b381b3b731)) = box19941_5_gram75_run0 := by decide +kernel

private theorem box19941_5_gram75_run : box19941_5_gram74_left.bind (run row19941Orientation.signs 15 0xa671615265326320605250b1708171838173b073708193b887b381b3b731) = box19941_5_gram75_run0 :=
  box19941_5_gram75_run0_eq

private def box19941_5_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram75_run0 0 0 1 11 (75229885023374) false).map Grid.toRows)
private def box19941_5_gram75_left : Option (Grid 12) := box19941_5_gram75_leftRows.map Grid.ofRows
private theorem box19941_5_gram75_left_eq : splitChild? row19941Orientation.signs box19941_5_gram75_run0 0 0 1 11 (75229885023374) false = box19941_5_gram75_left := by decide +kernel

private def box19941_5_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram75_run0 0 0 1 11 (75229885023374) true).map Grid.toRows)
private def box19941_5_gram75_right : Option (Grid 12) := box19941_5_gram75_rightRows.map Grid.ofRows
private theorem box19941_5_gram75_right_eq : splitChild? row19941Orientation.signs box19941_5_gram75_run0 0 0 1 11 (75229885023374) true = box19941_5_gram75_right := by decide +kernel

private def box19941_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram75_left.bind (run row19941Orientation.signs 19 0x80949062923193b860b4b940b6a79062a6719231903161209184b67184b0605250b140b1b051))).map Grid.toRows)
private def box19941_5_gram76_run0 : Option (Grid 12) := box19941_5_gram76_run0Rows.map Grid.ofRows
private theorem box19941_5_gram76_run0_eq : (box19941_5_gram75_left.bind (run row19941Orientation.signs 19 0x80949062923193b860b4b940b6a79062a6719231903161209184b67184b0605250b140b1b051)) = box19941_5_gram76_run0 := by decide +kernel

private theorem box19941_5_gram76_run : box19941_5_gram75_left.bind (run row19941Orientation.signs 19 0x80949062923193b860b4b940b6a79062a6719231903161209184b67184b0605250b140b1b051) = box19941_5_gram76_run0 :=
  box19941_5_gram76_run0_eq

def box19941_5_gram76 : Tree 12 := .close 19 0x80949062923193b860b4b940b6a79062a6719231903161209184b67184b0605250b140b1b051
private theorem box19941_5_gram76_checked : box19941_5_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram75_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram76_run (by decide +kernel)

private def box19941_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram75_right.bind (run row19941Orientation.signs 32 0x409884968694809490626052653263b19231903186b084b064b061b0b6a760b49184b6548073a6536052653250b140b1a341403184b064b06320b6a7a5b4a1b487b381b370b3b073605254b143b150b1b671b051b731))).map Grid.toRows)
private def box19941_5_gram77_run0 : Option (Grid 12) := box19941_5_gram77_run0Rows.map Grid.ofRows
private theorem box19941_5_gram77_run0_eq : (box19941_5_gram75_right.bind (run row19941Orientation.signs 32 0x409884968694809490626052653263b19231903186b084b064b061b0b6a760b49184b6548073a6536052653250b140b1a341403184b064b06320b6a7a5b4a1b487b381b370b3b073605254b143b150b1b671b051b731)) = box19941_5_gram77_run0 := by decide +kernel

private def box19941_5_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram77_run0.bind (run row19941Orientation.signs 11 0x409884968694809490626052653263b19231903186b0))).map Grid.toRows)
private def box19941_5_gram77_run32 : Option (Grid 12) := box19941_5_gram77_run32Rows.map Grid.ofRows
private theorem box19941_5_gram77_run32_eq : (box19941_5_gram77_run0.bind (run row19941Orientation.signs 11 0x409884968694809490626052653263b19231903186b0)) = box19941_5_gram77_run32 := by decide +kernel

private theorem box19941_5_gram77_run : box19941_5_gram75_right.bind (run row19941Orientation.signs 43 0x409884968694809490626052653263b19231903186b084b064b061b0b6a760b49184b6548073a6536052653250b140b1a341403184b064b06320b6a7a5b4a1b487b381b370b3b073605254b143b150b1b671b051b731) = box19941_5_gram77_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x409884968694809490626052653263b19231903186b084b064b061b0b6a760b49184b6548073a6536052653250b140b1a341403184b064b06320b6a7a5b4a1b487b381b370b3b073605254b143b150b1b671b051b731 box19941_5_gram77_run0_eq (box19941_5_gram77_run32_eq)

def box19941_5_gram77 : Tree 12 := .close 43 0x409884968694809490626052653263b19231903186b084b064b061b0b6a760b49184b6548073a6536052653250b140b1a341403184b064b06320b6a7a5b4a1b487b381b370b3b073605254b143b150b1b671b051b731
private theorem box19941_5_gram77_checked : box19941_5_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram77_run (by decide +kernel)

def box19941_5_gram75 : Tree 12 := .split 15 0xa671615265326320605250b1708171838173b073708193b887b381b3b731 1 11 (75229885023374) box19941_5_gram76 box19941_5_gram77
private theorem box19941_5_gram75_checked : box19941_5_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram75_run box19941_5_gram75_left_eq box19941_5_gram75_right_eq box19941_5_gram76_checked box19941_5_gram77_checked

private def box19941_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram74_right.bind (run row19941Orientation.signs 9 0x65326320605250b1b0737081817387b381b3))).map Grid.toRows)
private def box19941_5_gram78_run0 : Option (Grid 12) := box19941_5_gram78_run0Rows.map Grid.ofRows
private theorem box19941_5_gram78_run0_eq : (box19941_5_gram74_right.bind (run row19941Orientation.signs 9 0x65326320605250b1b0737081817387b381b3)) = box19941_5_gram78_run0 := by decide +kernel

private theorem box19941_5_gram78_run : box19941_5_gram74_right.bind (run row19941Orientation.signs 9 0x65326320605250b1b0737081817387b381b3) = box19941_5_gram78_run0 :=
  box19941_5_gram78_run0_eq

private def box19941_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram78_run0 0 0 1 11 (75229885023374) false).map Grid.toRows)
private def box19941_5_gram78_left : Option (Grid 12) := box19941_5_gram78_leftRows.map Grid.ofRows
private theorem box19941_5_gram78_left_eq : splitChild? row19941Orientation.signs box19941_5_gram78_run0 0 0 1 11 (75229885023374) false = box19941_5_gram78_left := by decide +kernel

private def box19941_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram78_run0 0 0 1 11 (75229885023374) true).map Grid.toRows)
private def box19941_5_gram78_right : Option (Grid 12) := box19941_5_gram78_rightRows.map Grid.ofRows
private theorem box19941_5_gram78_right_eq : splitChild? row19941Orientation.signs box19941_5_gram78_run0 0 0 1 11 (75229885023374) true = box19941_5_gram78_right := by decide +kernel

private def box19941_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram78_left.bind (run row19941Orientation.signs 27 0x10b5b064b654b153b6526052653253b1b67164b0b7306320b3105310b21060b4b652605254b170b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_5_gram79_run0 : Option (Grid 12) := box19941_5_gram79_run0Rows.map Grid.ofRows
private theorem box19941_5_gram79_run0_eq : (box19941_5_gram78_left.bind (run row19941Orientation.signs 27 0x10b5b064b654b153b6526052653253b1b67164b0b7306320b3105310b21060b4b652605254b170b150b140b1b671b251b051b731b031)) = box19941_5_gram79_run0 := by decide +kernel

private theorem box19941_5_gram79_run : box19941_5_gram78_left.bind (run row19941Orientation.signs 27 0x10b5b064b654b153b6526052653253b1b67164b0b7306320b3105310b21060b4b652605254b170b150b140b1b671b251b051b731b031) = box19941_5_gram79_run0 :=
  box19941_5_gram79_run0_eq

def box19941_5_gram79 : Tree 12 := .close 27 0x10b5b064b654b153b6526052653253b1b67164b0b7306320b3105310b21060b4b652605254b170b150b140b1b671b251b051b731b031
private theorem box19941_5_gram79_checked : box19941_5_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram78_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram79_run (by decide +kernel)

private def box19941_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram78_right.bind (run row19941Orientation.signs 32 0x429642b592659564b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653250b1b671a34184b064b0b730632061203210b6a7b073a653a25360526532603270b150b143517051a34143b021306320321075baa2b521b5a5b4a1b4b073b25354b1b671b251b051b731))).map Grid.toRows)
private def box19941_5_gram80_run0 : Option (Grid 12) := box19941_5_gram80_run0Rows.map Grid.ofRows
private theorem box19941_5_gram80_run0_eq : (box19941_5_gram78_right.bind (run row19941Orientation.signs 32 0x429642b592659564b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653250b1b671a34184b064b0b730632061203210b6a7b073a653a25360526532603270b150b143517051a34143b021306320321075baa2b521b5a5b4a1b4b073b25354b1b671b251b051b731)) = box19941_5_gram80_run0 := by decide +kernel

private def box19941_5_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram80_run0.bind (run row19941Orientation.signs 23 0x429642b592659564b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653250b1b671a34184b064b0))).map Grid.toRows)
private def box19941_5_gram80_run32 : Option (Grid 12) := box19941_5_gram80_run32Rows.map Grid.ofRows
private theorem box19941_5_gram80_run32_eq : (box19941_5_gram80_run0.bind (run row19941Orientation.signs 23 0x429642b592659564b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653250b1b671a34184b064b0)) = box19941_5_gram80_run32 := by decide +kernel

private theorem box19941_5_gram80_run : box19941_5_gram78_right.bind (run row19941Orientation.signs 55 0x429642b592659564b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653250b1b671a34184b064b0b730632061203210b6a7b073a653a25360526532603270b150b143517051a34143b021306320321075baa2b521b5a5b4a1b4b073b25354b1b671b251b051b731) = box19941_5_gram80_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x429642b592659564b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653250b1b671a34184b064b0b730632061203210b6a7b073a653a25360526532603270b150b143517051a34143b021306320321075baa2b521b5a5b4a1b4b073b25354b1b671b251b051b731 box19941_5_gram80_run0_eq (box19941_5_gram80_run32_eq)

def box19941_5_gram80 : Tree 12 := .close 55 0x429642b592659564b2a3a2636532954164b063b0b630b6a760b49184b6546052a632653250b1b671a34184b064b0b730632061203210b6a7b073a653a25360526532603270b150b143517051a34143b021306320321075baa2b521b5a5b4a1b4b073b25354b1b671b251b051b731
private theorem box19941_5_gram80_checked : box19941_5_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram80_run (by decide +kernel)

def box19941_5_gram78 : Tree 12 := .split 9 0x65326320605250b1b0737081817387b381b3 1 11 (75229885023374) box19941_5_gram79 box19941_5_gram80
private theorem box19941_5_gram78_checked : box19941_5_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram74_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram78_run box19941_5_gram78_left_eq box19941_5_gram78_right_eq box19941_5_gram79_checked box19941_5_gram80_checked

def box19941_5_gram74 : Tree 12 := .split 1 0xa1b4 3 11 (-125355297654274) box19941_5_gram75 box19941_5_gram78
private theorem box19941_5_gram74_checked : box19941_5_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram73_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram74_run box19941_5_gram74_left_eq box19941_5_gram74_right_eq box19941_5_gram75_checked box19941_5_gram78_checked

private def box19941_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram73_right.bind (run row19941Orientation.signs 26 0x71bab75474bab75474ba70b4b754b07375ba74ba70b4b754b073a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_5_gram81_run0 : Option (Grid 12) := box19941_5_gram81_run0Rows.map Grid.ofRows
private theorem box19941_5_gram81_run0_eq : (box19941_5_gram73_right.bind (run row19941Orientation.signs 26 0x71bab75474bab75474ba70b4b754b07375ba74ba70b4b754b073a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1)) = box19941_5_gram81_run0 := by decide +kernel

private theorem box19941_5_gram81_run : box19941_5_gram73_right.bind (run row19941Orientation.signs 26 0x71bab75474bab75474ba70b4b754b07375ba74ba70b4b754b073a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1) = box19941_5_gram81_run0 :=
  box19941_5_gram81_run0_eq

private def box19941_5_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram81_run0 0 0 3 11 (-125355297654274) false).map Grid.toRows)
private def box19941_5_gram81_left : Option (Grid 12) := box19941_5_gram81_leftRows.map Grid.ofRows
private theorem box19941_5_gram81_left_eq : splitChild? row19941Orientation.signs box19941_5_gram81_run0 0 0 3 11 (-125355297654274) false = box19941_5_gram81_left := by decide +kernel

private def box19941_5_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram81_run0 0 0 3 11 (-125355297654274) true).map Grid.toRows)
private def box19941_5_gram81_right : Option (Grid 12) := box19941_5_gram81_rightRows.map Grid.ofRows
private theorem box19941_5_gram81_right_eq : splitChild? row19941Orientation.signs box19941_5_gram81_run0 0 0 3 11 (-125355297654274) true = box19941_5_gram81_right := by decide +kernel

private def box19941_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram81_left.bind (run row19941Orientation.signs 32 0x60b4b051b6808694506264b16120b6a761b460b4a6b1b680869464b16120b6a761b460b4b680a680869464b1b6716120b6a7a68061b460b4869464b1b671612061b460b4b67164b0b6a7a65361526532a8b084b06320a087a0b48173605250b140b1a8b074ba71ba93b8a3b7a087a0b4a8b387b381b3b073b7317031))).map Grid.toRows)
private def box19941_5_gram82_run0 : Option (Grid 12) := box19941_5_gram82_run0Rows.map Grid.ofRows
private theorem box19941_5_gram82_run0_eq : (box19941_5_gram81_left.bind (run row19941Orientation.signs 32 0x60b4b051b6808694506264b16120b6a761b460b4a6b1b680869464b16120b6a761b460b4b680a680869464b1b6716120b6a7a68061b460b4869464b1b671612061b460b4b67164b0b6a7a65361526532a8b084b06320a087a0b48173605250b140b1a8b074ba71ba93b8a3b7a087a0b4a8b387b381b3b073b7317031)) = box19941_5_gram82_run0 := by decide +kernel

private def box19941_5_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram82_run0.bind (run row19941Orientation.signs 30 0x60b4b051b6808694506264b16120b6a761b460b4a6b1b680869464b16120b6a761b460b4b680a680869464b1b6716120b6a7a68061b460b4869464b1))).map Grid.toRows)
private def box19941_5_gram82_run32 : Option (Grid 12) := box19941_5_gram82_run32Rows.map Grid.ofRows
private theorem box19941_5_gram82_run32_eq : (box19941_5_gram82_run0.bind (run row19941Orientation.signs 30 0x60b4b051b6808694506264b16120b6a761b460b4a6b1b680869464b16120b6a761b460b4b680a680869464b1b6716120b6a7a68061b460b4869464b1)) = box19941_5_gram82_run32 := by decide +kernel

private theorem box19941_5_gram82_run : box19941_5_gram81_left.bind (run row19941Orientation.signs 62 0x60b4b051b6808694506264b16120b6a761b460b4a6b1b680869464b16120b6a761b460b4b680a680869464b1b6716120b6a7a68061b460b4869464b1b671612061b460b4b67164b0b6a7a65361526532a8b084b06320a087a0b48173605250b140b1a8b074ba71ba93b8a3b7a087a0b4a8b387b381b3b073b7317031) = box19941_5_gram82_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x60b4b051b6808694506264b16120b6a761b460b4a6b1b680869464b16120b6a761b460b4b680a680869464b1b6716120b6a7a68061b460b4869464b1b671612061b460b4b67164b0b6a7a65361526532a8b084b06320a087a0b48173605250b140b1a8b074ba71ba93b8a3b7a087a0b4a8b387b381b3b073b7317031 box19941_5_gram82_run0_eq (box19941_5_gram82_run32_eq)

private def box19941_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram82_run32 0 0 4 11 (51654193053203) false).map Grid.toRows)
private def box19941_5_gram82_left : Option (Grid 12) := box19941_5_gram82_leftRows.map Grid.ofRows
private theorem box19941_5_gram82_left_eq : splitChild? row19941Orientation.signs box19941_5_gram82_run32 0 0 4 11 (51654193053203) false = box19941_5_gram82_left := by decide +kernel

private def box19941_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram82_run32 0 0 4 11 (51654193053203) true).map Grid.toRows)
private def box19941_5_gram82_right : Option (Grid 12) := box19941_5_gram82_rightRows.map Grid.ofRows
private theorem box19941_5_gram82_right_eq : splitChild? row19941Orientation.signs box19941_5_gram82_run32 0 0 4 11 (51654193053203) true = box19941_5_gram82_right := by decide +kernel

private def box19941_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram82_left.bind (run row19941Orientation.signs 32 0x908480b3b0739062927197617261b05184b061b08490b6807260b73061b460b48694918490849764b05490625062605292319031703184b064b0b68071bab6a7a1b460b450b486949184b0545062a6b154b184b0b6806120))).map Grid.toRows)
private def box19941_5_gram83_run0 : Option (Grid 12) := box19941_5_gram83_run0Rows.map Grid.ofRows
private theorem box19941_5_gram83_run0_eq : (box19941_5_gram82_left.bind (run row19941Orientation.signs 32 0x908480b3b0739062927197617261b05184b061b08490b6807260b73061b460b48694918490849764b05490625062605292319031703184b064b0b68071bab6a7a1b460b450b486949184b0545062a6b154b184b0b6806120)) = box19941_5_gram83_run0 := by decide +kernel

private def box19941_5_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram83_run0.bind (run row19941Orientation.signs 12 0x908480b3b0739062927197617261b05184b061b08490b680))).map Grid.toRows)
private def box19941_5_gram83_run32 : Option (Grid 12) := box19941_5_gram83_run32Rows.map Grid.ofRows
private theorem box19941_5_gram83_run32_eq : (box19941_5_gram83_run0.bind (run row19941Orientation.signs 12 0x908480b3b0739062927197617261b05184b061b08490b680)) = box19941_5_gram83_run32 := by decide +kernel

private theorem box19941_5_gram83_run : box19941_5_gram82_left.bind (run row19941Orientation.signs 44 0x908480b3b0739062927197617261b05184b061b08490b6807260b73061b460b48694918490849764b05490625062605292319031703184b064b0b68071bab6a7a1b460b450b486949184b0545062a6b154b184b0b6806120) = box19941_5_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x908480b3b0739062927197617261b05184b061b08490b6807260b73061b460b48694918490849764b05490625062605292319031703184b064b0b68071bab6a7a1b460b450b486949184b0545062a6b154b184b0b6806120 box19941_5_gram83_run0_eq (box19941_5_gram83_run32_eq)

def box19941_5_gram83 : Tree 12 := .close 44 0x908480b3b0739062927197617261b05184b061b08490b6807260b73061b460b48694918490849764b05490625062605292319031703184b064b0b68071bab6a7a1b460b450b486949184b0545062a6b154b184b0b6806120
private theorem box19941_5_gram83_checked : box19941_5_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram82_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram83_run (by decide +kernel)

private def box19941_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram82_right.bind (run row19941Orientation.signs 9 0x653265b163b1b6a1a67171bab1a7a1b461b4))).map Grid.toRows)
private def box19941_5_gram84_run0 : Option (Grid 12) := box19941_5_gram84_run0Rows.map Grid.ofRows
private theorem box19941_5_gram84_run0_eq : (box19941_5_gram82_right.bind (run row19941Orientation.signs 9 0x653265b163b1b6a1a67171bab1a7a1b461b4)) = box19941_5_gram84_run0 := by decide +kernel

private theorem box19941_5_gram84_run : box19941_5_gram82_right.bind (run row19941Orientation.signs 9 0x653265b163b1b6a1a67171bab1a7a1b461b4) = box19941_5_gram84_run0 :=
  box19941_5_gram84_run0_eq

def box19941_5_gram84 : Tree 12 := .close 9 0x653265b163b1b6a1a67171bab1a7a1b461b4
private theorem box19941_5_gram84_checked : box19941_5_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram84_run (by decide +kernel)

def box19941_5_gram82 : Tree 12 := .split 62 0x60b4b051b6808694506264b16120b6a761b460b4a6b1b680869464b16120b6a761b460b4b680a680869464b1b6716120b6a7a68061b460b4869464b1b671612061b460b4b67164b0b6a7a65361526532a8b084b06320a087a0b48173605250b140b1a8b074ba71ba93b8a3b7a087a0b4a8b387b381b3b073b7317031 4 11 (51654193053203) box19941_5_gram83 box19941_5_gram84
private theorem box19941_5_gram82_checked : box19941_5_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram81_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram82_run box19941_5_gram82_left_eq box19941_5_gram82_right_eq box19941_5_gram83_checked box19941_5_gram84_checked

private def box19941_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram81_right.bind (run row19941Orientation.signs 17 0x40b1b671612074ba71bab6a775b4a6536532b7306320605250b1b073b730b0737031))).map Grid.toRows)
private def box19941_5_gram85_run0 : Option (Grid 12) := box19941_5_gram85_run0Rows.map Grid.ofRows
private theorem box19941_5_gram85_run0_eq : (box19941_5_gram81_right.bind (run row19941Orientation.signs 17 0x40b1b671612074ba71bab6a775b4a6536532b7306320605250b1b073b730b0737031)) = box19941_5_gram85_run0 := by decide +kernel

private theorem box19941_5_gram85_run : box19941_5_gram81_right.bind (run row19941Orientation.signs 17 0x40b1b671612074ba71bab6a775b4a6536532b7306320605250b1b073b730b0737031) = box19941_5_gram85_run0 :=
  box19941_5_gram85_run0_eq

private def box19941_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram85_run0 0 0 4 11 (51654193053203) false).map Grid.toRows)
private def box19941_5_gram85_left : Option (Grid 12) := box19941_5_gram85_leftRows.map Grid.ofRows
private theorem box19941_5_gram85_left_eq : splitChild? row19941Orientation.signs box19941_5_gram85_run0 0 0 4 11 (51654193053203) false = box19941_5_gram85_left := by decide +kernel

private def box19941_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram85_run0 0 0 4 11 (51654193053203) true).map Grid.toRows)
private def box19941_5_gram85_right : Option (Grid 12) := box19941_5_gram85_rightRows.map Grid.ofRows
private theorem box19941_5_gram85_right_eq : splitChild? row19941Orientation.signs box19941_5_gram85_run0 0 0 4 11 (51654193053203) true = box19941_5_gram85_right := by decide +kernel

private def box19941_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram85_left.bind (run row19941Orientation.signs 32 0xb064b05450626052653240b1b6a164b063b061b0b640b6a740b661b460b450b4b754b054a6b3b073b65350626052653240b164b063b0b680637074bab6a760b450b48694b754b0736052703164b0b680a68075ba71baa8b4a5b4a1b4a0b460b450b48694b75454b184b064b0))).map Grid.toRows)
private def box19941_5_gram86_run0 : Option (Grid 12) := box19941_5_gram86_run0Rows.map Grid.ofRows
private theorem box19941_5_gram86_run0_eq : (box19941_5_gram85_left.bind (run row19941Orientation.signs 32 0xb064b05450626052653240b1b6a164b063b061b0b640b6a740b661b460b450b4b754b054a6b3b073b65350626052653240b164b063b0b680637074bab6a760b450b48694b754b0736052703164b0b680a68075ba71baa8b4a5b4a1b4a0b460b450b48694b75454b184b064b0)) = box19941_5_gram86_run0 := by decide +kernel

private def box19941_5_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram86_run0.bind (run row19941Orientation.signs 22 0xb064b05450626052653240b1b6a164b063b061b0b640b6a740b661b460b450b4b754b054a6b3b073b6535062))).map Grid.toRows)
private def box19941_5_gram86_run32 : Option (Grid 12) := box19941_5_gram86_run32Rows.map Grid.ofRows
private theorem box19941_5_gram86_run32_eq : (box19941_5_gram86_run0.bind (run row19941Orientation.signs 22 0xb064b05450626052653240b1b6a164b063b061b0b640b6a740b661b460b450b4b754b054a6b3b073b6535062)) = box19941_5_gram86_run32 := by decide +kernel

private theorem box19941_5_gram86_run : box19941_5_gram85_left.bind (run row19941Orientation.signs 54 0xb064b05450626052653240b1b6a164b063b061b0b640b6a740b661b460b450b4b754b054a6b3b073b65350626052653240b164b063b0b680637074bab6a760b450b48694b754b0736052703164b0b680a68075ba71baa8b4a5b4a1b4a0b460b450b48694b75454b184b064b0) = box19941_5_gram86_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0xb064b05450626052653240b1b6a164b063b061b0b640b6a740b661b460b450b4b754b054a6b3b073b65350626052653240b164b063b0b680637074bab6a760b450b48694b754b0736052703164b0b680a68075ba71baa8b4a5b4a1b4a0b460b450b48694b75454b184b064b0 box19941_5_gram86_run0_eq (box19941_5_gram86_run32_eq)

def box19941_5_gram86 : Tree 12 := .close 54 0xb064b05450626052653240b1b6a164b063b061b0b640b6a740b661b460b450b4b754b054a6b3b073b65350626052653240b164b063b0b680637074bab6a760b450b48694b754b0736052703164b0b680a68075ba71baa8b4a5b4a1b4a0b460b450b48694b75454b184b064b0
private theorem box19941_5_gram86_checked : box19941_5_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram85_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram86_run (by decide +kernel)

private def box19941_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram85_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_5_gram87_run0 : Option (Grid 12) := box19941_5_gram87_run0Rows.map Grid.ofRows
private theorem box19941_5_gram87_run0_eq : (box19941_5_gram85_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4)) = box19941_5_gram87_run0 := by decide +kernel

private theorem box19941_5_gram87_run : box19941_5_gram85_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4) = box19941_5_gram87_run0 :=
  box19941_5_gram87_run0_eq

def box19941_5_gram87 : Tree 12 := .close 6 0xba71b7a1b74174ba71baa1b4
private theorem box19941_5_gram87_checked : box19941_5_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram85_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram87_run (by decide +kernel)

def box19941_5_gram85 : Tree 12 := .split 17 0x40b1b671612074ba71bab6a775b4a6536532b7306320605250b1b073b730b0737031 4 11 (51654193053203) box19941_5_gram86 box19941_5_gram87
private theorem box19941_5_gram85_checked : box19941_5_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram81_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram85_run box19941_5_gram85_left_eq box19941_5_gram85_right_eq box19941_5_gram86_checked box19941_5_gram87_checked

def box19941_5_gram81 : Tree 12 := .split 26 0x71bab75474bab75474ba70b4b754b07375ba74ba70b4b754b073a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1 3 11 (-125355297654274) box19941_5_gram82 box19941_5_gram85
private theorem box19941_5_gram81_checked : box19941_5_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram73_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram81_run box19941_5_gram81_left_eq box19941_5_gram81_right_eq box19941_5_gram82_checked box19941_5_gram85_checked

def box19941_5_gram73 : Tree 12 := .split 1 0xb051 4 11 (39866347068118) box19941_5_gram74 box19941_5_gram81
private theorem box19941_5_gram73_checked : box19941_5_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram73_run box19941_5_gram73_left_eq box19941_5_gram73_right_eq box19941_5_gram74_checked box19941_5_gram81_checked

private def box19941_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram72_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708187b381b3b051b731))).map Grid.toRows)
private def box19941_5_gram88_run0 : Option (Grid 12) := box19941_5_gram88_run0Rows.map Grid.ofRows
private theorem box19941_5_gram88_run0_eq : (box19941_5_gram72_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708187b381b3b051b731)) = box19941_5_gram88_run0 := by decide +kernel

private theorem box19941_5_gram88_run : box19941_5_gram72_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708187b381b3b051b731) = box19941_5_gram88_run0 :=
  box19941_5_gram88_run0_eq

private def box19941_5_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram88_run0 0 0 4 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram88_left : Option (Grid 12) := box19941_5_gram88_leftRows.map Grid.ofRows
private theorem box19941_5_gram88_left_eq : splitChild? row19941Orientation.signs box19941_5_gram88_run0 0 0 4 11 (39866347068118) false = box19941_5_gram88_left := by decide +kernel

private def box19941_5_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram88_run0 0 0 4 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram88_right : Option (Grid 12) := box19941_5_gram88_rightRows.map Grid.ofRows
private theorem box19941_5_gram88_right_eq : splitChild? row19941Orientation.signs box19941_5_gram88_run0 0 0 4 11 (39866347068118) true = box19941_5_gram88_right := by decide +kernel

private def box19941_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram88_left.bind (run row19941Orientation.signs 15 0xb671612060b4b6716320b6a7a6536052a051a341a5b4a1b450b454b143b1))).map Grid.toRows)
private def box19941_5_gram89_run0 : Option (Grid 12) := box19941_5_gram89_run0Rows.map Grid.ofRows
private theorem box19941_5_gram89_run0_eq : (box19941_5_gram88_left.bind (run row19941Orientation.signs 15 0xb671612060b4b6716320b6a7a6536052a051a341a5b4a1b450b454b143b1)) = box19941_5_gram89_run0 := by decide +kernel

private theorem box19941_5_gram89_run : box19941_5_gram88_left.bind (run row19941Orientation.signs 15 0xb671612060b4b6716320b6a7a6536052a051a341a5b4a1b450b454b143b1) = box19941_5_gram89_run0 :=
  box19941_5_gram89_run0_eq

private def box19941_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram89_run0 0 0 3 11 (-125355297654274) false).map Grid.toRows)
private def box19941_5_gram89_left : Option (Grid 12) := box19941_5_gram89_leftRows.map Grid.ofRows
private theorem box19941_5_gram89_left_eq : splitChild? row19941Orientation.signs box19941_5_gram89_run0 0 0 3 11 (-125355297654274) false = box19941_5_gram89_left := by decide +kernel

private def box19941_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram89_run0 0 0 3 11 (-125355297654274) true).map Grid.toRows)
private def box19941_5_gram89_right : Option (Grid 12) := box19941_5_gram89_rightRows.map Grid.ofRows
private theorem box19941_5_gram89_right_eq : splitChild? row19941Orientation.signs box19941_5_gram89_run0 0 0 3 11 (-125355297654274) true = box19941_5_gram89_right := by decide +kernel

private def box19941_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram89_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_5_gram90_run0 : Option (Grid 12) := box19941_5_gram90_run0Rows.map Grid.ofRows
private theorem box19941_5_gram90_run0_eq : (box19941_5_gram89_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_5_gram90_run0 := by decide +kernel

private theorem box19941_5_gram90_run : box19941_5_gram89_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_5_gram90_run0 :=
  box19941_5_gram90_run0_eq

def box19941_5_gram90 : Tree 12 := .close 1 0xb031
private theorem box19941_5_gram90_checked : box19941_5_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram90_run (by decide +kernel)

private def box19941_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram89_right.bind (run row19941Orientation.signs 32 0x809480a3a06390629231903163b093b8849660b486949184b964b654a0b38173653286b084b064b06320b6a78073a6536052403143ba50b4a054a8b387b3a5b381b370b3b073))).map Grid.toRows)
private def box19941_5_gram91_run0 : Option (Grid 12) := box19941_5_gram91_run0Rows.map Grid.ofRows
private theorem box19941_5_gram91_run0_eq : (box19941_5_gram89_right.bind (run row19941Orientation.signs 32 0x809480a3a06390629231903163b093b8849660b486949184b964b654a0b38173653286b084b064b06320b6a78073a6536052403143ba50b4a054a8b387b3a5b381b370b3b073)) = box19941_5_gram91_run0 := by decide +kernel

private def box19941_5_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram91_run0.bind (run row19941Orientation.signs 3 0x809480a3a063))).map Grid.toRows)
private def box19941_5_gram91_run32 : Option (Grid 12) := box19941_5_gram91_run32Rows.map Grid.ofRows
private theorem box19941_5_gram91_run32_eq : (box19941_5_gram91_run0.bind (run row19941Orientation.signs 3 0x809480a3a063)) = box19941_5_gram91_run32 := by decide +kernel

private theorem box19941_5_gram91_run : box19941_5_gram89_right.bind (run row19941Orientation.signs 35 0x809480a3a06390629231903163b093b8849660b486949184b964b654a0b38173653286b084b064b06320b6a78073a6536052403143ba50b4a054a8b387b3a5b381b370b3b073) = box19941_5_gram91_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x809480a3a06390629231903163b093b8849660b486949184b964b654a0b38173653286b084b064b06320b6a78073a6536052403143ba50b4a054a8b387b3a5b381b370b3b073 box19941_5_gram91_run0_eq (box19941_5_gram91_run32_eq)

def box19941_5_gram91 : Tree 12 := .close 35 0x809480a3a06390629231903163b093b8849660b486949184b964b654a0b38173653286b084b064b06320b6a78073a6536052403143ba50b4a054a8b387b3a5b381b370b3b073
private theorem box19941_5_gram91_checked : box19941_5_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram91_run (by decide +kernel)

def box19941_5_gram89 : Tree 12 := .split 15 0xb671612060b4b6716320b6a7a6536052a051a341a5b4a1b450b454b143b1 3 11 (-125355297654274) box19941_5_gram90 box19941_5_gram91
private theorem box19941_5_gram89_checked : box19941_5_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram88_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram89_run box19941_5_gram89_left_eq box19941_5_gram89_right_eq box19941_5_gram90_checked box19941_5_gram91_checked

private def box19941_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram88_right.bind (run row19941Orientation.signs 32 0x8094906292719761726197a661b5a6b461b460b4a964b6546532a6b164b1b65161b5637561b4653264b1b65161b5637561b4653264b0b6a763759184a6536052653250b1a341637575b48173b073435174baa5b4a1b454b1b34184b0))).map Grid.toRows)
private def box19941_5_gram92_run0 : Option (Grid 12) := box19941_5_gram92_run0Rows.map Grid.ofRows
private theorem box19941_5_gram92_run0_eq : (box19941_5_gram88_right.bind (run row19941Orientation.signs 32 0x8094906292719761726197a661b5a6b461b460b4a964b6546532a6b164b1b65161b5637561b4653264b1b65161b5637561b4653264b0b6a763759184a6536052653250b1a341637575b48173b073435174baa5b4a1b454b1b34184b0)) = box19941_5_gram92_run0 := by decide +kernel

private def box19941_5_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram92_run0.bind (run row19941Orientation.signs 14 0x8094906292719761726197a661b5a6b461b460b4a964b6546532a6b1))).map Grid.toRows)
private def box19941_5_gram92_run32 : Option (Grid 12) := box19941_5_gram92_run32Rows.map Grid.ofRows
private theorem box19941_5_gram92_run32_eq : (box19941_5_gram92_run0.bind (run row19941Orientation.signs 14 0x8094906292719761726197a661b5a6b461b460b4a964b6546532a6b1)) = box19941_5_gram92_run32 := by decide +kernel

private theorem box19941_5_gram92_run : box19941_5_gram88_right.bind (run row19941Orientation.signs 46 0x8094906292719761726197a661b5a6b461b460b4a964b6546532a6b164b1b65161b5637561b4653264b1b65161b5637561b4653264b0b6a763759184a6536052653250b1a341637575b48173b073435174baa5b4a1b454b1b34184b0) = box19941_5_gram92_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x8094906292719761726197a661b5a6b461b460b4a964b6546532a6b164b1b65161b5637561b4653264b1b65161b5637561b4653264b0b6a763759184a6536052653250b1a341637575b48173b073435174baa5b4a1b454b1b34184b0 box19941_5_gram92_run0_eq (box19941_5_gram92_run32_eq)

def box19941_5_gram92 : Tree 12 := .close 46 0x8094906292719761726197a661b5a6b461b460b4a964b6546532a6b164b1b65161b5637561b4653264b1b65161b5637561b4653264b0b6a763759184a6536052653250b1a341637575b48173b073435174baa5b4a1b454b1b34184b0
private theorem box19941_5_gram92_checked : box19941_5_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram88_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram92_run (by decide +kernel)

def box19941_5_gram88 : Tree 12 := .split 10 0x65326320605250b1b073708187b381b3b051b731 4 11 (39866347068118) box19941_5_gram89 box19941_5_gram92
private theorem box19941_5_gram88_checked : box19941_5_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram72_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram88_run box19941_5_gram88_left_eq box19941_5_gram88_right_eq box19941_5_gram89_checked box19941_5_gram92_checked

def box19941_5_gram72 : Tree 12 := .split 0 0x0 1 11 (87017731008459) box19941_5_gram73 box19941_5_gram88
private theorem box19941_5_gram72_checked : box19941_5_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram68_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram72_run box19941_5_gram72_left_eq box19941_5_gram72_right_eq box19941_5_gram73_checked box19941_5_gram88_checked

def box19941_5_gram68 : Tree 12 := .split 1 0xb341 3 11 (-140117172329917) box19941_5_gram69 box19941_5_gram72
theorem box19941_5_gram68_checked : box19941_5_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram67_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram68_run box19941_5_gram68_left_eq box19941_5_gram68_right_eq box19941_5_gram69_checked box19941_5_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
