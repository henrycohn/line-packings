module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

/-! # Gram checks for row 19941 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram112_right.bind (run row19941Orientation.signs 11 0x817365326320605250b1b073708187b381b3b731b031))).map Grid.toRows)
private def box19941_12_gram132_run0 : Option (Grid 12) := box19941_12_gram132_run0Rows.map Grid.ofRows
private theorem box19941_12_gram132_run0_eq : (box19941_12_gram112_right.bind (run row19941Orientation.signs 11 0x817365326320605250b1b073708187b381b3b731b031)) = box19941_12_gram132_run0 := by decide +kernel

private theorem box19941_12_gram132_run : box19941_12_gram112_right.bind (run row19941Orientation.signs 11 0x817365326320605250b1b073708187b381b3b731b031) = box19941_12_gram132_run0 :=
  box19941_12_gram132_run0_eq

private def box19941_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram132_run0 0 0 4 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram132_left : Option (Grid 12) := box19941_12_gram132_leftRows.map Grid.ofRows
private theorem box19941_12_gram132_left_eq : splitChild? row19941Orientation.signs box19941_12_gram132_run0 0 0 4 11 (43329746641927) false = box19941_12_gram132_left := by decide +kernel

private def box19941_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram132_run0 0 0 4 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram132_right : Option (Grid 12) := box19941_12_gram132_rightRows.map Grid.ofRows
private theorem box19941_12_gram132_right_eq : splitChild? row19941Orientation.signs box19941_12_gram132_run0 0 0 4 11 (43329746641927) true = box19941_12_gram132_right := by decide +kernel

private def box19941_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram132_left.bind (run row19941Orientation.signs 32 0x9130931093b891b490b4906292b1b980b940b26560b49174b65480a39062653297819271a031903164b0b6a7637560b4a6749174a1837253605265329781b67164b06120b6a7637575b450b4b974a8b387a374a3a673a3414031a1b49184a04354b143b184b0))).map Grid.toRows)
private def box19941_12_gram133_run0 : Option (Grid 12) := box19941_12_gram133_run0Rows.map Grid.ofRows
private theorem box19941_12_gram133_run0_eq : (box19941_12_gram132_left.bind (run row19941Orientation.signs 32 0x9130931093b891b490b4906292b1b980b940b26560b49174b65480a39062653297819271a031903164b0b6a7637560b4a6749174a1837253605265329781b67164b06120b6a7637575b450b4b974a8b387a374a3a673a3414031a1b49184a04354b143b184b0)) = box19941_12_gram133_run0 := by decide +kernel

private def box19941_12_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram133_run0.bind (run row19941Orientation.signs 19 0x9130931093b891b490b4906292b1b980b940b26560b49174b65480a39062653297819271a031))).map Grid.toRows)
private def box19941_12_gram133_run32 : Option (Grid 12) := box19941_12_gram133_run32Rows.map Grid.ofRows
private theorem box19941_12_gram133_run32_eq : (box19941_12_gram133_run0.bind (run row19941Orientation.signs 19 0x9130931093b891b490b4906292b1b980b940b26560b49174b65480a39062653297819271a031)) = box19941_12_gram133_run32 := by decide +kernel

private theorem box19941_12_gram133_run : box19941_12_gram132_left.bind (run row19941Orientation.signs 51 0x9130931093b891b490b4906292b1b980b940b26560b49174b65480a39062653297819271a031903164b0b6a7637560b4a6749174a1837253605265329781b67164b06120b6a7637575b450b4b974a8b387a374a3a673a3414031a1b49184a04354b143b184b0) = box19941_12_gram133_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x9130931093b891b490b4906292b1b980b940b26560b49174b65480a39062653297819271a031903164b0b6a7637560b4a6749174a1837253605265329781b67164b06120b6a7637575b450b4b974a8b387a374a3a673a3414031a1b49184a04354b143b184b0 box19941_12_gram133_run0_eq (box19941_12_gram133_run32_eq)

def box19941_12_gram133 : Tree 12 := .close 51 0x9130931093b891b490b4906292b1b980b940b26560b49174b65480a39062653297819271a031903164b0b6a7637560b4a6749174a1837253605265329781b67164b06120b6a7637575b450b4b974a8b387a374a3a673a3414031a1b49184a04354b143b184b0
private theorem box19941_12_gram133_checked : box19941_12_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram132_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram133_run (by decide +kernel)

private def box19941_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram132_right.bind (run row19941Orientation.signs 32 0x30b8b098b094809480739062605292b150b184b0b980b940b2404296b26560b49174b65470b3b07380739062653292719761b34187319031403164b06120b6a7637561b460b491748173a653725365329781b6714371873164b06120b6a7637575b491a4a97471838173a653605250b1a34174baa5b4a1b487b381b370b3b07354b143b1b341))).map Grid.toRows)
private def box19941_12_gram134_run0 : Option (Grid 12) := box19941_12_gram134_run0Rows.map Grid.ofRows
private theorem box19941_12_gram134_run0_eq : (box19941_12_gram132_right.bind (run row19941Orientation.signs 32 0x30b8b098b094809480739062605292b150b184b0b980b940b2404296b26560b49174b65470b3b07380739062653292719761b34187319031403164b06120b6a7637561b460b491748173a653725365329781b6714371873164b06120b6a7637575b491a4a97471838173a653605250b1a34174baa5b4a1b487b381b370b3b07354b143b1b341)) = box19941_12_gram134_run0 := by decide +kernel

private def box19941_12_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram134_run0.bind (run row19941Orientation.signs 32 0x30b8b098b094809480739062605292b150b184b0b980b940b2404296b26560b49174b65470b3b07380739062653292719761b34187319031403164b06120b6a7637561b460b4))).map Grid.toRows)
private def box19941_12_gram134_run32 : Option (Grid 12) := box19941_12_gram134_run32Rows.map Grid.ofRows
private theorem box19941_12_gram134_run32_eq : (box19941_12_gram134_run0.bind (run row19941Orientation.signs 32 0x30b8b098b094809480739062605292b150b184b0b980b940b2404296b26560b49174b65470b3b07380739062653292719761b34187319031403164b06120b6a7637561b460b4)) = box19941_12_gram134_run32 := by decide +kernel

private def box19941_12_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram134_run32.bind (run row19941Orientation.signs 3 0x30b8b098b094))).map Grid.toRows)
private def box19941_12_gram134_run64 : Option (Grid 12) := box19941_12_gram134_run64Rows.map Grid.ofRows
private theorem box19941_12_gram134_run64_eq : (box19941_12_gram134_run32.bind (run row19941Orientation.signs 3 0x30b8b098b094)) = box19941_12_gram134_run64 := by decide +kernel

private theorem box19941_12_gram134_run : box19941_12_gram132_right.bind (run row19941Orientation.signs 67 0x30b8b098b094809480739062605292b150b184b0b980b940b2404296b26560b49174b65470b3b07380739062653292719761b34187319031403164b06120b6a7637561b460b491748173a653725365329781b6714371873164b06120b6a7637575b491a4a97471838173a653605250b1a34174baa5b4a1b487b381b370b3b07354b143b1b341) = box19941_12_gram134_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x30b8b098b094809480739062605292b150b184b0b980b940b2404296b26560b49174b65470b3b07380739062653292719761b34187319031403164b06120b6a7637561b460b491748173a653725365329781b6714371873164b06120b6a7637575b491a4a97471838173a653605250b1a34174baa5b4a1b487b381b370b3b07354b143b1b341 box19941_12_gram134_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x30b8b098b094809480739062605292b150b184b0b980b940b2404296b26560b49174b65470b3b07380739062653292719761b34187319031403164b06120b6a7637561b460b4 box19941_12_gram134_run32_eq (box19941_12_gram134_run64_eq))

def box19941_12_gram134 : Tree 12 := .close 67 0x30b8b098b094809480739062605292b150b184b0b980b940b2404296b26560b49174b65470b3b07380739062653292719761b34187319031403164b06120b6a7637561b460b491748173a653725365329781b6714371873164b06120b6a7637575b491a4a97471838173a653605250b1a34174baa5b4a1b487b381b370b3b07354b143b1b341
private theorem box19941_12_gram134_checked : box19941_12_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram132_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram134_run (by decide +kernel)

def box19941_12_gram132 : Tree 12 := .split 11 0x817365326320605250b1b073708187b381b3b731b031 4 11 (43329746641927) box19941_12_gram133 box19941_12_gram134
theorem box19941_12_gram132_checked : box19941_12_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram132_run box19941_12_gram132_left_eq box19941_12_gram132_right_eq box19941_12_gram133_checked box19941_12_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
