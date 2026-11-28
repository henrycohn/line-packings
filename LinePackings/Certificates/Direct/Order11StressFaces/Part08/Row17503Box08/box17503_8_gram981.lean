module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram980_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram981_run0 : Option (Grid 11) := box17503_8_gram981_run0Rows.map Grid.ofRows
private theorem box17503_8_gram981_run0_eq : (box17503_8_gram980_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram981_run0 := by decide +kernel

private theorem box17503_8_gram981_run : box17503_8_gram980_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram981_run0 :=
  box17503_8_gram981_run0_eq

private def box17503_8_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram981_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram981_left : Option (Grid 11) := box17503_8_gram981_leftRows.map Grid.ofRows
private theorem box17503_8_gram981_left_eq : splitChild? row17503Orientation.signs box17503_8_gram981_run0 0 0 1 10 (109726581454583) false = box17503_8_gram981_left := by decide +kernel

private def box17503_8_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram981_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram981_right : Option (Grid 11) := box17503_8_gram981_rightRows.map Grid.ofRows
private theorem box17503_8_gram981_right_eq : splitChild? row17503Orientation.signs box17503_8_gram981_run0 0 0 1 10 (109726581454583) true = box17503_8_gram981_right := by decide +kernel

private def box17503_8_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram981_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_8_gram982_run0 : Option (Grid 11) := box17503_8_gram982_run0Rows.map Grid.ofRows
private theorem box17503_8_gram982_run0_eq : (box17503_8_gram981_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_8_gram982_run0 := by decide +kernel

private theorem box17503_8_gram982_run : box17503_8_gram981_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_8_gram982_run0 :=
  box17503_8_gram982_run0_eq

private def box17503_8_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram982_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram982_left : Option (Grid 11) := box17503_8_gram982_leftRows.map Grid.ofRows
private theorem box17503_8_gram982_left_eq : splitChild? row17503Orientation.signs box17503_8_gram982_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram982_left := by decide +kernel

private def box17503_8_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram982_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram982_right : Option (Grid 11) := box17503_8_gram982_rightRows.map Grid.ofRows
private theorem box17503_8_gram982_right_eq : splitChild? row17503Orientation.signs box17503_8_gram982_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram982_right := by decide +kernel

private def box17503_8_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram982_left.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25153a891a851a884a1a081))).map Grid.toRows)
private def box17503_8_gram983_run0 : Option (Grid 11) := box17503_8_gram983_run0Rows.map Grid.ofRows
private theorem box17503_8_gram983_run0_eq : (box17503_8_gram982_left.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25153a891a851a884a1a081)) = box17503_8_gram983_run0 := by decide +kernel

private def box17503_8_gram983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram983_run0.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_8_gram983_run8 : Option (Grid 11) := box17503_8_gram983_run8Rows.map Grid.ofRows
private theorem box17503_8_gram983_run8_eq : (box17503_8_gram983_run0.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_8_gram983_run8 := by decide +kernel

private def box17503_8_gram983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram983_run8.bind (run row17503Orientation.signs 5 0x927672a121a0a28582a0))).map Grid.toRows)
private def box17503_8_gram983_run16 : Option (Grid 11) := box17503_8_gram983_run16Rows.map Grid.ofRows
private theorem box17503_8_gram983_run16_eq : (box17503_8_gram983_run8.bind (run row17503Orientation.signs 5 0x927672a121a0a28582a0)) = box17503_8_gram983_run16 := by decide +kernel

private theorem box17503_8_gram983_run : box17503_8_gram982_left.bind (run row17503Orientation.signs 21 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25153a891a851a884a1a081) = box17503_8_gram983_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25153a891a851a884a1a081 box17503_8_gram983_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_8_gram983_run8_eq (box17503_8_gram983_run16_eq))

private def box17503_8_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram983_run16 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram983_left : Option (Grid 11) := box17503_8_gram983_leftRows.map Grid.ofRows
private theorem box17503_8_gram983_left_eq : splitChild? row17503Orientation.signs box17503_8_gram983_run16 0 0 1 8 (161374410411196) false = box17503_8_gram983_left := by decide +kernel

private def box17503_8_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram983_run16 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram983_right : Option (Grid 11) := box17503_8_gram983_rightRows.map Grid.ofRows
private theorem box17503_8_gram983_right_eq : splitChild? row17503Orientation.signs box17503_8_gram983_run16 0 0 1 8 (161374410411196) true = box17503_8_gram983_right := by decide +kernel

private def box17503_8_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram983_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram984_run0 : Option (Grid 11) := box17503_8_gram984_run0Rows.map Grid.ofRows
private theorem box17503_8_gram984_run0_eq : (box17503_8_gram983_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031)) = box17503_8_gram984_run0 := by decide +kernel

private def box17503_8_gram984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram984_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a9814081903121a0))).map Grid.toRows)
private def box17503_8_gram984_run8 : Option (Grid 11) := box17503_8_gram984_run8Rows.map Grid.ofRows
private theorem box17503_8_gram984_run8_eq : (box17503_8_gram984_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a9814081903121a0)) = box17503_8_gram984_run8 := by decide +kernel

private theorem box17503_8_gram984_run : box17503_8_gram983_left.bind (run row17503Orientation.signs 15 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031) = box17503_8_gram984_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031 box17503_8_gram984_run0_eq (box17503_8_gram984_run8_eq)

def box17503_8_gram984 : Tree 11 := .close 15 0x8094905292a1a9814081903121a050a89184954384a193814381a0818031
private theorem box17503_8_gram984_checked : box17503_8_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram983_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram984_run (by decide +kernel)

private def box17503_8_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram983_right.bind (run row17503Orientation.signs 8 0xa941a9219180a9209276a285908491a2905292a1a98140817251903182a021a091a851a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram985_run0 : Option (Grid 11) := box17503_8_gram985_run0Rows.map Grid.ofRows
private theorem box17503_8_gram985_run0_eq : (box17503_8_gram983_right.bind (run row17503Orientation.signs 8 0xa941a9219180a9209276a285908491a2905292a1a98140817251903182a021a091a851a850a89184954384a193814381a0818031)) = box17503_8_gram985_run0 := by decide +kernel

private def box17503_8_gram985_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram985_run0.bind (run row17503Orientation.signs 8 0xa941a9219180a9209276a285908491a2905292a1a98140817251903182a021a091a851a8))).map Grid.toRows)
private def box17503_8_gram985_run8 : Option (Grid 11) := box17503_8_gram985_run8Rows.map Grid.ofRows
private theorem box17503_8_gram985_run8_eq : (box17503_8_gram985_run0.bind (run row17503Orientation.signs 8 0xa941a9219180a9209276a285908491a2905292a1a98140817251903182a021a091a851a8)) = box17503_8_gram985_run8 := by decide +kernel

private def box17503_8_gram985_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram985_run8.bind (run row17503Orientation.signs 8 0xa941a9219180a9209276a285908491a2905292a1))).map Grid.toRows)
private def box17503_8_gram985_run16 : Option (Grid 11) := box17503_8_gram985_run16Rows.map Grid.ofRows
private theorem box17503_8_gram985_run16_eq : (box17503_8_gram985_run8.bind (run row17503Orientation.signs 8 0xa941a9219180a9209276a285908491a2905292a1)) = box17503_8_gram985_run16 := by decide +kernel

private def box17503_8_gram985_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram985_run16.bind (run row17503Orientation.signs 2 0xa941a921))).map Grid.toRows)
private def box17503_8_gram985_run24 : Option (Grid 11) := box17503_8_gram985_run24Rows.map Grid.ofRows
private theorem box17503_8_gram985_run24_eq : (box17503_8_gram985_run16.bind (run row17503Orientation.signs 2 0xa941a921)) = box17503_8_gram985_run24 := by decide +kernel

private theorem box17503_8_gram985_run : box17503_8_gram983_right.bind (run row17503Orientation.signs 26 0xa941a9219180a9209276a285908491a2905292a1a98140817251903182a021a091a851a850a89184954384a193814381a0818031) = box17503_8_gram985_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa941a9219180a9209276a285908491a2905292a1a98140817251903182a021a091a851a850a89184954384a193814381a0818031 box17503_8_gram985_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa941a9219180a9209276a285908491a2905292a1a98140817251903182a021a091a851a8 box17503_8_gram985_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa941a9219180a9209276a285908491a2905292a1 box17503_8_gram985_run16_eq (box17503_8_gram985_run24_eq)))

def box17503_8_gram985 : Tree 11 := .close 26 0xa941a9219180a9209276a285908491a2905292a1a98140817251903182a021a091a851a850a89184954384a193814381a0818031
private theorem box17503_8_gram985_checked : box17503_8_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram983_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram985_run (by decide +kernel)

def box17503_8_gram983 : Tree 11 := .split 21 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a075a154a1a25153a891a851a884a1a081 1 8 (161374410411196) box17503_8_gram984 box17503_8_gram985
private theorem box17503_8_gram983_checked : box17503_8_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram982_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram983_run box17503_8_gram983_left_eq box17503_8_gram983_right_eq box17503_8_gram984_checked box17503_8_gram985_checked

private def box17503_8_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram982_right.bind (run row17503Orientation.signs 8 0xa28582a0a2854251904182a0a28582a0a087918387a154a193814081a25153a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram986_run0 : Option (Grid 11) := box17503_8_gram986_run0Rows.map Grid.ofRows
private theorem box17503_8_gram986_run0_eq : (box17503_8_gram982_right.bind (run row17503Orientation.signs 8 0xa28582a0a2854251904182a0a28582a0a087918387a154a193814081a25153a851a8918487a384a1a381a081)) = box17503_8_gram986_run0 := by decide +kernel

private def box17503_8_gram986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram986_run0.bind (run row17503Orientation.signs 8 0xa28582a0a2854251904182a0a28582a0a087918387a154a193814081))).map Grid.toRows)
private def box17503_8_gram986_run8 : Option (Grid 11) := box17503_8_gram986_run8Rows.map Grid.ofRows
private theorem box17503_8_gram986_run8_eq : (box17503_8_gram986_run0.bind (run row17503Orientation.signs 8 0xa28582a0a2854251904182a0a28582a0a087918387a154a193814081)) = box17503_8_gram986_run8 := by decide +kernel

private def box17503_8_gram986_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram986_run8.bind (run row17503Orientation.signs 6 0xa28582a0a2854251904182a0))).map Grid.toRows)
private def box17503_8_gram986_run16 : Option (Grid 11) := box17503_8_gram986_run16Rows.map Grid.ofRows
private theorem box17503_8_gram986_run16_eq : (box17503_8_gram986_run8.bind (run row17503Orientation.signs 6 0xa28582a0a2854251904182a0)) = box17503_8_gram986_run16 := by decide +kernel

private theorem box17503_8_gram986_run : box17503_8_gram982_right.bind (run row17503Orientation.signs 22 0xa28582a0a2854251904182a0a28582a0a087918387a154a193814081a25153a851a8918487a384a1a381a081) = box17503_8_gram986_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a2854251904182a0a28582a0a087918387a154a193814081a25153a851a8918487a384a1a381a081 box17503_8_gram986_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a2854251904182a0a28582a0a087918387a154a193814081 box17503_8_gram986_run8_eq (box17503_8_gram986_run16_eq))

private def box17503_8_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram986_run16 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram986_left : Option (Grid 11) := box17503_8_gram986_leftRows.map Grid.ofRows
private theorem box17503_8_gram986_left_eq : splitChild? row17503Orientation.signs box17503_8_gram986_run16 0 0 1 8 (161374410411196) false = box17503_8_gram986_left := by decide +kernel

private def box17503_8_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram986_run16 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram986_right : Option (Grid 11) := box17503_8_gram986_rightRows.map Grid.ofRows
private theorem box17503_8_gram986_right_eq : splitChild? row17503Orientation.signs box17503_8_gram986_run16 0 0 1 8 (161374410411196) true = box17503_8_gram986_right := by decide +kernel

private def box17503_8_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram986_left.bind (run row17503Orientation.signs 8 0x542050a8429892769285954384a172a1978193814381a0814081803182a021a0))).map Grid.toRows)
private def box17503_8_gram987_run0 : Option (Grid 11) := box17503_8_gram987_run0Rows.map Grid.ofRows
private theorem box17503_8_gram987_run0_eq : (box17503_8_gram986_left.bind (run row17503Orientation.signs 8 0x542050a8429892769285954384a172a1978193814381a0814081803182a021a0)) = box17503_8_gram987_run0 := by decide +kernel

private def box17503_8_gram987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram987_run0.bind (run row17503Orientation.signs 8 0x542050a8429892769285954384a172a1))).map Grid.toRows)
private def box17503_8_gram987_run8 : Option (Grid 11) := box17503_8_gram987_run8Rows.map Grid.ofRows
private theorem box17503_8_gram987_run8_eq : (box17503_8_gram987_run0.bind (run row17503Orientation.signs 8 0x542050a8429892769285954384a172a1)) = box17503_8_gram987_run8 := by decide +kernel

private theorem box17503_8_gram987_run : box17503_8_gram986_left.bind (run row17503Orientation.signs 16 0x542050a8429892769285954384a172a1978193814381a0814081803182a021a0) = box17503_8_gram987_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x542050a8429892769285954384a172a1978193814381a0814081803182a021a0 box17503_8_gram987_run0_eq (box17503_8_gram987_run8_eq)

def box17503_8_gram987 : Tree 11 := .close 16 0x542050a8429892769285954384a172a1978193814381a0814081803182a021a0
private theorem box17503_8_gram987_checked : box17503_8_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram986_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram987_run (by decide +kernel)

private def box17503_8_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram986_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a8927691849183954384a172a193814381a081803121a0))).map Grid.toRows)
private def box17503_8_gram988_run0 : Option (Grid 11) := box17503_8_gram988_run0Rows.map Grid.ofRows
private theorem box17503_8_gram988_run0_eq : (box17503_8_gram986_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a8927691849183954384a172a193814381a081803121a0)) = box17503_8_gram988_run0 := by decide +kernel

private def box17503_8_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram988_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a8927691849183))).map Grid.toRows)
private def box17503_8_gram988_run8 : Option (Grid 11) := box17503_8_gram988_run8Rows.map Grid.ofRows
private theorem box17503_8_gram988_run8_eq : (box17503_8_gram988_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a8927691849183)) = box17503_8_gram988_run8 := by decide +kernel

private def box17503_8_gram988_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram988_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_8_gram988_run16 : Option (Grid 11) := box17503_8_gram988_run16Rows.map Grid.ofRows
private theorem box17503_8_gram988_run16_eq : (box17503_8_gram988_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_8_gram988_run16 := by decide +kernel

private theorem box17503_8_gram988_run : box17503_8_gram986_right.bind (run row17503Orientation.signs 18 0x8094905292a1a981408121a050a8927691849183954384a172a193814381a081803121a0) = box17503_8_gram988_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094905292a1a981408121a050a8927691849183954384a172a193814381a081803121a0 box17503_8_gram988_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a1a981408121a050a8927691849183 box17503_8_gram988_run8_eq (box17503_8_gram988_run16_eq))

def box17503_8_gram988 : Tree 11 := .close 18 0x8094905292a1a981408121a050a8927691849183954384a172a193814381a081803121a0
private theorem box17503_8_gram988_checked : box17503_8_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram986_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram988_run (by decide +kernel)

def box17503_8_gram986 : Tree 11 := .split 22 0xa28582a0a2854251904182a0a28582a0a087918387a154a193814081a25153a851a8918487a384a1a381a081 1 8 (161374410411196) box17503_8_gram987 box17503_8_gram988
private theorem box17503_8_gram986_checked : box17503_8_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram982_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram986_run box17503_8_gram986_left_eq box17503_8_gram986_right_eq box17503_8_gram987_checked box17503_8_gram988_checked

def box17503_8_gram982 : Tree 11 := .split 2 0xa083a381 8 10 (-84480884863233) box17503_8_gram983 box17503_8_gram986
private theorem box17503_8_gram982_checked : box17503_8_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram981_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram982_run box17503_8_gram982_left_eq box17503_8_gram982_right_eq box17503_8_gram983_checked box17503_8_gram986_checked

private def box17503_8_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram981_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_8_gram989_run0 : Option (Grid 11) := box17503_8_gram989_run0Rows.map Grid.ofRows
private theorem box17503_8_gram989_run0_eq : (box17503_8_gram981_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_8_gram989_run0 := by decide +kernel

private theorem box17503_8_gram989_run : box17503_8_gram981_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_8_gram989_run0 :=
  box17503_8_gram989_run0_eq

private def box17503_8_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram989_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram989_left : Option (Grid 11) := box17503_8_gram989_leftRows.map Grid.ofRows
private theorem box17503_8_gram989_left_eq : splitChild? row17503Orientation.signs box17503_8_gram989_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram989_left := by decide +kernel

private def box17503_8_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram989_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram989_right : Option (Grid 11) := box17503_8_gram989_rightRows.map Grid.ofRows
private theorem box17503_8_gram989_right_eq : splitChild? row17503Orientation.signs box17503_8_gram989_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram989_right := by decide +kernel

private def box17503_8_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram989_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_8_gram990_run0 : Option (Grid 11) := box17503_8_gram990_run0Rows.map Grid.ofRows
private theorem box17503_8_gram990_run0_eq : (box17503_8_gram989_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_8_gram990_run0 := by decide +kernel

private theorem box17503_8_gram990_run : box17503_8_gram989_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_8_gram990_run0 :=
  box17503_8_gram990_run0_eq

private def box17503_8_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram990_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram990_left : Option (Grid 11) := box17503_8_gram990_leftRows.map Grid.ofRows
private theorem box17503_8_gram990_left_eq : splitChild? row17503Orientation.signs box17503_8_gram990_run0 0 0 1 8 (161374410411196) false = box17503_8_gram990_left := by decide +kernel

private def box17503_8_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram990_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram990_right : Option (Grid 11) := box17503_8_gram990_rightRows.map Grid.ofRows
private theorem box17503_8_gram990_right_eq : splitChild? row17503Orientation.signs box17503_8_gram990_run0 0 0 1 8 (161374410411196) true = box17503_8_gram990_right := by decide +kernel

private def box17503_8_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram990_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram991_run0 : Option (Grid 11) := box17503_8_gram991_run0Rows.map Grid.ofRows
private theorem box17503_8_gram991_run0_eq : (box17503_8_gram990_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_8_gram991_run0 := by decide +kernel

private def box17503_8_gram991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram991_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_8_gram991_run8 : Option (Grid 11) := box17503_8_gram991_run8Rows.map Grid.ofRows
private theorem box17503_8_gram991_run8_eq : (box17503_8_gram991_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a285a943954354a1a981938143814081)) = box17503_8_gram991_run8 := by decide +kernel

private def box17503_8_gram991_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram991_run8.bind (run row17503Orientation.signs 6 0x4098809490a2905292a121a0))).map Grid.toRows)
private def box17503_8_gram991_run16 : Option (Grid 11) := box17503_8_gram991_run16Rows.map Grid.ofRows
private theorem box17503_8_gram991_run16_eq : (box17503_8_gram991_run8.bind (run row17503Orientation.signs 6 0x4098809490a2905292a121a0)) = box17503_8_gram991_run16 := by decide +kernel

private theorem box17503_8_gram991_run : box17503_8_gram990_left.bind (run row17503Orientation.signs 22 0x4098809490a2905292a121a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_8_gram991_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x4098809490a2905292a121a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_8_gram991_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x4098809490a2905292a121a0a285a943954354a1a981938143814081 box17503_8_gram991_run8_eq (box17503_8_gram991_run16_eq))

def box17503_8_gram991 : Tree 11 := .close 22 0x4098809490a2905292a121a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_8_gram991_checked : box17503_8_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram990_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram991_run (by decide +kernel)

private def box17503_8_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram990_right.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a943954375a154a1938143814081a94182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram992_run0 : Option (Grid 11) := box17503_8_gram992_run0Rows.map Grid.ofRows
private theorem box17503_8_gram992_run0_eq : (box17503_8_gram990_right.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a943954375a154a1938143814081a94182a053a891a851a850a8918484a1a381a0818031)) = box17503_8_gram992_run0 := by decide +kernel

private def box17503_8_gram992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram992_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a943954375a154a1938143814081a94182a053a8))).map Grid.toRows)
private def box17503_8_gram992_run8 : Option (Grid 11) := box17503_8_gram992_run8Rows.map Grid.ofRows
private theorem box17503_8_gram992_run8_eq : (box17503_8_gram992_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a943954375a154a1938143814081a94182a053a8)) = box17503_8_gram992_run8 := by decide +kernel

private def box17503_8_gram992_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram992_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a9439543))).map Grid.toRows)
private def box17503_8_gram992_run16 : Option (Grid 11) := box17503_8_gram992_run16Rows.map Grid.ofRows
private theorem box17503_8_gram992_run16_eq : (box17503_8_gram992_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a9439543)) = box17503_8_gram992_run16 := by decide +kernel

private def box17503_8_gram992_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram992_run16.bind (run row17503Orientation.signs 7 0x409890a2905292a121a09276a285))).map Grid.toRows)
private def box17503_8_gram992_run24 : Option (Grid 11) := box17503_8_gram992_run24Rows.map Grid.ofRows
private theorem box17503_8_gram992_run24_eq : (box17503_8_gram992_run16.bind (run row17503Orientation.signs 7 0x409890a2905292a121a09276a285)) = box17503_8_gram992_run24 := by decide +kernel

private theorem box17503_8_gram992_run : box17503_8_gram990_right.bind (run row17503Orientation.signs 31 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a943954375a154a1938143814081a94182a053a891a851a850a8918484a1a381a0818031) = box17503_8_gram992_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a943954375a154a1938143814081a94182a053a891a851a850a8918484a1a381a0818031 box17503_8_gram992_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a943954375a154a1938143814081a94182a053a8 box17503_8_gram992_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a9439543 box17503_8_gram992_run16_eq (box17503_8_gram992_run24_eq)))

def box17503_8_gram992 : Tree 11 := .close 31 0x409890a2905292a121a09276a28597a1725182a021a0a985a285a943954375a154a1938143814081a94182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_8_gram992_checked : box17503_8_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram990_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram992_run (by decide +kernel)

def box17503_8_gram990 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (161374410411196) box17503_8_gram991 box17503_8_gram992
private theorem box17503_8_gram990_checked : box17503_8_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram989_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram990_run box17503_8_gram990_left_eq box17503_8_gram990_right_eq box17503_8_gram991_checked box17503_8_gram992_checked

private def box17503_8_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram989_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a081a25151a8a083a381))).map Grid.toRows)
private def box17503_8_gram993_run0 : Option (Grid 11) := box17503_8_gram993_run0Rows.map Grid.ofRows
private theorem box17503_8_gram993_run0_eq : (box17503_8_gram989_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a081a25151a8a083a381)) = box17503_8_gram993_run0 := by decide +kernel

private def box17503_8_gram993_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram993_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_8_gram993_run8 : Option (Grid 11) := box17503_8_gram993_run8Rows.map Grid.ofRows
private theorem box17503_8_gram993_run8_eq : (box17503_8_gram993_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_8_gram993_run8 := by decide +kernel

private def box17503_8_gram993_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram993_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_8_gram993_run16 : Option (Grid 11) := box17503_8_gram993_run16Rows.map Grid.ofRows
private theorem box17503_8_gram993_run16_eq : (box17503_8_gram993_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_8_gram993_run16 := by decide +kernel

private theorem box17503_8_gram993_run : box17503_8_gram989_right.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a081a25151a8a083a381) = box17503_8_gram993_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a081a25151a8a083a381 box17503_8_gram993_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_8_gram993_run8_eq (box17503_8_gram993_run16_eq))

private def box17503_8_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram993_run16 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram993_left : Option (Grid 11) := box17503_8_gram993_leftRows.map Grid.ofRows
private theorem box17503_8_gram993_left_eq : splitChild? row17503Orientation.signs box17503_8_gram993_run16 0 0 1 8 (161374410411196) false = box17503_8_gram993_left := by decide +kernel

private def box17503_8_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram993_run16 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram993_right : Option (Grid 11) := box17503_8_gram993_rightRows.map Grid.ofRows
private theorem box17503_8_gram993_right_eq : splitChild? row17503Orientation.signs box17503_8_gram993_run16 0 0 1 8 (161374410411196) true = box17503_8_gram993_right := by decide +kernel

private def box17503_8_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram993_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a89184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_8_gram994_run0 : Option (Grid 11) := box17503_8_gram994_run0Rows.map Grid.ofRows
private theorem box17503_8_gram994_run0_eq : (box17503_8_gram993_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a89184918387a184a19381a0818031)) = box17503_8_gram994_run0 := by decide +kernel

private def box17503_8_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram994_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a8))).map Grid.toRows)
private def box17503_8_gram994_run8 : Option (Grid 11) := box17503_8_gram994_run8Rows.map Grid.ofRows
private theorem box17503_8_gram994_run8_eq : (box17503_8_gram994_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a8)) = box17503_8_gram994_run8 := by decide +kernel

private def box17503_8_gram994_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram994_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1))).map Grid.toRows)
private def box17503_8_gram994_run16 : Option (Grid 11) := box17503_8_gram994_run16Rows.map Grid.ofRows
private theorem box17503_8_gram994_run16_eq : (box17503_8_gram994_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1)) = box17503_8_gram994_run16 := by decide +kernel

private def box17503_8_gram994_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram994_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_8_gram994_run24 : Option (Grid 11) := box17503_8_gram994_run24Rows.map Grid.ofRows
private theorem box17503_8_gram994_run24_eq : (box17503_8_gram994_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_8_gram994_run24 := by decide +kernel

private theorem box17503_8_gram994_run : box17503_8_gram993_left.bind (run row17503Orientation.signs 26 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a89184918387a184a19381a0818031) = box17503_8_gram994_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a89184918387a184a19381a0818031 box17503_8_gram994_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a8 box17503_8_gram994_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a28592859543976254a192a1 box17503_8_gram994_run16_eq (box17503_8_gram994_run24_eq)))

def box17503_8_gram994 : Tree 11 := .close 26 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a89184918387a184a19381a0818031
private theorem box17503_8_gram994_checked : box17503_8_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram993_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram994_run (by decide +kernel)

private def box17503_8_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram993_right.bind (run row17503Orientation.signs 8 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a9819381438140817251903182a042a021a053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram995_run0 : Option (Grid 11) := box17503_8_gram995_run0Rows.map Grid.ofRows
private theorem box17503_8_gram995_run0_eq : (box17503_8_gram993_right.bind (run row17503Orientation.signs 8 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a9819381438140817251903182a042a021a053a891a851a850a8918484a1a3819381a0818031)) = box17503_8_gram995_run0 := by decide +kernel

private def box17503_8_gram995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram995_run0.bind (run row17503Orientation.signs 8 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a9819381438140817251903182a042a021a053a891a8))).map Grid.toRows)
private def box17503_8_gram995_run8 : Option (Grid 11) := box17503_8_gram995_run8Rows.map Grid.ofRows
private theorem box17503_8_gram995_run8_eq : (box17503_8_gram995_run0.bind (run row17503Orientation.signs 8 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a9819381438140817251903182a042a021a053a891a8)) = box17503_8_gram995_run8 := by decide +kernel

private def box17503_8_gram995_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram995_run8.bind (run row17503Orientation.signs 8 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a98193814381))).map Grid.toRows)
private def box17503_8_gram995_run16 : Option (Grid 11) := box17503_8_gram995_run16Rows.map Grid.ofRows
private theorem box17503_8_gram995_run16_eq : (box17503_8_gram995_run8.bind (run row17503Orientation.signs 8 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a98193814381)) = box17503_8_gram995_run16 := by decide +kernel

private def box17503_8_gram995_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram995_run16.bind (run row17503Orientation.signs 8 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a28592859084))).map Grid.toRows)
private def box17503_8_gram995_run24 : Option (Grid 11) := box17503_8_gram995_run24Rows.map Grid.ofRows
private theorem box17503_8_gram995_run24_eq : (box17503_8_gram995_run16.bind (run row17503Orientation.signs 8 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a28592859084)) = box17503_8_gram995_run24 := by decide +kernel

private def box17503_8_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram995_run24.bind (run row17503Orientation.signs 8 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762))).map Grid.toRows)
private def box17503_8_gram995_run32 : Option (Grid 11) := box17503_8_gram995_run32Rows.map Grid.ofRows
private theorem box17503_8_gram995_run32_eq : (box17503_8_gram995_run24.bind (run row17503Orientation.signs 8 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762)) = box17503_8_gram995_run32 := by decide +kernel

private def box17503_8_gram995_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram995_run32.bind (run row17503Orientation.signs 7 0x7092976297a192a190a170a1a041))).map Grid.toRows)
private def box17503_8_gram995_run40 : Option (Grid 11) := box17503_8_gram995_run40Rows.map Grid.ofRows
private theorem box17503_8_gram995_run40_eq : (box17503_8_gram995_run32.bind (run row17503Orientation.signs 7 0x7092976297a192a190a170a1a041)) = box17503_8_gram995_run40 := by decide +kernel

private theorem box17503_8_gram995_run : box17503_8_gram993_right.bind (run row17503Orientation.signs 47 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a9819381438140817251903182a042a021a053a891a851a850a8918484a1a3819381a0818031) = box17503_8_gram995_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a9819381438140817251903182a042a021a053a891a851a850a8918484a1a3819381a0818031 box17503_8_gram995_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a9819381438140817251903182a042a021a053a891a8 box17503_8_gram995_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a98193814381 box17503_8_gram995_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a28592859084 box17503_8_gram995_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762 box17503_8_gram995_run32_eq (box17503_8_gram995_run40_eq)))))

def box17503_8_gram995 : Tree 11 := .close 47 0x7092976297a192a190a170a1a041a9809180a94021404210409891729762905242a1725121a07296a285928590849543976275a154a192a1a9819381438140817251903182a042a021a053a891a851a850a8918484a1a3819381a0818031
private theorem box17503_8_gram995_checked : box17503_8_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram993_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram995_run (by decide +kernel)

def box17503_8_gram993 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a081a25151a8a083a381 1 8 (161374410411196) box17503_8_gram994 box17503_8_gram995
private theorem box17503_8_gram993_checked : box17503_8_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram989_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram993_run box17503_8_gram993_left_eq box17503_8_gram993_right_eq box17503_8_gram994_checked box17503_8_gram995_checked

def box17503_8_gram989 : Tree 11 := .split 1 0x51a4 8 10 (-84480884863233) box17503_8_gram990 box17503_8_gram993
private theorem box17503_8_gram989_checked : box17503_8_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram981_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram989_run box17503_8_gram989_left_eq box17503_8_gram989_right_eq box17503_8_gram990_checked box17503_8_gram993_checked

def box17503_8_gram981 : Tree 11 := .split 1 0x8031 1 10 (109726581454583) box17503_8_gram982 box17503_8_gram989
theorem box17503_8_gram981_checked : box17503_8_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram980_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram981_run box17503_8_gram981_left_eq box17503_8_gram981_right_eq box17503_8_gram982_checked box17503_8_gram989_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
