module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

/-! # Gram checks for row 19941 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram20_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_4_gram58_run0 : Option (Grid 12) := box19941_4_gram58_run0Rows.map Grid.ofRows
private theorem box19941_4_gram58_run0_eq : (box19941_4_gram20_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_4_gram58_run0 := by decide +kernel

private theorem box19941_4_gram58_run : box19941_4_gram20_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_4_gram58_run0 :=
  box19941_4_gram58_run0_eq

private def box19941_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram58_run0 0 0 3 11 (-133852244287611) false).map Grid.toRows)
private def box19941_4_gram58_left : Option (Grid 12) := box19941_4_gram58_leftRows.map Grid.ofRows
private theorem box19941_4_gram58_left_eq : splitChild? row19941Orientation.signs box19941_4_gram58_run0 0 0 3 11 (-133852244287611) false = box19941_4_gram58_left := by decide +kernel

private def box19941_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram58_run0 0 0 3 11 (-133852244287611) true).map Grid.toRows)
private def box19941_4_gram58_right : Option (Grid 12) := box19941_4_gram58_rightRows.map Grid.ofRows
private theorem box19941_4_gram58_right_eq : splitChild? row19941Orientation.signs box19941_4_gram58_run0 0 0 3 11 (-133852244287611) true = box19941_4_gram58_right := by decide +kernel

private def box19941_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram58_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab74174ba74b1b731))).map Grid.toRows)
private def box19941_4_gram59_run0 : Option (Grid 12) := box19941_4_gram59_run0Rows.map Grid.ofRows
private theorem box19941_4_gram59_run0_eq : (box19941_4_gram58_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab74174ba74b1b731)) = box19941_4_gram59_run0 := by decide +kernel

private theorem box19941_4_gram59_run : box19941_4_gram58_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab74174ba74b1b731) = box19941_4_gram59_run0 :=
  box19941_4_gram59_run0_eq

def box19941_4_gram59 : Tree 12 := .close 9 0xb7a474b1b7a1b74174bab74174ba74b1b731
private theorem box19941_4_gram59_checked : box19941_4_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram58_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram59_run (by decide +kernel)

private theorem box19941_4_gram60_run : box19941_4_gram58_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram58_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram58_right

private def box19941_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram58_right 0 0 4 11 (86612758542120) false).map Grid.toRows)
private def box19941_4_gram60_left : Option (Grid 12) := box19941_4_gram60_leftRows.map Grid.ofRows
private theorem box19941_4_gram60_left_eq : splitChild? row19941Orientation.signs box19941_4_gram58_right 0 0 4 11 (86612758542120) false = box19941_4_gram60_left := by decide +kernel

private def box19941_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram58_right 0 0 4 11 (86612758542120) true).map Grid.toRows)
private def box19941_4_gram60_right : Option (Grid 12) := box19941_4_gram60_rightRows.map Grid.ofRows
private theorem box19941_4_gram60_right_eq : splitChild? row19941Orientation.signs box19941_4_gram58_right 0 0 4 11 (86612758542120) true = box19941_4_gram60_right := by decide +kernel

private def box19941_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram60_left.bind (run row19941Orientation.signs 11 0xb07370b1b07343b774b1b7a1b7a474b1a1b4b7a474b1))).map Grid.toRows)
private def box19941_4_gram61_run0 : Option (Grid 12) := box19941_4_gram61_run0Rows.map Grid.ofRows
private theorem box19941_4_gram61_run0_eq : (box19941_4_gram60_left.bind (run row19941Orientation.signs 11 0xb07370b1b07343b774b1b7a1b7a474b1a1b4b7a474b1)) = box19941_4_gram61_run0 := by decide +kernel

private theorem box19941_4_gram61_run : box19941_4_gram60_left.bind (run row19941Orientation.signs 11 0xb07370b1b07343b774b1b7a1b7a474b1a1b4b7a474b1) = box19941_4_gram61_run0 :=
  box19941_4_gram61_run0_eq

private def box19941_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram61_run0 0 0 1 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram61_left : Option (Grid 12) := box19941_4_gram61_leftRows.map Grid.ofRows
private theorem box19941_4_gram61_left_eq : splitChild? row19941Orientation.signs box19941_4_gram61_run0 0 0 1 11 (39373272796630) false = box19941_4_gram61_left := by decide +kernel

private def box19941_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram61_run0 0 0 1 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram61_right : Option (Grid 12) := box19941_4_gram61_rightRows.map Grid.ofRows
private theorem box19941_4_gram61_right_eq : splitChild? row19941Orientation.signs box19941_4_gram61_run0 0 0 1 11 (39373272796630) true = box19941_4_gram61_right := by decide +kernel

private def box19941_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram61_left.bind (run row19941Orientation.signs 12 0xb05270b1b21071b3b052b7a1b210a1b4a5b1b731b231b031))).map Grid.toRows)
private def box19941_4_gram62_run0 : Option (Grid 12) := box19941_4_gram62_run0Rows.map Grid.ofRows
private theorem box19941_4_gram62_run0_eq : (box19941_4_gram61_left.bind (run row19941Orientation.signs 12 0xb05270b1b21071b3b052b7a1b210a1b4a5b1b731b231b031)) = box19941_4_gram62_run0 := by decide +kernel

private theorem box19941_4_gram62_run : box19941_4_gram61_left.bind (run row19941Orientation.signs 12 0xb05270b1b21071b3b052b7a1b210a1b4a5b1b731b231b031) = box19941_4_gram62_run0 :=
  box19941_4_gram62_run0_eq

private def box19941_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram62_run0 0 0 3 11 (-122042372851239) false).map Grid.toRows)
private def box19941_4_gram62_left : Option (Grid 12) := box19941_4_gram62_leftRows.map Grid.ofRows
private theorem box19941_4_gram62_left_eq : splitChild? row19941Orientation.signs box19941_4_gram62_run0 0 0 3 11 (-122042372851239) false = box19941_4_gram62_left := by decide +kernel

private def box19941_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram62_run0 0 0 3 11 (-122042372851239) true).map Grid.toRows)
private def box19941_4_gram62_right : Option (Grid 12) := box19941_4_gram62_rightRows.map Grid.ofRows
private theorem box19941_4_gram62_right_eq : splitChild? row19941Orientation.signs box19941_4_gram62_run0 0 0 3 11 (-122042372851239) true = box19941_4_gram62_right := by decide +kernel

private def box19941_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram62_left.bind (run row19941Orientation.signs 32 0x649884968675869487b3653264303210649885b78675637560526532603240b1b7a1502121b0321075ba85b784b7637587b371b3b073b052b7a1a571703121b0b21075ba74ba84b371b3b07374b143b1b731))).map Grid.toRows)
private def box19941_4_gram63_run0 : Option (Grid 12) := box19941_4_gram63_run0Rows.map Grid.ofRows
private theorem box19941_4_gram63_run0_eq : (box19941_4_gram62_left.bind (run row19941Orientation.signs 32 0x649884968675869487b3653264303210649885b78675637560526532603240b1b7a1502121b0321075ba85b784b7637587b371b3b073b052b7a1a571703121b0b21075ba74ba84b371b3b07374b143b1b731)) = box19941_4_gram63_run0 := by decide +kernel

private def box19941_4_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram63_run0.bind (run row19941Orientation.signs 9 0x649884968675869487b36532643032106498))).map Grid.toRows)
private def box19941_4_gram63_run32 : Option (Grid 12) := box19941_4_gram63_run32Rows.map Grid.ofRows
private theorem box19941_4_gram63_run32_eq : (box19941_4_gram63_run0.bind (run row19941Orientation.signs 9 0x649884968675869487b36532643032106498)) = box19941_4_gram63_run32 := by decide +kernel

private theorem box19941_4_gram63_run : box19941_4_gram62_left.bind (run row19941Orientation.signs 41 0x649884968675869487b3653264303210649885b78675637560526532603240b1b7a1502121b0321075ba85b784b7637587b371b3b073b052b7a1a571703121b0b21075ba74ba84b371b3b07374b143b1b731) = box19941_4_gram63_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x649884968675869487b3653264303210649885b78675637560526532603240b1b7a1502121b0321075ba85b784b7637587b371b3b073b052b7a1a571703121b0b21075ba74ba84b371b3b07374b143b1b731 box19941_4_gram63_run0_eq (box19941_4_gram63_run32_eq)

def box19941_4_gram63 : Tree 12 := .close 41 0x649884968675869487b3653264303210649885b78675637560526532603240b1b7a1502121b0321075ba85b784b7637587b371b3b073b052b7a1a571703121b0b21075ba74ba84b371b3b07374b143b1b731
private theorem box19941_4_gram63_checked : box19941_4_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram62_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram63_run (by decide +kernel)

private def box19941_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram62_right.bind (run row19941Orientation.signs 11 0x52b3b253536253103210215350b221b032b5b073b253))).map Grid.toRows)
private def box19941_4_gram64_run0 : Option (Grid 12) := box19941_4_gram64_run0Rows.map Grid.ofRows
private theorem box19941_4_gram64_run0_eq : (box19941_4_gram62_right.bind (run row19941Orientation.signs 11 0x52b3b253536253103210215350b221b032b5b073b253)) = box19941_4_gram64_run0 := by decide +kernel

private theorem box19941_4_gram64_run : box19941_4_gram62_right.bind (run row19941Orientation.signs 11 0x52b3b253536253103210215350b221b032b5b073b253) = box19941_4_gram64_run0 :=
  box19941_4_gram64_run0_eq

def box19941_4_gram64 : Tree 12 := .close 11 0x52b3b253536253103210215350b221b032b5b073b253
private theorem box19941_4_gram64_checked : box19941_4_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram62_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram64_run (by decide +kernel)

def box19941_4_gram62 : Tree 12 := .split 12 0xb05270b1b21071b3b052b7a1b210a1b4a5b1b731b231b031 3 11 (-122042372851239) box19941_4_gram63 box19941_4_gram64
private theorem box19941_4_gram62_checked : box19941_4_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram61_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram62_run box19941_4_gram62_left_eq box19941_4_gram62_right_eq box19941_4_gram63_checked box19941_4_gram64_checked

private def box19941_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram61_right.bind (run row19941Orientation.signs 7 0x10b5b07370b150b1b051b731b031))).map Grid.toRows)
private def box19941_4_gram65_run0 : Option (Grid 12) := box19941_4_gram65_run0Rows.map Grid.ofRows
private theorem box19941_4_gram65_run0_eq : (box19941_4_gram61_right.bind (run row19941Orientation.signs 7 0x10b5b07370b150b1b051b731b031)) = box19941_4_gram65_run0 := by decide +kernel

private theorem box19941_4_gram65_run : box19941_4_gram61_right.bind (run row19941Orientation.signs 7 0x10b5b07370b150b1b051b731b031) = box19941_4_gram65_run0 :=
  box19941_4_gram65_run0_eq

def box19941_4_gram65 : Tree 12 := .close 7 0x10b5b07370b150b1b051b731b031
private theorem box19941_4_gram65_checked : box19941_4_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram61_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram65_run (by decide +kernel)

def box19941_4_gram61 : Tree 12 := .split 11 0xb07370b1b07343b774b1b7a1b7a474b1a1b4b7a474b1 1 11 (39373272796630) box19941_4_gram62 box19941_4_gram65
private theorem box19941_4_gram61_checked : box19941_4_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram60_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram61_run box19941_4_gram61_left_eq box19941_4_gram61_right_eq box19941_4_gram62_checked box19941_4_gram65_checked

private def box19941_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram60_right.bind (run row19941Orientation.signs 32 0x637575b4a1b474b371b3b173b073b052653274b1b7a1b731b210637575b4a1b474b371b3b173b073653270b16375653254b7637575b4b052653274b1b731b21054b7637575b4b052653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731b21054b775b4a1b474b371b3b173b07374b170b1b7a1b73154b7a1b474b371b3b173b7a1b731a1b471b3b173b073b052753272b170b1b7a1b271a1b471b3b173b073b7a143b7a1b471b3b17374b1b7a1a1b4))).map Grid.toRows)
private def box19941_4_gram66_run0 : Option (Grid 12) := box19941_4_gram66_run0Rows.map Grid.ofRows
private theorem box19941_4_gram66_run0_eq : (box19941_4_gram60_right.bind (run row19941Orientation.signs 32 0x637575b4a1b474b371b3b173b073b052653274b1b7a1b731b210637575b4a1b474b371b3b173b073653270b16375653254b7637575b4b052653274b1b731b21054b7637575b4b052653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731b21054b775b4a1b474b371b3b173b07374b170b1b7a1b73154b7a1b474b371b3b173b7a1b731a1b471b3b173b073b052753272b170b1b7a1b271a1b471b3b173b073b7a143b7a1b471b3b17374b1b7a1a1b4)) = box19941_4_gram66_run0 := by decide +kernel

private def box19941_4_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram66_run0.bind (run row19941Orientation.signs 32 0x637575b4a1b474b371b3b173b073b052653274b1b7a1b731b210637575b4a1b474b371b3b173b073653270b16375653254b7637575b4b052653274b1b731b21054b7637575b4b052653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731b21054b775b4a1b474b371b3b173b07374b1))).map Grid.toRows)
private def box19941_4_gram66_run32 : Option (Grid 12) := box19941_4_gram66_run32Rows.map Grid.ofRows
private theorem box19941_4_gram66_run32_eq : (box19941_4_gram66_run0.bind (run row19941Orientation.signs 32 0x637575b4a1b474b371b3b173b073b052653274b1b7a1b731b210637575b4a1b474b371b3b173b073653270b16375653254b7637575b4b052653274b1b731b21054b7637575b4b052653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731b21054b775b4a1b474b371b3b173b07374b1)) = box19941_4_gram66_run32 := by decide +kernel

private def box19941_4_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram66_run32.bind (run row19941Orientation.signs 25 0x637575b4a1b474b371b3b173b073b052653274b1b7a1b731b210637575b4a1b474b371b3b173b073653270b16375653254b7))).map Grid.toRows)
private def box19941_4_gram66_run64 : Option (Grid 12) := box19941_4_gram66_run64Rows.map Grid.ofRows
private theorem box19941_4_gram66_run64_eq : (box19941_4_gram66_run32.bind (run row19941Orientation.signs 25 0x637575b4a1b474b371b3b173b073b052653274b1b7a1b731b210637575b4a1b474b371b3b173b073653270b16375653254b7)) = box19941_4_gram66_run64 := by decide +kernel

private theorem box19941_4_gram66_run : box19941_4_gram60_right.bind (run row19941Orientation.signs 89 0x637575b4a1b474b371b3b173b073b052653274b1b7a1b731b210637575b4a1b474b371b3b173b073653270b16375653254b7637575b4b052653274b1b731b21054b7637575b4b052653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731b21054b775b4a1b474b371b3b173b07374b170b1b7a1b73154b7a1b474b371b3b173b7a1b731a1b471b3b173b073b052753272b170b1b7a1b271a1b471b3b173b073b7a143b7a1b471b3b17374b1b7a1a1b4) = box19941_4_gram66_run64 :=
  run_from_eq row19941Orientation.signs 32 57 0x637575b4a1b474b371b3b173b073b052653274b1b7a1b731b210637575b4a1b474b371b3b173b073653270b16375653254b7637575b4b052653274b1b731b21054b7637575b4b052653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731b21054b775b4a1b474b371b3b173b07374b170b1b7a1b73154b7a1b474b371b3b173b7a1b731a1b471b3b173b073b052753272b170b1b7a1b271a1b471b3b173b073b7a143b7a1b471b3b17374b1b7a1a1b4 box19941_4_gram66_run0_eq (run_from_eq row19941Orientation.signs 32 25 0x637575b4a1b474b371b3b173b073b052653274b1b7a1b731b210637575b4a1b474b371b3b173b073653270b16375653254b7637575b4b052653274b1b731b21054b7637575b4b052653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731b21054b775b4a1b474b371b3b173b07374b1 box19941_4_gram66_run32_eq (box19941_4_gram66_run64_eq))

private def box19941_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram66_run64 0 0 1 11 (31801750535407) false).map Grid.toRows)
private def box19941_4_gram66_left : Option (Grid 12) := box19941_4_gram66_leftRows.map Grid.ofRows
private theorem box19941_4_gram66_left_eq : splitChild? row19941Orientation.signs box19941_4_gram66_run64 0 0 1 11 (31801750535407) false = box19941_4_gram66_left := by decide +kernel

private def box19941_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram66_run64 0 0 1 11 (31801750535407) true).map Grid.toRows)
private def box19941_4_gram66_right : Option (Grid 12) := box19941_4_gram66_rightRows.map Grid.ofRows
private theorem box19941_4_gram66_right_eq : splitChild? row19941Orientation.signs box19941_4_gram66_run64 0 0 1 11 (31801750535407) true = box19941_4_gram66_right := by decide +kernel

private def box19941_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram66_left.bind (run row19941Orientation.signs 32 0x634243606340321064988496427660858675869487b374b384537253425321536532b7a121b06430321075ba85b784b7637575b487b371b3b253b05260526532a5b174b172b1b7a1a571504121b0b21075ba74ba637575b4a1b474b371b3b0526532a5b174b154b143b140b1b7a1b731b031b210))).map Grid.toRows)
private def box19941_4_gram67_run0 : Option (Grid 12) := box19941_4_gram67_run0Rows.map Grid.ofRows
private theorem box19941_4_gram67_run0_eq : (box19941_4_gram66_left.bind (run row19941Orientation.signs 32 0x634243606340321064988496427660858675869487b374b384537253425321536532b7a121b06430321075ba85b784b7637575b487b371b3b253b05260526532a5b174b172b1b7a1a571504121b0b21075ba74ba637575b4a1b474b371b3b0526532a5b174b154b143b140b1b7a1b731b031b210)) = box19941_4_gram67_run0 := by decide +kernel

private def box19941_4_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram67_run0.bind (run row19941Orientation.signs 26 0x634243606340321064988496427660858675869487b374b384537253425321536532b7a121b06430321075ba85b784b7637575b4))).map Grid.toRows)
private def box19941_4_gram67_run32 : Option (Grid 12) := box19941_4_gram67_run32Rows.map Grid.ofRows
private theorem box19941_4_gram67_run32_eq : (box19941_4_gram67_run0.bind (run row19941Orientation.signs 26 0x634243606340321064988496427660858675869487b374b384537253425321536532b7a121b06430321075ba85b784b7637575b4)) = box19941_4_gram67_run32 := by decide +kernel

private theorem box19941_4_gram67_run : box19941_4_gram66_left.bind (run row19941Orientation.signs 58 0x634243606340321064988496427660858675869487b374b384537253425321536532b7a121b06430321075ba85b784b7637575b487b371b3b253b05260526532a5b174b172b1b7a1a571504121b0b21075ba74ba637575b4a1b474b371b3b0526532a5b174b154b143b140b1b7a1b731b031b210) = box19941_4_gram67_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x634243606340321064988496427660858675869487b374b384537253425321536532b7a121b06430321075ba85b784b7637575b487b371b3b253b05260526532a5b174b172b1b7a1a571504121b0b21075ba74ba637575b4a1b474b371b3b0526532a5b174b154b143b140b1b7a1b731b031b210 box19941_4_gram67_run0_eq (box19941_4_gram67_run32_eq)

def box19941_4_gram67 : Tree 12 := .close 58 0x634243606340321064988496427660858675869487b374b384537253425321536532b7a121b06430321075ba85b784b7637575b487b371b3b253b05260526532a5b174b172b1b7a1a571504121b0b21075ba74ba637575b4a1b474b371b3b0526532a5b174b154b143b140b1b7a1b731b031b210
private theorem box19941_4_gram67_checked : box19941_4_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram66_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram67_run (by decide +kernel)

private def box19941_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram66_right.bind (run row19941Orientation.signs 3 0x70b3b051b731))).map Grid.toRows)
private def box19941_4_gram68_run0 : Option (Grid 12) := box19941_4_gram68_run0Rows.map Grid.ofRows
private theorem box19941_4_gram68_run0_eq : (box19941_4_gram66_right.bind (run row19941Orientation.signs 3 0x70b3b051b731)) = box19941_4_gram68_run0 := by decide +kernel

private theorem box19941_4_gram68_run : box19941_4_gram66_right.bind (run row19941Orientation.signs 3 0x70b3b051b731) = box19941_4_gram68_run0 :=
  box19941_4_gram68_run0_eq

def box19941_4_gram68 : Tree 12 := .close 3 0x70b3b051b731
private theorem box19941_4_gram68_checked : box19941_4_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram68_run (by decide +kernel)

def box19941_4_gram66 : Tree 12 := .split 89 0x637575b4a1b474b371b3b173b073b052653274b1b7a1b731b210637575b4a1b474b371b3b173b073653270b16375653254b7637575b4b052653274b1b731b21054b7637575b4b052653274b1b7a154b7637575b4a1b474b371b3b173b7a1b731b21054b775b4a1b474b371b3b173b07374b170b1b7a1b73154b7a1b474b371b3b173b7a1b731a1b471b3b173b073b052753272b170b1b7a1b271a1b471b3b173b073b7a143b7a1b471b3b17374b1b7a1a1b4 1 11 (31801750535407) box19941_4_gram67 box19941_4_gram68
private theorem box19941_4_gram66_checked : box19941_4_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram60_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram66_run box19941_4_gram66_left_eq box19941_4_gram66_right_eq box19941_4_gram67_checked box19941_4_gram68_checked

def box19941_4_gram60 : Tree 12 := .split 0 0x0 4 11 (86612758542120) box19941_4_gram61 box19941_4_gram66
private theorem box19941_4_gram60_checked : box19941_4_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram58_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram60_run box19941_4_gram60_left_eq box19941_4_gram60_right_eq box19941_4_gram61_checked box19941_4_gram66_checked

def box19941_4_gram58 : Tree 12 := .split 1 0xa1b4 3 11 (-133852244287611) box19941_4_gram59 box19941_4_gram60
theorem box19941_4_gram58_checked : box19941_4_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram58_run box19941_4_gram58_left_eq box19941_4_gram58_right_eq box19941_4_gram59_checked box19941_4_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
