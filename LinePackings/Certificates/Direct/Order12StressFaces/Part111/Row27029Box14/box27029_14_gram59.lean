module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

/-! # Gram checks for row 27029 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram49_right.bind (run row27029Orientation.signs 3 0xb781b451b051))).map Grid.toRows)
private def box27029_14_gram59_run0 : Option (Grid 12) := box27029_14_gram59_run0Rows.map Grid.ofRows
private theorem box27029_14_gram59_run0_eq : (box27029_14_gram49_right.bind (run row27029Orientation.signs 3 0xb781b451b051)) = box27029_14_gram59_run0 := by decide +kernel

private theorem box27029_14_gram59_run : box27029_14_gram49_right.bind (run row27029Orientation.signs 3 0xb781b451b051) = box27029_14_gram59_run0 :=
  box27029_14_gram59_run0_eq

private def box27029_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram59_run0 0 0 3 11 (-45539705961011) false).map Grid.toRows)
private def box27029_14_gram59_left : Option (Grid 12) := box27029_14_gram59_leftRows.map Grid.ofRows
private theorem box27029_14_gram59_left_eq : splitChild? row27029Orientation.signs box27029_14_gram59_run0 0 0 3 11 (-45539705961011) false = box27029_14_gram59_left := by decide +kernel

private def box27029_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram59_run0 0 0 3 11 (-45539705961011) true).map Grid.toRows)
private def box27029_14_gram59_right : Option (Grid 12) := box27029_14_gram59_rightRows.map Grid.ofRows
private theorem box27029_14_gram59_right_eq : splitChild? row27029Orientation.signs box27029_14_gram59_run0 0 0 3 11 (-45539705961011) true = box27029_14_gram59_right := by decide +kernel

private theorem box27029_14_gram60_run : box27029_14_gram59_left.bind (run row27029Orientation.signs 0 0x0) = box27029_14_gram59_left :=
  run_from_zero row27029Orientation.signs 0 box27029_14_gram59_left

private def box27029_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram59_left 0 0 1 11 (117924729310895) false).map Grid.toRows)
private def box27029_14_gram60_left : Option (Grid 12) := box27029_14_gram60_leftRows.map Grid.ofRows
private theorem box27029_14_gram60_left_eq : splitChild? row27029Orientation.signs box27029_14_gram59_left 0 0 1 11 (117924729310895) false = box27029_14_gram60_left := by decide +kernel

private def box27029_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram59_left 0 0 1 11 (117924729310895) true).map Grid.toRows)
private def box27029_14_gram60_right : Option (Grid 12) := box27029_14_gram60_rightRows.map Grid.ofRows
private theorem box27029_14_gram60_right_eq : splitChild? row27029Orientation.signs box27029_14_gram59_left 0 0 1 11 (117924729310895) true = box27029_14_gram60_right := by decide +kernel

private def box27029_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram60_left.bind (run row27029Orientation.signs 10 0xa3b8a3b5ba75b78181b3814384b3b431b410b031))).map Grid.toRows)
private def box27029_14_gram61_run0 : Option (Grid 12) := box27029_14_gram61_run0Rows.map Grid.ofRows
private theorem box27029_14_gram61_run0_eq : (box27029_14_gram60_left.bind (run row27029Orientation.signs 10 0xa3b8a3b5ba75b78181b3814384b3b431b410b031)) = box27029_14_gram61_run0 := by decide +kernel

private theorem box27029_14_gram61_run : box27029_14_gram60_left.bind (run row27029Orientation.signs 10 0xa3b8a3b5ba75b78181b3814384b3b431b410b031) = box27029_14_gram61_run0 :=
  box27029_14_gram61_run0_eq

private def box27029_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram61_run0 0 0 3 11 (-53920377812161) false).map Grid.toRows)
private def box27029_14_gram61_left : Option (Grid 12) := box27029_14_gram61_leftRows.map Grid.ofRows
private theorem box27029_14_gram61_left_eq : splitChild? row27029Orientation.signs box27029_14_gram61_run0 0 0 3 11 (-53920377812161) false = box27029_14_gram61_left := by decide +kernel

private def box27029_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram61_run0 0 0 3 11 (-53920377812161) true).map Grid.toRows)
private def box27029_14_gram61_right : Option (Grid 12) := box27029_14_gram61_rightRows.map Grid.ofRows
private theorem box27029_14_gram61_right_eq : splitChild? row27029Orientation.signs box27029_14_gram61_run0 0 0 3 11 (-53920377812161) true = box27029_14_gram61_right := by decide +kernel

private def box27029_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram61_left.bind (run row27029Orientation.signs 32 0x5094549090b660b49054b9a395a364a9a3b8ba75a3b49354a6b3b783b7539051a3b873b873a5ba75a3b463b495a491a4a4b3b783ba53b75364a9a3b873a5a3b493b4a4b354b354b153b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram62_run0 : Option (Grid 12) := box27029_14_gram62_run0Rows.map Grid.ofRows
private theorem box27029_14_gram62_run0_eq : (box27029_14_gram61_left.bind (run row27029Orientation.signs 32 0x5094549090b660b49054b9a395a364a9a3b8ba75a3b49354a6b3b783b7539051a3b873b873a5ba75a3b463b495a491a4a4b3b783ba53b75364a9a3b873a5a3b493b4a4b354b354b153b150b1b431b031)) = box27029_14_gram62_run0 := by decide +kernel

private def box27029_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram62_run0.bind (run row27029Orientation.signs 8 0x5094549090b660b49054b9a395a364a9))).map Grid.toRows)
private def box27029_14_gram62_run32 : Option (Grid 12) := box27029_14_gram62_run32Rows.map Grid.ofRows
private theorem box27029_14_gram62_run32_eq : (box27029_14_gram62_run0.bind (run row27029Orientation.signs 8 0x5094549090b660b49054b9a395a364a9)) = box27029_14_gram62_run32 := by decide +kernel

private theorem box27029_14_gram62_run : box27029_14_gram61_left.bind (run row27029Orientation.signs 40 0x5094549090b660b49054b9a395a364a9a3b8ba75a3b49354a6b3b783b7539051a3b873b873a5ba75a3b463b495a491a4a4b3b783ba53b75364a9a3b873a5a3b493b4a4b354b354b153b150b1b431b031) = box27029_14_gram62_run32 :=
  run_from_eq row27029Orientation.signs 32 8 0x5094549090b660b49054b9a395a364a9a3b8ba75a3b49354a6b3b783b7539051a3b873b873a5ba75a3b463b495a491a4a4b3b783ba53b75364a9a3b873a5a3b493b4a4b354b354b153b150b1b431b031 box27029_14_gram62_run0_eq (box27029_14_gram62_run32_eq)

def box27029_14_gram62 : Tree 12 := .close 40 0x5094549090b660b49054b9a395a364a9a3b8ba75a3b49354a6b3b783b7539051a3b873b873a5ba75a3b463b495a491a4a4b3b783ba53b75364a9a3b873a5a3b493b4a4b354b354b153b150b1b431b031
private theorem box27029_14_gram62_checked : box27029_14_gram62.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram62_run (by decide +kernel)

private def box27029_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram61_right.bind (run row27029Orientation.signs 32 0x509495a35493906293523210a3b892b6a3b460b4935492549054b9a395a3ba5342312180321064a9a4b8a3b8a875a3b493b485b3a4b3b9539043804385b1428182714251853121b0b21093b484b354b381b3b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram63_run0 : Option (Grid 12) := box27029_14_gram63_run0Rows.map Grid.ofRows
private theorem box27029_14_gram63_run0_eq : (box27029_14_gram61_right.bind (run row27029Orientation.signs 32 0x509495a35493906293523210a3b892b6a3b460b4935492549054b9a395a3ba5342312180321064a9a4b8a3b8a875a3b493b485b3a4b3b9539043804385b1428182714251853121b0b21093b484b354b381b3b253605253b150b1b431b031)) = box27029_14_gram63_run0 := by decide +kernel

private def box27029_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram63_run0.bind (run row27029Orientation.signs 15 0x509495a35493906293523210a3b892b6a3b460b4935492549054b9a395a3))).map Grid.toRows)
private def box27029_14_gram63_run32 : Option (Grid 12) := box27029_14_gram63_run32Rows.map Grid.ofRows
private theorem box27029_14_gram63_run32_eq : (box27029_14_gram63_run0.bind (run row27029Orientation.signs 15 0x509495a35493906293523210a3b892b6a3b460b4935492549054b9a395a3)) = box27029_14_gram63_run32 := by decide +kernel

private theorem box27029_14_gram63_run : box27029_14_gram61_right.bind (run row27029Orientation.signs 47 0x509495a35493906293523210a3b892b6a3b460b4935492549054b9a395a3ba5342312180321064a9a4b8a3b8a875a3b493b485b3a4b3b9539043804385b1428182714251853121b0b21093b484b354b381b3b253605253b150b1b431b031) = box27029_14_gram63_run32 :=
  run_from_eq row27029Orientation.signs 32 15 0x509495a35493906293523210a3b892b6a3b460b4935492549054b9a395a3ba5342312180321064a9a4b8a3b8a875a3b493b485b3a4b3b9539043804385b1428182714251853121b0b21093b484b354b381b3b253605253b150b1b431b031 box27029_14_gram63_run0_eq (box27029_14_gram63_run32_eq)

def box27029_14_gram63 : Tree 12 := .close 47 0x509495a35493906293523210a3b892b6a3b460b4935492549054b9a395a3ba5342312180321064a9a4b8a3b8a875a3b493b485b3a4b3b9539043804385b1428182714251853121b0b21093b484b354b381b3b253605253b150b1b431b031
private theorem box27029_14_gram63_checked : box27029_14_gram63.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram63_run (by decide +kernel)

def box27029_14_gram61 : Tree 12 := .split 10 0xa3b8a3b5ba75b78181b3814384b3b431b410b031 3 11 (-53920377812161) box27029_14_gram62 box27029_14_gram63
private theorem box27029_14_gram61_checked : box27029_14_gram61.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram61_run box27029_14_gram61_left_eq box27029_14_gram61_right_eq box27029_14_gram62_checked box27029_14_gram63_checked

private def box27029_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram60_right.bind (run row27029Orientation.signs 8 0x4210b41071b5b05353b150b1b781b031))).map Grid.toRows)
private def box27029_14_gram64_run0 : Option (Grid 12) := box27029_14_gram64_run0Rows.map Grid.ofRows
private theorem box27029_14_gram64_run0_eq : (box27029_14_gram60_right.bind (run row27029Orientation.signs 8 0x4210b41071b5b05353b150b1b781b031)) = box27029_14_gram64_run0 := by decide +kernel

private theorem box27029_14_gram64_run : box27029_14_gram60_right.bind (run row27029Orientation.signs 8 0x4210b41071b5b05353b150b1b781b031) = box27029_14_gram64_run0 :=
  box27029_14_gram64_run0_eq

private def box27029_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram64_run0 0 0 3 11 (-53920377812161) false).map Grid.toRows)
private def box27029_14_gram64_left : Option (Grid 12) := box27029_14_gram64_leftRows.map Grid.ofRows
private theorem box27029_14_gram64_left_eq : splitChild? row27029Orientation.signs box27029_14_gram64_run0 0 0 3 11 (-53920377812161) false = box27029_14_gram64_left := by decide +kernel

private def box27029_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram64_run0 0 0 3 11 (-53920377812161) true).map Grid.toRows)
private def box27029_14_gram64_right : Option (Grid 12) := box27029_14_gram64_rightRows.map Grid.ofRows
private theorem box27029_14_gram64_right_eq : splitChild? row27029Orientation.signs box27029_14_gram64_run0 0 0 3 11 (-53920377812161) true = box27029_14_gram64_right := by decide +kernel

private def box27029_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram64_left.bind (run row27029Orientation.signs 32 0x5094905454b395a3b4a354a350a3a043a0729062935270b154818471934174baa3b853b8b7a885a752a771b571a5ba75a87560b491a4a8b3a4b3a1b395a3b783a2539253934164a9a3b885a773a5a175a3b495a491a4a8b3a6b3a4b3a1b3a3b8a1b571b5ba75a875a3b4a8b385b3b783ba53637276b1854161b0325073a5a3b463b460b481b38143605250b164a9a4b874b8a3b873b8a3b584b354b3b04354b153b1b431))).map Grid.toRows)
private def box27029_14_gram65_run0 : Option (Grid 12) := box27029_14_gram65_run0Rows.map Grid.ofRows
private theorem box27029_14_gram65_run0_eq : (box27029_14_gram64_left.bind (run row27029Orientation.signs 32 0x5094905454b395a3b4a354a350a3a043a0729062935270b154818471934174baa3b853b8b7a885a752a771b571a5ba75a87560b491a4a8b3a4b3a1b395a3b783a2539253934164a9a3b885a773a5a175a3b495a491a4a8b3a6b3a4b3a1b3a3b8a1b571b5ba75a875a3b4a8b385b3b783ba53637276b1854161b0325073a5a3b463b460b481b38143605250b164a9a4b874b8a3b873b8a3b584b354b3b04354b153b1b431)) = box27029_14_gram65_run0 := by decide +kernel

private def box27029_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram65_run0.bind (run row27029Orientation.signs 32 0x5094905454b395a3b4a354a350a3a043a0729062935270b154818471934174baa3b853b8b7a885a752a771b571a5ba75a87560b491a4a8b3a4b3a1b395a3b783a2539253934164a9a3b885a773a5a175a3b495a491a4a8b3a6b3a4b3a1b3a3b8a1b571b5))).map Grid.toRows)
private def box27029_14_gram65_run32 : Option (Grid 12) := box27029_14_gram65_run32Rows.map Grid.ofRows
private theorem box27029_14_gram65_run32_eq : (box27029_14_gram65_run0.bind (run row27029Orientation.signs 32 0x5094905454b395a3b4a354a350a3a043a0729062935270b154818471934174baa3b853b8b7a885a752a771b571a5ba75a87560b491a4a8b3a4b3a1b395a3b783a2539253934164a9a3b885a773a5a175a3b495a491a4a8b3a6b3a4b3a1b3a3b8a1b571b5)) = box27029_14_gram65_run32 := by decide +kernel

private def box27029_14_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram65_run32.bind (run row27029Orientation.signs 18 0x5094905454b395a3b4a354a350a3a043a0729062935270b154818471934174baa3b853b8))).map Grid.toRows)
private def box27029_14_gram65_run64 : Option (Grid 12) := box27029_14_gram65_run64Rows.map Grid.ofRows
private theorem box27029_14_gram65_run64_eq : (box27029_14_gram65_run32.bind (run row27029Orientation.signs 18 0x5094905454b395a3b4a354a350a3a043a0729062935270b154818471934174baa3b853b8)) = box27029_14_gram65_run64 := by decide +kernel

private theorem box27029_14_gram65_run : box27029_14_gram64_left.bind (run row27029Orientation.signs 82 0x5094905454b395a3b4a354a350a3a043a0729062935270b154818471934174baa3b853b8b7a885a752a771b571a5ba75a87560b491a4a8b3a4b3a1b395a3b783a2539253934164a9a3b885a773a5a175a3b495a491a4a8b3a6b3a4b3a1b3a3b8a1b571b5ba75a875a3b4a8b385b3b783ba53637276b1854161b0325073a5a3b463b460b481b38143605250b164a9a4b874b8a3b873b8a3b584b354b3b04354b153b1b431) = box27029_14_gram65_run64 :=
  run_from_eq row27029Orientation.signs 32 50 0x5094905454b395a3b4a354a350a3a043a0729062935270b154818471934174baa3b853b8b7a885a752a771b571a5ba75a87560b491a4a8b3a4b3a1b395a3b783a2539253934164a9a3b885a773a5a175a3b495a491a4a8b3a6b3a4b3a1b3a3b8a1b571b5ba75a875a3b4a8b385b3b783ba53637276b1854161b0325073a5a3b463b460b481b38143605250b164a9a4b874b8a3b873b8a3b584b354b3b04354b153b1b431 box27029_14_gram65_run0_eq (run_from_eq row27029Orientation.signs 32 18 0x5094905454b395a3b4a354a350a3a043a0729062935270b154818471934174baa3b853b8b7a885a752a771b571a5ba75a87560b491a4a8b3a4b3a1b395a3b783a2539253934164a9a3b885a773a5a175a3b495a491a4a8b3a6b3a4b3a1b3a3b8a1b571b5 box27029_14_gram65_run32_eq (box27029_14_gram65_run64_eq))

def box27029_14_gram65 : Tree 12 := .close 82 0x5094905454b395a3b4a354a350a3a043a0729062935270b154818471934174baa3b853b8b7a885a752a771b571a5ba75a87560b491a4a8b3a4b3a1b395a3b783a2539253934164a9a3b885a773a5a175a3b495a491a4a8b3a6b3a4b3a1b3a3b8a1b571b5ba75a875a3b4a8b385b3b783ba53637276b1854161b0325073a5a3b463b460b481b38143605250b164a9a4b874b8a3b873b8a3b584b354b3b04354b153b1b431
private theorem box27029_14_gram65_checked : box27029_14_gram65.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram65_run (by decide +kernel)

private def box27029_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram64_right.bind (run row27029Orientation.signs 32 0x642064a942b6a694a6b3a4b364b3b25342316350321064a960b4a6b365b32180635064a9a3b4a6b365b3827121806350a3b8a3b5ba75a87565b385b163b1b78165b061b0a3b463b460b482b381b385438143804364a9a4b8a3b885b384b3605254b153b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram66_run0 : Option (Grid 12) := box27029_14_gram66_run0Rows.map Grid.ofRows
private theorem box27029_14_gram66_run0_eq : (box27029_14_gram64_right.bind (run row27029Orientation.signs 32 0x642064a942b6a694a6b3a4b364b3b25342316350321064a960b4a6b365b32180635064a9a3b4a6b365b3827121806350a3b8a3b5ba75a87565b385b163b1b78165b061b0a3b463b460b482b381b385438143804364a9a4b8a3b885b384b3605254b153b150b1b431b031)) = box27029_14_gram66_run0 := by decide +kernel

private def box27029_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram66_run0.bind (run row27029Orientation.signs 21 0x642064a942b6a694a6b3a4b364b3b25342316350321064a960b4a6b365b32180635064a9a3b4a6b365b3))).map Grid.toRows)
private def box27029_14_gram66_run32 : Option (Grid 12) := box27029_14_gram66_run32Rows.map Grid.ofRows
private theorem box27029_14_gram66_run32_eq : (box27029_14_gram66_run0.bind (run row27029Orientation.signs 21 0x642064a942b6a694a6b3a4b364b3b25342316350321064a960b4a6b365b32180635064a9a3b4a6b365b3)) = box27029_14_gram66_run32 := by decide +kernel

private theorem box27029_14_gram66_run : box27029_14_gram64_right.bind (run row27029Orientation.signs 53 0x642064a942b6a694a6b3a4b364b3b25342316350321064a960b4a6b365b32180635064a9a3b4a6b365b3827121806350a3b8a3b5ba75a87565b385b163b1b78165b061b0a3b463b460b482b381b385438143804364a9a4b8a3b885b384b3605254b153b150b1b431b031) = box27029_14_gram66_run32 :=
  run_from_eq row27029Orientation.signs 32 21 0x642064a942b6a694a6b3a4b364b3b25342316350321064a960b4a6b365b32180635064a9a3b4a6b365b3827121806350a3b8a3b5ba75a87565b385b163b1b78165b061b0a3b463b460b482b381b385438143804364a9a4b8a3b885b384b3605254b153b150b1b431b031 box27029_14_gram66_run0_eq (box27029_14_gram66_run32_eq)

def box27029_14_gram66 : Tree 12 := .close 53 0x642064a942b6a694a6b3a4b364b3b25342316350321064a960b4a6b365b32180635064a9a3b4a6b365b3827121806350a3b8a3b5ba75a87565b385b163b1b78165b061b0a3b463b460b482b381b385438143804364a9a4b8a3b885b384b3605254b153b150b1b431b031
private theorem box27029_14_gram66_checked : box27029_14_gram66.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram66_run (by decide +kernel)

def box27029_14_gram64 : Tree 12 := .split 8 0x4210b41071b5b05353b150b1b781b031 3 11 (-53920377812161) box27029_14_gram65 box27029_14_gram66
private theorem box27029_14_gram64_checked : box27029_14_gram64.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram64_run box27029_14_gram64_left_eq box27029_14_gram64_right_eq box27029_14_gram65_checked box27029_14_gram66_checked

def box27029_14_gram60 : Tree 12 := .split 0 0x0 1 11 (117924729310895) box27029_14_gram61 box27029_14_gram64
private theorem box27029_14_gram60_checked : box27029_14_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram60_run box27029_14_gram60_left_eq box27029_14_gram60_right_eq box27029_14_gram61_checked box27029_14_gram64_checked

private def box27029_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram59_right.bind (run row27029Orientation.signs 2 0x428382b3))).map Grid.toRows)
private def box27029_14_gram67_run0 : Option (Grid 12) := box27029_14_gram67_run0Rows.map Grid.ofRows
private theorem box27029_14_gram67_run0_eq : (box27029_14_gram59_right.bind (run row27029Orientation.signs 2 0x428382b3)) = box27029_14_gram67_run0 := by decide +kernel

private theorem box27029_14_gram67_run : box27029_14_gram59_right.bind (run row27029Orientation.signs 2 0x428382b3) = box27029_14_gram67_run0 :=
  box27029_14_gram67_run0_eq

private def box27029_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram67_run0 0 0 1 11 (117924729310895) false).map Grid.toRows)
private def box27029_14_gram67_left : Option (Grid 12) := box27029_14_gram67_leftRows.map Grid.ofRows
private theorem box27029_14_gram67_left_eq : splitChild? row27029Orientation.signs box27029_14_gram67_run0 0 0 1 11 (117924729310895) false = box27029_14_gram67_left := by decide +kernel

private def box27029_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram67_run0 0 0 1 11 (117924729310895) true).map Grid.toRows)
private def box27029_14_gram67_right : Option (Grid 12) := box27029_14_gram67_rightRows.map Grid.ofRows
private theorem box27029_14_gram67_right_eq : splitChild? row27029Orientation.signs box27029_14_gram67_run0 0 0 1 11 (117924729310895) true = box27029_14_gram67_right := by decide +kernel

private def box27029_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram67_left.bind (run row27029Orientation.signs 32 0x93b4b963635293b465b3b963635293b465b3b963635293b463b465b364b3b953635293b463b465b364b3b953635293b465b3b953635293b465b3b953635293b465b36350321065b3502121b063203210b953b25332808043652161b021b0b210a1b593b463b484b380b3b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram68_run0 : Option (Grid 12) := box27029_14_gram68_run0Rows.map Grid.ofRows
private theorem box27029_14_gram68_run0_eq : (box27029_14_gram67_left.bind (run row27029Orientation.signs 32 0x93b4b963635293b465b3b963635293b465b3b963635293b463b465b364b3b953635293b463b465b364b3b953635293b465b3b953635293b465b3b953635293b465b36350321065b3502121b063203210b953b25332808043652161b021b0b210a1b593b463b484b380b3b253605253b150b1b431b031)) = box27029_14_gram68_run0 := by decide +kernel

private def box27029_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram68_run0.bind (run row27029Orientation.signs 27 0x93b4b963635293b465b3b963635293b465b3b963635293b463b465b364b3b953635293b463b465b364b3b953635293b465b3b9536352))).map Grid.toRows)
private def box27029_14_gram68_run32 : Option (Grid 12) := box27029_14_gram68_run32Rows.map Grid.ofRows
private theorem box27029_14_gram68_run32_eq : (box27029_14_gram68_run0.bind (run row27029Orientation.signs 27 0x93b4b963635293b465b3b963635293b465b3b963635293b463b465b364b3b953635293b463b465b364b3b953635293b465b3b9536352)) = box27029_14_gram68_run32 := by decide +kernel

private theorem box27029_14_gram68_run : box27029_14_gram67_left.bind (run row27029Orientation.signs 59 0x93b4b963635293b465b3b963635293b465b3b963635293b463b465b364b3b953635293b463b465b364b3b953635293b465b3b953635293b465b3b953635293b465b36350321065b3502121b063203210b953b25332808043652161b021b0b210a1b593b463b484b380b3b253605253b150b1b431b031) = box27029_14_gram68_run32 :=
  run_from_eq row27029Orientation.signs 32 27 0x93b4b963635293b465b3b963635293b465b3b963635293b463b465b364b3b953635293b463b465b364b3b953635293b465b3b953635293b465b3b953635293b465b36350321065b3502121b063203210b953b25332808043652161b021b0b210a1b593b463b484b380b3b253605253b150b1b431b031 box27029_14_gram68_run0_eq (box27029_14_gram68_run32_eq)

private def box27029_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram68_run32 0 0 3 11 (-37159034109861) false).map Grid.toRows)
private def box27029_14_gram68_left : Option (Grid 12) := box27029_14_gram68_leftRows.map Grid.ofRows
private theorem box27029_14_gram68_left_eq : splitChild? row27029Orientation.signs box27029_14_gram68_run32 0 0 3 11 (-37159034109861) false = box27029_14_gram68_left := by decide +kernel

private def box27029_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram68_run32 0 0 3 11 (-37159034109861) true).map Grid.toRows)
private def box27029_14_gram68_right : Option (Grid 12) := box27029_14_gram68_rightRows.map Grid.ofRows
private theorem box27029_14_gram68_right_eq : splitChild? row27029Orientation.signs box27029_14_gram68_run32 0 0 3 11 (-37159034109861) true = box27029_14_gram68_right := by decide +kernel

private def box27029_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram68_left.bind (run row27029Orientation.signs 32 0x529495a3a3829532a25142313280a180218032104296a3b5ba75a3b493b464b392b3b96381438043a0826352a051b72121b064a9a4b8a3b8a28793b463b465b384b354b382b3b963b25353b1b431b031))).map Grid.toRows)
private def box27029_14_gram69_run0 : Option (Grid 12) := box27029_14_gram69_run0Rows.map Grid.ofRows
private theorem box27029_14_gram69_run0_eq : (box27029_14_gram68_left.bind (run row27029Orientation.signs 32 0x529495a3a3829532a25142313280a180218032104296a3b5ba75a3b493b464b392b3b96381438043a0826352a051b72121b064a9a4b8a3b8a28793b463b465b384b354b382b3b963b25353b1b431b031)) = box27029_14_gram69_run0 := by decide +kernel

private def box27029_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram69_run0.bind (run row27029Orientation.signs 8 0x529495a3a3829532a25142313280a180))).map Grid.toRows)
private def box27029_14_gram69_run32 : Option (Grid 12) := box27029_14_gram69_run32Rows.map Grid.ofRows
private theorem box27029_14_gram69_run32_eq : (box27029_14_gram69_run0.bind (run row27029Orientation.signs 8 0x529495a3a3829532a25142313280a180)) = box27029_14_gram69_run32 := by decide +kernel

private theorem box27029_14_gram69_run : box27029_14_gram68_left.bind (run row27029Orientation.signs 40 0x529495a3a3829532a25142313280a180218032104296a3b5ba75a3b493b464b392b3b96381438043a0826352a051b72121b064a9a4b8a3b8a28793b463b465b384b354b382b3b963b25353b1b431b031) = box27029_14_gram69_run32 :=
  run_from_eq row27029Orientation.signs 32 8 0x529495a3a3829532a25142313280a180218032104296a3b5ba75a3b493b464b392b3b96381438043a0826352a051b72121b064a9a4b8a3b8a28793b463b465b384b354b382b3b963b25353b1b431b031 box27029_14_gram69_run0_eq (box27029_14_gram69_run32_eq)

def box27029_14_gram69 : Tree 12 := .close 40 0x529495a3a3829532a25142313280a180218032104296a3b5ba75a3b493b464b392b3b96381438043a0826352a051b72121b064a9a4b8a3b8a28793b463b465b384b354b382b3b963b25353b1b431b031
private theorem box27029_14_gram69_checked : box27029_14_gram69.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram69_run (by decide +kernel)

private def box27029_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram68_right.bind (run row27029Orientation.signs 32 0x529495b3b9a395a3b963ba5363b2a3828271423121b042803280b210a3b8a287528793b463b495b385b384b354b382b381b380b3b283b963b943635253b132b1b431b031))).map Grid.toRows)
private def box27029_14_gram70_run0 : Option (Grid 12) := box27029_14_gram70_run0Rows.map Grid.ofRows
private theorem box27029_14_gram70_run0_eq : (box27029_14_gram68_right.bind (run row27029Orientation.signs 32 0x529495b3b9a395a3b963ba5363b2a3828271423121b042803280b210a3b8a287528793b463b495b385b384b354b382b381b380b3b283b963b943635253b132b1b431b031)) = box27029_14_gram70_run0 := by decide +kernel

private def box27029_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram70_run0.bind (run row27029Orientation.signs 2 0x529495b3))).map Grid.toRows)
private def box27029_14_gram70_run32 : Option (Grid 12) := box27029_14_gram70_run32Rows.map Grid.ofRows
private theorem box27029_14_gram70_run32_eq : (box27029_14_gram70_run0.bind (run row27029Orientation.signs 2 0x529495b3)) = box27029_14_gram70_run32 := by decide +kernel

private theorem box27029_14_gram70_run : box27029_14_gram68_right.bind (run row27029Orientation.signs 34 0x529495b3b9a395a3b963ba5363b2a3828271423121b042803280b210a3b8a287528793b463b495b385b384b354b382b381b380b3b283b963b943635253b132b1b431b031) = box27029_14_gram70_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0x529495b3b9a395a3b963ba5363b2a3828271423121b042803280b210a3b8a287528793b463b495b385b384b354b382b381b380b3b283b963b943635253b132b1b431b031 box27029_14_gram70_run0_eq (box27029_14_gram70_run32_eq)

def box27029_14_gram70 : Tree 12 := .close 34 0x529495b3b9a395a3b963ba5363b2a3828271423121b042803280b210a3b8a287528793b463b495b385b384b354b382b381b380b3b283b963b943635253b132b1b431b031
private theorem box27029_14_gram70_checked : box27029_14_gram70.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram70_run (by decide +kernel)

def box27029_14_gram68 : Tree 12 := .split 59 0x93b4b963635293b465b3b963635293b465b3b963635293b463b465b364b3b953635293b463b465b364b3b953635293b465b3b953635293b465b3b953635293b465b36350321065b3502121b063203210b953b25332808043652161b021b0b210a1b593b463b484b380b3b253605253b150b1b431b031 3 11 (-37159034109861) box27029_14_gram69 box27029_14_gram70
private theorem box27029_14_gram68_checked : box27029_14_gram68.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram68_run box27029_14_gram68_left_eq box27029_14_gram68_right_eq box27029_14_gram69_checked box27029_14_gram70_checked

private def box27029_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram67_right.bind (run row27029Orientation.signs 24 0x6320321063b88671a05121b03280a1758143804365b1b27161b021b0b21071b561b584b3b253605250b1b781b431b031))).map Grid.toRows)
private def box27029_14_gram71_run0 : Option (Grid 12) := box27029_14_gram71_run0Rows.map Grid.ofRows
private theorem box27029_14_gram71_run0_eq : (box27029_14_gram67_right.bind (run row27029Orientation.signs 24 0x6320321063b88671a05121b03280a1758143804365b1b27161b021b0b21071b561b584b3b253605250b1b781b431b031)) = box27029_14_gram71_run0 := by decide +kernel

private theorem box27029_14_gram71_run : box27029_14_gram67_right.bind (run row27029Orientation.signs 24 0x6320321063b88671a05121b03280a1758143804365b1b27161b021b0b21071b561b584b3b253605250b1b781b431b031) = box27029_14_gram71_run0 :=
  box27029_14_gram71_run0_eq

private def box27029_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram71_run0 0 0 3 11 (-37159034109861) false).map Grid.toRows)
private def box27029_14_gram71_left : Option (Grid 12) := box27029_14_gram71_leftRows.map Grid.ofRows
private theorem box27029_14_gram71_left_eq : splitChild? row27029Orientation.signs box27029_14_gram71_run0 0 0 3 11 (-37159034109861) false = box27029_14_gram71_left := by decide +kernel

private def box27029_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram71_run0 0 0 3 11 (-37159034109861) true).map Grid.toRows)
private def box27029_14_gram71_right : Option (Grid 12) := box27029_14_gram71_rightRows.map Grid.ofRows
private theorem box27029_14_gram71_right_eq : splitChild? row27029Orientation.signs box27029_14_gram71_run0 0 0 3 11 (-37159034109861) true = box27029_14_gram71_right := by decide +kernel

private def box27029_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram71_left.bind (run row27029Orientation.signs 32 0x642064a942b660b4a694a6b3a4b364b3b253635264a9a3b8a3b4a6b365b3a38282714231635063203210a4b8a3b5ba75a87585b385b1b78132802180a3b465b381b3a25385438143804363b161b0a4b8a3b8a3b584b354b382b353b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram72_run0 : Option (Grid 12) := box27029_14_gram72_run0Rows.map Grid.ofRows
private theorem box27029_14_gram72_run0_eq : (box27029_14_gram71_left.bind (run row27029Orientation.signs 32 0x642064a942b660b4a694a6b3a4b364b3b253635264a9a3b8a3b4a6b365b3a38282714231635063203210a4b8a3b5ba75a87585b385b1b78132802180a3b465b381b3a25385438143804363b161b0a4b8a3b8a3b584b354b382b353b150b1b431b031)) = box27029_14_gram72_run0 := by decide +kernel

private def box27029_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram72_run0.bind (run row27029Orientation.signs 17 0x642064a942b660b4a694a6b3a4b364b3b253635264a9a3b8a3b4a6b365b3a3828271))).map Grid.toRows)
private def box27029_14_gram72_run32 : Option (Grid 12) := box27029_14_gram72_run32Rows.map Grid.ofRows
private theorem box27029_14_gram72_run32_eq : (box27029_14_gram72_run0.bind (run row27029Orientation.signs 17 0x642064a942b660b4a694a6b3a4b364b3b253635264a9a3b8a3b4a6b365b3a3828271)) = box27029_14_gram72_run32 := by decide +kernel

private theorem box27029_14_gram72_run : box27029_14_gram71_left.bind (run row27029Orientation.signs 49 0x642064a942b660b4a694a6b3a4b364b3b253635264a9a3b8a3b4a6b365b3a38282714231635063203210a4b8a3b5ba75a87585b385b1b78132802180a3b465b381b3a25385438143804363b161b0a4b8a3b8a3b584b354b382b353b150b1b431b031) = box27029_14_gram72_run32 :=
  run_from_eq row27029Orientation.signs 32 17 0x642064a942b660b4a694a6b3a4b364b3b253635264a9a3b8a3b4a6b365b3a38282714231635063203210a4b8a3b5ba75a87585b385b1b78132802180a3b465b381b3a25385438143804363b161b0a4b8a3b8a3b584b354b382b353b150b1b431b031 box27029_14_gram72_run0_eq (box27029_14_gram72_run32_eq)

def box27029_14_gram72 : Tree 12 := .close 49 0x642064a942b660b4a694a6b3a4b364b3b253635264a9a3b8a3b4a6b365b3a38282714231635063203210a4b8a3b5ba75a87585b385b1b78132802180a3b465b381b3a25385438143804363b161b0a4b8a3b8a3b584b354b382b353b150b1b431b031
private theorem box27029_14_gram72_checked : box27029_14_gram72.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram72_run (by decide +kernel)

private def box27029_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram71_right.bind (run row27029Orientation.signs 32 0xb463b4626352423142802130321064a9a6b365b3a4b364b3b283a38263528271a280328021803210a3b85287a3b5ba7565b382b381438043a082b72121b0328063506320b21063b832b8a28785b365b384b382b380b3b283b25353b1a0b160b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram73_run0 : Option (Grid 12) := box27029_14_gram73_run0Rows.map Grid.ofRows
private theorem box27029_14_gram73_run0_eq : (box27029_14_gram71_right.bind (run row27029Orientation.signs 32 0xb463b4626352423142802130321064a9a6b365b3a4b364b3b283a38263528271a280328021803210a3b85287a3b5ba7565b382b381438043a082b72121b0328063506320b21063b832b8a28785b365b384b382b380b3b283b25353b1a0b160b150b1b431b031)) = box27029_14_gram73_run0 := by decide +kernel

private def box27029_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram73_run0.bind (run row27029Orientation.signs 19 0xb463b4626352423142802130321064a9a6b365b3a4b364b3b283a38263528271a28032802180))).map Grid.toRows)
private def box27029_14_gram73_run32 : Option (Grid 12) := box27029_14_gram73_run32Rows.map Grid.ofRows
private theorem box27029_14_gram73_run32_eq : (box27029_14_gram73_run0.bind (run row27029Orientation.signs 19 0xb463b4626352423142802130321064a9a6b365b3a4b364b3b283a38263528271a28032802180)) = box27029_14_gram73_run32 := by decide +kernel

private theorem box27029_14_gram73_run : box27029_14_gram71_right.bind (run row27029Orientation.signs 51 0xb463b4626352423142802130321064a9a6b365b3a4b364b3b283a38263528271a280328021803210a3b85287a3b5ba7565b382b381438043a082b72121b0328063506320b21063b832b8a28785b365b384b382b380b3b283b25353b1a0b160b150b1b431b031) = box27029_14_gram73_run32 :=
  run_from_eq row27029Orientation.signs 32 19 0xb463b4626352423142802130321064a9a6b365b3a4b364b3b283a38263528271a280328021803210a3b85287a3b5ba7565b382b381438043a082b72121b0328063506320b21063b832b8a28785b365b384b382b380b3b283b25353b1a0b160b150b1b431b031 box27029_14_gram73_run0_eq (box27029_14_gram73_run32_eq)

def box27029_14_gram73 : Tree 12 := .close 51 0xb463b4626352423142802130321064a9a6b365b3a4b364b3b283a38263528271a280328021803210a3b85287a3b5ba7565b382b381438043a082b72121b0328063506320b21063b832b8a28785b365b384b382b380b3b283b25353b1a0b160b150b1b431b031
private theorem box27029_14_gram73_checked : box27029_14_gram73.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram73_run (by decide +kernel)

def box27029_14_gram71 : Tree 12 := .split 24 0x6320321063b88671a05121b03280a1758143804365b1b27161b021b0b21071b561b584b3b253605250b1b781b431b031 3 11 (-37159034109861) box27029_14_gram72 box27029_14_gram73
private theorem box27029_14_gram71_checked : box27029_14_gram71.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram71_run box27029_14_gram71_left_eq box27029_14_gram71_right_eq box27029_14_gram72_checked box27029_14_gram73_checked

def box27029_14_gram67 : Tree 12 := .split 2 0x428382b3 1 11 (117924729310895) box27029_14_gram68 box27029_14_gram71
private theorem box27029_14_gram67_checked : box27029_14_gram67.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram67_run box27029_14_gram67_left_eq box27029_14_gram67_right_eq box27029_14_gram68_checked box27029_14_gram71_checked

def box27029_14_gram59 : Tree 12 := .split 3 0xb781b451b051 3 11 (-45539705961011) box27029_14_gram60 box27029_14_gram67
theorem box27029_14_gram59_checked : box27029_14_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram59_run box27029_14_gram59_left_eq box27029_14_gram59_right_eq box27029_14_gram60_checked box27029_14_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
