module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_11_gram151_run : box21995_11_gram150_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram150_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram150_left

private def box21995_11_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram150_left 0 0 1 11 (98260669822041) false).map Grid.toRows)
private def box21995_11_gram151_left : Option (Grid 12) := box21995_11_gram151_leftRows.map Grid.ofRows
private theorem box21995_11_gram151_left_eq : splitChild? row21995Orientation.signs box21995_11_gram150_left 0 0 1 11 (98260669822041) false = box21995_11_gram151_left := by decide +kernel

private def box21995_11_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram150_left 0 0 1 11 (98260669822041) true).map Grid.toRows)
private def box21995_11_gram151_right : Option (Grid 12) := box21995_11_gram151_rightRows.map Grid.ofRows
private theorem box21995_11_gram151_right_eq : splitChild? row21995Orientation.signs box21995_11_gram150_left 0 0 1 11 (98260669822041) true = box21995_11_gram151_right := by decide +kernel

private def box21995_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram151_left.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_11_gram152_run0 : Option (Grid 12) := box21995_11_gram152_run0Rows.map Grid.ofRows
private theorem box21995_11_gram152_run0_eq : (box21995_11_gram151_left.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_11_gram152_run0 := by decide +kernel

private theorem box21995_11_gram152_run : box21995_11_gram151_left.bind (run row21995Orientation.signs 1 0x85b1) = box21995_11_gram152_run0 :=
  box21995_11_gram152_run0_eq

private def box21995_11_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram152_run0 0 0 0 5 (192108485338787) false).map Grid.toRows)
private def box21995_11_gram152_left : Option (Grid 12) := box21995_11_gram152_leftRows.map Grid.ofRows
private theorem box21995_11_gram152_left_eq : splitChild? row21995Orientation.signs box21995_11_gram152_run0 0 0 0 5 (192108485338787) false = box21995_11_gram152_left := by decide +kernel

private def box21995_11_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram152_run0 0 0 0 5 (192108485338787) true).map Grid.toRows)
private def box21995_11_gram152_right : Option (Grid 12) := box21995_11_gram152_rightRows.map Grid.ofRows
private theorem box21995_11_gram152_right_eq : splitChild? row21995Orientation.signs box21995_11_gram152_run0 0 0 0 5 (192108485338787) true = box21995_11_gram152_right := by decide +kernel

private def box21995_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram152_left.bind (run row21995Orientation.signs 18 0xa3b89083a8b270527532703271203210738598b3825380537032b351b251325021505310))).map Grid.toRows)
private def box21995_11_gram153_run0 : Option (Grid 12) := box21995_11_gram153_run0Rows.map Grid.ofRows
private theorem box21995_11_gram153_run0_eq : (box21995_11_gram152_left.bind (run row21995Orientation.signs 18 0xa3b89083a8b270527532703271203210738598b3825380537032b351b251325021505310)) = box21995_11_gram153_run0 := by decide +kernel

private theorem box21995_11_gram153_run : box21995_11_gram152_left.bind (run row21995Orientation.signs 18 0xa3b89083a8b270527532703271203210738598b3825380537032b351b251325021505310) = box21995_11_gram153_run0 :=
  box21995_11_gram153_run0_eq

private def box21995_11_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram153_run0 0 0 1 11 (95462027536774) false).map Grid.toRows)
private def box21995_11_gram153_left : Option (Grid 12) := box21995_11_gram153_leftRows.map Grid.ofRows
private theorem box21995_11_gram153_left_eq : splitChild? row21995Orientation.signs box21995_11_gram153_run0 0 0 1 11 (95462027536774) false = box21995_11_gram153_left := by decide +kernel

private def box21995_11_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram153_run0 0 0 1 11 (95462027536774) true).map Grid.toRows)
private def box21995_11_gram153_right : Option (Grid 12) := box21995_11_gram153_rightRows.map Grid.ofRows
private theorem box21995_11_gram153_right_eq : splitChild? row21995Orientation.signs box21995_11_gram153_run0 0 0 1 11 (95462027536774) true = box21995_11_gram153_right := by decide +kernel

private def box21995_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram153_left.bind (run row21995Orientation.signs 32 0x219661a492a39283a132a2b1a2718271a321a6b071baa3b8a1b8a087a16461b2b732a0b1a891a6b0a1b091b0b6907385a164a2b3a0b3908361b27532a0b1a6b0b690a3b87385a16498b3a0b380b39083a8b261b27532a132a6b0b690b310a3b8738598b3a2b3a0b38253a8b2a3b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram154_run0 : Option (Grid 12) := box21995_11_gram154_run0Rows.map Grid.ofRows
private theorem box21995_11_gram154_run0_eq : (box21995_11_gram153_left.bind (run row21995Orientation.signs 32 0x219661a492a39283a132a2b1a2718271a321a6b071baa3b8a1b8a087a16461b2b732a0b1a891a6b0a1b091b0b6907385a164a2b3a0b3908361b27532a0b1a6b0b690a3b87385a16498b3a0b380b39083a8b261b27532a132a6b0b690b310a3b8738598b3a2b3a0b38253a8b2a3b2a0b285b1b351b251b051)) = box21995_11_gram154_run0 := by decide +kernel

private def box21995_11_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram154_run0.bind (run row21995Orientation.signs 28 0x219661a492a39283a132a2b1a2718271a321a6b071baa3b8a1b8a087a16461b2b732a0b1a891a6b0a1b091b0b6907385a164a2b3a0b39083))).map Grid.toRows)
private def box21995_11_gram154_run32 : Option (Grid 12) := box21995_11_gram154_run32Rows.map Grid.ofRows
private theorem box21995_11_gram154_run32_eq : (box21995_11_gram154_run0.bind (run row21995Orientation.signs 28 0x219661a492a39283a132a2b1a2718271a321a6b071baa3b8a1b8a087a16461b2b732a0b1a891a6b0a1b091b0b6907385a164a2b3a0b39083)) = box21995_11_gram154_run32 := by decide +kernel

private theorem box21995_11_gram154_run : box21995_11_gram153_left.bind (run row21995Orientation.signs 60 0x219661a492a39283a132a2b1a2718271a321a6b071baa3b8a1b8a087a16461b2b732a0b1a891a6b0a1b091b0b6907385a164a2b3a0b3908361b27532a0b1a6b0b690a3b87385a16498b3a0b380b39083a8b261b27532a132a6b0b690b310a3b8738598b3a2b3a0b38253a8b2a3b2a0b285b1b351b251b051) = box21995_11_gram154_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x219661a492a39283a132a2b1a2718271a321a6b071baa3b8a1b8a087a16461b2b732a0b1a891a6b0a1b091b0b6907385a164a2b3a0b3908361b27532a0b1a6b0b690a3b87385a16498b3a0b380b39083a8b261b27532a132a6b0b690b310a3b8738598b3a2b3a0b38253a8b2a3b2a0b285b1b351b251b051 box21995_11_gram154_run0_eq (box21995_11_gram154_run32_eq)

def box21995_11_gram154 : Tree 12 := .close 60 0x219661a492a39283a132a2b1a2718271a321a6b071baa3b8a1b8a087a16461b2b732a0b1a891a6b0a1b091b0b6907385a164a2b3a0b3908361b27532a0b1a6b0b690a3b87385a16498b3a0b380b39083a8b261b27532a132a6b0b690b310a3b8738598b3a2b3a0b38253a8b2a3b2a0b285b1b351b251b051
private theorem box21995_11_gram154_checked : box21995_11_gram154.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram153_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram154_run (by decide +kernel)

private def box21995_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram153_right.bind (run row21995Orientation.signs 32 0x21a7219661a4a1649283a253a132a5b1a2b1a2718271a6b0a3b071baa3b8a1b8a164a0b3b732a132a0b1a891a6b0a3b0a3b8a164a2b3a0b361b2a0b1a891a6b0a1b091b0b690a3b8a1b57385a164a5b3a0b39083a8b261b2a6b0b690a3b898b382b3a0b39083a8b2b310a3b898b382b3a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram155_run0 : Option (Grid 12) := box21995_11_gram155_run0Rows.map Grid.ofRows
private theorem box21995_11_gram155_run0_eq : (box21995_11_gram153_right.bind (run row21995Orientation.signs 32 0x21a7219661a4a1649283a253a132a5b1a2b1a2718271a6b0a3b071baa3b8a1b8a164a0b3b732a132a0b1a891a6b0a3b0a3b8a164a2b3a0b361b2a0b1a891a6b0a1b091b0b690a3b8a1b57385a164a5b3a0b39083a8b261b2a6b0b690a3b898b382b3a0b39083a8b2b310a3b898b382b3a0b285b1b351b251b051)) = box21995_11_gram155_run0 := by decide +kernel

private def box21995_11_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram155_run0.bind (run row21995Orientation.signs 29 0x21a7219661a4a1649283a253a132a5b1a2b1a2718271a6b0a3b071baa3b8a1b8a164a0b3b732a132a0b1a891a6b0a3b0a3b8a164a2b3a0b361b2))).map Grid.toRows)
private def box21995_11_gram155_run32 : Option (Grid 12) := box21995_11_gram155_run32Rows.map Grid.ofRows
private theorem box21995_11_gram155_run32_eq : (box21995_11_gram155_run0.bind (run row21995Orientation.signs 29 0x21a7219661a4a1649283a253a132a5b1a2b1a2718271a6b0a3b071baa3b8a1b8a164a0b3b732a132a0b1a891a6b0a3b0a3b8a164a2b3a0b361b2)) = box21995_11_gram155_run32 := by decide +kernel

private theorem box21995_11_gram155_run : box21995_11_gram153_right.bind (run row21995Orientation.signs 61 0x21a7219661a4a1649283a253a132a5b1a2b1a2718271a6b0a3b071baa3b8a1b8a164a0b3b732a132a0b1a891a6b0a3b0a3b8a164a2b3a0b361b2a0b1a891a6b0a1b091b0b690a3b8a1b57385a164a5b3a0b39083a8b261b2a6b0b690a3b898b382b3a0b39083a8b2b310a3b898b382b3a0b285b1b351b251b051) = box21995_11_gram155_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0x21a7219661a4a1649283a253a132a5b1a2b1a2718271a6b0a3b071baa3b8a1b8a164a0b3b732a132a0b1a891a6b0a3b0a3b8a164a2b3a0b361b2a0b1a891a6b0a1b091b0b690a3b8a1b57385a164a5b3a0b39083a8b261b2a6b0b690a3b898b382b3a0b39083a8b2b310a3b898b382b3a0b285b1b351b251b051 box21995_11_gram155_run0_eq (box21995_11_gram155_run32_eq)

def box21995_11_gram155 : Tree 12 := .close 61 0x21a7219661a4a1649283a253a132a5b1a2b1a2718271a6b0a3b071baa3b8a1b8a164a0b3b732a132a0b1a891a6b0a3b0a3b8a164a2b3a0b361b2a0b1a891a6b0a1b091b0b690a3b8a1b57385a164a5b3a0b39083a8b261b2a6b0b690a3b898b382b3a0b39083a8b2b310a3b898b382b3a0b285b1b351b251b051
private theorem box21995_11_gram155_checked : box21995_11_gram155.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram153_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram155_run (by decide +kernel)

def box21995_11_gram153 : Tree 12 := .split 18 0xa3b89083a8b270527532703271203210738598b3825380537032b351b251325021505310 1 11 (95462027536774) box21995_11_gram154 box21995_11_gram155
private theorem box21995_11_gram153_checked : box21995_11_gram153.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram152_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram153_run box21995_11_gram153_left_eq box21995_11_gram153_right_eq box21995_11_gram154_checked box21995_11_gram155_checked

private def box21995_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram152_right.bind (run row21995Orientation.signs 24 0x84937532435143b0946054b140b1b460b690908371203210a3b8738598b38053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram156_run0 : Option (Grid 12) := box21995_11_gram156_run0Rows.map Grid.ofRows
private theorem box21995_11_gram156_run0_eq : (box21995_11_gram152_right.bind (run row21995Orientation.signs 24 0x84937532435143b0946054b140b1b460b690908371203210a3b8738598b38053a8b27032b351b251b051325021505310)) = box21995_11_gram156_run0 := by decide +kernel

private theorem box21995_11_gram156_run : box21995_11_gram152_right.bind (run row21995Orientation.signs 24 0x84937532435143b0946054b140b1b460b690908371203210a3b8738598b38053a8b27032b351b251b051325021505310) = box21995_11_gram156_run0 :=
  box21995_11_gram156_run0_eq

private def box21995_11_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram156_run0 0 0 1 11 (95462027536774) false).map Grid.toRows)
private def box21995_11_gram156_left : Option (Grid 12) := box21995_11_gram156_leftRows.map Grid.ofRows
private theorem box21995_11_gram156_left_eq : splitChild? row21995Orientation.signs box21995_11_gram156_run0 0 0 1 11 (95462027536774) false = box21995_11_gram156_left := by decide +kernel

private def box21995_11_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram156_run0 0 0 1 11 (95462027536774) true).map Grid.toRows)
private def box21995_11_gram156_right : Option (Grid 12) := box21995_11_gram156_rightRows.map Grid.ofRows
private theorem box21995_11_gram156_right_eq : splitChild? row21995Orientation.signs box21995_11_gram156_run0 0 0 1 11 (95462027536774) true = box21995_11_gram156_right := by decide +kernel

private def box21995_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram156_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a64242b1a0b140b1b481a271a231a6b0b46084ba71baa3b8a1b84296a094a164a0b361b240b1a8918491a6b094b0a1b091b0b4a0b690b4909460a3b8a094a164a0b392839083a8b2a0b140b1a091a6b091b0b4a0b690b4909460a3b8a16498b3a2b382b3a0b39083a8b261b2b7627652b73240b1a6b0b4a0b690b460b310a3b8738598b3a0b38253a8b265b2a0b285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_11_gram157_run0 : Option (Grid 12) := box21995_11_gram157_run0Rows.map Grid.ofRows
private theorem box21995_11_gram157_run0_eq : (box21995_11_gram156_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a64242b1a0b140b1b481a271a231a6b0b46084ba71baa3b8a1b84296a094a164a0b361b240b1a8918491a6b094b0a1b091b0b4a0b690b4909460a3b8a094a164a0b392839083a8b2a0b140b1a091a6b091b0b4a0b690b4909460a3b8a16498b3a2b382b3a0b39083a8b261b2b7627652b73240b1a6b0b4a0b690b460b310a3b8738598b3a0b38253a8b265b2a0b285b140b1b351b251b051b460)) = box21995_11_gram157_run0 := by decide +kernel

private def box21995_11_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram157_run0.bind (run row21995Orientation.signs 32 0xa06460a2a072a64242b1a0b140b1b481a271a231a6b0b46084ba71baa3b8a1b84296a094a164a0b361b240b1a8918491a6b094b0a1b091b0b4a0b690b4909460a3b8a094a164a0b392839083a8b2a0b140b1a091a6b091b0b4a0b690b4909460))).map Grid.toRows)
private def box21995_11_gram157_run32 : Option (Grid 12) := box21995_11_gram157_run32Rows.map Grid.ofRows
private theorem box21995_11_gram157_run32_eq : (box21995_11_gram157_run0.bind (run row21995Orientation.signs 32 0xa06460a2a072a64242b1a0b140b1b481a271a231a6b0b46084ba71baa3b8a1b84296a094a164a0b361b240b1a8918491a6b094b0a1b091b0b4a0b690b4909460a3b8a094a164a0b392839083a8b2a0b140b1a091a6b091b0b4a0b690b4909460)) = box21995_11_gram157_run32 := by decide +kernel

private def box21995_11_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram157_run32.bind (run row21995Orientation.signs 16 0xa06460a2a072a64242b1a0b140b1b481a271a231a6b0b46084ba71baa3b8a1b8))).map Grid.toRows)
private def box21995_11_gram157_run64 : Option (Grid 12) := box21995_11_gram157_run64Rows.map Grid.ofRows
private theorem box21995_11_gram157_run64_eq : (box21995_11_gram157_run32.bind (run row21995Orientation.signs 16 0xa06460a2a072a64242b1a0b140b1b481a271a231a6b0b46084ba71baa3b8a1b8)) = box21995_11_gram157_run64 := by decide +kernel

private theorem box21995_11_gram157_run : box21995_11_gram156_left.bind (run row21995Orientation.signs 80 0xa06460a2a072a64242b1a0b140b1b481a271a231a6b0b46084ba71baa3b8a1b84296a094a164a0b361b240b1a8918491a6b094b0a1b091b0b4a0b690b4909460a3b8a094a164a0b392839083a8b2a0b140b1a091a6b091b0b4a0b690b4909460a3b8a16498b3a2b382b3a0b39083a8b261b2b7627652b73240b1a6b0b4a0b690b460b310a3b8738598b3a0b38253a8b265b2a0b285b140b1b351b251b051b460) = box21995_11_gram157_run64 :=
  run_from_eq row21995Orientation.signs 32 48 0xa06460a2a072a64242b1a0b140b1b481a271a231a6b0b46084ba71baa3b8a1b84296a094a164a0b361b240b1a8918491a6b094b0a1b091b0b4a0b690b4909460a3b8a094a164a0b392839083a8b2a0b140b1a091a6b091b0b4a0b690b4909460a3b8a16498b3a2b382b3a0b39083a8b261b2b7627652b73240b1a6b0b4a0b690b460b310a3b8738598b3a0b38253a8b265b2a0b285b140b1b351b251b051b460 box21995_11_gram157_run0_eq (run_from_eq row21995Orientation.signs 32 16 0xa06460a2a072a64242b1a0b140b1b481a271a231a6b0b46084ba71baa3b8a1b84296a094a164a0b361b240b1a8918491a6b094b0a1b091b0b4a0b690b4909460a3b8a094a164a0b392839083a8b2a0b140b1a091a6b091b0b4a0b690b4909460 box21995_11_gram157_run32_eq (box21995_11_gram157_run64_eq))

def box21995_11_gram157 : Tree 12 := .close 80 0xa06460a2a072a64242b1a0b140b1b481a271a231a6b0b46084ba71baa3b8a1b84296a094a164a0b361b240b1a8918491a6b094b0a1b091b0b4a0b690b4909460a3b8a094a164a0b392839083a8b2a0b140b1a091a6b091b0b4a0b690b4909460a3b8a16498b3a2b382b3a0b39083a8b261b2b7627652b73240b1a6b0b4a0b690b460b310a3b8738598b3a0b38253a8b265b2a0b285b140b1b351b251b051b460
private theorem box21995_11_gram157_checked : box21995_11_gram157.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram156_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram157_run (by decide +kernel)

private def box21995_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram156_right.bind (run row21995Orientation.signs 32 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71baa3b8a1b8a094a164a854a2b3a0b361b2a5b184b154b140b18491a6b091b0b4a0b690b460946084baa3b8a164a0b392839083a8b2a0b140b1a6b0a1b0b4a0b690b460a3b8a1b5a16498b3a5b382b3a0b39083a8b261b2b762b73240b1a6b0b690b460b310a3b8738598b382b3a0b38253a8b2a0b285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_11_gram158_run0 : Option (Grid 12) := box21995_11_gram158_run0Rows.map Grid.ofRows
private theorem box21995_11_gram158_run0_eq : (box21995_11_gram156_right.bind (run row21995Orientation.signs 32 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71baa3b8a1b8a094a164a854a2b3a0b361b2a5b184b154b140b18491a6b091b0b4a0b690b460946084baa3b8a164a0b392839083a8b2a0b140b1a6b0a1b0b4a0b690b460a3b8a1b5a16498b3a5b382b3a0b39083a8b261b2b762b73240b1a6b0b690b460b310a3b8738598b382b3a0b38253a8b2a0b285b140b1b351b251b051b460)) = box21995_11_gram158_run0 := by decide +kernel

private def box21995_11_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram158_run0.bind (run row21995Orientation.signs 32 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71baa3b8a1b8a094a164a854a2b3a0b361b2a5b184b154b140b18491a6b091b0b4a0b690b460946084baa3b8a164a0b392839083a8b2a0b140b1a6b0a1b0b4a0b690))).map Grid.toRows)
private def box21995_11_gram158_run32 : Option (Grid 12) := box21995_11_gram158_run32Rows.map Grid.ofRows
private theorem box21995_11_gram158_run32_eq : (box21995_11_gram158_run0.bind (run row21995Orientation.signs 32 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71baa3b8a1b8a094a164a854a2b3a0b361b2a5b184b154b140b18491a6b091b0b4a0b690b460946084baa3b8a164a0b392839083a8b2a0b140b1a6b0a1b0b4a0b690)) = box21995_11_gram158_run32 := by decide +kernel

private def box21995_11_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram158_run32.bind (run row21995Orientation.signs 32 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71ba))).map Grid.toRows)
private def box21995_11_gram158_run64 : Option (Grid 12) := box21995_11_gram158_run64Rows.map Grid.ofRows
private theorem box21995_11_gram158_run64_eq : (box21995_11_gram158_run32.bind (run row21995Orientation.signs 32 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71ba)) = box21995_11_gram158_run64 := by decide +kernel

private def box21995_11_gram158_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram158_run64.bind (run row21995Orientation.signs 1 0xa762))).map Grid.toRows)
private def box21995_11_gram158_run96 : Option (Grid 12) := box21995_11_gram158_run96Rows.map Grid.ofRows
private theorem box21995_11_gram158_run96_eq : (box21995_11_gram158_run64.bind (run row21995Orientation.signs 1 0xa762)) = box21995_11_gram158_run96 := by decide +kernel

private theorem box21995_11_gram158_run : box21995_11_gram156_right.bind (run row21995Orientation.signs 97 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71baa3b8a1b8a094a164a854a2b3a0b361b2a5b184b154b140b18491a6b091b0b4a0b690b460946084baa3b8a164a0b392839083a8b2a0b140b1a6b0a1b0b4a0b690b460a3b8a1b5a16498b3a5b382b3a0b39083a8b261b2b762b73240b1a6b0b690b460b310a3b8738598b382b3a0b38253a8b2a0b285b140b1b351b251b051b460) = box21995_11_gram158_run96 :=
  run_from_eq row21995Orientation.signs 32 65 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71baa3b8a1b8a094a164a854a2b3a0b361b2a5b184b154b140b18491a6b091b0b4a0b690b460946084baa3b8a164a0b392839083a8b2a0b140b1a6b0a1b0b4a0b690b460a3b8a1b5a16498b3a5b382b3a0b39083a8b261b2b762b73240b1a6b0b690b460b310a3b8738598b382b3a0b38253a8b2a0b285b140b1b351b251b051b460 box21995_11_gram158_run0_eq (run_from_eq row21995Orientation.signs 32 33 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71baa3b8a1b8a094a164a854a2b3a0b361b2a5b184b154b140b18491a6b091b0b4a0b690b460946084baa3b8a164a0b392839083a8b2a0b140b1a6b0a1b0b4a0b690 box21995_11_gram158_run32_eq (run_from_eq row21995Orientation.signs 32 1 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71ba box21995_11_gram158_run64_eq (box21995_11_gram158_run96_eq)))

def box21995_11_gram158 : Tree 12 := .close 97 0xa762a6427642a6b176b1a2b142b1b7a1a271b261b4a0219691a471a461a4a164a072a13274b1a2b140b1b7a1b481a271b721a321a6b0b4a0b460946084ba74ba71baa3b8a1b8a094a164a854a2b3a0b361b2a5b184b154b140b18491a6b091b0b4a0b690b460946084baa3b8a164a0b392839083a8b2a0b140b1a6b0a1b0b4a0b690b460a3b8a1b5a16498b3a5b382b3a0b39083a8b261b2b762b73240b1a6b0b690b460b310a3b8738598b382b3a0b38253a8b2a0b285b140b1b351b251b051b460
private theorem box21995_11_gram158_checked : box21995_11_gram158.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram156_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram158_run (by decide +kernel)

def box21995_11_gram156 : Tree 12 := .split 24 0x84937532435143b0946054b140b1b460b690908371203210a3b8738598b38053a8b27032b351b251b051325021505310 1 11 (95462027536774) box21995_11_gram157 box21995_11_gram158
private theorem box21995_11_gram156_checked : box21995_11_gram156.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram152_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram156_run box21995_11_gram156_left_eq box21995_11_gram156_right_eq box21995_11_gram157_checked box21995_11_gram158_checked

def box21995_11_gram152 : Tree 12 := .split 1 0x85b1 0 5 (192108485338787) box21995_11_gram153 box21995_11_gram156
private theorem box21995_11_gram152_checked : box21995_11_gram152.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram151_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram152_run box21995_11_gram152_left_eq box21995_11_gram152_right_eq box21995_11_gram153_checked box21995_11_gram156_checked

private def box21995_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram151_right.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_11_gram159_run0 : Option (Grid 12) := box21995_11_gram159_run0Rows.map Grid.ofRows
private theorem box21995_11_gram159_run0_eq : (box21995_11_gram151_right.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_11_gram159_run0 := by decide +kernel

private theorem box21995_11_gram159_run : box21995_11_gram151_right.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_11_gram159_run0 :=
  box21995_11_gram159_run0_eq

private def box21995_11_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram159_run0 0 0 0 5 (192108485338787) false).map Grid.toRows)
private def box21995_11_gram159_left : Option (Grid 12) := box21995_11_gram159_leftRows.map Grid.ofRows
private theorem box21995_11_gram159_left_eq : splitChild? row21995Orientation.signs box21995_11_gram159_run0 0 0 0 5 (192108485338787) false = box21995_11_gram159_left := by decide +kernel

private def box21995_11_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram159_run0 0 0 0 5 (192108485338787) true).map Grid.toRows)
private def box21995_11_gram159_right : Option (Grid 12) := box21995_11_gram159_rightRows.map Grid.ofRows
private theorem box21995_11_gram159_right_eq : splitChild? row21995Orientation.signs box21995_11_gram159_run0 0 0 0 5 (192108485338787) true = box21995_11_gram159_right := by decide +kernel

private def box21995_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram159_left.bind (run row21995Orientation.signs 13 0x705275327032b690712032107385908380537032325021505310))).map Grid.toRows)
private def box21995_11_gram160_run0 : Option (Grid 12) := box21995_11_gram160_run0Rows.map Grid.ofRows
private theorem box21995_11_gram160_run0_eq : (box21995_11_gram159_left.bind (run row21995Orientation.signs 13 0x705275327032b690712032107385908380537032325021505310)) = box21995_11_gram160_run0 := by decide +kernel

private theorem box21995_11_gram160_run : box21995_11_gram159_left.bind (run row21995Orientation.signs 13 0x705275327032b690712032107385908380537032325021505310) = box21995_11_gram160_run0 :=
  box21995_11_gram160_run0_eq

private def box21995_11_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram160_run0 0 0 1 11 (101059312107308) false).map Grid.toRows)
private def box21995_11_gram160_left : Option (Grid 12) := box21995_11_gram160_leftRows.map Grid.ofRows
private theorem box21995_11_gram160_left_eq : splitChild? row21995Orientation.signs box21995_11_gram160_run0 0 0 1 11 (101059312107308) false = box21995_11_gram160_left := by decide +kernel

private def box21995_11_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram160_run0 0 0 1 11 (101059312107308) true).map Grid.toRows)
private def box21995_11_gram160_right : Option (Grid 12) := box21995_11_gram160_rightRows.map Grid.ofRows
private theorem box21995_11_gram160_right_eq : splitChild? row21995Orientation.signs box21995_11_gram160_run0 0 0 1 11 (101059312107308) true = box21995_11_gram160_right := by decide +kernel

private def box21995_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram160_left.bind (run row21995Orientation.signs 32 0xb0838073b382735275b1b7a1827181ba71ba73b8a187a1648132a8b1a891b7818271b721a6b071baa087a164a89361b2b732a0b1a6b0a3b0a1b0b6907385a164a0b361b260b27532a0b1a091a6b091b0b690a3b8a1b57385a164a5b3a0b39083a8b261b2753285b1a6b0b6908130a3b8a087738598b382b380b39083a8b260b2b690b720b31098b382b3a0b260b285b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram161_run0 : Option (Grid 12) := box21995_11_gram161_run0Rows.map Grid.ofRows
private theorem box21995_11_gram161_run0_eq : (box21995_11_gram160_left.bind (run row21995Orientation.signs 32 0xb0838073b382735275b1b7a1827181ba71ba73b8a187a1648132a8b1a891b7818271b721a6b071baa087a164a89361b2b732a0b1a6b0a3b0a1b0b6907385a164a0b361b260b27532a0b1a091a6b091b0b690a3b8a1b57385a164a5b3a0b39083a8b261b2753285b1a6b0b6908130a3b8a087738598b382b380b39083a8b260b2b690b720b31098b382b3a0b260b285b1b351b251b051)) = box21995_11_gram161_run0 := by decide +kernel

private def box21995_11_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram161_run0.bind (run row21995Orientation.signs 32 0xb0838073b382735275b1b7a1827181ba71ba73b8a187a1648132a8b1a891b7818271b721a6b071baa087a164a89361b2b732a0b1a6b0a3b0a1b0b6907385a164a0b361b260b27532a0b1a091a6b091b0b690a3b8a1b5))).map Grid.toRows)
private def box21995_11_gram161_run32 : Option (Grid 12) := box21995_11_gram161_run32Rows.map Grid.ofRows
private theorem box21995_11_gram161_run32_eq : (box21995_11_gram161_run0.bind (run row21995Orientation.signs 32 0xb0838073b382735275b1b7a1827181ba71ba73b8a187a1648132a8b1a891b7818271b721a6b071baa087a164a89361b2b732a0b1a6b0a3b0a1b0b6907385a164a0b361b260b27532a0b1a091a6b091b0b690a3b8a1b5)) = box21995_11_gram161_run32 := by decide +kernel

private def box21995_11_gram161_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram161_run32.bind (run row21995Orientation.signs 11 0xb0838073b382735275b1b7a1827181ba71ba73b8a187))).map Grid.toRows)
private def box21995_11_gram161_run64 : Option (Grid 12) := box21995_11_gram161_run64Rows.map Grid.ofRows
private theorem box21995_11_gram161_run64_eq : (box21995_11_gram161_run32.bind (run row21995Orientation.signs 11 0xb0838073b382735275b1b7a1827181ba71ba73b8a187)) = box21995_11_gram161_run64 := by decide +kernel

private theorem box21995_11_gram161_run : box21995_11_gram160_left.bind (run row21995Orientation.signs 75 0xb0838073b382735275b1b7a1827181ba71ba73b8a187a1648132a8b1a891b7818271b721a6b071baa087a164a89361b2b732a0b1a6b0a3b0a1b0b6907385a164a0b361b260b27532a0b1a091a6b091b0b690a3b8a1b57385a164a5b3a0b39083a8b261b2753285b1a6b0b6908130a3b8a087738598b382b380b39083a8b260b2b690b720b31098b382b3a0b260b285b1b351b251b051) = box21995_11_gram161_run64 :=
  run_from_eq row21995Orientation.signs 32 43 0xb0838073b382735275b1b7a1827181ba71ba73b8a187a1648132a8b1a891b7818271b721a6b071baa087a164a89361b2b732a0b1a6b0a3b0a1b0b6907385a164a0b361b260b27532a0b1a091a6b091b0b690a3b8a1b57385a164a5b3a0b39083a8b261b2753285b1a6b0b6908130a3b8a087738598b382b380b39083a8b260b2b690b720b31098b382b3a0b260b285b1b351b251b051 box21995_11_gram161_run0_eq (run_from_eq row21995Orientation.signs 32 11 0xb0838073b382735275b1b7a1827181ba71ba73b8a187a1648132a8b1a891b7818271b721a6b071baa087a164a89361b2b732a0b1a6b0a3b0a1b0b6907385a164a0b361b260b27532a0b1a091a6b091b0b690a3b8a1b5 box21995_11_gram161_run32_eq (box21995_11_gram161_run64_eq))

def box21995_11_gram161 : Tree 12 := .close 75 0xb0838073b382735275b1b7a1827181ba71ba73b8a187a1648132a8b1a891b7818271b721a6b071baa087a164a89361b2b732a0b1a6b0a3b0a1b0b6907385a164a0b361b260b27532a0b1a091a6b091b0b690a3b8a1b57385a164a5b3a0b39083a8b261b2753285b1a6b0b6908130a3b8a087738598b382b380b39083a8b260b2b690b720b31098b382b3a0b260b285b1b351b251b051
private theorem box21995_11_gram161_checked : box21995_11_gram161.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram160_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram161_run (by decide +kernel)

private def box21995_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram160_right.bind (run row21995Orientation.signs 32 0xb17571a4a174a164b783b382753275b174b1b781b47182717321a6b0b4a0b46074ba71ba73b8a187a087a1648132a0b140b1a891b78182717051b721a6b0b4a0b46071baa087a16461b2b732a0b140b1a891a6b0a1b0b690b4607385a16461b260b27532a0b140b1a091a6b091b0b690b460a087a1b57385a164a5b39083a8b261b260b2753240b1a6b0b690b460a3b8a087738598b385b382b380b39083a8b260b2b690b720b31098b382b3a0b260b2b351b251b051))).map Grid.toRows)
private def box21995_11_gram162_run0 : Option (Grid 12) := box21995_11_gram162_run0Rows.map Grid.ofRows
private theorem box21995_11_gram162_run0_eq : (box21995_11_gram160_right.bind (run row21995Orientation.signs 32 0xb17571a4a174a164b783b382753275b174b1b781b47182717321a6b0b4a0b46074ba71ba73b8a187a087a1648132a0b140b1a891b78182717051b721a6b0b4a0b46071baa087a16461b2b732a0b140b1a891a6b0a1b0b690b4607385a16461b260b27532a0b140b1a091a6b091b0b690b460a087a1b57385a164a5b39083a8b261b260b2753240b1a6b0b690b460a3b8a087738598b385b382b380b39083a8b260b2b690b720b31098b382b3a0b260b2b351b251b051)) = box21995_11_gram162_run0 := by decide +kernel

private def box21995_11_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram162_run0.bind (run row21995Orientation.signs 32 0xb17571a4a174a164b783b382753275b174b1b781b47182717321a6b0b4a0b46074ba71ba73b8a187a087a1648132a0b140b1a891b78182717051b721a6b0b4a0b46071baa087a16461b2b732a0b140b1a891a6b0a1b0b690b4607385a16461b260b27532a0b140b1a091a6b091b0b690b460a087a1b5))).map Grid.toRows)
private def box21995_11_gram162_run32 : Option (Grid 12) := box21995_11_gram162_run32Rows.map Grid.ofRows
private theorem box21995_11_gram162_run32_eq : (box21995_11_gram162_run0.bind (run row21995Orientation.signs 32 0xb17571a4a174a164b783b382753275b174b1b781b47182717321a6b0b4a0b46074ba71ba73b8a187a087a1648132a0b140b1a891b78182717051b721a6b0b4a0b46071baa087a16461b2b732a0b140b1a891a6b0a1b0b690b4607385a16461b260b27532a0b140b1a091a6b091b0b690b460a087a1b5)) = box21995_11_gram162_run32 := by decide +kernel

private def box21995_11_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram162_run32.bind (run row21995Orientation.signs 27 0xb17571a4a174a164b783b382753275b174b1b781b47182717321a6b0b4a0b46074ba71ba73b8a187a087a1648132a0b140b1a891b781))).map Grid.toRows)
private def box21995_11_gram162_run64 : Option (Grid 12) := box21995_11_gram162_run64Rows.map Grid.ofRows
private theorem box21995_11_gram162_run64_eq : (box21995_11_gram162_run32.bind (run row21995Orientation.signs 27 0xb17571a4a174a164b783b382753275b174b1b781b47182717321a6b0b4a0b46074ba71ba73b8a187a087a1648132a0b140b1a891b781)) = box21995_11_gram162_run64 := by decide +kernel

private theorem box21995_11_gram162_run : box21995_11_gram160_right.bind (run row21995Orientation.signs 91 0xb17571a4a174a164b783b382753275b174b1b781b47182717321a6b0b4a0b46074ba71ba73b8a187a087a1648132a0b140b1a891b78182717051b721a6b0b4a0b46071baa087a16461b2b732a0b140b1a891a6b0a1b0b690b4607385a16461b260b27532a0b140b1a091a6b091b0b690b460a087a1b57385a164a5b39083a8b261b260b2753240b1a6b0b690b460a3b8a087738598b385b382b380b39083a8b260b2b690b720b31098b382b3a0b260b2b351b251b051) = box21995_11_gram162_run64 :=
  run_from_eq row21995Orientation.signs 32 59 0xb17571a4a174a164b783b382753275b174b1b781b47182717321a6b0b4a0b46074ba71ba73b8a187a087a1648132a0b140b1a891b78182717051b721a6b0b4a0b46071baa087a16461b2b732a0b140b1a891a6b0a1b0b690b4607385a16461b260b27532a0b140b1a091a6b091b0b690b460a087a1b57385a164a5b39083a8b261b260b2753240b1a6b0b690b460a3b8a087738598b385b382b380b39083a8b260b2b690b720b31098b382b3a0b260b2b351b251b051 box21995_11_gram162_run0_eq (run_from_eq row21995Orientation.signs 32 27 0xb17571a4a174a164b783b382753275b174b1b781b47182717321a6b0b4a0b46074ba71ba73b8a187a087a1648132a0b140b1a891b78182717051b721a6b0b4a0b46071baa087a16461b2b732a0b140b1a891a6b0a1b0b690b4607385a16461b260b27532a0b140b1a091a6b091b0b690b460a087a1b5 box21995_11_gram162_run32_eq (box21995_11_gram162_run64_eq))

def box21995_11_gram162 : Tree 12 := .close 91 0xb17571a4a174a164b783b382753275b174b1b781b47182717321a6b0b4a0b46074ba71ba73b8a187a087a1648132a0b140b1a891b78182717051b721a6b0b4a0b46071baa087a16461b2b732a0b140b1a891a6b0a1b0b690b4607385a16461b260b27532a0b140b1a091a6b091b0b690b460a087a1b57385a164a5b39083a8b261b260b2753240b1a6b0b690b460a3b8a087738598b385b382b380b39083a8b260b2b690b720b31098b382b3a0b260b2b351b251b051
private theorem box21995_11_gram162_checked : box21995_11_gram162.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram160_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram162_run (by decide +kernel)

def box21995_11_gram160 : Tree 12 := .split 13 0x705275327032b690712032107385908380537032325021505310 1 11 (101059312107308) box21995_11_gram161 box21995_11_gram162
private theorem box21995_11_gram160_checked : box21995_11_gram160.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram159_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram160_run box21995_11_gram160_left_eq box21995_11_gram160_right_eq box21995_11_gram161_checked box21995_11_gram162_checked

private def box21995_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram159_right.bind (run row21995Orientation.signs 17 0x70527532b460738575327032b690712032107385908380537032b051325021505310))).map Grid.toRows)
private def box21995_11_gram163_run0 : Option (Grid 12) := box21995_11_gram163_run0Rows.map Grid.ofRows
private theorem box21995_11_gram163_run0_eq : (box21995_11_gram159_right.bind (run row21995Orientation.signs 17 0x70527532b460738575327032b690712032107385908380537032b051325021505310)) = box21995_11_gram163_run0 := by decide +kernel

private theorem box21995_11_gram163_run : box21995_11_gram159_right.bind (run row21995Orientation.signs 17 0x70527532b460738575327032b690712032107385908380537032b051325021505310) = box21995_11_gram163_run0 :=
  box21995_11_gram163_run0_eq

private def box21995_11_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram163_run0 0 0 1 11 (101059312107308) false).map Grid.toRows)
private def box21995_11_gram163_left : Option (Grid 12) := box21995_11_gram163_leftRows.map Grid.ofRows
private theorem box21995_11_gram163_left_eq : splitChild? row21995Orientation.signs box21995_11_gram163_run0 0 0 1 11 (101059312107308) false = box21995_11_gram163_left := by decide +kernel

private def box21995_11_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram163_run0 0 0 1 11 (101059312107308) true).map Grid.toRows)
private def box21995_11_gram163_right : Option (Grid 12) := box21995_11_gram163_rightRows.map Grid.ofRows
private theorem box21995_11_gram163_right_eq : splitChild? row21995Orientation.signs box21995_11_gram163_run0 0 0 1 11 (101059312107308) true = box21995_11_gram163_right := by decide +kernel

private def box21995_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram163_left.bind (run row21995Orientation.signs 32 0x10b5b0a4a072a2b140b1a271b4a0b46071baa1b8a164a2b3a0b340b1a891b781b721a6b0a1b0b4a0b46071baa3b8a087a094a164a89340b1a6b0a3b0b4a0b4609460a0b361b2a0b140b1a091b4a0b690b460a3b8a164a0b39083a8b261b240b1a6b091b0b690b460a3b898b382b3a0b380b39083a8b260b2b73240b1b690b460b720b310a3b8738598b382b3a8b2a0b260b285b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram164_run0 : Option (Grid 12) := box21995_11_gram164_run0Rows.map Grid.ofRows
private theorem box21995_11_gram164_run0_eq : (box21995_11_gram163_left.bind (run row21995Orientation.signs 32 0x10b5b0a4a072a2b140b1a271b4a0b46071baa1b8a164a2b3a0b340b1a891b781b721a6b0a1b0b4a0b46071baa3b8a087a094a164a89340b1a6b0a3b0b4a0b4609460a0b361b2a0b140b1a091b4a0b690b460a3b8a164a0b39083a8b261b240b1a6b091b0b690b460a3b898b382b3a0b380b39083a8b260b2b73240b1b690b460b720b310a3b8738598b382b3a8b2a0b260b285b1b351b251b051)) = box21995_11_gram164_run0 := by decide +kernel

private def box21995_11_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram164_run0.bind (run row21995Orientation.signs 32 0x10b5b0a4a072a2b140b1a271b4a0b46071baa1b8a164a2b3a0b340b1a891b781b721a6b0a1b0b4a0b46071baa3b8a087a094a164a89340b1a6b0a3b0b4a0b4609460a0b361b2a0b140b1a091b4a0b690b460a3b8a164a0b39083))).map Grid.toRows)
private def box21995_11_gram164_run32 : Option (Grid 12) := box21995_11_gram164_run32Rows.map Grid.ofRows
private theorem box21995_11_gram164_run32_eq : (box21995_11_gram164_run0.bind (run row21995Orientation.signs 32 0x10b5b0a4a072a2b140b1a271b4a0b46071baa1b8a164a2b3a0b340b1a891b781b721a6b0a1b0b4a0b46071baa3b8a087a094a164a89340b1a6b0a3b0b4a0b4609460a0b361b2a0b140b1a091b4a0b690b460a3b8a164a0b39083)) = box21995_11_gram164_run32 := by decide +kernel

private def box21995_11_gram164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram164_run32.bind (run row21995Orientation.signs 13 0x10b5b0a4a072a2b140b1a271b4a0b46071baa1b8a164a2b3a0b3))).map Grid.toRows)
private def box21995_11_gram164_run64 : Option (Grid 12) := box21995_11_gram164_run64Rows.map Grid.ofRows
private theorem box21995_11_gram164_run64_eq : (box21995_11_gram164_run32.bind (run row21995Orientation.signs 13 0x10b5b0a4a072a2b140b1a271b4a0b46071baa1b8a164a2b3a0b3)) = box21995_11_gram164_run64 := by decide +kernel

private theorem box21995_11_gram164_run : box21995_11_gram163_left.bind (run row21995Orientation.signs 77 0x10b5b0a4a072a2b140b1a271b4a0b46071baa1b8a164a2b3a0b340b1a891b781b721a6b0a1b0b4a0b46071baa3b8a087a094a164a89340b1a6b0a3b0b4a0b4609460a0b361b2a0b140b1a091b4a0b690b460a3b8a164a0b39083a8b261b240b1a6b091b0b690b460a3b898b382b3a0b380b39083a8b260b2b73240b1b690b460b720b310a3b8738598b382b3a8b2a0b260b285b1b351b251b051) = box21995_11_gram164_run64 :=
  run_from_eq row21995Orientation.signs 32 45 0x10b5b0a4a072a2b140b1a271b4a0b46071baa1b8a164a2b3a0b340b1a891b781b721a6b0a1b0b4a0b46071baa3b8a087a094a164a89340b1a6b0a3b0b4a0b4609460a0b361b2a0b140b1a091b4a0b690b460a3b8a164a0b39083a8b261b240b1a6b091b0b690b460a3b898b382b3a0b380b39083a8b260b2b73240b1b690b460b720b310a3b8738598b382b3a8b2a0b260b285b1b351b251b051 box21995_11_gram164_run0_eq (run_from_eq row21995Orientation.signs 32 13 0x10b5b0a4a072a2b140b1a271b4a0b46071baa1b8a164a2b3a0b340b1a891b781b721a6b0a1b0b4a0b46071baa3b8a087a094a164a89340b1a6b0a3b0b4a0b4609460a0b361b2a0b140b1a091b4a0b690b460a3b8a164a0b39083 box21995_11_gram164_run32_eq (box21995_11_gram164_run64_eq))

def box21995_11_gram164 : Tree 12 := .close 77 0x10b5b0a4a072a2b140b1a271b4a0b46071baa1b8a164a2b3a0b340b1a891b781b721a6b0a1b0b4a0b46071baa3b8a087a094a164a89340b1a6b0a3b0b4a0b4609460a0b361b2a0b140b1a091b4a0b690b460a3b8a164a0b39083a8b261b240b1a6b091b0b690b460a3b898b382b3a0b380b39083a8b260b2b73240b1b690b460b720b310a3b8738598b382b3a8b2a0b260b285b1b351b251b051
private theorem box21995_11_gram164_checked : box21995_11_gram164.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram163_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram164_run (by decide +kernel)

private def box21995_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram163_right.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1b471a271b751b46074ba71baa287a187a16440b1a8917491b7819781b7219721a6b0b4a0b46071baa087a094a164a893b762765240b1a3b0b4a0a690b4609460a094a0b365b261b2a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b261b2b73240b1a6b0b690b460a3b8738598b385b382b3a0b380b39083a8b260b240b1b690b460b310a3b898b382b3a8b2a0b260b240b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram165_run0 : Option (Grid 12) := box21995_11_gram165_run0Rows.map Grid.ofRows
private theorem box21995_11_gram165_run0_eq : (box21995_11_gram163_right.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1b471a271b751b46074ba71baa287a187a16440b1a8917491b7819781b7219721a6b0b4a0b46071baa087a094a164a893b762765240b1a3b0b4a0a690b4609460a094a0b365b261b2a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b261b2b73240b1a6b0b690b460a3b8738598b385b382b3a0b380b39083a8b260b240b1b690b460b310a3b898b382b3a8b2a0b260b240b1b351b251b051)) = box21995_11_gram165_run0 := by decide +kernel

private def box21995_11_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram165_run0.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1b471a271b751b46074ba71baa287a187a16440b1a8917491b7819781b7219721a6b0b4a0b46071baa087a094a164a893b762765240b1a3b0b4a0a690b4609460a094a0b365b261b2a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b3))).map Grid.toRows)
private def box21995_11_gram165_run32 : Option (Grid 12) := box21995_11_gram165_run32Rows.map Grid.ofRows
private theorem box21995_11_gram165_run32_eq : (box21995_11_gram165_run0.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1b471a271b751b46074ba71baa287a187a16440b1a8917491b7819781b7219721a6b0b4a0b46071baa087a094a164a893b762765240b1a3b0b4a0a690b4609460a094a0b365b261b2a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b3)) = box21995_11_gram165_run32 := by decide +kernel

private def box21995_11_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram165_run32.bind (run row21995Orientation.signs 21 0xb0a4a072a2b140b1b471a271b751b46074ba71baa287a187a16440b1a8917491b7819781b7219721a6b0))).map Grid.toRows)
private def box21995_11_gram165_run64 : Option (Grid 12) := box21995_11_gram165_run64Rows.map Grid.ofRows
private theorem box21995_11_gram165_run64_eq : (box21995_11_gram165_run32.bind (run row21995Orientation.signs 21 0xb0a4a072a2b140b1b471a271b751b46074ba71baa287a187a16440b1a8917491b7819781b7219721a6b0)) = box21995_11_gram165_run64 := by decide +kernel

private theorem box21995_11_gram165_run : box21995_11_gram163_right.bind (run row21995Orientation.signs 85 0xb0a4a072a2b140b1b471a271b751b46074ba71baa287a187a16440b1a8917491b7819781b7219721a6b0b4a0b46071baa087a094a164a893b762765240b1a3b0b4a0a690b4609460a094a0b365b261b2a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b261b2b73240b1a6b0b690b460a3b8738598b385b382b3a0b380b39083a8b260b240b1b690b460b310a3b898b382b3a8b2a0b260b240b1b351b251b051) = box21995_11_gram165_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0xb0a4a072a2b140b1b471a271b751b46074ba71baa287a187a16440b1a8917491b7819781b7219721a6b0b4a0b46071baa087a094a164a893b762765240b1a3b0b4a0a690b4609460a094a0b365b261b2a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b261b2b73240b1a6b0b690b460a3b8738598b385b382b3a0b380b39083a8b260b240b1b690b460b310a3b898b382b3a8b2a0b260b240b1b351b251b051 box21995_11_gram165_run0_eq (run_from_eq row21995Orientation.signs 32 21 0xb0a4a072a2b140b1b471a271b751b46074ba71baa287a187a16440b1a8917491b7819781b7219721a6b0b4a0b46071baa087a094a164a893b762765240b1a3b0b4a0a690b4609460a094a0b365b261b2a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b3 box21995_11_gram165_run32_eq (box21995_11_gram165_run64_eq))

def box21995_11_gram165 : Tree 12 := .close 85 0xb0a4a072a2b140b1b471a271b751b46074ba71baa287a187a16440b1a8917491b7819781b7219721a6b0b4a0b46071baa087a094a164a893b762765240b1a3b0b4a0a690b4609460a094a0b365b261b2a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b261b2b73240b1a6b0b690b460a3b8738598b385b382b3a0b380b39083a8b260b240b1b690b460b310a3b898b382b3a8b2a0b260b240b1b351b251b051
private theorem box21995_11_gram165_checked : box21995_11_gram165.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram163_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram165_run (by decide +kernel)

def box21995_11_gram163 : Tree 12 := .split 17 0x70527532b460738575327032b690712032107385908380537032b051325021505310 1 11 (101059312107308) box21995_11_gram164 box21995_11_gram165
private theorem box21995_11_gram163_checked : box21995_11_gram163.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram159_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram163_run box21995_11_gram163_left_eq box21995_11_gram163_right_eq box21995_11_gram164_checked box21995_11_gram165_checked

def box21995_11_gram159 : Tree 12 := .split 3 0x98b3b310b051 0 5 (192108485338787) box21995_11_gram160 box21995_11_gram163
private theorem box21995_11_gram159_checked : box21995_11_gram159.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram151_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram159_run box21995_11_gram159_left_eq box21995_11_gram159_right_eq box21995_11_gram160_checked box21995_11_gram163_checked

def box21995_11_gram151 : Tree 12 := .split 0 0x0 1 11 (98260669822041) box21995_11_gram152 box21995_11_gram159
theorem box21995_11_gram151_checked : box21995_11_gram151.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram150_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram151_run box21995_11_gram151_left_eq box21995_11_gram151_right_eq box21995_11_gram152_checked box21995_11_gram159_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
