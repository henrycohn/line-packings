module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

/-! # Gram checks for row 23072 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23072_13_gram46_run : box23072_13_gram45_left.bind (run row23072Orientation.signs 0 0x0) = box23072_13_gram45_left :=
  run_from_zero row23072Orientation.signs 0 box23072_13_gram45_left

private def box23072_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram45_left 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23072_13_gram46_left : Option (Grid 12) := box23072_13_gram46_leftRows.map Grid.ofRows
private theorem box23072_13_gram46_left_eq : splitChild? row23072Orientation.signs box23072_13_gram45_left 0 0 0 5 (198219201960087) false = box23072_13_gram46_left := by decide +kernel

private def box23072_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram45_left 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23072_13_gram46_right : Option (Grid 12) := box23072_13_gram46_rightRows.map Grid.ofRows
private theorem box23072_13_gram46_right_eq : splitChild? row23072Orientation.signs box23072_13_gram45_left 0 0 0 5 (198219201960087) true = box23072_13_gram46_right := by decide +kernel

private def box23072_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram46_left.bind (run row23072Orientation.signs 12 0xb490b960b460a0646052712065b27032b251b05132502150))).map Grid.toRows)
private def box23072_13_gram47_run0 : Option (Grid 12) := box23072_13_gram47_run0Rows.map Grid.ofRows
private theorem box23072_13_gram47_run0_eq : (box23072_13_gram46_left.bind (run row23072Orientation.signs 12 0xb490b960b460a0646052712065b27032b251b05132502150)) = box23072_13_gram47_run0 := by decide +kernel

private theorem box23072_13_gram47_run : box23072_13_gram46_left.bind (run row23072Orientation.signs 12 0xb490b960b460a0646052712065b27032b251b05132502150) = box23072_13_gram47_run0 :=
  box23072_13_gram47_run0_eq

private def box23072_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram47_run0 0 0 1 11 (98798703990782) false).map Grid.toRows)
private def box23072_13_gram47_left : Option (Grid 12) := box23072_13_gram47_leftRows.map Grid.ofRows
private theorem box23072_13_gram47_left_eq : splitChild? row23072Orientation.signs box23072_13_gram47_run0 0 0 1 11 (98798703990782) false = box23072_13_gram47_left := by decide +kernel

private def box23072_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram47_run0 0 0 1 11 (98798703990782) true).map Grid.toRows)
private def box23072_13_gram47_right : Option (Grid 12) := box23072_13_gram47_rightRows.map Grid.ofRows
private theorem box23072_13_gram47_right_eq : splitChild? row23072Orientation.signs box23072_13_gram47_run0 0 0 1 11 (98798703990782) true = box23072_13_gram47_right := by decide +kernel

private def box23072_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram47_left.bind (run row23072Orientation.signs 32 0xa87585b475a4a8b1a5b184b174b154b1b7a1b781b481b49084ba74ba81ba71baa1b8a587a1b481b4a8b185b184b140b1b781b481b49084ba81bab7a8a1b4a8b184b140b1b4a1b490a1b440b1b4a18461b490a1b440b1b4a1b490649084baa1b440b1b4a1b490a1b440b1b4a1b490a1b8a8b1a8614051a16486b154b161b0b4906490b960b46061b540b1b051))).map Grid.toRows)
private def box23072_13_gram48_run0 : Option (Grid 12) := box23072_13_gram48_run0Rows.map Grid.ofRows
private theorem box23072_13_gram48_run0_eq : (box23072_13_gram47_left.bind (run row23072Orientation.signs 32 0xa87585b475a4a8b1a5b184b174b154b1b7a1b781b481b49084ba74ba81ba71baa1b8a587a1b481b4a8b185b184b140b1b781b481b49084ba81bab7a8a1b4a8b184b140b1b4a1b490a1b440b1b4a18461b490a1b440b1b4a1b490649084baa1b440b1b4a1b490a1b440b1b4a1b490a1b8a8b1a8614051a16486b154b161b0b4906490b960b46061b540b1b051)) = box23072_13_gram48_run0 := by decide +kernel

private def box23072_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram48_run0.bind (run row23072Orientation.signs 32 0xa87585b475a4a8b1a5b184b174b154b1b7a1b781b481b49084ba74ba81ba71baa1b8a587a1b481b4a8b185b184b140b1b781b481b49084ba81bab7a8a1b4a8b184b140b1b4a1b490a1b440b1))).map Grid.toRows)
private def box23072_13_gram48_run32 : Option (Grid 12) := box23072_13_gram48_run32Rows.map Grid.ofRows
private theorem box23072_13_gram48_run32_eq : (box23072_13_gram48_run0.bind (run row23072Orientation.signs 32 0xa87585b475a4a8b1a5b184b174b154b1b7a1b781b481b49084ba74ba81ba71baa1b8a587a1b481b4a8b185b184b140b1b781b481b49084ba81bab7a8a1b4a8b184b140b1b4a1b490a1b440b1)) = box23072_13_gram48_run32 := by decide +kernel

private def box23072_13_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram48_run32.bind (run row23072Orientation.signs 6 0xa87585b475a4a8b1a5b184b1))).map Grid.toRows)
private def box23072_13_gram48_run64 : Option (Grid 12) := box23072_13_gram48_run64Rows.map Grid.ofRows
private theorem box23072_13_gram48_run64_eq : (box23072_13_gram48_run32.bind (run row23072Orientation.signs 6 0xa87585b475a4a8b1a5b184b1)) = box23072_13_gram48_run64 := by decide +kernel

private theorem box23072_13_gram48_run : box23072_13_gram47_left.bind (run row23072Orientation.signs 70 0xa87585b475a4a8b1a5b184b174b154b1b7a1b781b481b49084ba74ba81ba71baa1b8a587a1b481b4a8b185b184b140b1b781b481b49084ba81bab7a8a1b4a8b184b140b1b4a1b490a1b440b1b4a18461b490a1b440b1b4a1b490649084baa1b440b1b4a1b490a1b440b1b4a1b490a1b8a8b1a8614051a16486b154b161b0b4906490b960b46061b540b1b051) = box23072_13_gram48_run64 :=
  run_from_eq row23072Orientation.signs 32 38 0xa87585b475a4a8b1a5b184b174b154b1b7a1b781b481b49084ba74ba81ba71baa1b8a587a1b481b4a8b185b184b140b1b781b481b49084ba81bab7a8a1b4a8b184b140b1b4a1b490a1b440b1b4a18461b490a1b440b1b4a1b490649084baa1b440b1b4a1b490a1b440b1b4a1b490a1b8a8b1a8614051a16486b154b161b0b4906490b960b46061b540b1b051 box23072_13_gram48_run0_eq (run_from_eq row23072Orientation.signs 32 6 0xa87585b475a4a8b1a5b184b174b154b1b7a1b781b481b49084ba74ba81ba71baa1b8a587a1b481b4a8b185b184b140b1b781b481b49084ba81bab7a8a1b4a8b184b140b1b4a1b490a1b440b1 box23072_13_gram48_run32_eq (box23072_13_gram48_run64_eq))

def box23072_13_gram48 : Tree 12 := .close 70 0xa87585b475a4a8b1a5b184b174b154b1b7a1b781b481b49084ba74ba81ba71baa1b8a587a1b481b4a8b185b184b140b1b781b481b49084ba81bab7a8a1b4a8b184b140b1b4a1b490a1b440b1b4a18461b490a1b440b1b4a1b490649084baa1b440b1b4a1b490a1b440b1b4a1b490a1b8a8b1a8614051a16486b154b161b0b4906490b960b46061b540b1b051
private theorem box23072_13_gram48_checked : box23072_13_gram48.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram48_run (by decide +kernel)

private def box23072_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram47_right.bind (run row23072Orientation.signs 6 0xa16486b161b0649061b5b051))).map Grid.toRows)
private def box23072_13_gram49_run0 : Option (Grid 12) := box23072_13_gram49_run0Rows.map Grid.ofRows
private theorem box23072_13_gram49_run0_eq : (box23072_13_gram47_right.bind (run row23072Orientation.signs 6 0xa16486b161b0649061b5b051)) = box23072_13_gram49_run0 := by decide +kernel

private theorem box23072_13_gram49_run : box23072_13_gram47_right.bind (run row23072Orientation.signs 6 0xa16486b161b0649061b5b051) = box23072_13_gram49_run0 :=
  box23072_13_gram49_run0_eq

private def box23072_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram49_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box23072_13_gram49_left : Option (Grid 12) := box23072_13_gram49_leftRows.map Grid.ofRows
private theorem box23072_13_gram49_left_eq : splitChild? row23072Orientation.signs box23072_13_gram49_run0 0 0 0 5 (192848810022344) false = box23072_13_gram49_left := by decide +kernel

private def box23072_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram49_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box23072_13_gram49_right : Option (Grid 12) := box23072_13_gram49_rightRows.map Grid.ofRows
private theorem box23072_13_gram49_right_eq : splitChild? row23072Orientation.signs box23072_13_gram49_run0 0 0 0 5 (192848810022344) true = box23072_13_gram49_right := by decide +kernel

private def box23072_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram49_left.bind (run row23072Orientation.signs 32 0xb0a4a072a2b140b1b4a1a271a261b49071baa187b7a471a4a16474614051b7217621a6b061b0b4a0649074ba71baa1b8a087a164705260527532a13254b1a2b140b1b781a861a6b0a3b0a1b061b0b4906490b960b460b72071203210a3b8a087738580b3805365b2605275327032a0b1a861b351b251b051325021505310))).map Grid.toRows)
private def box23072_13_gram50_run0 : Option (Grid 12) := box23072_13_gram50_run0Rows.map Grid.ofRows
private theorem box23072_13_gram50_run0_eq : (box23072_13_gram49_left.bind (run row23072Orientation.signs 32 0xb0a4a072a2b140b1b4a1a271a261b49071baa187b7a471a4a16474614051b7217621a6b061b0b4a0649074ba71baa1b8a087a164705260527532a13254b1a2b140b1b781a861a6b0a3b0a1b061b0b4906490b960b460b72071203210a3b8a087738580b3805365b2605275327032a0b1a861b351b251b051325021505310)) = box23072_13_gram50_run0 := by decide +kernel

private def box23072_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram50_run0.bind (run row23072Orientation.signs 31 0xb0a4a072a2b140b1b4a1a271a261b49071baa187b7a471a4a16474614051b7217621a6b061b0b4a0649074ba71baa1b8a087a164705260527532a13254b1))).map Grid.toRows)
private def box23072_13_gram50_run32 : Option (Grid 12) := box23072_13_gram50_run32Rows.map Grid.ofRows
private theorem box23072_13_gram50_run32_eq : (box23072_13_gram50_run0.bind (run row23072Orientation.signs 31 0xb0a4a072a2b140b1b4a1a271a261b49071baa187b7a471a4a16474614051b7217621a6b061b0b4a0649074ba71baa1b8a087a164705260527532a13254b1)) = box23072_13_gram50_run32 := by decide +kernel

private theorem box23072_13_gram50_run : box23072_13_gram49_left.bind (run row23072Orientation.signs 63 0xb0a4a072a2b140b1b4a1a271a261b49071baa187b7a471a4a16474614051b7217621a6b061b0b4a0649074ba71baa1b8a087a164705260527532a13254b1a2b140b1b781a861a6b0a3b0a1b061b0b4906490b960b460b72071203210a3b8a087738580b3805365b2605275327032a0b1a861b351b251b051325021505310) = box23072_13_gram50_run32 :=
  run_from_eq row23072Orientation.signs 32 31 0xb0a4a072a2b140b1b4a1a271a261b49071baa187b7a471a4a16474614051b7217621a6b061b0b4a0649074ba71baa1b8a087a164705260527532a13254b1a2b140b1b781a861a6b0a3b0a1b061b0b4906490b960b460b72071203210a3b8a087738580b3805365b2605275327032a0b1a861b351b251b051325021505310 box23072_13_gram50_run0_eq (box23072_13_gram50_run32_eq)

def box23072_13_gram50 : Tree 12 := .close 63 0xb0a4a072a2b140b1b4a1a271a261b49071baa187b7a471a4a16474614051b7217621a6b061b0b4a0649074ba71baa1b8a087a164705260527532a13254b1a2b140b1b781a861a6b0a3b0a1b061b0b4906490b960b460b72071203210a3b8a087738580b3805365b2605275327032a0b1a861b351b251b051325021505310
private theorem box23072_13_gram50_checked : box23072_13_gram50.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram50_run (by decide +kernel)

private def box23072_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram49_right.bind (run row23072Orientation.signs 32 0x21a771b5a1b4b7a4b1a4a253a132a5b174b1b7a1b4a1a271a341b721b49074ba43ba71baa187a1b4b7a471a4a164a354a253a5b140b1b4a174614351b7217621a6b0b4906490b96074baa18771a4a164a0b140b174617621a6b061b0b4a0b490649074ba71baa3b8a1b8a164a2b3a0b36052a13265b154b1a2b140b1b781a861a3b061b0b4906490b960b460b7207120b3103210a3b87032a0b140b1a861b351b251b051b490b460325021505310))).map Grid.toRows)
private def box23072_13_gram51_run0 : Option (Grid 12) := box23072_13_gram51_run0Rows.map Grid.ofRows
private theorem box23072_13_gram51_run0_eq : (box23072_13_gram49_right.bind (run row23072Orientation.signs 32 0x21a771b5a1b4b7a4b1a4a253a132a5b174b1b7a1b4a1a271a341b721b49074ba43ba71baa187a1b4b7a471a4a164a354a253a5b140b1b4a174614351b7217621a6b0b4906490b96074baa18771a4a164a0b140b174617621a6b061b0b4a0b490649074ba71baa3b8a1b8a164a2b3a0b36052a13265b154b1a2b140b1b781a861a3b061b0b4906490b960b460b7207120b3103210a3b87032a0b140b1a861b351b251b051b490b460325021505310)) = box23072_13_gram51_run0 := by decide +kernel

private def box23072_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram51_run0.bind (run row23072Orientation.signs 32 0x21a771b5a1b4b7a4b1a4a253a132a5b174b1b7a1b4a1a271a341b721b49074ba43ba71baa187a1b4b7a471a4a164a354a253a5b140b1b4a174614351b7217621a6b0b4906490b96074baa18771a4a164a0b140b174617621a6b061b0b4a0b490649074ba71baa3b8a1b8a164a2b3))).map Grid.toRows)
private def box23072_13_gram51_run32 : Option (Grid 12) := box23072_13_gram51_run32Rows.map Grid.ofRows
private theorem box23072_13_gram51_run32_eq : (box23072_13_gram51_run0.bind (run row23072Orientation.signs 32 0x21a771b5a1b4b7a4b1a4a253a132a5b174b1b7a1b4a1a271a341b721b49074ba43ba71baa187a1b4b7a471a4a164a354a253a5b140b1b4a174614351b7217621a6b0b4906490b96074baa18771a4a164a0b140b174617621a6b061b0b4a0b490649074ba71baa3b8a1b8a164a2b3)) = box23072_13_gram51_run32 := by decide +kernel

private def box23072_13_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram51_run32.bind (run row23072Orientation.signs 23 0x21a771b5a1b4b7a4b1a4a253a132a5b174b1b7a1b4a1a271a341b721b49074ba43ba71baa187a1b4b7a471a4a164))).map Grid.toRows)
private def box23072_13_gram51_run64 : Option (Grid 12) := box23072_13_gram51_run64Rows.map Grid.ofRows
private theorem box23072_13_gram51_run64_eq : (box23072_13_gram51_run32.bind (run row23072Orientation.signs 23 0x21a771b5a1b4b7a4b1a4a253a132a5b174b1b7a1b4a1a271a341b721b49074ba43ba71baa187a1b4b7a471a4a164)) = box23072_13_gram51_run64 := by decide +kernel

private theorem box23072_13_gram51_run : box23072_13_gram49_right.bind (run row23072Orientation.signs 87 0x21a771b5a1b4b7a4b1a4a253a132a5b174b1b7a1b4a1a271a341b721b49074ba43ba71baa187a1b4b7a471a4a164a354a253a5b140b1b4a174614351b7217621a6b0b4906490b96074baa18771a4a164a0b140b174617621a6b061b0b4a0b490649074ba71baa3b8a1b8a164a2b3a0b36052a13265b154b1a2b140b1b781a861a3b061b0b4906490b960b460b7207120b3103210a3b87032a0b140b1a861b351b251b051b490b460325021505310) = box23072_13_gram51_run64 :=
  run_from_eq row23072Orientation.signs 32 55 0x21a771b5a1b4b7a4b1a4a253a132a5b174b1b7a1b4a1a271a341b721b49074ba43ba71baa187a1b4b7a471a4a164a354a253a5b140b1b4a174614351b7217621a6b0b4906490b96074baa18771a4a164a0b140b174617621a6b061b0b4a0b490649074ba71baa3b8a1b8a164a2b3a0b36052a13265b154b1a2b140b1b781a861a3b061b0b4906490b960b460b7207120b3103210a3b87032a0b140b1a861b351b251b051b490b460325021505310 box23072_13_gram51_run0_eq (run_from_eq row23072Orientation.signs 32 23 0x21a771b5a1b4b7a4b1a4a253a132a5b174b1b7a1b4a1a271a341b721b49074ba43ba71baa187a1b4b7a471a4a164a354a253a5b140b1b4a174614351b7217621a6b0b4906490b96074baa18771a4a164a0b140b174617621a6b061b0b4a0b490649074ba71baa3b8a1b8a164a2b3 box23072_13_gram51_run32_eq (box23072_13_gram51_run64_eq))

def box23072_13_gram51 : Tree 12 := .close 87 0x21a771b5a1b4b7a4b1a4a253a132a5b174b1b7a1b4a1a271a341b721b49074ba43ba71baa187a1b4b7a471a4a164a354a253a5b140b1b4a174614351b7217621a6b0b4906490b96074baa18771a4a164a0b140b174617621a6b061b0b4a0b490649074ba71baa3b8a1b8a164a2b3a0b36052a13265b154b1a2b140b1b781a861a3b061b0b4906490b960b460b7207120b3103210a3b87032a0b140b1a861b351b251b051b490b460325021505310
private theorem box23072_13_gram51_checked : box23072_13_gram51.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram51_run (by decide +kernel)

def box23072_13_gram49 : Tree 12 := .split 6 0xa16486b161b0649061b5b051 0 5 (192848810022344) box23072_13_gram50 box23072_13_gram51
private theorem box23072_13_gram49_checked : box23072_13_gram49.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram49_run box23072_13_gram49_left_eq box23072_13_gram49_right_eq box23072_13_gram50_checked box23072_13_gram51_checked

def box23072_13_gram47 : Tree 12 := .split 12 0xb490b960b460a0646052712065b27032b251b05132502150 1 11 (98798703990782) box23072_13_gram48 box23072_13_gram49
private theorem box23072_13_gram47_checked : box23072_13_gram47.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram47_run box23072_13_gram47_left_eq box23072_13_gram47_right_eq box23072_13_gram48_checked box23072_13_gram49_checked

private def box23072_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram46_right.bind (run row23072Orientation.signs 16 0x84934390a194a06498b39853953143b091b0b490b96061b5b351b05195305310))).map Grid.toRows)
private def box23072_13_gram52_run0 : Option (Grid 12) := box23072_13_gram52_run0Rows.map Grid.ofRows
private theorem box23072_13_gram52_run0_eq : (box23072_13_gram46_right.bind (run row23072Orientation.signs 16 0x84934390a194a06498b39853953143b091b0b490b96061b5b351b05195305310)) = box23072_13_gram52_run0 := by decide +kernel

private theorem box23072_13_gram52_run : box23072_13_gram46_right.bind (run row23072Orientation.signs 16 0x84934390a194a06498b39853953143b091b0b490b96061b5b351b05195305310) = box23072_13_gram52_run0 :=
  box23072_13_gram52_run0_eq

private def box23072_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram52_run0 0 0 1 11 (98798703990782) false).map Grid.toRows)
private def box23072_13_gram52_left : Option (Grid 12) := box23072_13_gram52_leftRows.map Grid.ofRows
private theorem box23072_13_gram52_left_eq : splitChild? row23072Orientation.signs box23072_13_gram52_run0 0 0 1 11 (98798703990782) false = box23072_13_gram52_left := by decide +kernel

private def box23072_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram52_run0 0 0 1 11 (98798703990782) true).map Grid.toRows)
private def box23072_13_gram52_right : Option (Grid 12) := box23072_13_gram52_rightRows.map Grid.ofRows
private theorem box23072_13_gram52_right_eq : splitChild? row23072Orientation.signs box23072_13_gram52_run0 0 0 1 11 (98798703990782) true = box23072_13_gram52_right := by decide +kernel

private def box23072_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram52_left.bind (run row23072Orientation.signs 31 0xa16440b1b4a0b490649040b1b4a040b1b4a0b49040b1b4a0b49040b1a3b0b4a0a0b3a3b865b140b1a86165b061b0b960b460a16486b185b1b351b05161b0))).map Grid.toRows)
private def box23072_13_gram53_run0 : Option (Grid 12) := box23072_13_gram53_run0Rows.map Grid.ofRows
private theorem box23072_13_gram53_run0_eq : (box23072_13_gram52_left.bind (run row23072Orientation.signs 31 0xa16440b1b4a0b490649040b1b4a040b1b4a0b49040b1b4a0b49040b1a3b0b4a0a0b3a3b865b140b1a86165b061b0b960b460a16486b185b1b351b05161b0)) = box23072_13_gram53_run0 := by decide +kernel

private theorem box23072_13_gram53_run : box23072_13_gram52_left.bind (run row23072Orientation.signs 31 0xa16440b1b4a0b490649040b1b4a040b1b4a0b49040b1b4a0b49040b1a3b0b4a0a0b3a3b865b140b1a86165b061b0b960b460a16486b185b1b351b05161b0) = box23072_13_gram53_run0 :=
  box23072_13_gram53_run0_eq

private def box23072_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram53_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box23072_13_gram53_left : Option (Grid 12) := box23072_13_gram53_leftRows.map Grid.ofRows
private theorem box23072_13_gram53_left_eq : splitChild? row23072Orientation.signs box23072_13_gram53_run0 0 0 0 5 (203589593897830) false = box23072_13_gram53_left := by decide +kernel

private def box23072_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram53_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box23072_13_gram53_right : Option (Grid 12) := box23072_13_gram53_rightRows.map Grid.ofRows
private theorem box23072_13_gram53_right_eq : splitChild? row23072Orientation.signs box23072_13_gram53_run0 0 0 0 5 (203589593897830) true = box23072_13_gram53_right := by decide +kernel

private def box23072_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram53_left.bind (run row23072Orientation.signs 32 0x84a5a875a5b485b454a3a5437532a5b184b154b1b4814351a341b49084baa1b873854385a1b4815385b184b154b140b14351b4a0b4908490b9609840321084baa3b898b3a0b380b38153805360527532a13254b1a2b140b1a861b351b251b051b4a0b490325021505310))).map Grid.toRows)
private def box23072_13_gram54_run0 : Option (Grid 12) := box23072_13_gram54_run0Rows.map Grid.ofRows
private theorem box23072_13_gram54_run0_eq : (box23072_13_gram53_left.bind (run row23072Orientation.signs 32 0x84a5a875a5b485b454a3a5437532a5b184b154b1b4814351a341b49084baa1b873854385a1b4815385b184b154b140b14351b4a0b4908490b9609840321084baa3b898b3a0b380b38153805360527532a13254b1a2b140b1a861b351b251b051b4a0b490325021505310)) = box23072_13_gram54_run0 := by decide +kernel

private def box23072_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram54_run0.bind (run row23072Orientation.signs 21 0x84a5a875a5b485b454a3a5437532a5b184b154b1b4814351a341b49084baa1b873854385a1b4815385b1))).map Grid.toRows)
private def box23072_13_gram54_run32 : Option (Grid 12) := box23072_13_gram54_run32Rows.map Grid.ofRows
private theorem box23072_13_gram54_run32_eq : (box23072_13_gram54_run0.bind (run row23072Orientation.signs 21 0x84a5a875a5b485b454a3a5437532a5b184b154b1b4814351a341b49084baa1b873854385a1b4815385b1)) = box23072_13_gram54_run32 := by decide +kernel

private theorem box23072_13_gram54_run : box23072_13_gram53_left.bind (run row23072Orientation.signs 53 0x84a5a875a5b485b454a3a5437532a5b184b154b1b4814351a341b49084baa1b873854385a1b4815385b184b154b140b14351b4a0b4908490b9609840321084baa3b898b3a0b380b38153805360527532a13254b1a2b140b1a861b351b251b051b4a0b490325021505310) = box23072_13_gram54_run32 :=
  run_from_eq row23072Orientation.signs 32 21 0x84a5a875a5b485b454a3a5437532a5b184b154b1b4814351a341b49084baa1b873854385a1b4815385b184b154b140b14351b4a0b4908490b9609840321084baa3b898b3a0b380b38153805360527532a13254b1a2b140b1a861b351b251b051b4a0b490325021505310 box23072_13_gram54_run0_eq (box23072_13_gram54_run32_eq)

def box23072_13_gram54 : Tree 12 := .close 53 0x84a5a875a5b485b454a3a5437532a5b184b154b1b4814351a341b49084baa1b873854385a1b4815385b184b154b140b14351b4a0b4908490b9609840321084baa3b898b3a0b380b38153805360527532a13254b1a2b140b1a861b351b251b051b4a0b490325021505310
private theorem box23072_13_gram54_checked : box23072_13_gram54.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram54_run (by decide +kernel)

private def box23072_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram53_right.bind (run row23072Orientation.signs 32 0xa872a8b1a271a231823181ba71baa1b8b7a8a1b4a25382538153a8b185b1b781b481b4a0a890b4908490b960a9409840712084baa3b898b3a5b3a0b3815380537032a0b140b1a861b351b051b4a0325021505310))).map Grid.toRows)
private def box23072_13_gram55_run0 : Option (Grid 12) := box23072_13_gram55_run0Rows.map Grid.ofRows
private theorem box23072_13_gram55_run0_eq : (box23072_13_gram53_right.bind (run row23072Orientation.signs 32 0xa872a8b1a271a231823181ba71baa1b8b7a8a1b4a25382538153a8b185b1b781b481b4a0a890b4908490b960a9409840712084baa3b898b3a5b3a0b3815380537032a0b140b1a861b351b051b4a0325021505310)) = box23072_13_gram55_run0 := by decide +kernel

private def box23072_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram55_run0.bind (run row23072Orientation.signs 10 0xa872a8b1a271a231823181ba71baa1b8b7a8a1b4))).map Grid.toRows)
private def box23072_13_gram55_run32 : Option (Grid 12) := box23072_13_gram55_run32Rows.map Grid.ofRows
private theorem box23072_13_gram55_run32_eq : (box23072_13_gram55_run0.bind (run row23072Orientation.signs 10 0xa872a8b1a271a231823181ba71baa1b8b7a8a1b4)) = box23072_13_gram55_run32 := by decide +kernel

private theorem box23072_13_gram55_run : box23072_13_gram53_right.bind (run row23072Orientation.signs 42 0xa872a8b1a271a231823181ba71baa1b8b7a8a1b4a25382538153a8b185b1b781b481b4a0a890b4908490b960a9409840712084baa3b898b3a5b3a0b3815380537032a0b140b1a861b351b051b4a0325021505310) = box23072_13_gram55_run32 :=
  run_from_eq row23072Orientation.signs 32 10 0xa872a8b1a271a231823181ba71baa1b8b7a8a1b4a25382538153a8b185b1b781b481b4a0a890b4908490b960a9409840712084baa3b898b3a5b3a0b3815380537032a0b140b1a861b351b051b4a0325021505310 box23072_13_gram55_run0_eq (box23072_13_gram55_run32_eq)

def box23072_13_gram55 : Tree 12 := .close 42 0xa872a8b1a271a231823181ba71baa1b8b7a8a1b4a25382538153a8b185b1b781b481b4a0a890b4908490b960a9409840712084baa3b898b3a5b3a0b3815380537032a0b140b1a861b351b051b4a0325021505310
private theorem box23072_13_gram55_checked : box23072_13_gram55.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram55_run (by decide +kernel)

def box23072_13_gram53 : Tree 12 := .split 31 0xa16440b1b4a0b490649040b1b4a040b1b4a0b49040b1b4a0b49040b1a3b0b4a0a0b3a3b865b140b1a86165b061b0b960b460a16486b185b1b351b05161b0 0 5 (203589593897830) box23072_13_gram54 box23072_13_gram55
private theorem box23072_13_gram53_checked : box23072_13_gram53.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram53_run box23072_13_gram53_left_eq box23072_13_gram53_right_eq box23072_13_gram54_checked box23072_13_gram55_checked

private def box23072_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram52_right.bind (run row23072Orientation.signs 16 0xb460a3b8a164a861b4906490a16486b154b140b161b0b4606510b351b05161b0))).map Grid.toRows)
private def box23072_13_gram56_run0 : Option (Grid 12) := box23072_13_gram56_run0Rows.map Grid.ofRows
private theorem box23072_13_gram56_run0_eq : (box23072_13_gram52_right.bind (run row23072Orientation.signs 16 0xb460a3b8a164a861b4906490a16486b154b140b161b0b4606510b351b05161b0)) = box23072_13_gram56_run0 := by decide +kernel

private theorem box23072_13_gram56_run : box23072_13_gram52_right.bind (run row23072Orientation.signs 16 0xb460a3b8a164a861b4906490a16486b154b140b161b0b4606510b351b05161b0) = box23072_13_gram56_run0 :=
  box23072_13_gram56_run0_eq

private def box23072_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram56_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box23072_13_gram56_left : Option (Grid 12) := box23072_13_gram56_leftRows.map Grid.ofRows
private theorem box23072_13_gram56_left_eq : splitChild? row23072Orientation.signs box23072_13_gram56_run0 0 0 0 5 (203589593897830) false = box23072_13_gram56_left := by decide +kernel

private def box23072_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram56_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box23072_13_gram56_right : Option (Grid 12) := box23072_13_gram56_rightRows.map Grid.ofRows
private theorem box23072_13_gram56_right_eq : splitChild? row23072Orientation.signs box23072_13_gram56_run0 0 0 0 5 (203589593897830) true = box23072_13_gram56_right := by decide +kernel

private def box23072_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram56_left.bind (run row23072Orientation.signs 32 0xa072a0b1a271a23171baa1b4b481b49084ba84b140b1b781b4a0b49084909840b72084baa1b898b3a0b380b38153a13285b140b1a861a3b061b0b4a0b490b9607120a3b8a2b3a0b38153805360527032a0b140b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_13_gram57_run0 : Option (Grid 12) := box23072_13_gram57_run0Rows.map Grid.ofRows
private theorem box23072_13_gram57_run0_eq : (box23072_13_gram56_left.bind (run row23072Orientation.signs 32 0xa072a0b1a271a23171baa1b4b481b49084ba84b140b1b781b4a0b49084909840b72084baa1b898b3a0b380b38153a13285b140b1a861a3b061b0b4a0b490b9607120a3b8a2b3a0b38153805360527032a0b140b1b351b251b051325021505310)) = box23072_13_gram57_run0 := by decide +kernel

private def box23072_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram57_run0.bind (run row23072Orientation.signs 16 0xa072a0b1a271a23171baa1b4b481b49084ba84b140b1b781b4a0b49084909840))).map Grid.toRows)
private def box23072_13_gram57_run32 : Option (Grid 12) := box23072_13_gram57_run32Rows.map Grid.ofRows
private theorem box23072_13_gram57_run32_eq : (box23072_13_gram57_run0.bind (run row23072Orientation.signs 16 0xa072a0b1a271a23171baa1b4b481b49084ba84b140b1b781b4a0b49084909840)) = box23072_13_gram57_run32 := by decide +kernel

private theorem box23072_13_gram57_run : box23072_13_gram56_left.bind (run row23072Orientation.signs 48 0xa072a0b1a271a23171baa1b4b481b49084ba84b140b1b781b4a0b49084909840b72084baa1b898b3a0b380b38153a13285b140b1a861a3b061b0b4a0b490b9607120a3b8a2b3a0b38153805360527032a0b140b1b351b251b051325021505310) = box23072_13_gram57_run32 :=
  run_from_eq row23072Orientation.signs 32 16 0xa072a0b1a271a23171baa1b4b481b49084ba84b140b1b781b4a0b49084909840b72084baa1b898b3a0b380b38153a13285b140b1a861a3b061b0b4a0b490b9607120a3b8a2b3a0b38153805360527032a0b140b1b351b251b051325021505310 box23072_13_gram57_run0_eq (box23072_13_gram57_run32_eq)

def box23072_13_gram57 : Tree 12 := .close 48 0xa072a0b1a271a23171baa1b4b481b49084ba84b140b1b781b4a0b49084909840b72084baa1b898b3a0b380b38153a13285b140b1a861a3b061b0b4a0b490b9607120a3b8a2b3a0b38153805360527032a0b140b1b351b251b051325021505310
private theorem box23072_13_gram57_checked : box23072_13_gram57.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram57_run (by decide +kernel)

private def box23072_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram56_right.bind (run row23072Orientation.signs 32 0xb481b490b96084ba908498b3b9a3815385b140b1b481a341b4a0b490a94084ba43baa1b8a164a0b3815385b140b1a6b0a3b061b0b4a0b4908490b960a3b8a1b598b3a5b3a0b380b3985381538053a0b140b1b3514351b0515310))).map Grid.toRows)
private def box23072_13_gram58_run0 : Option (Grid 12) := box23072_13_gram58_run0Rows.map Grid.ofRows
private theorem box23072_13_gram58_run0_eq : (box23072_13_gram56_right.bind (run row23072Orientation.signs 32 0xb481b490b96084ba908498b3b9a3815385b140b1b481a341b4a0b490a94084ba43baa1b8a164a0b3815385b140b1a6b0a3b061b0b4a0b4908490b960a3b8a1b598b3a5b3a0b380b3985381538053a0b140b1b3514351b0515310)) = box23072_13_gram58_run0 := by decide +kernel

private def box23072_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram58_run0.bind (run row23072Orientation.signs 13 0xb481b490b96084ba908498b3b9a3815385b140b1b481a341b4a0))).map Grid.toRows)
private def box23072_13_gram58_run32 : Option (Grid 12) := box23072_13_gram58_run32Rows.map Grid.ofRows
private theorem box23072_13_gram58_run32_eq : (box23072_13_gram58_run0.bind (run row23072Orientation.signs 13 0xb481b490b96084ba908498b3b9a3815385b140b1b481a341b4a0)) = box23072_13_gram58_run32 := by decide +kernel

private theorem box23072_13_gram58_run : box23072_13_gram56_right.bind (run row23072Orientation.signs 45 0xb481b490b96084ba908498b3b9a3815385b140b1b481a341b4a0b490a94084ba43baa1b8a164a0b3815385b140b1a6b0a3b061b0b4a0b4908490b960a3b8a1b598b3a5b3a0b380b3985381538053a0b140b1b3514351b0515310) = box23072_13_gram58_run32 :=
  run_from_eq row23072Orientation.signs 32 13 0xb481b490b96084ba908498b3b9a3815385b140b1b481a341b4a0b490a94084ba43baa1b8a164a0b3815385b140b1a6b0a3b061b0b4a0b4908490b960a3b8a1b598b3a5b3a0b380b3985381538053a0b140b1b3514351b0515310 box23072_13_gram58_run0_eq (box23072_13_gram58_run32_eq)

def box23072_13_gram58 : Tree 12 := .close 45 0xb481b490b96084ba908498b3b9a3815385b140b1b481a341b4a0b490a94084ba43baa1b8a164a0b3815385b140b1a6b0a3b061b0b4a0b4908490b960a3b8a1b598b3a5b3a0b380b3985381538053a0b140b1b3514351b0515310
private theorem box23072_13_gram58_checked : box23072_13_gram58.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram58_run (by decide +kernel)

def box23072_13_gram56 : Tree 12 := .split 16 0xb460a3b8a164a861b4906490a16486b154b140b161b0b4606510b351b05161b0 0 5 (203589593897830) box23072_13_gram57 box23072_13_gram58
private theorem box23072_13_gram56_checked : box23072_13_gram56.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram56_run box23072_13_gram56_left_eq box23072_13_gram56_right_eq box23072_13_gram57_checked box23072_13_gram58_checked

def box23072_13_gram52 : Tree 12 := .split 16 0x84934390a194a06498b39853953143b091b0b490b96061b5b351b05195305310 1 11 (98798703990782) box23072_13_gram53 box23072_13_gram56
private theorem box23072_13_gram52_checked : box23072_13_gram52.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram52_run box23072_13_gram52_left_eq box23072_13_gram52_right_eq box23072_13_gram53_checked box23072_13_gram56_checked

def box23072_13_gram46 : Tree 12 := .split 0 0x0 0 5 (198219201960087) box23072_13_gram47 box23072_13_gram52
theorem box23072_13_gram46_checked : box23072_13_gram46.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram46_run box23072_13_gram46_left_eq box23072_13_gram46_right_eq box23072_13_gram47_checked box23072_13_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
