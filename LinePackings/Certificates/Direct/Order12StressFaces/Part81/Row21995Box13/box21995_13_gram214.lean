module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_13_gram214_run : box21995_13_gram198_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram198_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram198_right

private def box21995_13_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram198_right 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box21995_13_gram214_left : Option (Grid 12) := box21995_13_gram214_leftRows.map Grid.ofRows
private theorem box21995_13_gram214_left_eq : splitChild? row21995Orientation.signs box21995_13_gram198_right 0 0 0 5 (182108026146858) false = box21995_13_gram214_left := by decide +kernel

private def box21995_13_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram198_right 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box21995_13_gram214_right : Option (Grid 12) := box21995_13_gram214_rightRows.map Grid.ofRows
private theorem box21995_13_gram214_right_eq : splitChild? row21995Orientation.signs box21995_13_gram198_right 0 0 0 5 (182108026146858) true = box21995_13_gram214_right := by decide +kernel

private def box21995_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram214_left.bind (run row21995Orientation.signs 5 0x70323210805321505310))).map Grid.toRows)
private def box21995_13_gram215_run0 : Option (Grid 12) := box21995_13_gram215_run0Rows.map Grid.ofRows
private theorem box21995_13_gram215_run0_eq : (box21995_13_gram214_left.bind (run row21995Orientation.signs 5 0x70323210805321505310)) = box21995_13_gram215_run0 := by decide +kernel

private theorem box21995_13_gram215_run : box21995_13_gram214_left.bind (run row21995Orientation.signs 5 0x70323210805321505310) = box21995_13_gram215_run0 :=
  box21995_13_gram215_run0_eq

private def box21995_13_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram215_run0 0 0 1 11 (112474937046254) false).map Grid.toRows)
private def box21995_13_gram215_left : Option (Grid 12) := box21995_13_gram215_leftRows.map Grid.ofRows
private theorem box21995_13_gram215_left_eq : splitChild? row21995Orientation.signs box21995_13_gram215_run0 0 0 1 11 (112474937046254) false = box21995_13_gram215_left := by decide +kernel

private def box21995_13_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram215_run0 0 0 1 11 (112474937046254) true).map Grid.toRows)
private def box21995_13_gram215_right : Option (Grid 12) := box21995_13_gram215_rightRows.map Grid.ofRows
private theorem box21995_13_gram215_right_eq : splitChild? row21995Orientation.signs box21995_13_gram215_run0 0 0 1 11 (112474937046254) true = box21995_13_gram215_right := by decide +kernel

private def box21995_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram215_left.bind (run row21995Orientation.signs 32 0x738575327385753273857532b690738560b27532b690738560b27532b690738560b27532b6907385908360b27532738598b385b382b380b3b690b720b310b251b051))).map Grid.toRows)
private def box21995_13_gram216_run0 : Option (Grid 12) := box21995_13_gram216_run0Rows.map Grid.ofRows
private theorem box21995_13_gram216_run0_eq : (box21995_13_gram215_left.bind (run row21995Orientation.signs 32 0x738575327385753273857532b690738560b27532b690738560b27532b690738560b27532b6907385908360b27532738598b385b382b380b3b690b720b310b251b051)) = box21995_13_gram216_run0 := by decide +kernel

private def box21995_13_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram216_run0.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_13_gram216_run32 : Option (Grid 12) := box21995_13_gram216_run32Rows.map Grid.ofRows
private theorem box21995_13_gram216_run32_eq : (box21995_13_gram216_run0.bind (run row21995Orientation.signs 1 0x7385)) = box21995_13_gram216_run32 := by decide +kernel

private theorem box21995_13_gram216_run : box21995_13_gram215_left.bind (run row21995Orientation.signs 33 0x738575327385753273857532b690738560b27532b690738560b27532b690738560b27532b6907385908360b27532738598b385b382b380b3b690b720b310b251b051) = box21995_13_gram216_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x738575327385753273857532b690738560b27532b690738560b27532b690738560b27532b6907385908360b27532738598b385b382b380b3b690b720b310b251b051 box21995_13_gram216_run0_eq (box21995_13_gram216_run32_eq)

private def box21995_13_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram216_run32 0 0 0 5 (179422830177986) false).map Grid.toRows)
private def box21995_13_gram216_left : Option (Grid 12) := box21995_13_gram216_leftRows.map Grid.ofRows
private theorem box21995_13_gram216_left_eq : splitChild? row21995Orientation.signs box21995_13_gram216_run32 0 0 0 5 (179422830177986) false = box21995_13_gram216_left := by decide +kernel

private def box21995_13_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram216_run32 0 0 0 5 (179422830177986) true).map Grid.toRows)
private def box21995_13_gram216_right : Option (Grid 12) := box21995_13_gram216_rightRows.map Grid.ofRows
private theorem box21995_13_gram216_right_eq : splitChild? row21995Orientation.signs box21995_13_gram216_run32 0 0 0 5 (179422830177986) true = box21995_13_gram216_right := by decide +kernel

private def box21995_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram216_left.bind (run row21995Orientation.signs 32 0xa18771b5a875b7a471a4a174a164a854a5b385b3b382a8728472a372b462853275328132a5b184b174b154b1a2b142b18491b781b4718271b721a6b0a1b0b690b46074ba71baa197a08773858475a164a06485b382b380b39083a8b261b260b27052b7327532813271327491a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram217_run0 : Option (Grid 12) := box21995_13_gram217_run0Rows.map Grid.ofRows
private theorem box21995_13_gram217_run0_eq : (box21995_13_gram216_left.bind (run row21995Orientation.signs 32 0xa18771b5a875b7a471a4a174a164a854a5b385b3b382a8728472a372b462853275328132a5b184b174b154b1a2b142b18491b781b4718271b721a6b0a1b0b690b46074ba71baa197a08773858475a164a06485b382b380b39083a8b261b260b27052b7327532813271327491a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532b351b251b051325021505310)) = box21995_13_gram217_run0 := by decide +kernel

private def box21995_13_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram217_run0.bind (run row21995Orientation.signs 32 0xa18771b5a875b7a471a4a174a164a854a5b385b3b382a8728472a372b462853275328132a5b184b174b154b1a2b142b18491b781b4718271b721a6b0a1b0b690b46074ba71baa197a08773858475a164a06485b382b380b39083a8b261b260b27052b732753281327132))).map Grid.toRows)
private def box21995_13_gram217_run32 : Option (Grid 12) := box21995_13_gram217_run32Rows.map Grid.ofRows
private theorem box21995_13_gram217_run32_eq : (box21995_13_gram217_run0.bind (run row21995Orientation.signs 32 0xa18771b5a875b7a471a4a174a164a854a5b385b3b382a8728472a372b462853275328132a5b184b174b154b1a2b142b18491b781b4718271b721a6b0a1b0b690b46074ba71baa197a08773858475a164a06485b382b380b39083a8b261b260b27052b732753281327132)) = box21995_13_gram217_run32 := by decide +kernel

private def box21995_13_gram217_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram217_run32.bind (run row21995Orientation.signs 21 0xa18771b5a875b7a471a4a174a164a854a5b385b3b382a8728472a372b462853275328132a5b184b174b1))).map Grid.toRows)
private def box21995_13_gram217_run64 : Option (Grid 12) := box21995_13_gram217_run64Rows.map Grid.ofRows
private theorem box21995_13_gram217_run64_eq : (box21995_13_gram217_run32.bind (run row21995Orientation.signs 21 0xa18771b5a875b7a471a4a174a164a854a5b385b3b382a8728472a372b462853275328132a5b184b174b1)) = box21995_13_gram217_run64 := by decide +kernel

private theorem box21995_13_gram217_run : box21995_13_gram216_left.bind (run row21995Orientation.signs 85 0xa18771b5a875b7a471a4a174a164a854a5b385b3b382a8728472a372b462853275328132a5b184b174b154b1a2b142b18491b781b4718271b721a6b0a1b0b690b46074ba71baa197a08773858475a164a06485b382b380b39083a8b261b260b27052b7327532813271327491a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532b351b251b051325021505310) = box21995_13_gram217_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0xa18771b5a875b7a471a4a174a164a854a5b385b3b382a8728472a372b462853275328132a5b184b174b154b1a2b142b18491b781b4718271b721a6b0a1b0b690b46074ba71baa197a08773858475a164a06485b382b380b39083a8b261b260b27052b7327532813271327491a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532b351b251b051325021505310 box21995_13_gram217_run0_eq (run_from_eq row21995Orientation.signs 32 21 0xa18771b5a875b7a471a4a174a164a854a5b385b3b382a8728472a372b462853275328132a5b184b174b154b1a2b142b18491b781b4718271b721a6b0a1b0b690b46074ba71baa197a08773858475a164a06485b382b380b39083a8b261b260b27052b732753281327132 box21995_13_gram217_run32_eq (box21995_13_gram217_run64_eq))

def box21995_13_gram217 : Tree 12 := .close 85 0xa18771b5a875b7a471a4a174a164a854a5b385b3b382a8728472a372b462853275328132a5b184b174b154b1a2b142b18491b781b4718271b721a6b0a1b0b690b46074ba71baa197a08773858475a164a06485b382b380b39083a8b261b260b27052b7327532813271327491a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532b351b251b051325021505310
private theorem box21995_13_gram217_checked : box21995_13_gram217.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram216_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram217_run (by decide +kernel)

private def box21995_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram216_right.bind (run row21995Orientation.signs 32 0xb7a4b753b382b462753274b142b1b781b4718271b7217321b690b46074ba71baa1977385a16485b382b361b260b2b7627652b73275328132713240b1a6b091b0b690b4607120b310321097b8a087738598b385b382b380b3908382538053a8b265b2a0b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram218_run0 : Option (Grid 12) := box21995_13_gram218_run0Rows.map Grid.ofRows
private theorem box21995_13_gram218_run0_eq : (box21995_13_gram216_right.bind (run row21995Orientation.signs 32 0xb7a4b753b382b462753274b142b1b781b4718271b7217321b690b46074ba71baa1977385a16485b382b361b260b2b7627652b73275328132713240b1a6b091b0b690b4607120b310321097b8a087738598b385b382b380b3908382538053a8b265b2a0b260b27052b7327532b351b251b051325021505310)) = box21995_13_gram218_run0 := by decide +kernel

private def box21995_13_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram218_run0.bind (run row21995Orientation.signs 28 0xb7a4b753b382b462753274b142b1b781b4718271b7217321b690b46074ba71baa1977385a16485b382b361b260b2b7627652b73275328132))).map Grid.toRows)
private def box21995_13_gram218_run32 : Option (Grid 12) := box21995_13_gram218_run32Rows.map Grid.ofRows
private theorem box21995_13_gram218_run32_eq : (box21995_13_gram218_run0.bind (run row21995Orientation.signs 28 0xb7a4b753b382b462753274b142b1b781b4718271b7217321b690b46074ba71baa1977385a16485b382b361b260b2b7627652b73275328132)) = box21995_13_gram218_run32 := by decide +kernel

private theorem box21995_13_gram218_run : box21995_13_gram216_right.bind (run row21995Orientation.signs 60 0xb7a4b753b382b462753274b142b1b781b4718271b7217321b690b46074ba71baa1977385a16485b382b361b260b2b7627652b73275328132713240b1a6b091b0b690b4607120b310321097b8a087738598b385b382b380b3908382538053a8b265b2a0b260b27052b7327532b351b251b051325021505310) = box21995_13_gram218_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xb7a4b753b382b462753274b142b1b781b4718271b7217321b690b46074ba71baa1977385a16485b382b361b260b2b7627652b73275328132713240b1a6b091b0b690b4607120b310321097b8a087738598b385b382b380b3908382538053a8b265b2a0b260b27052b7327532b351b251b051325021505310 box21995_13_gram218_run0_eq (box21995_13_gram218_run32_eq)

def box21995_13_gram218 : Tree 12 := .close 60 0xb7a4b753b382b462753274b142b1b781b4718271b7217321b690b46074ba71baa1977385a16485b382b361b260b2b7627652b73275328132713240b1a6b091b0b690b4607120b310321097b8a087738598b385b382b380b3908382538053a8b265b2a0b260b27052b7327532b351b251b051325021505310
private theorem box21995_13_gram218_checked : box21995_13_gram218.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram216_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram218_run (by decide +kernel)

def box21995_13_gram216 : Tree 12 := .split 33 0x738575327385753273857532b690738560b27532b690738560b27532b690738560b27532b6907385908360b27532738598b385b382b380b3b690b720b310b251b051 0 5 (179422830177986) box21995_13_gram217 box21995_13_gram218
private theorem box21995_13_gram216_checked : box21995_13_gram216.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram215_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram216_run box21995_13_gram216_left_eq box21995_13_gram216_right_eq box21995_13_gram217_checked box21995_13_gram218_checked

private def box21995_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram215_right.bind (run row21995Orientation.signs 20 0xb690738560b27532b6907385908360b27532b690738598b385b382b380b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram219_run0 : Option (Grid 12) := box21995_13_gram219_run0Rows.map Grid.ofRows
private theorem box21995_13_gram219_run0_eq : (box21995_13_gram215_right.bind (run row21995Orientation.signs 20 0xb690738560b27532b6907385908360b27532b690738598b385b382b380b360b2b690b310b251b051)) = box21995_13_gram219_run0 := by decide +kernel

private theorem box21995_13_gram219_run : box21995_13_gram215_right.bind (run row21995Orientation.signs 20 0xb690738560b27532b6907385908360b27532b690738598b385b382b380b360b2b690b310b251b051) = box21995_13_gram219_run0 :=
  box21995_13_gram219_run0_eq

private def box21995_13_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram219_run0 0 0 0 5 (179422830177986) false).map Grid.toRows)
private def box21995_13_gram219_left : Option (Grid 12) := box21995_13_gram219_leftRows.map Grid.ofRows
private theorem box21995_13_gram219_left_eq : splitChild? row21995Orientation.signs box21995_13_gram219_run0 0 0 0 5 (179422830177986) false = box21995_13_gram219_left := by decide +kernel

private def box21995_13_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram219_run0 0 0 0 5 (179422830177986) true).map Grid.toRows)
private def box21995_13_gram219_right : Option (Grid 12) := box21995_13_gram219_rightRows.map Grid.ofRows
private theorem box21995_13_gram219_right_eq : splitChild? row21995Orientation.signs box21995_13_gram219_run0 0 0 0 5 (179422830177986) true = box21995_13_gram219_right := by decide +kernel

private def box21995_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram219_left.bind (run row21995Orientation.signs 32 0xb1a4a174b46274b142b1b781b471b690b46074ba71baa197a16461b260b2b732a6b091b0b690b4608130b7207120b310321097b8a087738585b380b390838053a8b2a0b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram220_run0 : Option (Grid 12) := box21995_13_gram220_run0Rows.map Grid.ofRows
private theorem box21995_13_gram220_run0_eq : (box21995_13_gram219_left.bind (run row21995Orientation.signs 32 0xb1a4a174b46274b142b1b781b471b690b46074ba71baa197a16461b260b2b732a6b091b0b690b4608130b7207120b310321097b8a087738585b380b390838053a8b2a0b260b27052b7327532b351b251b051325021505310)) = box21995_13_gram220_run0 := by decide +kernel

private def box21995_13_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram220_run0.bind (run row21995Orientation.signs 12 0xb1a4a174b46274b142b1b781b471b690b46074ba71baa197))).map Grid.toRows)
private def box21995_13_gram220_run32 : Option (Grid 12) := box21995_13_gram220_run32Rows.map Grid.ofRows
private theorem box21995_13_gram220_run32_eq : (box21995_13_gram220_run0.bind (run row21995Orientation.signs 12 0xb1a4a174b46274b142b1b781b471b690b46074ba71baa197)) = box21995_13_gram220_run32 := by decide +kernel

private theorem box21995_13_gram220_run : box21995_13_gram219_left.bind (run row21995Orientation.signs 44 0xb1a4a174b46274b142b1b781b471b690b46074ba71baa197a16461b260b2b732a6b091b0b690b4608130b7207120b310321097b8a087738585b380b390838053a8b2a0b260b27052b7327532b351b251b051325021505310) = box21995_13_gram220_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xb1a4a174b46274b142b1b781b471b690b46074ba71baa197a16461b260b2b732a6b091b0b690b4608130b7207120b310321097b8a087738585b380b390838053a8b2a0b260b27052b7327532b351b251b051325021505310 box21995_13_gram220_run0_eq (box21995_13_gram220_run32_eq)

def box21995_13_gram220 : Tree 12 := .close 44 0xb1a4a174b46274b142b1b781b471b690b46074ba71baa197a16461b260b2b732a6b091b0b690b4608130b7207120b310321097b8a087738585b380b390838053a8b2a0b260b27052b7327532b351b251b051325021505310
private theorem box21995_13_gram220_checked : box21995_13_gram220.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram219_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram220_run (by decide +kernel)

private def box21995_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram219_right.bind (run row21995Orientation.signs 32 0x71a4a174a16461b274b1b781b471b721a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532813240b1a6b091b0b690b4607120b310321097b8a087738585b382b380b3908382538053a8b265b2a0b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram221_run0 : Option (Grid 12) := box21995_13_gram221_run0Rows.map Grid.ofRows
private theorem box21995_13_gram221_run0_eq : (box21995_13_gram219_right.bind (run row21995Orientation.signs 32 0x71a4a174a16461b274b1b781b471b721a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532813240b1a6b091b0b690b4607120b310321097b8a087738585b382b380b3908382538053a8b265b2a0b260b27052b7327532b351b251b051325021505310)) = box21995_13_gram221_run0 := by decide +kernel

private def box21995_13_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram221_run0.bind (run row21995Orientation.signs 25 0x71a4a174a16461b274b1b781b471b721a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b732))).map Grid.toRows)
private def box21995_13_gram221_run32 : Option (Grid 12) := box21995_13_gram221_run32Rows.map Grid.ofRows
private theorem box21995_13_gram221_run32_eq : (box21995_13_gram221_run0.bind (run row21995Orientation.signs 25 0x71a4a174a16461b274b1b781b471b721a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b732)) = box21995_13_gram221_run32 := by decide +kernel

private theorem box21995_13_gram221_run : box21995_13_gram219_right.bind (run row21995Orientation.signs 57 0x71a4a174a16461b274b1b781b471b721a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532813240b1a6b091b0b690b4607120b310321097b8a087738585b382b380b3908382538053a8b265b2a0b260b27052b7327532b351b251b051325021505310) = box21995_13_gram221_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0x71a4a174a16461b274b1b781b471b721a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532813240b1a6b091b0b690b4607120b310321097b8a087738585b382b380b3908382538053a8b265b2a0b260b27052b7327532b351b251b051325021505310 box21995_13_gram221_run0_eq (box21995_13_gram221_run32_eq)

def box21995_13_gram221 : Tree 12 := .close 57 0x71a4a174a16461b274b1b781b471b721a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532813240b1a6b091b0b690b4607120b310321097b8a087738585b382b380b3908382538053a8b265b2a0b260b27052b7327532b351b251b051325021505310
private theorem box21995_13_gram221_checked : box21995_13_gram221.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram219_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram221_run (by decide +kernel)

def box21995_13_gram219 : Tree 12 := .split 20 0xb690738560b27532b6907385908360b27532b690738598b385b382b380b360b2b690b310b251b051 0 5 (179422830177986) box21995_13_gram220 box21995_13_gram221
private theorem box21995_13_gram219_checked : box21995_13_gram219.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram215_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram219_run box21995_13_gram219_left_eq box21995_13_gram219_right_eq box21995_13_gram220_checked box21995_13_gram221_checked

def box21995_13_gram215 : Tree 12 := .split 5 0x70323210805321505310 1 11 (112474937046254) box21995_13_gram216 box21995_13_gram219
private theorem box21995_13_gram215_checked : box21995_13_gram215.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram214_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram215_run box21995_13_gram215_left_eq box21995_13_gram215_right_eq box21995_13_gram216_checked box21995_13_gram219_checked

private def box21995_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram214_right.bind (run row21995Orientation.signs 5 0x70323210805321505310))).map Grid.toRows)
private def box21995_13_gram222_run0 : Option (Grid 12) := box21995_13_gram222_run0Rows.map Grid.ofRows
private theorem box21995_13_gram222_run0_eq : (box21995_13_gram214_right.bind (run row21995Orientation.signs 5 0x70323210805321505310)) = box21995_13_gram222_run0 := by decide +kernel

private theorem box21995_13_gram222_run : box21995_13_gram214_right.bind (run row21995Orientation.signs 5 0x70323210805321505310) = box21995_13_gram222_run0 :=
  box21995_13_gram222_run0_eq

private def box21995_13_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram222_run0 0 0 1 11 (112474937046254) false).map Grid.toRows)
private def box21995_13_gram222_left : Option (Grid 12) := box21995_13_gram222_leftRows.map Grid.ofRows
private theorem box21995_13_gram222_left_eq : splitChild? row21995Orientation.signs box21995_13_gram222_run0 0 0 1 11 (112474937046254) false = box21995_13_gram222_left := by decide +kernel

private def box21995_13_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram222_run0 0 0 1 11 (112474937046254) true).map Grid.toRows)
private def box21995_13_gram222_right : Option (Grid 12) := box21995_13_gram222_rightRows.map Grid.ofRows
private theorem box21995_13_gram222_right_eq : splitChild? row21995Orientation.signs box21995_13_gram222_run0 0 0 1 11 (112474937046254) true = box21995_13_gram222_right := by decide +kernel

private def box21995_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram222_left.bind (run row21995Orientation.signs 23 0x738575327385753273857532b690738560b2b690908360b27532b690738598b385b382b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram223_run0 : Option (Grid 12) := box21995_13_gram223_run0Rows.map Grid.ofRows
private theorem box21995_13_gram223_run0_eq : (box21995_13_gram222_left.bind (run row21995Orientation.signs 23 0x738575327385753273857532b690738560b2b690908360b27532b690738598b385b382b360b2b690b310b251b051)) = box21995_13_gram223_run0 := by decide +kernel

private theorem box21995_13_gram223_run : box21995_13_gram222_left.bind (run row21995Orientation.signs 23 0x738575327385753273857532b690738560b2b690908360b27532b690738598b385b382b360b2b690b310b251b051) = box21995_13_gram223_run0 :=
  box21995_13_gram223_run0_eq

private def box21995_13_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram223_run0 0 0 0 5 (184793222115729) false).map Grid.toRows)
private def box21995_13_gram223_left : Option (Grid 12) := box21995_13_gram223_leftRows.map Grid.ofRows
private theorem box21995_13_gram223_left_eq : splitChild? row21995Orientation.signs box21995_13_gram223_run0 0 0 0 5 (184793222115729) false = box21995_13_gram223_left := by decide +kernel

private def box21995_13_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram223_run0 0 0 0 5 (184793222115729) true).map Grid.toRows)
private def box21995_13_gram223_right : Option (Grid 12) := box21995_13_gram223_rightRows.map Grid.ofRows
private theorem box21995_13_gram223_right_eq : splitChild? row21995Orientation.signs box21995_13_gram223_run0 0 0 0 5 (184793222115729) true = box21995_13_gram223_right := by decide +kernel

private def box21995_13_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram223_left.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16482b361b2b732a6b0b690b7207120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram224_run0 : Option (Grid 12) := box21995_13_gram224_run0Rows.map Grid.ofRows
private theorem box21995_13_gram224_run0_eq : (box21995_13_gram223_left.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16482b361b2b732a6b0b690b7207120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram224_run0 := by decide +kernel

private theorem box21995_13_gram224_run : box21995_13_gram223_left.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16482b361b2b732a6b0b690b7207120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram224_run0 :=
  box21995_13_gram224_run0_eq

def box21995_13_gram224 : Tree 12 := .close 32 0xb283b253b382827171baa16482b361b2b732a6b0b690b7207120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram224_checked : box21995_13_gram224.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram223_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram224_run (by decide +kernel)

private def box21995_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram223_right.bind (run row21995Orientation.signs 32 0xb0838073b38282717321813071baa1977385a16485b382b380b3815361b2b7627652b73275327132a6b091b0b6907120b310321097b8a087738598b385b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram225_run0 : Option (Grid 12) := box21995_13_gram225_run0Rows.map Grid.ofRows
private theorem box21995_13_gram225_run0_eq : (box21995_13_gram223_right.bind (run row21995Orientation.signs 32 0xb0838073b38282717321813071baa1977385a16485b382b380b3815361b2b7627652b73275327132a6b091b0b6907120b310321097b8a087738598b385b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310)) = box21995_13_gram225_run0 := by decide +kernel

private def box21995_13_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram225_run0.bind (run row21995Orientation.signs 15 0xb0838073b38282717321813071baa1977385a16485b382b380b3815361b2))).map Grid.toRows)
private def box21995_13_gram225_run32 : Option (Grid 12) := box21995_13_gram225_run32Rows.map Grid.ofRows
private theorem box21995_13_gram225_run32_eq : (box21995_13_gram225_run0.bind (run row21995Orientation.signs 15 0xb0838073b38282717321813071baa1977385a16485b382b380b3815361b2)) = box21995_13_gram225_run32 := by decide +kernel

private theorem box21995_13_gram225_run : box21995_13_gram223_right.bind (run row21995Orientation.signs 47 0xb0838073b38282717321813071baa1977385a16485b382b380b3815361b2b7627652b73275327132a6b091b0b6907120b310321097b8a087738598b385b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310) = box21995_13_gram225_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb0838073b38282717321813071baa1977385a16485b382b380b3815361b2b7627652b73275327132a6b091b0b6907120b310321097b8a087738598b385b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310 box21995_13_gram225_run0_eq (box21995_13_gram225_run32_eq)

def box21995_13_gram225 : Tree 12 := .close 47 0xb0838073b38282717321813071baa1977385a16485b382b380b3815361b2b7627652b73275327132a6b091b0b6907120b310321097b8a087738598b385b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310
private theorem box21995_13_gram225_checked : box21995_13_gram225.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram223_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram225_run (by decide +kernel)

def box21995_13_gram223 : Tree 12 := .split 23 0x738575327385753273857532b690738560b2b690908360b27532b690738598b385b382b360b2b690b310b251b051 0 5 (184793222115729) box21995_13_gram224 box21995_13_gram225
private theorem box21995_13_gram223_checked : box21995_13_gram223.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram222_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram223_run box21995_13_gram223_left_eq box21995_13_gram223_right_eq box21995_13_gram224_checked box21995_13_gram225_checked

private def box21995_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram222_right.bind (run row21995Orientation.signs 13 0xb690908360b2b690738598b385b382b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram226_run0 : Option (Grid 12) := box21995_13_gram226_run0Rows.map Grid.ofRows
private theorem box21995_13_gram226_run0_eq : (box21995_13_gram222_right.bind (run row21995Orientation.signs 13 0xb690908360b2b690738598b385b382b360b2b690b310b251b051)) = box21995_13_gram226_run0 := by decide +kernel

private theorem box21995_13_gram226_run : box21995_13_gram222_right.bind (run row21995Orientation.signs 13 0xb690908360b2b690738598b385b382b360b2b690b310b251b051) = box21995_13_gram226_run0 :=
  box21995_13_gram226_run0_eq

private def box21995_13_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram226_run0 0 0 0 5 (184793222115729) false).map Grid.toRows)
private def box21995_13_gram226_left : Option (Grid 12) := box21995_13_gram226_leftRows.map Grid.ofRows
private theorem box21995_13_gram226_left_eq : splitChild? row21995Orientation.signs box21995_13_gram226_run0 0 0 0 5 (184793222115729) false = box21995_13_gram226_left := by decide +kernel

private def box21995_13_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram226_run0 0 0 0 5 (184793222115729) true).map Grid.toRows)
private def box21995_13_gram226_right : Option (Grid 12) := box21995_13_gram226_rightRows.map Grid.ofRows
private theorem box21995_13_gram226_right_eq : splitChild? row21995Orientation.signs box21995_13_gram226_run0 0 0 0 5 (184793222115729) true = box21995_13_gram226_right := by decide +kernel

private def box21995_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram226_left.bind (run row21995Orientation.signs 32 0xa174a16461b274b1b781b471a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532713240b1a6b091b0b690b46081307120b310321097b8a087738598b385b382b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram227_run0 : Option (Grid 12) := box21995_13_gram227_run0Rows.map Grid.ofRows
private theorem box21995_13_gram227_run0_eq : (box21995_13_gram226_left.bind (run row21995Orientation.signs 32 0xa174a16461b274b1b781b471a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532713240b1a6b091b0b690b46081307120b310321097b8a087738598b385b382b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310)) = box21995_13_gram227_run0 := by decide +kernel

private def box21995_13_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram227_run0.bind (run row21995Orientation.signs 24 0xa174a16461b274b1b781b471a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532))).map Grid.toRows)
private def box21995_13_gram227_run32 : Option (Grid 12) := box21995_13_gram227_run32Rows.map Grid.ofRows
private theorem box21995_13_gram227_run32_eq : (box21995_13_gram227_run0.bind (run row21995Orientation.signs 24 0xa174a16461b274b1b781b471a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532)) = box21995_13_gram227_run32 := by decide +kernel

private theorem box21995_13_gram227_run : box21995_13_gram226_left.bind (run row21995Orientation.signs 56 0xa174a16461b274b1b781b471a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532713240b1a6b091b0b690b46081307120b310321097b8a087738598b385b382b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310) = box21995_13_gram227_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xa174a16461b274b1b781b471a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532713240b1a6b091b0b690b46081307120b310321097b8a087738598b385b382b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310 box21995_13_gram227_run0_eq (box21995_13_gram227_run32_eq)

def box21995_13_gram227 : Tree 12 := .close 56 0xa174a16461b274b1b781b471a6b0b690b46074ba71baa197a087a164a06480b3a8b261b260b2b76276527052b7327532713240b1a6b091b0b690b46081307120b310321097b8a087738598b385b382b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310
private theorem box21995_13_gram227_checked : box21995_13_gram227.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram226_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram227_run (by decide +kernel)

private def box21995_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram226_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa197a16482b3815361b2b7627652b7327532a6b091b0b6907120b310321097b8a087738585b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram228_run0 : Option (Grid 12) := box21995_13_gram228_run0Rows.map Grid.ofRows
private theorem box21995_13_gram228_run0_eq : (box21995_13_gram226_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa197a16482b3815361b2b7627652b7327532a6b091b0b6907120b310321097b8a087738585b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310)) = box21995_13_gram228_run0 := by decide +kernel

private def box21995_13_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram228_run0.bind (run row21995Orientation.signs 8 0xb283b253b382827171baa197a16482b3))).map Grid.toRows)
private def box21995_13_gram228_run32 : Option (Grid 12) := box21995_13_gram228_run32Rows.map Grid.ofRows
private theorem box21995_13_gram228_run32_eq : (box21995_13_gram228_run0.bind (run row21995Orientation.signs 8 0xb283b253b382827171baa197a16482b3)) = box21995_13_gram228_run32 := by decide +kernel

private theorem box21995_13_gram228_run : box21995_13_gram226_right.bind (run row21995Orientation.signs 40 0xb283b253b382827171baa197a16482b3815361b2b7627652b7327532a6b091b0b6907120b310321097b8a087738585b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310) = box21995_13_gram228_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xb283b253b382827171baa197a16482b3815361b2b7627652b7327532a6b091b0b6907120b310321097b8a087738585b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310 box21995_13_gram228_run0_eq (box21995_13_gram228_run32_eq)

def box21995_13_gram228 : Tree 12 := .close 40 0xb283b253b382827171baa197a16482b3815361b2b7627652b7327532a6b091b0b6907120b310321097b8a087738585b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310
private theorem box21995_13_gram228_checked : box21995_13_gram228.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram226_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram228_run (by decide +kernel)

def box21995_13_gram226 : Tree 12 := .split 13 0xb690908360b2b690738598b385b382b360b2b690b310b251b051 0 5 (184793222115729) box21995_13_gram227 box21995_13_gram228
private theorem box21995_13_gram226_checked : box21995_13_gram226.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram222_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram226_run box21995_13_gram226_left_eq box21995_13_gram226_right_eq box21995_13_gram227_checked box21995_13_gram228_checked

def box21995_13_gram222 : Tree 12 := .split 5 0x70323210805321505310 1 11 (112474937046254) box21995_13_gram223 box21995_13_gram226
private theorem box21995_13_gram222_checked : box21995_13_gram222.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram214_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram222_run box21995_13_gram222_left_eq box21995_13_gram222_right_eq box21995_13_gram223_checked box21995_13_gram226_checked

def box21995_13_gram214 : Tree 12 := .split 0 0x0 0 5 (182108026146858) box21995_13_gram215 box21995_13_gram222
theorem box21995_13_gram214_checked : box21995_13_gram214.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram198_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram214_run box21995_13_gram214_left_eq box21995_13_gram214_right_eq box21995_13_gram215_checked box21995_13_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
