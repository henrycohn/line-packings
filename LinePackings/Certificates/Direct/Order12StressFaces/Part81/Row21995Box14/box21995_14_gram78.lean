module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram66_right.bind (run row21995Orientation.signs 5 0x71207032321021505310))).map Grid.toRows)
private def box21995_14_gram78_run0 : Option (Grid 12) := box21995_14_gram78_run0Rows.map Grid.ofRows
private theorem box21995_14_gram78_run0_eq : (box21995_14_gram66_right.bind (run row21995Orientation.signs 5 0x71207032321021505310)) = box21995_14_gram78_run0 := by decide +kernel

private theorem box21995_14_gram78_run : box21995_14_gram66_right.bind (run row21995Orientation.signs 5 0x71207032321021505310) = box21995_14_gram78_run0 :=
  box21995_14_gram78_run0_eq

private def box21995_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram78_run0 0 0 1 11 (77435648440008) false).map Grid.toRows)
private def box21995_14_gram78_left : Option (Grid 12) := box21995_14_gram78_leftRows.map Grid.ofRows
private theorem box21995_14_gram78_left_eq : splitChild? row21995Orientation.signs box21995_14_gram78_run0 0 0 1 11 (77435648440008) false = box21995_14_gram78_left := by decide +kernel

private def box21995_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram78_run0 0 0 1 11 (77435648440008) true).map Grid.toRows)
private def box21995_14_gram78_right : Option (Grid 12) := box21995_14_gram78_rightRows.map Grid.ofRows
private theorem box21995_14_gram78_right_eq : splitChild? row21995Orientation.signs box21995_14_gram78_run0 0 0 1 11 (77435648440008) true = box21995_14_gram78_right := by decide +kernel

private def box21995_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram78_left.bind (run row21995Orientation.signs 3 0x54b1b460b051))).map Grid.toRows)
private def box21995_14_gram79_run0 : Option (Grid 12) := box21995_14_gram79_run0Rows.map Grid.ofRows
private theorem box21995_14_gram79_run0_eq : (box21995_14_gram78_left.bind (run row21995Orientation.signs 3 0x54b1b460b051)) = box21995_14_gram79_run0 := by decide +kernel

private theorem box21995_14_gram79_run : box21995_14_gram78_left.bind (run row21995Orientation.signs 3 0x54b1b460b051) = box21995_14_gram79_run0 :=
  box21995_14_gram79_run0_eq

private def box21995_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram79_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram79_left : Option (Grid 12) := box21995_14_gram79_leftRows.map Grid.ofRows
private theorem box21995_14_gram79_left_eq : splitChild? row21995Orientation.signs box21995_14_gram79_run0 0 0 0 5 (182474960625252) false = box21995_14_gram79_left := by decide +kernel

private def box21995_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram79_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram79_right : Option (Grid 12) := box21995_14_gram79_rightRows.map Grid.ofRows
private theorem box21995_14_gram79_right_eq : splitChild? row21995Orientation.signs box21995_14_gram79_run0 0 0 0 5 (182474960625252) true = box21995_14_gram79_right := by decide +kernel

private def box21995_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram79_left.bind (run row21995Orientation.signs 32 0x84ba40b1b48194b0b46084ba40b1b481b460946084ba40b1b481b46084ba40b1b481b46084ba40b1b481b4a0b46084ba40b1b4a0b46084b140b18491b4a0b4609460a0b140b1b4a0b46084a7a164a0b140b1a6b0b4a0b690b460a1649083a8b174b1a0b140b1b781a6b091b061b0b4a0b690a1b8a1b598b39083a832a5327132a2b1a0b17120b3103210a3b8a1b898b382538053a8b2a3b2a0b2b351b251b051405121505310))).map Grid.toRows)
private def box21995_14_gram80_run0 : Option (Grid 12) := box21995_14_gram80_run0Rows.map Grid.ofRows
private theorem box21995_14_gram80_run0_eq : (box21995_14_gram79_left.bind (run row21995Orientation.signs 32 0x84ba40b1b48194b0b46084ba40b1b481b460946084ba40b1b481b46084ba40b1b481b46084ba40b1b481b4a0b46084ba40b1b4a0b46084b140b18491b4a0b4609460a0b140b1b4a0b46084a7a164a0b140b1a6b0b4a0b690b460a1649083a8b174b1a0b140b1b781a6b091b061b0b4a0b690a1b8a1b598b39083a832a5327132a2b1a0b17120b3103210a3b8a1b898b382538053a8b2a3b2a0b2b351b251b051405121505310)) = box21995_14_gram80_run0 := by decide +kernel

private def box21995_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram80_run0.bind (run row21995Orientation.signs 32 0x84ba40b1b48194b0b46084ba40b1b481b460946084ba40b1b481b46084ba40b1b481b46084ba40b1b481b4a0b46084ba40b1b4a0b46084b140b18491b4a0b4609460a0b140b1b4a0b46084a7a164a0b140b1a6b0b4a0b690b460a1649083a8b174b1a0b140b1))).map Grid.toRows)
private def box21995_14_gram80_run32 : Option (Grid 12) := box21995_14_gram80_run32Rows.map Grid.ofRows
private theorem box21995_14_gram80_run32_eq : (box21995_14_gram80_run0.bind (run row21995Orientation.signs 32 0x84ba40b1b48194b0b46084ba40b1b481b460946084ba40b1b481b46084ba40b1b481b46084ba40b1b481b4a0b46084ba40b1b4a0b46084b140b18491b4a0b4609460a0b140b1b4a0b46084a7a164a0b140b1a6b0b4a0b690b460a1649083a8b174b1a0b140b1)) = box21995_14_gram80_run32 := by decide +kernel

private def box21995_14_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram80_run32.bind (run row21995Orientation.signs 19 0x84ba40b1b48194b0b46084ba40b1b481b460946084ba40b1b481b46084ba40b1b481b46084ba))).map Grid.toRows)
private def box21995_14_gram80_run64 : Option (Grid 12) := box21995_14_gram80_run64Rows.map Grid.ofRows
private theorem box21995_14_gram80_run64_eq : (box21995_14_gram80_run32.bind (run row21995Orientation.signs 19 0x84ba40b1b48194b0b46084ba40b1b481b460946084ba40b1b481b46084ba40b1b481b46084ba)) = box21995_14_gram80_run64 := by decide +kernel

private theorem box21995_14_gram80_run : box21995_14_gram79_left.bind (run row21995Orientation.signs 83 0x84ba40b1b48194b0b46084ba40b1b481b460946084ba40b1b481b46084ba40b1b481b46084ba40b1b481b4a0b46084ba40b1b4a0b46084b140b18491b4a0b4609460a0b140b1b4a0b46084a7a164a0b140b1a6b0b4a0b690b460a1649083a8b174b1a0b140b1b781a6b091b061b0b4a0b690a1b8a1b598b39083a832a5327132a2b1a0b17120b3103210a3b8a1b898b382538053a8b2a3b2a0b2b351b251b051405121505310) = box21995_14_gram80_run64 :=
  run_from_eq row21995Orientation.signs 32 51 0x84ba40b1b48194b0b46084ba40b1b481b460946084ba40b1b481b46084ba40b1b481b46084ba40b1b481b4a0b46084ba40b1b4a0b46084b140b18491b4a0b4609460a0b140b1b4a0b46084a7a164a0b140b1a6b0b4a0b690b460a1649083a8b174b1a0b140b1b781a6b091b061b0b4a0b690a1b8a1b598b39083a832a5327132a2b1a0b17120b3103210a3b8a1b898b382538053a8b2a3b2a0b2b351b251b051405121505310 box21995_14_gram80_run0_eq (run_from_eq row21995Orientation.signs 32 19 0x84ba40b1b48194b0b46084ba40b1b481b460946084ba40b1b481b46084ba40b1b481b46084ba40b1b481b4a0b46084ba40b1b4a0b46084b140b18491b4a0b4609460a0b140b1b4a0b46084a7a164a0b140b1a6b0b4a0b690b460a1649083a8b174b1a0b140b1 box21995_14_gram80_run32_eq (box21995_14_gram80_run64_eq))

private def box21995_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram80_run64 0 0 1 11 (74732465874380) false).map Grid.toRows)
private def box21995_14_gram80_left : Option (Grid 12) := box21995_14_gram80_leftRows.map Grid.ofRows
private theorem box21995_14_gram80_left_eq : splitChild? row21995Orientation.signs box21995_14_gram80_run64 0 0 1 11 (74732465874380) false = box21995_14_gram80_left := by decide +kernel

private def box21995_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram80_run64 0 0 1 11 (74732465874380) true).map Grid.toRows)
private def box21995_14_gram80_right : Option (Grid 12) := box21995_14_gram80_rightRows.map Grid.ofRows
private theorem box21995_14_gram80_right_eq : splitChild? row21995Orientation.signs box21995_14_gram80_run64 0 0 1 11 (74732465874380) true = box21995_14_gram80_right := by decide +kernel

private def box21995_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram80_left.bind (run row21995Orientation.signs 25 0x32b9b26492649283b481423194b0b46094609840b640b31084ba43b842969283825384b140b1b481b351b251b05194b0b460))).map Grid.toRows)
private def box21995_14_gram81_run0 : Option (Grid 12) := box21995_14_gram81_run0Rows.map Grid.ofRows
private theorem box21995_14_gram81_run0_eq : (box21995_14_gram80_left.bind (run row21995Orientation.signs 25 0x32b9b26492649283b481423194b0b46094609840b640b31084ba43b842969283825384b140b1b481b351b251b05194b0b460)) = box21995_14_gram81_run0 := by decide +kernel

private theorem box21995_14_gram81_run : box21995_14_gram80_left.bind (run row21995Orientation.signs 25 0x32b9b26492649283b481423194b0b46094609840b640b31084ba43b842969283825384b140b1b481b351b251b05194b0b460) = box21995_14_gram81_run0 :=
  box21995_14_gram81_run0_eq

def box21995_14_gram81 : Tree 12 := .close 25 0x32b9b26492649283b481423194b0b46094609840b640b31084ba43b842969283825384b140b1b481b351b251b05194b0b460
private theorem box21995_14_gram81_checked : box21995_14_gram81.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram81_run (by decide +kernel)

private def box21995_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram80_right.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492838253a8b184b1b48194b0b49094609840b31084ba80b498b3908384b140b1b481b351b05194b0b46094609840))).map Grid.toRows)
private def box21995_14_gram82_run0 : Option (Grid 12) := box21995_14_gram82_run0Rows.map Grid.ofRows
private theorem box21995_14_gram82_run0_eq : (box21995_14_gram80_right.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492838253a8b184b1b48194b0b49094609840b31084ba80b498b3908384b140b1b481b351b05194b0b46094609840)) = box21995_14_gram82_run0 := by decide +kernel

private def box21995_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram82_run0.bind (run row21995Orientation.signs 3 0x843282418231))).map Grid.toRows)
private def box21995_14_gram82_run32 : Option (Grid 12) := box21995_14_gram82_run32Rows.map Grid.ofRows
private theorem box21995_14_gram82_run32_eq : (box21995_14_gram82_run0.bind (run row21995Orientation.signs 3 0x843282418231)) = box21995_14_gram82_run32 := by decide +kernel

private theorem box21995_14_gram82_run : box21995_14_gram80_right.bind (run row21995Orientation.signs 35 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492838253a8b184b1b48194b0b49094609840b31084ba80b498b3908384b140b1b481b351b05194b0b46094609840) = box21995_14_gram82_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492838253a8b184b1b48194b0b49094609840b31084ba80b498b3908384b140b1b481b351b05194b0b46094609840 box21995_14_gram82_run0_eq (box21995_14_gram82_run32_eq)

def box21995_14_gram82 : Tree 12 := .close 35 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492838253a8b184b1b48194b0b49094609840b31084ba80b498b3908384b140b1b481b351b05194b0b46094609840
private theorem box21995_14_gram82_checked : box21995_14_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram82_run (by decide +kernel)

def box21995_14_gram80 : Tree 12 := .split 83 0x84ba40b1b48194b0b46084ba40b1b481b460946084ba40b1b481b46084ba40b1b481b46084ba40b1b481b4a0b46084ba40b1b4a0b46084b140b18491b4a0b4609460a0b140b1b4a0b46084a7a164a0b140b1a6b0b4a0b690b460a1649083a8b174b1a0b140b1b781a6b091b061b0b4a0b690a1b8a1b598b39083a832a5327132a2b1a0b17120b3103210a3b8a1b898b382538053a8b2a3b2a0b2b351b251b051405121505310 1 11 (74732465874380) box21995_14_gram81 box21995_14_gram82
private theorem box21995_14_gram80_checked : box21995_14_gram80.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram80_run box21995_14_gram80_left_eq box21995_14_gram80_right_eq box21995_14_gram81_checked box21995_14_gram82_checked

private def box21995_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram79_right.bind (run row21995Orientation.signs 32 0x219661b4926492a3a2439143a342b4814381a2414231432191b061b0b690b4909460b64084ba81ba43b8a1b84296a1b481b49283908340b1b48194b0b4909460984084baa8b184b140b1b48194b0b490946084baa16440b1b481a6b094b0b4a0b46084ba84b140b18491b4a0b46084a774b140b1b78191b061b0b4a0b690b460946090837132a8b140b1b4a0b690a1b5738598b390838253a532a2b1a0b1b3103210a3b8a1b898b38053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram83_run0 : Option (Grid 12) := box21995_14_gram83_run0Rows.map Grid.ofRows
private theorem box21995_14_gram83_run0_eq : (box21995_14_gram79_right.bind (run row21995Orientation.signs 32 0x219661b4926492a3a2439143a342b4814381a2414231432191b061b0b690b4909460b64084ba81ba43b8a1b84296a1b481b49283908340b1b48194b0b4909460984084baa8b184b140b1b48194b0b490946084baa16440b1b481a6b094b0b4a0b46084ba84b140b18491b4a0b46084a774b140b1b78191b061b0b4a0b690b460946090837132a8b140b1b4a0b690a1b5738598b390838253a532a2b1a0b1b3103210a3b8a1b898b38053a8b2a0b2b351b251b05121505310)) = box21995_14_gram83_run0 := by decide +kernel

private def box21995_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram83_run0.bind (run row21995Orientation.signs 32 0x219661b4926492a3a2439143a342b4814381a2414231432191b061b0b690b4909460b64084ba81ba43b8a1b84296a1b481b49283908340b1b48194b0b4909460984084baa8b184b140b1b48194b0b490946084baa16440b1b481a6b094b0b4a0b46084ba84b140b18491b4a0b46084a774b140b1b78191b0))).map Grid.toRows)
private def box21995_14_gram83_run32 : Option (Grid 12) := box21995_14_gram83_run32Rows.map Grid.ofRows
private theorem box21995_14_gram83_run32_eq : (box21995_14_gram83_run0.bind (run row21995Orientation.signs 32 0x219661b4926492a3a2439143a342b4814381a2414231432191b061b0b690b4909460b64084ba81ba43b8a1b84296a1b481b49283908340b1b48194b0b4909460984084baa8b184b140b1b48194b0b490946084baa16440b1b481a6b094b0b4a0b46084ba84b140b18491b4a0b46084a774b140b1b78191b0)) = box21995_14_gram83_run32 := by decide +kernel

private def box21995_14_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram83_run32.bind (run row21995Orientation.signs 28 0x219661b4926492a3a2439143a342b4814381a2414231432191b061b0b690b4909460b64084ba81ba43b8a1b84296a1b481b49283908340b1))).map Grid.toRows)
private def box21995_14_gram83_run64 : Option (Grid 12) := box21995_14_gram83_run64Rows.map Grid.ofRows
private theorem box21995_14_gram83_run64_eq : (box21995_14_gram83_run32.bind (run row21995Orientation.signs 28 0x219661b4926492a3a2439143a342b4814381a2414231432191b061b0b690b4909460b64084ba81ba43b8a1b84296a1b481b49283908340b1)) = box21995_14_gram83_run64 := by decide +kernel

private theorem box21995_14_gram83_run : box21995_14_gram79_right.bind (run row21995Orientation.signs 92 0x219661b4926492a3a2439143a342b4814381a2414231432191b061b0b690b4909460b64084ba81ba43b8a1b84296a1b481b49283908340b1b48194b0b4909460984084baa8b184b140b1b48194b0b490946084baa16440b1b481a6b094b0b4a0b46084ba84b140b18491b4a0b46084a774b140b1b78191b061b0b4a0b690b460946090837132a8b140b1b4a0b690a1b5738598b390838253a532a2b1a0b1b3103210a3b8a1b898b38053a8b2a0b2b351b251b05121505310) = box21995_14_gram83_run64 :=
  run_from_eq row21995Orientation.signs 32 60 0x219661b4926492a3a2439143a342b4814381a2414231432191b061b0b690b4909460b64084ba81ba43b8a1b84296a1b481b49283908340b1b48194b0b4909460984084baa8b184b140b1b48194b0b490946084baa16440b1b481a6b094b0b4a0b46084ba84b140b18491b4a0b46084a774b140b1b78191b061b0b4a0b690b460946090837132a8b140b1b4a0b690a1b5738598b390838253a532a2b1a0b1b3103210a3b8a1b898b38053a8b2a0b2b351b251b05121505310 box21995_14_gram83_run0_eq (run_from_eq row21995Orientation.signs 32 28 0x219661b4926492a3a2439143a342b4814381a2414231432191b061b0b690b4909460b64084ba81ba43b8a1b84296a1b481b49283908340b1b48194b0b4909460984084baa8b184b140b1b48194b0b490946084baa16440b1b481a6b094b0b4a0b46084ba84b140b18491b4a0b46084a774b140b1b78191b0 box21995_14_gram83_run32_eq (box21995_14_gram83_run64_eq))

def box21995_14_gram83 : Tree 12 := .close 92 0x219661b4926492a3a2439143a342b4814381a2414231432191b061b0b690b4909460b64084ba81ba43b8a1b84296a1b481b49283908340b1b48194b0b4909460984084baa8b184b140b1b48194b0b490946084baa16440b1b481a6b094b0b4a0b46084ba84b140b18491b4a0b46084a774b140b1b78191b061b0b4a0b690b460946090837132a8b140b1b4a0b690a1b5738598b390838253a532a2b1a0b1b3103210a3b8a1b898b38053a8b2a0b2b351b251b05121505310
private theorem box21995_14_gram83_checked : box21995_14_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram83_run (by decide +kernel)

def box21995_14_gram79 : Tree 12 := .split 3 0x54b1b460b051 0 5 (182474960625252) box21995_14_gram80 box21995_14_gram83
private theorem box21995_14_gram79_checked : box21995_14_gram79.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram79_run box21995_14_gram79_left_eq box21995_14_gram79_right_eq box21995_14_gram80_checked box21995_14_gram83_checked

private def box21995_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram78_right.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_14_gram84_run0 : Option (Grid 12) := box21995_14_gram84_run0Rows.map Grid.ofRows
private theorem box21995_14_gram84_run0_eq : (box21995_14_gram78_right.bind (run row21995Orientation.signs 1 0x7385)) = box21995_14_gram84_run0 := by decide +kernel

private theorem box21995_14_gram84_run : box21995_14_gram78_right.bind (run row21995Orientation.signs 1 0x7385) = box21995_14_gram84_run0 :=
  box21995_14_gram84_run0_eq

private def box21995_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram84_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram84_left : Option (Grid 12) := box21995_14_gram84_leftRows.map Grid.ofRows
private theorem box21995_14_gram84_left_eq : splitChild? row21995Orientation.signs box21995_14_gram84_run0 0 0 0 5 (182474960625252) false = box21995_14_gram84_left := by decide +kernel

private def box21995_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram84_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram84_right : Option (Grid 12) := box21995_14_gram84_rightRows.map Grid.ofRows
private theorem box21995_14_gram84_right_eq : splitChild? row21995Orientation.signs box21995_14_gram84_run0 0 0 0 5 (182474960625252) true = box21995_14_gram84_right := by decide +kernel

private def box21995_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram84_left.bind (run row21995Orientation.signs 32 0xa164a0b14051a6b0a16454b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b061b0b690a1b8a8b7a1b59083a532a2b1a0b1b781a1b8a187a1b598b3a53271327120b31032108053a8b2a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram85_run0 : Option (Grid 12) := box21995_14_gram85_run0Rows.map Grid.ofRows
private theorem box21995_14_gram85_run0_eq : (box21995_14_gram84_left.bind (run row21995Orientation.signs 32 0xa164a0b14051a6b0a16454b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b061b0b690a1b8a8b7a1b59083a532a2b1a0b1b781a1b8a187a1b598b3a53271327120b31032108053a8b2a3b2a0b2b351b251b05121505310)) = box21995_14_gram85_run0 := by decide +kernel

private def box21995_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram85_run0.bind (run row21995Orientation.signs 21 0xa164a0b14051a6b0a16454b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1))).map Grid.toRows)
private def box21995_14_gram85_run32 : Option (Grid 12) := box21995_14_gram85_run32Rows.map Grid.ofRows
private theorem box21995_14_gram85_run32_eq : (box21995_14_gram85_run0.bind (run row21995Orientation.signs 21 0xa164a0b14051a6b0a16454b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1)) = box21995_14_gram85_run32 := by decide +kernel

private theorem box21995_14_gram85_run : box21995_14_gram84_left.bind (run row21995Orientation.signs 53 0xa164a0b14051a6b0a16454b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b061b0b690a1b8a8b7a1b59083a532a2b1a0b1b781a1b8a187a1b598b3a53271327120b31032108053a8b2a3b2a0b2b351b251b05121505310) = box21995_14_gram85_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xa164a0b14051a6b0a16454b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b061b0b690a1b8a8b7a1b59083a532a2b1a0b1b781a1b8a187a1b598b3a53271327120b31032108053a8b2a3b2a0b2b351b251b05121505310 box21995_14_gram85_run0_eq (box21995_14_gram85_run32_eq)

private def box21995_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram85_run32 0 0 1 11 (80138831005636) false).map Grid.toRows)
private def box21995_14_gram85_left : Option (Grid 12) := box21995_14_gram85_leftRows.map Grid.ofRows
private theorem box21995_14_gram85_left_eq : splitChild? row21995Orientation.signs box21995_14_gram85_run32 0 0 1 11 (80138831005636) false = box21995_14_gram85_left := by decide +kernel

private def box21995_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram85_run32 0 0 1 11 (80138831005636) true).map Grid.toRows)
private def box21995_14_gram85_right : Option (Grid 12) := box21995_14_gram85_rightRows.map Grid.ofRows
private theorem box21995_14_gram85_right_eq : splitChild? row21995Orientation.signs box21995_14_gram85_run32 0 0 1 11 (80138831005636) true = box21995_14_gram85_right := by decide +kernel

private def box21995_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram85_left.bind (run row21995Orientation.signs 32 0xb261b251b621b69021303210219661a49264a6b142b160b1b48194b061b0b690946084baa1b8429661a4a164a6b184b160b140b1b4a194b0b4a0b490946084ba81ba61a4a164a8b1a0b140b1b4a1a6b094b091b061b0b4a0b690b4909460a164a0b392839083a0b140b1a6b061b0b4a0b690b460a3b8a16498b39083a0b140b1a6b061b0b4a0b690b460b310a1b8a16498b3825361b2a0b140b1b351b251b051a6b0b4a0b460))).map Grid.toRows)
private def box21995_14_gram86_run0 : Option (Grid 12) := box21995_14_gram86_run0Rows.map Grid.ofRows
private theorem box21995_14_gram86_run0_eq : (box21995_14_gram85_left.bind (run row21995Orientation.signs 32 0xb261b251b621b69021303210219661a49264a6b142b160b1b48194b061b0b690946084baa1b8429661a4a164a6b184b160b140b1b4a194b0b4a0b490946084ba81ba61a4a164a8b1a0b140b1b4a1a6b094b091b061b0b4a0b690b4909460a164a0b392839083a0b140b1a6b061b0b4a0b690b460a3b8a16498b39083a0b140b1a6b061b0b4a0b690b460b310a1b8a16498b3825361b2a0b140b1b351b251b051a6b0b4a0b460)) = box21995_14_gram86_run0 := by decide +kernel

private def box21995_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram86_run0.bind (run row21995Orientation.signs 32 0xb261b251b621b69021303210219661a49264a6b142b160b1b48194b061b0b690946084baa1b8429661a4a164a6b184b160b140b1b4a194b0b4a0b490946084ba81ba61a4a164a8b1a0b140b1b4a1a6b094b091b061b0b4a0b690b4909460a164a0b392839083))).map Grid.toRows)
private def box21995_14_gram86_run32 : Option (Grid 12) := box21995_14_gram86_run32Rows.map Grid.ofRows
private theorem box21995_14_gram86_run32_eq : (box21995_14_gram86_run0.bind (run row21995Orientation.signs 32 0xb261b251b621b69021303210219661a49264a6b142b160b1b48194b061b0b690946084baa1b8429661a4a164a6b184b160b140b1b4a194b0b4a0b490946084ba81ba61a4a164a8b1a0b140b1b4a1a6b094b091b061b0b4a0b690b4909460a164a0b392839083)) = box21995_14_gram86_run32 := by decide +kernel

private def box21995_14_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram86_run32.bind (run row21995Orientation.signs 19 0xb261b251b621b69021303210219661a49264a6b142b160b1b48194b061b0b690946084baa1b8))).map Grid.toRows)
private def box21995_14_gram86_run64 : Option (Grid 12) := box21995_14_gram86_run64Rows.map Grid.ofRows
private theorem box21995_14_gram86_run64_eq : (box21995_14_gram86_run32.bind (run row21995Orientation.signs 19 0xb261b251b621b69021303210219661a49264a6b142b160b1b48194b061b0b690946084baa1b8)) = box21995_14_gram86_run64 := by decide +kernel

private theorem box21995_14_gram86_run : box21995_14_gram85_left.bind (run row21995Orientation.signs 83 0xb261b251b621b69021303210219661a49264a6b142b160b1b48194b061b0b690946084baa1b8429661a4a164a6b184b160b140b1b4a194b0b4a0b490946084ba81ba61a4a164a8b1a0b140b1b4a1a6b094b091b061b0b4a0b690b4909460a164a0b392839083a0b140b1a6b061b0b4a0b690b460a3b8a16498b39083a0b140b1a6b061b0b4a0b690b460b310a1b8a16498b3825361b2a0b140b1b351b251b051a6b0b4a0b460) = box21995_14_gram86_run64 :=
  run_from_eq row21995Orientation.signs 32 51 0xb261b251b621b69021303210219661a49264a6b142b160b1b48194b061b0b690946084baa1b8429661a4a164a6b184b160b140b1b4a194b0b4a0b490946084ba81ba61a4a164a8b1a0b140b1b4a1a6b094b091b061b0b4a0b690b4909460a164a0b392839083a0b140b1a6b061b0b4a0b690b460a3b8a16498b39083a0b140b1a6b061b0b4a0b690b460b310a1b8a16498b3825361b2a0b140b1b351b251b051a6b0b4a0b460 box21995_14_gram86_run0_eq (run_from_eq row21995Orientation.signs 32 19 0xb261b251b621b69021303210219661a49264a6b142b160b1b48194b061b0b690946084baa1b8429661a4a164a6b184b160b140b1b4a194b0b4a0b490946084ba81ba61a4a164a8b1a0b140b1b4a1a6b094b091b061b0b4a0b690b4909460a164a0b392839083 box21995_14_gram86_run32_eq (box21995_14_gram86_run64_eq))

def box21995_14_gram86 : Tree 12 := .close 83 0xb261b251b621b69021303210219661a49264a6b142b160b1b48194b061b0b690946084baa1b8429661a4a164a6b184b160b140b1b4a194b0b4a0b490946084ba81ba61a4a164a8b1a0b140b1b4a1a6b094b091b061b0b4a0b690b4909460a164a0b392839083a0b140b1a6b061b0b4a0b690b460a3b8a16498b39083a0b140b1a6b061b0b4a0b690b460b310a1b8a16498b3825361b2a0b140b1b351b251b051a6b0b4a0b460
private theorem box21995_14_gram86_checked : box21995_14_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram86_run (by decide +kernel)

private def box21995_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram85_right.bind (run row21995Orientation.signs 32 0x843282b142b1b481b26182414321b64084ba81baa1b84296a1b481b461b4b48194b0b4909460b64084baa8b140b1b48194b0b490946084ba40b1b48194b0b4a0b46084ba84b1a0b140b1b4a1b460a16440b1b4a18491a6b091b061b0b690b460a164a0b39283908361b2a0b140b1a6b0b4a0b690b460a3b884a7a16498b39083a0b140b1a6b0b4a0b690b4609460b310a1b8a16498b3825361b2a8b174b1a0b140b1b351b251b051a6b0))).map Grid.toRows)
private def box21995_14_gram87_run0 : Option (Grid 12) := box21995_14_gram87_run0Rows.map Grid.ofRows
private theorem box21995_14_gram87_run0_eq : (box21995_14_gram85_right.bind (run row21995Orientation.signs 32 0x843282b142b1b481b26182414321b64084ba81baa1b84296a1b481b461b4b48194b0b4909460b64084baa8b140b1b48194b0b490946084ba40b1b48194b0b4a0b46084ba84b1a0b140b1b4a1b460a16440b1b4a18491a6b091b061b0b690b460a164a0b39283908361b2a0b140b1a6b0b4a0b690b460a3b884a7a16498b39083a0b140b1a6b0b4a0b690b4609460b310a1b8a16498b3825361b2a8b174b1a0b140b1b351b251b051a6b0)) = box21995_14_gram87_run0 := by decide +kernel

private def box21995_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram87_run0.bind (run row21995Orientation.signs 32 0x843282b142b1b481b26182414321b64084ba81baa1b84296a1b481b461b4b48194b0b4909460b64084baa8b140b1b48194b0b490946084ba40b1b48194b0b4a0b46084ba84b1a0b140b1b4a1b460a16440b1b4a18491a6b091b061b0b690b460a164a0b39283908361b2))).map Grid.toRows)
private def box21995_14_gram87_run32 : Option (Grid 12) := box21995_14_gram87_run32Rows.map Grid.ofRows
private theorem box21995_14_gram87_run32_eq : (box21995_14_gram87_run0.bind (run row21995Orientation.signs 32 0x843282b142b1b481b26182414321b64084ba81baa1b84296a1b481b461b4b48194b0b4909460b64084baa8b140b1b48194b0b490946084ba40b1b48194b0b4a0b46084ba84b1a0b140b1b4a1b460a16440b1b4a18491a6b091b061b0b690b460a164a0b39283908361b2)) = box21995_14_gram87_run32 := by decide +kernel

private def box21995_14_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram87_run32.bind (run row21995Orientation.signs 21 0x843282b142b1b481b26182414321b64084ba81baa1b84296a1b481b461b4b48194b0b4909460b64084ba))).map Grid.toRows)
private def box21995_14_gram87_run64 : Option (Grid 12) := box21995_14_gram87_run64Rows.map Grid.ofRows
private theorem box21995_14_gram87_run64_eq : (box21995_14_gram87_run32.bind (run row21995Orientation.signs 21 0x843282b142b1b481b26182414321b64084ba81baa1b84296a1b481b461b4b48194b0b4909460b64084ba)) = box21995_14_gram87_run64 := by decide +kernel

private theorem box21995_14_gram87_run : box21995_14_gram85_right.bind (run row21995Orientation.signs 85 0x843282b142b1b481b26182414321b64084ba81baa1b84296a1b481b461b4b48194b0b4909460b64084baa8b140b1b48194b0b490946084ba40b1b48194b0b4a0b46084ba84b1a0b140b1b4a1b460a16440b1b4a18491a6b091b061b0b690b460a164a0b39283908361b2a0b140b1a6b0b4a0b690b460a3b884a7a16498b39083a0b140b1a6b0b4a0b690b4609460b310a1b8a16498b3825361b2a8b174b1a0b140b1b351b251b051a6b0) = box21995_14_gram87_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0x843282b142b1b481b26182414321b64084ba81baa1b84296a1b481b461b4b48194b0b4909460b64084baa8b140b1b48194b0b490946084ba40b1b48194b0b4a0b46084ba84b1a0b140b1b4a1b460a16440b1b4a18491a6b091b061b0b690b460a164a0b39283908361b2a0b140b1a6b0b4a0b690b460a3b884a7a16498b39083a0b140b1a6b0b4a0b690b4609460b310a1b8a16498b3825361b2a8b174b1a0b140b1b351b251b051a6b0 box21995_14_gram87_run0_eq (run_from_eq row21995Orientation.signs 32 21 0x843282b142b1b481b26182414321b64084ba81baa1b84296a1b481b461b4b48194b0b4909460b64084baa8b140b1b48194b0b490946084ba40b1b48194b0b4a0b46084ba84b1a0b140b1b4a1b460a16440b1b4a18491a6b091b061b0b690b460a164a0b39283908361b2 box21995_14_gram87_run32_eq (box21995_14_gram87_run64_eq))

def box21995_14_gram87 : Tree 12 := .close 85 0x843282b142b1b481b26182414321b64084ba81baa1b84296a1b481b461b4b48194b0b4909460b64084baa8b140b1b48194b0b490946084ba40b1b48194b0b4a0b46084ba84b1a0b140b1b4a1b460a16440b1b4a18491a6b091b061b0b690b460a164a0b39283908361b2a0b140b1a6b0b4a0b690b460a3b884a7a16498b39083a0b140b1a6b0b4a0b690b4609460b310a1b8a16498b3825361b2a8b174b1a0b140b1b351b251b051a6b0
private theorem box21995_14_gram87_checked : box21995_14_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram85_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram87_run (by decide +kernel)

def box21995_14_gram85 : Tree 12 := .split 53 0xa164a0b14051a6b0a16454b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b0a164a0b1a6b061b0b690a1b8a8b7a1b59083a532a2b1a0b1b781a1b8a187a1b598b3a53271327120b31032108053a8b2a3b2a0b2b351b251b05121505310 1 11 (80138831005636) box21995_14_gram86 box21995_14_gram87
private theorem box21995_14_gram85_checked : box21995_14_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram85_run box21995_14_gram85_left_eq box21995_14_gram85_right_eq box21995_14_gram86_checked box21995_14_gram87_checked

private def box21995_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram84_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a0b140b1b4a0b460a1b884a7a8b1a0b140b1b4a0b460a1b8a8b7a164a0b140b1b781a6b061b0b690b460a1b8a8b79083713274b1a0b1b781b690b460738598b39083753271327120b3103210a1b8a187738598b38053a8b2a0b275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram88_run0 : Option (Grid 12) := box21995_14_gram88_run0Rows.map Grid.ofRows
private theorem box21995_14_gram88_run0_eq : (box21995_14_gram84_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a0b140b1b4a0b460a1b884a7a8b1a0b140b1b4a0b460a1b8a8b7a164a0b140b1b781a6b061b0b690b460a1b8a8b79083713274b1a0b1b781b690b460738598b39083753271327120b3103210a1b8a187738598b38053a8b2a0b275327132b351b251b051325021505310)) = box21995_14_gram88_run0 := by decide +kernel

private def box21995_14_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram88_run0.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a0b140b1b4a0b460a1b884a7a8b1a0b140b1b4a0b460a1b8a8b7a164a0b140b1b781a6b061b0b690b460))).map Grid.toRows)
private def box21995_14_gram88_run32 : Option (Grid 12) := box21995_14_gram88_run32Rows.map Grid.ofRows
private theorem box21995_14_gram88_run32_eq : (box21995_14_gram88_run0.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a0b140b1b4a0b460a1b884a7a8b1a0b140b1b4a0b460a1b8a8b7a164a0b140b1b781a6b061b0b690b460)) = box21995_14_gram88_run32 := by decide +kernel

private def box21995_14_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram88_run32.bind (run row21995Orientation.signs 3 0x40b1b4a0b460))).map Grid.toRows)
private def box21995_14_gram88_run64 : Option (Grid 12) := box21995_14_gram88_run64Rows.map Grid.ofRows
private theorem box21995_14_gram88_run64_eq : (box21995_14_gram88_run32.bind (run row21995Orientation.signs 3 0x40b1b4a0b460)) = box21995_14_gram88_run64 := by decide +kernel

private theorem box21995_14_gram88_run : box21995_14_gram84_right.bind (run row21995Orientation.signs 67 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a0b140b1b4a0b460a1b884a7a8b1a0b140b1b4a0b460a1b8a8b7a164a0b140b1b781a6b061b0b690b460a1b8a8b79083713274b1a0b1b781b690b460738598b39083753271327120b3103210a1b8a187738598b38053a8b2a0b275327132b351b251b051325021505310) = box21995_14_gram88_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a0b140b1b4a0b460a1b884a7a8b1a0b140b1b4a0b460a1b8a8b7a164a0b140b1b781a6b061b0b690b460a1b8a8b79083713274b1a0b1b781b690b460738598b39083753271327120b3103210a1b8a187738598b38053a8b2a0b275327132b351b251b051325021505310 box21995_14_gram88_run0_eq (run_from_eq row21995Orientation.signs 32 3 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a0b140b1b4a0b460a1b884a7a8b1a0b140b1b4a0b460a1b8a8b7a164a0b140b1b781a6b061b0b690b460 box21995_14_gram88_run32_eq (box21995_14_gram88_run64_eq))

private def box21995_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram88_run64 0 0 1 11 (80138831005636) false).map Grid.toRows)
private def box21995_14_gram88_left : Option (Grid 12) := box21995_14_gram88_leftRows.map Grid.ofRows
private theorem box21995_14_gram88_left_eq : splitChild? row21995Orientation.signs box21995_14_gram88_run64 0 0 1 11 (80138831005636) false = box21995_14_gram88_left := by decide +kernel

private def box21995_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram88_run64 0 0 1 11 (80138831005636) true).map Grid.toRows)
private def box21995_14_gram88_right : Option (Grid 12) := box21995_14_gram88_rightRows.map Grid.ofRows
private theorem box21995_14_gram88_right_eq : splitChild? row21995Orientation.signs box21995_14_gram88_run64 0 0 1 11 (80138831005636) true = box21995_14_gram88_right := by decide +kernel

private def box21995_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram88_left.bind (run row21995Orientation.signs 32 0xa253a24343a2a342a5b143214296a16492838253a6b094b061b0b4a0b690a3b898b3a2b3a0b3908342b1a0b140b1b4a0b460b310a3b8a1b8a16498b3a0b140b1b351b051a6b0))).map Grid.toRows)
private def box21995_14_gram89_run0 : Option (Grid 12) := box21995_14_gram89_run0Rows.map Grid.ofRows
private theorem box21995_14_gram89_run0_eq : (box21995_14_gram88_left.bind (run row21995Orientation.signs 32 0xa253a24343a2a342a5b143214296a16492838253a6b094b061b0b4a0b690a3b898b3a2b3a0b3908342b1a0b140b1b4a0b460b310a3b8a1b8a16498b3a0b140b1b351b051a6b0)) = box21995_14_gram89_run0 := by decide +kernel

private def box21995_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram89_run0.bind (run row21995Orientation.signs 3 0xa253a24343a2))).map Grid.toRows)
private def box21995_14_gram89_run32 : Option (Grid 12) := box21995_14_gram89_run32Rows.map Grid.ofRows
private theorem box21995_14_gram89_run32_eq : (box21995_14_gram89_run0.bind (run row21995Orientation.signs 3 0xa253a24343a2)) = box21995_14_gram89_run32 := by decide +kernel

private theorem box21995_14_gram89_run : box21995_14_gram88_left.bind (run row21995Orientation.signs 35 0xa253a24343a2a342a5b143214296a16492838253a6b094b061b0b4a0b690a3b898b3a2b3a0b3908342b1a0b140b1b4a0b460b310a3b8a1b8a16498b3a0b140b1b351b051a6b0) = box21995_14_gram89_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xa253a24343a2a342a5b143214296a16492838253a6b094b061b0b4a0b690a3b898b3a2b3a0b3908342b1a0b140b1b4a0b460b310a3b8a1b8a16498b3a0b140b1b351b051a6b0 box21995_14_gram89_run0_eq (box21995_14_gram89_run32_eq)

def box21995_14_gram89 : Tree 12 := .close 35 0xa253a24343a2a342a5b143214296a16492838253a6b094b061b0b4a0b690a3b898b3a2b3a0b3908342b1a0b140b1b4a0b460b310a3b8a1b8a16498b3a0b140b1b351b051a6b0
private theorem box21995_14_gram89_checked : box21995_14_gram89.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram88_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram89_run (by decide +kernel)

private def box21995_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram88_right.bind (run row21995Orientation.signs 32 0x504254b140b1b481b490946084ba429640b1b48194b0b4a0b490946084baa0b39283908340b194b0b4a0b4909460a3b898b3a0b3908340b194b0b4a0b460b310a3b898b38253a0b140b18491b351b05191b0b4a0b4609460))).map Grid.toRows)
private def box21995_14_gram90_run0 : Option (Grid 12) := box21995_14_gram90_run0Rows.map Grid.ofRows
private theorem box21995_14_gram90_run0_eq : (box21995_14_gram88_right.bind (run row21995Orientation.signs 32 0x504254b140b1b481b490946084ba429640b1b48194b0b4a0b490946084baa0b39283908340b194b0b4a0b4909460a3b898b3a0b3908340b194b0b4a0b460b310a3b898b38253a0b140b18491b351b05191b0b4a0b4609460)) = box21995_14_gram90_run0 := by decide +kernel

private def box21995_14_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram90_run0.bind (run row21995Orientation.signs 12 0x504254b140b1b481b490946084ba429640b1b48194b0b4a0))).map Grid.toRows)
private def box21995_14_gram90_run32 : Option (Grid 12) := box21995_14_gram90_run32Rows.map Grid.ofRows
private theorem box21995_14_gram90_run32_eq : (box21995_14_gram90_run0.bind (run row21995Orientation.signs 12 0x504254b140b1b481b490946084ba429640b1b48194b0b4a0)) = box21995_14_gram90_run32 := by decide +kernel

private theorem box21995_14_gram90_run : box21995_14_gram88_right.bind (run row21995Orientation.signs 44 0x504254b140b1b481b490946084ba429640b1b48194b0b4a0b490946084baa0b39283908340b194b0b4a0b4909460a3b898b3a0b3908340b194b0b4a0b460b310a3b898b38253a0b140b18491b351b05191b0b4a0b4609460) = box21995_14_gram90_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x504254b140b1b481b490946084ba429640b1b48194b0b4a0b490946084baa0b39283908340b194b0b4a0b4909460a3b898b3a0b3908340b194b0b4a0b460b310a3b898b38253a0b140b18491b351b05191b0b4a0b4609460 box21995_14_gram90_run0_eq (box21995_14_gram90_run32_eq)

def box21995_14_gram90 : Tree 12 := .close 44 0x504254b140b1b481b490946084ba429640b1b48194b0b4a0b490946084baa0b39283908340b194b0b4a0b4909460a3b898b3a0b3908340b194b0b4a0b460b310a3b898b38253a0b140b18491b351b05191b0b4a0b4609460
private theorem box21995_14_gram90_checked : box21995_14_gram90.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram90_run (by decide +kernel)

def box21995_14_gram88 : Tree 12 := .split 67 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0a0b140b1b4a0b460a1b884a7a8b1a0b140b1b4a0b460a1b8a8b7a164a0b140b1b781a6b061b0b690b460a1b8a8b79083713274b1a0b1b781b690b460738598b39083753271327120b3103210a1b8a187738598b38053a8b2a0b275327132b351b251b051325021505310 1 11 (80138831005636) box21995_14_gram89 box21995_14_gram90
private theorem box21995_14_gram88_checked : box21995_14_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram88_run box21995_14_gram88_left_eq box21995_14_gram88_right_eq box21995_14_gram89_checked box21995_14_gram90_checked

def box21995_14_gram84 : Tree 12 := .split 1 0x7385 0 5 (182474960625252) box21995_14_gram85 box21995_14_gram88
private theorem box21995_14_gram84_checked : box21995_14_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram78_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram84_run box21995_14_gram84_left_eq box21995_14_gram84_right_eq box21995_14_gram85_checked box21995_14_gram88_checked

def box21995_14_gram78 : Tree 12 := .split 5 0x71207032321021505310 1 11 (77435648440008) box21995_14_gram79 box21995_14_gram84
theorem box21995_14_gram78_checked : box21995_14_gram78.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram78_run box21995_14_gram78_left_eq box21995_14_gram78_right_eq box21995_14_gram79_checked box21995_14_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
