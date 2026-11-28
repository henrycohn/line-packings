module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_8_gram79_run : box21995_8_gram78_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram78_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram78_left

private def box21995_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram78_left 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box21995_8_gram79_left : Option (Grid 12) := box21995_8_gram79_leftRows.map Grid.ofRows
private theorem box21995_8_gram79_left_eq : splitChild? row21995Orientation.signs box21995_8_gram78_left 0 0 0 5 (174862264382303) false = box21995_8_gram79_left := by decide +kernel

private def box21995_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram78_left 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box21995_8_gram79_right : Option (Grid 12) := box21995_8_gram79_rightRows.map Grid.ofRows
private theorem box21995_8_gram79_right_eq : splitChild? row21995Orientation.signs box21995_8_gram78_left 0 0 0 5 (174862264382303) true = box21995_8_gram79_right := by decide +kernel

private def box21995_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram79_left.bind (run row21995Orientation.signs 32 0x21303210a8b77385b73275328132b78121307120321073858253b73275327132b251213032107385705375322130321073857532213032107385b35121505310))).map Grid.toRows)
private def box21995_8_gram80_run0 : Option (Grid 12) := box21995_8_gram80_run0Rows.map Grid.ofRows
private theorem box21995_8_gram80_run0_eq : (box21995_8_gram79_left.bind (run row21995Orientation.signs 32 0x21303210a8b77385b73275328132b78121307120321073858253b73275327132b251213032107385705375322130321073857532213032107385b35121505310)) = box21995_8_gram80_run0 := by decide +kernel

private theorem box21995_8_gram80_run : box21995_8_gram79_left.bind (run row21995Orientation.signs 32 0x21303210a8b77385b73275328132b78121307120321073858253b73275327132b251213032107385705375322130321073857532213032107385b35121505310) = box21995_8_gram80_run0 :=
  box21995_8_gram80_run0_eq

private def box21995_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram80_run0 0 0 1 11 (97339254233611) false).map Grid.toRows)
private def box21995_8_gram80_left : Option (Grid 12) := box21995_8_gram80_leftRows.map Grid.ofRows
private theorem box21995_8_gram80_left_eq : splitChild? row21995Orientation.signs box21995_8_gram80_run0 0 0 1 11 (97339254233611) false = box21995_8_gram80_left := by decide +kernel

private def box21995_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram80_run0 0 0 1 11 (97339254233611) true).map Grid.toRows)
private def box21995_8_gram80_right : Option (Grid 12) := box21995_8_gram80_rightRows.map Grid.ofRows
private theorem box21995_8_gram80_right_eq : splitChild? row21995Orientation.signs box21995_8_gram80_run0 0 0 1 11 (97339254233611) true = box21995_8_gram80_right := by decide +kernel

private def box21995_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram80_left.bind (run row21995Orientation.signs 32 0x71baa18771b5a1647532b781b751a6b071baa1b8a8b7a187a0877385a16480537053b73275327132703285b1a091b781a6b071baa8b7a0877385a16481538053705361b2b732753285b1a6b091b0b690b310a8b7a0877385815380537053a8b2a0b2b73285b182b1b781b351b251b051))).map Grid.toRows)
private def box21995_8_gram81_run0 : Option (Grid 12) := box21995_8_gram81_run0Rows.map Grid.ofRows
private theorem box21995_8_gram81_run0_eq : (box21995_8_gram80_left.bind (run row21995Orientation.signs 32 0x71baa18771b5a1647532b781b751a6b071baa1b8a8b7a187a0877385a16480537053b73275327132703285b1a091b781a6b071baa8b7a0877385a16481538053705361b2b732753285b1a6b091b0b690b310a8b7a0877385815380537053a8b2a0b2b73285b182b1b781b351b251b051)) = box21995_8_gram81_run0 := by decide +kernel

private def box21995_8_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram81_run0.bind (run row21995Orientation.signs 24 0x71baa18771b5a1647532b781b751a6b071baa1b8a8b7a187a0877385a16480537053b73275327132703285b1a091b781))).map Grid.toRows)
private def box21995_8_gram81_run32 : Option (Grid 12) := box21995_8_gram81_run32Rows.map Grid.ofRows
private theorem box21995_8_gram81_run32_eq : (box21995_8_gram81_run0.bind (run row21995Orientation.signs 24 0x71baa18771b5a1647532b781b751a6b071baa1b8a8b7a187a0877385a16480537053b73275327132703285b1a091b781)) = box21995_8_gram81_run32 := by decide +kernel

private theorem box21995_8_gram81_run : box21995_8_gram80_left.bind (run row21995Orientation.signs 56 0x71baa18771b5a1647532b781b751a6b071baa1b8a8b7a187a0877385a16480537053b73275327132703285b1a091b781a6b071baa8b7a0877385a16481538053705361b2b732753285b1a6b091b0b690b310a8b7a0877385815380537053a8b2a0b2b73285b182b1b781b351b251b051) = box21995_8_gram81_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x71baa18771b5a1647532b781b751a6b071baa1b8a8b7a187a0877385a16480537053b73275327132703285b1a091b781a6b071baa8b7a0877385a16481538053705361b2b732753285b1a6b091b0b690b310a8b7a0877385815380537053a8b2a0b2b73285b182b1b781b351b251b051 box21995_8_gram81_run0_eq (box21995_8_gram81_run32_eq)

def box21995_8_gram81 : Tree 12 := .close 56 0x71baa18771b5a1647532b781b751a6b071baa1b8a8b7a187a0877385a16480537053b73275327132703285b1a091b781a6b071baa8b7a0877385a16481538053705361b2b732753285b1a6b091b0b690b310a8b7a0877385815380537053a8b2a0b2b73285b182b1b781b351b251b051
private theorem box21995_8_gram81_checked : box21995_8_gram81.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram81_run (by decide +kernel)

private def box21995_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram80_right.bind (run row21995Orientation.signs 32 0xb264b273b382b4627352b64275b142b1b781b481b281b4718271b751b45171ba73858475a1648253b7327532713285b18491b781547184517451a6b0841074ba71baa0877385a164815380537053b73275327132703285b154b1a891a091a6b0b460a187a0877385a16498b381538053705361b27532713285b1b321a6b091b0b690b310a8b7a0877385815380537053a0b2b732753285b1b351b251b051b321))).map Grid.toRows)
private def box21995_8_gram82_run0 : Option (Grid 12) := box21995_8_gram82_run0Rows.map Grid.ofRows
private theorem box21995_8_gram82_run0_eq : (box21995_8_gram80_right.bind (run row21995Orientation.signs 32 0xb264b273b382b4627352b64275b142b1b781b481b281b4718271b751b45171ba73858475a1648253b7327532713285b18491b781547184517451a6b0841074ba71baa0877385a164815380537053b73275327132703285b154b1a891a091a6b0b460a187a0877385a16498b381538053705361b27532713285b1b321a6b091b0b690b310a8b7a0877385815380537053a0b2b732753285b1b351b251b051b321)) = box21995_8_gram82_run0 := by decide +kernel

private def box21995_8_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram82_run0.bind (run row21995Orientation.signs 32 0xb264b273b382b4627352b64275b142b1b781b481b281b4718271b751b45171ba73858475a1648253b7327532713285b18491b781547184517451a6b0841074ba71baa0877385a164815380537053b73275327132703285b154b1a891a091a6b0))).map Grid.toRows)
private def box21995_8_gram82_run32 : Option (Grid 12) := box21995_8_gram82_run32Rows.map Grid.ofRows
private theorem box21995_8_gram82_run32_eq : (box21995_8_gram82_run0.bind (run row21995Orientation.signs 32 0xb264b273b382b4627352b64275b142b1b781b481b281b4718271b751b45171ba73858475a1648253b7327532713285b18491b781547184517451a6b0841074ba71baa0877385a164815380537053b73275327132703285b154b1a891a091a6b0)) = box21995_8_gram82_run32 := by decide +kernel

private def box21995_8_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram82_run32.bind (run row21995Orientation.signs 16 0xb264b273b382b4627352b64275b142b1b781b481b281b4718271b751b45171ba))).map Grid.toRows)
private def box21995_8_gram82_run64 : Option (Grid 12) := box21995_8_gram82_run64Rows.map Grid.ofRows
private theorem box21995_8_gram82_run64_eq : (box21995_8_gram82_run32.bind (run row21995Orientation.signs 16 0xb264b273b382b4627352b64275b142b1b781b481b281b4718271b751b45171ba)) = box21995_8_gram82_run64 := by decide +kernel

private theorem box21995_8_gram82_run : box21995_8_gram80_right.bind (run row21995Orientation.signs 80 0xb264b273b382b4627352b64275b142b1b781b481b281b4718271b751b45171ba73858475a1648253b7327532713285b18491b781547184517451a6b0841074ba71baa0877385a164815380537053b73275327132703285b154b1a891a091a6b0b460a187a0877385a16498b381538053705361b27532713285b1b321a6b091b0b690b310a8b7a0877385815380537053a0b2b732753285b1b351b251b051b321) = box21995_8_gram82_run64 :=
  run_from_eq row21995Orientation.signs 32 48 0xb264b273b382b4627352b64275b142b1b781b481b281b4718271b751b45171ba73858475a1648253b7327532713285b18491b781547184517451a6b0841074ba71baa0877385a164815380537053b73275327132703285b154b1a891a091a6b0b460a187a0877385a16498b381538053705361b27532713285b1b321a6b091b0b690b310a8b7a0877385815380537053a0b2b732753285b1b351b251b051b321 box21995_8_gram82_run0_eq (run_from_eq row21995Orientation.signs 32 16 0xb264b273b382b4627352b64275b142b1b781b481b281b4718271b751b45171ba73858475a1648253b7327532713285b18491b781547184517451a6b0841074ba71baa0877385a164815380537053b73275327132703285b154b1a891a091a6b0 box21995_8_gram82_run32_eq (box21995_8_gram82_run64_eq))

def box21995_8_gram82 : Tree 12 := .close 80 0xb264b273b382b4627352b64275b142b1b781b481b281b4718271b751b45171ba73858475a1648253b7327532713285b18491b781547184517451a6b0841074ba71baa0877385a164815380537053b73275327132703285b154b1a891a091a6b0b460a187a0877385a16498b381538053705361b27532713285b1b321a6b091b0b690b310a8b7a0877385815380537053a0b2b732753285b1b351b251b051b321
private theorem box21995_8_gram82_checked : box21995_8_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram80_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram82_run (by decide +kernel)

def box21995_8_gram80 : Tree 12 := .split 32 0x21303210a8b77385b73275328132b78121307120321073858253b73275327132b251213032107385705375322130321073857532213032107385b35121505310 1 11 (97339254233611) box21995_8_gram81 box21995_8_gram82
private theorem box21995_8_gram80_checked : box21995_8_gram80.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram80_run box21995_8_gram80_left_eq box21995_8_gram80_right_eq box21995_8_gram81_checked box21995_8_gram82_checked

private def box21995_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram79_right.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_8_gram83_run0 : Option (Grid 12) := box21995_8_gram83_run0Rows.map Grid.ofRows
private theorem box21995_8_gram83_run0_eq : (box21995_8_gram79_right.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_8_gram83_run0 := by decide +kernel

private theorem box21995_8_gram83_run : box21995_8_gram79_right.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_8_gram83_run0 :=
  box21995_8_gram83_run0_eq

private def box21995_8_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram83_run0 0 0 1 11 (97339254233611) false).map Grid.toRows)
private def box21995_8_gram83_left : Option (Grid 12) := box21995_8_gram83_leftRows.map Grid.ofRows
private theorem box21995_8_gram83_left_eq : splitChild? row21995Orientation.signs box21995_8_gram83_run0 0 0 1 11 (97339254233611) false = box21995_8_gram83_left := by decide +kernel

private def box21995_8_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram83_run0 0 0 1 11 (97339254233611) true).map Grid.toRows)
private def box21995_8_gram83_right : Option (Grid 12) := box21995_8_gram83_rightRows.map Grid.ofRows
private theorem box21995_8_gram83_right_eq : splitChild? row21995Orientation.signs box21995_8_gram83_run0 0 0 1 11 (97339254233611) true = box21995_8_gram83_right := by decide +kernel

private def box21995_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram83_left.bind (run row21995Orientation.signs 10 0x73857532738575327385753273857532738585b1))).map Grid.toRows)
private def box21995_8_gram84_run0 : Option (Grid 12) := box21995_8_gram84_run0Rows.map Grid.ofRows
private theorem box21995_8_gram84_run0_eq : (box21995_8_gram83_left.bind (run row21995Orientation.signs 10 0x73857532738575327385753273857532738585b1)) = box21995_8_gram84_run0 := by decide +kernel

private theorem box21995_8_gram84_run : box21995_8_gram83_left.bind (run row21995Orientation.signs 10 0x73857532738575327385753273857532738585b1) = box21995_8_gram84_run0 :=
  box21995_8_gram84_run0_eq

private def box21995_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram84_run0 0 0 0 5 (180237354702070) false).map Grid.toRows)
private def box21995_8_gram84_left : Option (Grid 12) := box21995_8_gram84_leftRows.map Grid.ofRows
private theorem box21995_8_gram84_left_eq : splitChild? row21995Orientation.signs box21995_8_gram84_run0 0 0 0 5 (180237354702070) false = box21995_8_gram84_left := by decide +kernel

private def box21995_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram84_run0 0 0 0 5 (180237354702070) true).map Grid.toRows)
private def box21995_8_gram84_right : Option (Grid 12) := box21995_8_gram84_rightRows.map Grid.ofRows
private theorem box21995_8_gram84_right_eq : splitChild? row21995Orientation.signs box21995_8_gram84_run0 0 0 0 5 (180237354702070) true = box21995_8_gram84_right := by decide +kernel

private def box21995_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram84_left.bind (run row21995Orientation.signs 32 0xb781b75171baa16461b275327132a6b0b690a0877385908380537053a8b2b732753285b182b1b7813210738598b38153a0b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram85_run0 : Option (Grid 12) := box21995_8_gram85_run0Rows.map Grid.ofRows
private theorem box21995_8_gram85_run0_eq : (box21995_8_gram84_left.bind (run row21995Orientation.signs 32 0xb781b75171baa16461b275327132a6b0b690a0877385908380537053a8b2b732753285b182b1b7813210738598b38153a0b2b73275327132b351b251b051325021505310)) = box21995_8_gram85_run0 := by decide +kernel

private def box21995_8_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram85_run0.bind (run row21995Orientation.signs 2 0xb781b751))).map Grid.toRows)
private def box21995_8_gram85_run32 : Option (Grid 12) := box21995_8_gram85_run32Rows.map Grid.ofRows
private theorem box21995_8_gram85_run32_eq : (box21995_8_gram85_run0.bind (run row21995Orientation.signs 2 0xb781b751)) = box21995_8_gram85_run32 := by decide +kernel

private theorem box21995_8_gram85_run : box21995_8_gram84_left.bind (run row21995Orientation.signs 34 0xb781b75171baa16461b275327132a6b0b690a0877385908380537053a8b2b732753285b182b1b7813210738598b38153a0b2b73275327132b351b251b051325021505310) = box21995_8_gram85_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xb781b75171baa16461b275327132a6b0b690a0877385908380537053a8b2b732753285b182b1b7813210738598b38153a0b2b73275327132b351b251b051325021505310 box21995_8_gram85_run0_eq (box21995_8_gram85_run32_eq)

def box21995_8_gram85 : Tree 12 := .close 34 0xb781b75171baa16461b275327132a6b0b690a0877385908380537053a8b2b732753285b182b1b7813210738598b38153a0b2b73275327132b351b251b051325021505310
private theorem box21995_8_gram85_checked : box21995_8_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram84_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram85_run (by decide +kernel)

private def box21995_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram84_right.bind (run row21995Orientation.signs 32 0xb74174bab4a7713274b1b781b751b46074ba71ba7385a16461b2b7327532713285b1a6b0b690b4909460a0877385908381537053a8b2753285b13210738598b380b382538153a0b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram86_run0 : Option (Grid 12) := box21995_8_gram86_run0Rows.map Grid.ofRows
private theorem box21995_8_gram86_run0_eq : (box21995_8_gram84_right.bind (run row21995Orientation.signs 32 0xb74174bab4a7713274b1b781b751b46074ba71ba7385a16461b2b7327532713285b1a6b0b690b4909460a0877385908381537053a8b2753285b13210738598b380b382538153a0b27532b351b251b051325021505310)) = box21995_8_gram86_run0 := by decide +kernel

private def box21995_8_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram86_run0.bind (run row21995Orientation.signs 11 0xb74174bab4a7713274b1b781b751b46074ba71ba7385))).map Grid.toRows)
private def box21995_8_gram86_run32 : Option (Grid 12) := box21995_8_gram86_run32Rows.map Grid.ofRows
private theorem box21995_8_gram86_run32_eq : (box21995_8_gram86_run0.bind (run row21995Orientation.signs 11 0xb74174bab4a7713274b1b781b751b46074ba71ba7385)) = box21995_8_gram86_run32 := by decide +kernel

private theorem box21995_8_gram86_run : box21995_8_gram84_right.bind (run row21995Orientation.signs 43 0xb74174bab4a7713274b1b781b751b46074ba71ba7385a16461b2b7327532713285b1a6b0b690b4909460a0877385908381537053a8b2753285b13210738598b380b382538153a0b27532b351b251b051325021505310) = box21995_8_gram86_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xb74174bab4a7713274b1b781b751b46074ba71ba7385a16461b2b7327532713285b1a6b0b690b4909460a0877385908381537053a8b2753285b13210738598b380b382538153a0b27532b351b251b051325021505310 box21995_8_gram86_run0_eq (box21995_8_gram86_run32_eq)

def box21995_8_gram86 : Tree 12 := .close 43 0xb74174bab4a7713274b1b781b751b46074ba71ba7385a16461b2b7327532713285b1a6b0b690b4909460a0877385908381537053a8b2753285b13210738598b380b382538153a0b27532b351b251b051325021505310
private theorem box21995_8_gram86_checked : box21995_8_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram86_run (by decide +kernel)

def box21995_8_gram84 : Tree 12 := .split 10 0x73857532738575327385753273857532738585b1 0 5 (180237354702070) box21995_8_gram85 box21995_8_gram86
private theorem box21995_8_gram84_checked : box21995_8_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram83_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram84_run box21995_8_gram84_left_eq box21995_8_gram84_right_eq box21995_8_gram85_checked box21995_8_gram86_checked

private def box21995_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram83_right.bind (run row21995Orientation.signs 11 0x7385753273857532738575327385b690825385b1b051))).map Grid.toRows)
private def box21995_8_gram87_run0 : Option (Grid 12) := box21995_8_gram87_run0Rows.map Grid.ofRows
private theorem box21995_8_gram87_run0_eq : (box21995_8_gram83_right.bind (run row21995Orientation.signs 11 0x7385753273857532738575327385b690825385b1b051)) = box21995_8_gram87_run0 := by decide +kernel

private theorem box21995_8_gram87_run : box21995_8_gram83_right.bind (run row21995Orientation.signs 11 0x7385753273857532738575327385b690825385b1b051) = box21995_8_gram87_run0 :=
  box21995_8_gram87_run0_eq

private def box21995_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram87_run0 0 0 0 5 (180237354702070) false).map Grid.toRows)
private def box21995_8_gram87_left : Option (Grid 12) := box21995_8_gram87_leftRows.map Grid.ofRows
private theorem box21995_8_gram87_left_eq : splitChild? row21995Orientation.signs box21995_8_gram87_run0 0 0 0 5 (180237354702070) false = box21995_8_gram87_left := by decide +kernel

private def box21995_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram87_run0 0 0 0 5 (180237354702070) true).map Grid.toRows)
private def box21995_8_gram87_right : Option (Grid 12) := box21995_8_gram87_rightRows.map Grid.ofRows
private theorem box21995_8_gram87_right_eq : splitChild? row21995Orientation.signs box21995_8_gram87_run0 0 0 0 5 (180237354702070) true = box21995_8_gram87_right := by decide +kernel

private def box21995_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram87_left.bind (run row21995Orientation.signs 32 0xb781b741b4a0b46074ba71baa0b7a08771b5a164805361b2b73275327032a0b1a891a091b78170517321a6b091b0b690b46071baa187a0877385a1649083705361b2b7327532713285b1b781a6b0b6903210a087738598b380b381537053a8b2a0b260b2b7327532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram88_run0 : Option (Grid 12) := box21995_8_gram88_run0Rows.map Grid.ofRows
private theorem box21995_8_gram88_run0_eq : (box21995_8_gram87_left.bind (run row21995Orientation.signs 32 0xb781b741b4a0b46074ba71baa0b7a08771b5a164805361b2b73275327032a0b1a891a091b78170517321a6b091b0b690b46071baa187a0877385a1649083705361b2b7327532713285b1b781a6b0b6903210a087738598b380b381537053a8b2a0b260b2b7327532713282b1b351b251b051325021505310)) = box21995_8_gram88_run0 := by decide +kernel

private def box21995_8_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram88_run0.bind (run row21995Orientation.signs 28 0xb781b741b4a0b46074ba71baa0b7a08771b5a164805361b2b73275327032a0b1a891a091b78170517321a6b091b0b690b46071baa187a087))).map Grid.toRows)
private def box21995_8_gram88_run32 : Option (Grid 12) := box21995_8_gram88_run32Rows.map Grid.ofRows
private theorem box21995_8_gram88_run32_eq : (box21995_8_gram88_run0.bind (run row21995Orientation.signs 28 0xb781b741b4a0b46074ba71baa0b7a08771b5a164805361b2b73275327032a0b1a891a091b78170517321a6b091b0b690b46071baa187a087)) = box21995_8_gram88_run32 := by decide +kernel

private theorem box21995_8_gram88_run : box21995_8_gram87_left.bind (run row21995Orientation.signs 60 0xb781b741b4a0b46074ba71baa0b7a08771b5a164805361b2b73275327032a0b1a891a091b78170517321a6b091b0b690b46071baa187a0877385a1649083705361b2b7327532713285b1b781a6b0b6903210a087738598b380b381537053a8b2a0b260b2b7327532713282b1b351b251b051325021505310) = box21995_8_gram88_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xb781b741b4a0b46074ba71baa0b7a08771b5a164805361b2b73275327032a0b1a891a091b78170517321a6b091b0b690b46071baa187a0877385a1649083705361b2b7327532713285b1b781a6b0b6903210a087738598b380b381537053a8b2a0b260b2b7327532713282b1b351b251b051325021505310 box21995_8_gram88_run0_eq (box21995_8_gram88_run32_eq)

def box21995_8_gram88 : Tree 12 := .close 60 0xb781b741b4a0b46074ba71baa0b7a08771b5a164805361b2b73275327032a0b1a891a091b78170517321a6b091b0b690b46071baa187a0877385a1649083705361b2b7327532713285b1b781a6b0b6903210a087738598b380b381537053a8b2a0b260b2b7327532713282b1b351b251b051325021505310
private theorem box21995_8_gram88_checked : box21995_8_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram87_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram88_run (by decide +kernel)

private def box21995_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram87_right.bind (run row21995Orientation.signs 32 0xb164b471b451745174ba71baa164b7327132b7815471a6b0b46074ba71ba7385a16461b2b7327532713285b154b1a091a6b091b0b690b460a0877385a164908381537053a8b261b2753285b1a6b03210a087738598b380b3825381537053a8b2a0b260b27532b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram89_run0 : Option (Grid 12) := box21995_8_gram89_run0Rows.map Grid.ofRows
private theorem box21995_8_gram89_run0_eq : (box21995_8_gram87_right.bind (run row21995Orientation.signs 32 0xb164b471b451745174ba71baa164b7327132b7815471a6b0b46074ba71ba7385a16461b2b7327532713285b154b1a091a6b091b0b690b460a0877385a164908381537053a8b261b2753285b1a6b03210a087738598b380b3825381537053a8b2a0b260b27532b351b251b05121505310)) = box21995_8_gram89_run0 := by decide +kernel

private def box21995_8_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram89_run0.bind (run row21995Orientation.signs 24 0xb164b471b451745174ba71baa164b7327132b7815471a6b0b46074ba71ba7385a16461b2b7327532713285b154b1a091))).map Grid.toRows)
private def box21995_8_gram89_run32 : Option (Grid 12) := box21995_8_gram89_run32Rows.map Grid.ofRows
private theorem box21995_8_gram89_run32_eq : (box21995_8_gram89_run0.bind (run row21995Orientation.signs 24 0xb164b471b451745174ba71baa164b7327132b7815471a6b0b46074ba71ba7385a16461b2b7327532713285b154b1a091)) = box21995_8_gram89_run32 := by decide +kernel

private theorem box21995_8_gram89_run : box21995_8_gram87_right.bind (run row21995Orientation.signs 56 0xb164b471b451745174ba71baa164b7327132b7815471a6b0b46074ba71ba7385a16461b2b7327532713285b154b1a091a6b091b0b690b460a0877385a164908381537053a8b261b2753285b1a6b03210a087738598b380b3825381537053a8b2a0b260b27532b351b251b05121505310) = box21995_8_gram89_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xb164b471b451745174ba71baa164b7327132b7815471a6b0b46074ba71ba7385a16461b2b7327532713285b154b1a091a6b091b0b690b460a0877385a164908381537053a8b261b2753285b1a6b03210a087738598b380b3825381537053a8b2a0b260b27532b351b251b05121505310 box21995_8_gram89_run0_eq (box21995_8_gram89_run32_eq)

def box21995_8_gram89 : Tree 12 := .close 56 0xb164b471b451745174ba71baa164b7327132b7815471a6b0b46074ba71ba7385a16461b2b7327532713285b154b1a091a6b091b0b690b460a0877385a164908381537053a8b261b2753285b1a6b03210a087738598b380b3825381537053a8b2a0b260b27532b351b251b05121505310
private theorem box21995_8_gram89_checked : box21995_8_gram89.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram87_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram89_run (by decide +kernel)

def box21995_8_gram87 : Tree 12 := .split 11 0x7385753273857532738575327385b690825385b1b051 0 5 (180237354702070) box21995_8_gram88 box21995_8_gram89
private theorem box21995_8_gram87_checked : box21995_8_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram83_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram87_run box21995_8_gram87_left_eq box21995_8_gram87_right_eq box21995_8_gram88_checked box21995_8_gram89_checked

def box21995_8_gram83 : Tree 12 := .split 3 0x321021505310 1 11 (97339254233611) box21995_8_gram84 box21995_8_gram87
private theorem box21995_8_gram83_checked : box21995_8_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram79_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram83_run box21995_8_gram83_left_eq box21995_8_gram83_right_eq box21995_8_gram84_checked box21995_8_gram87_checked

def box21995_8_gram79 : Tree 12 := .split 0 0x0 0 5 (174862264382303) box21995_8_gram80 box21995_8_gram83
theorem box21995_8_gram79_checked : box21995_8_gram79.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram78_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram79_run box21995_8_gram79_left_eq box21995_8_gram79_right_eq box21995_8_gram80_checked box21995_8_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
