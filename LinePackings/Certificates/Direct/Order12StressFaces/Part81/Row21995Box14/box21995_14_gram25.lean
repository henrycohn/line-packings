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
private theorem box21995_14_gram25_run : box21995_14_gram13_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram13_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram13_right

private def box21995_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram13_right 0 0 0 5 (177104068401801) false).map Grid.toRows)
private def box21995_14_gram25_left : Option (Grid 12) := box21995_14_gram25_leftRows.map Grid.ofRows
private theorem box21995_14_gram25_left_eq : splitChild? row21995Orientation.signs box21995_14_gram13_right 0 0 0 5 (177104068401801) false = box21995_14_gram25_left := by decide +kernel

private def box21995_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram13_right 0 0 0 5 (177104068401801) true).map Grid.toRows)
private def box21995_14_gram25_right : Option (Grid 12) := box21995_14_gram25_rightRows.map Grid.ofRows
private theorem box21995_14_gram25_right_eq : splitChild? row21995Orientation.signs box21995_14_gram13_right 0 0 0 5 (177104068401801) true = box21995_14_gram25_right := by decide +kernel

private def box21995_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram25_left.bind (run row21995Orientation.signs 15 0xa1b5a532b46021303210a1b8a8b2a3b27032b25154212130321021505310))).map Grid.toRows)
private def box21995_14_gram26_run0 : Option (Grid 12) := box21995_14_gram26_run0Rows.map Grid.ofRows
private theorem box21995_14_gram26_run0_eq : (box21995_14_gram25_left.bind (run row21995Orientation.signs 15 0xa1b5a532b46021303210a1b8a8b2a3b27032b25154212130321021505310)) = box21995_14_gram26_run0 := by decide +kernel

private theorem box21995_14_gram26_run : box21995_14_gram25_left.bind (run row21995Orientation.signs 15 0xa1b5a532b46021303210a1b8a8b2a3b27032b25154212130321021505310) = box21995_14_gram26_run0 :=
  box21995_14_gram26_run0_eq

private def box21995_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram26_run0 0 0 1 11 (66622918177497) false).map Grid.toRows)
private def box21995_14_gram26_left : Option (Grid 12) := box21995_14_gram26_leftRows.map Grid.ofRows
private theorem box21995_14_gram26_left_eq : splitChild? row21995Orientation.signs box21995_14_gram26_run0 0 0 1 11 (66622918177497) false = box21995_14_gram26_left := by decide +kernel

private def box21995_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram26_run0 0 0 1 11 (66622918177497) true).map Grid.toRows)
private def box21995_14_gram26_right : Option (Grid 12) := box21995_14_gram26_rightRows.map Grid.ofRows
private theorem box21995_14_gram26_right_eq : splitChild? row21995Orientation.signs box21995_14_gram26_run0 0 0 1 11 (66622918177497) true = box21995_14_gram26_right := by decide +kernel

private def box21995_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram26_left.bind (run row21995Orientation.signs 19 0xa0514051a5b154b1b4a0a1b5a532a3b2a0b2a2b1a0b14051b690b310a1b8a8b154b1b251b051))).map Grid.toRows)
private def box21995_14_gram27_run0 : Option (Grid 12) := box21995_14_gram27_run0Rows.map Grid.ofRows
private theorem box21995_14_gram27_run0_eq : (box21995_14_gram26_left.bind (run row21995Orientation.signs 19 0xa0514051a5b154b1b4a0a1b5a532a3b2a0b2a2b1a0b14051b690b310a1b8a8b154b1b251b051)) = box21995_14_gram27_run0 := by decide +kernel

private theorem box21995_14_gram27_run : box21995_14_gram26_left.bind (run row21995Orientation.signs 19 0xa0514051a5b154b1b4a0a1b5a532a3b2a0b2a2b1a0b14051b690b310a1b8a8b154b1b251b051) = box21995_14_gram27_run0 :=
  box21995_14_gram27_run0_eq

private def box21995_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram27_run0 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box21995_14_gram27_left : Option (Grid 12) := box21995_14_gram27_leftRows.map Grid.ofRows
private theorem box21995_14_gram27_left_eq : splitChild? row21995Orientation.signs box21995_14_gram27_run0 0 0 0 5 (171733176178350) false = box21995_14_gram27_left := by decide +kernel

private def box21995_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram27_run0 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box21995_14_gram27_right : Option (Grid 12) := box21995_14_gram27_rightRows.map Grid.ofRows
private theorem box21995_14_gram27_right_eq : splitChild? row21995Orientation.signs box21995_14_gram27_run0 0 0 0 5 (171733176178350) true = box21995_14_gram27_right := by decide +kernel

private def box21995_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram27_left.bind (run row21995Orientation.signs 9 0x325121305320325153203210213032102150))).map Grid.toRows)
private def box21995_14_gram28_run0 : Option (Grid 12) := box21995_14_gram28_run0Rows.map Grid.ofRows
private theorem box21995_14_gram28_run0_eq : (box21995_14_gram27_left.bind (run row21995Orientation.signs 9 0x325121305320325153203210213032102150)) = box21995_14_gram28_run0 := by decide +kernel

private theorem box21995_14_gram28_run : box21995_14_gram27_left.bind (run row21995Orientation.signs 9 0x325121305320325153203210213032102150) = box21995_14_gram28_run0 :=
  box21995_14_gram28_run0_eq

def box21995_14_gram28 : Tree 12 := .close 9 0x325121305320325153203210213032102150
private theorem box21995_14_gram28_checked : box21995_14_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram28_run (by decide +kernel)

private def box21995_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram27_right.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0b4a0b690b490946021303210a1b8a164908382538132a0b140b14351b2514231a6b094b061b0b4a0b690b490946021303210a3b884a7a1b598b39083825343a2a532a8b174b154b1a2b142b1a0b140b1b78194b0b4a0b46021307120b3103210a3b8a1b598b38053a3b2a5327132a0b140b1b351b251b051b4a0b46021505310))).map Grid.toRows)
private def box21995_14_gram29_run0 : Option (Grid 12) := box21995_14_gram29_run0Rows.map Grid.ofRows
private theorem box21995_14_gram29_run0_eq : (box21995_14_gram27_right.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0b4a0b690b490946021303210a1b8a164908382538132a0b140b14351b2514231a6b094b061b0b4a0b690b490946021303210a3b884a7a1b598b39083825343a2a532a8b174b154b1a2b142b1a0b140b1b78194b0b4a0b46021307120b3103210a3b8a1b598b38053a3b2a5327132a0b140b1b351b251b051b4a0b46021505310)) = box21995_14_gram29_run0 := by decide +kernel

private def box21995_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram29_run0.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0b4a0b690b490946021303210a1b8a164908382538132a0b140b14351b2514231a6b094b061b0b4a0b690b490946021303210a3b884a7a1b598b39083825343a2))).map Grid.toRows)
private def box21995_14_gram29_run32 : Option (Grid 12) := box21995_14_gram29_run32Rows.map Grid.ofRows
private theorem box21995_14_gram29_run32_eq : (box21995_14_gram29_run0.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0b4a0b690b490946021303210a1b8a164908382538132a0b140b14351b2514231a6b094b061b0b4a0b690b490946021303210a3b884a7a1b598b39083825343a2)) = box21995_14_gram29_run32 := by decide +kernel

private def box21995_14_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram29_run32.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0))).map Grid.toRows)
private def box21995_14_gram29_run64 : Option (Grid 12) := box21995_14_gram29_run64Rows.map Grid.ofRows
private theorem box21995_14_gram29_run64_eq : (box21995_14_gram29_run32.bind (run row21995Orientation.signs 32 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0)) = box21995_14_gram29_run64 := by decide +kernel

private def box21995_14_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram29_run64.bind (run row21995Orientation.signs 27 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b4))).map Grid.toRows)
private def box21995_14_gram29_run96 : Option (Grid 12) := box21995_14_gram29_run96Rows.map Grid.ofRows
private theorem box21995_14_gram29_run96_eq : (box21995_14_gram29_run64.bind (run row21995Orientation.signs 27 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b4)) = box21995_14_gram29_run96 := by decide +kernel

private theorem box21995_14_gram29_run : box21995_14_gram27_right.bind (run row21995Orientation.signs 123 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0b4a0b690b490946021303210a1b8a164908382538132a0b140b14351b2514231a6b094b061b0b4a0b690b490946021303210a3b884a7a1b598b39083825343a2a532a8b174b154b1a2b142b1a0b140b1b78194b0b4a0b46021307120b3103210a3b8a1b598b38053a3b2a5327132a0b140b1b351b251b051b4a0b46021505310) = box21995_14_gram29_run96 :=
  run_from_eq row21995Orientation.signs 32 91 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0b4a0b690b490946021303210a1b8a164908382538132a0b140b14351b2514231a6b094b061b0b4a0b690b490946021303210a3b884a7a1b598b39083825343a2a532a8b174b154b1a2b142b1a0b140b1b78194b0b4a0b46021307120b3103210a3b8a1b598b38053a3b2a5327132a0b140b1b351b251b051b4a0b46021505310 box21995_14_gram29_run0_eq (run_from_eq row21995Orientation.signs 32 59 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0b4a0b690b490946021303210a1b8a164908382538132a0b140b14351b2514231a6b094b061b0b4a0b690b490946021303210a3b884a7a1b598b39083825343a2 box21995_14_gram29_run32_eq (run_from_eq row21995Orientation.signs 32 27 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0 box21995_14_gram29_run64_eq (box21995_14_gram29_run96_eq)))

def box21995_14_gram29 : Tree 12 := .close 123 0x8432824182314231432184ba81ba43b8a1b84296a1b481b492a3a34284b1a2b1b4814231432194b0b490946084ba81baa1b84296a1b481b492a343a2a34284b1a2b140b1b4814351b251423194b0b4a0b4602130321084baa1b84296a1649283825343a2813284b154b1a2b142b1a0b140b194b061b0b4a0b690b490946021303210a1b8a164908382538132a0b140b14351b2514231a6b094b061b0b4a0b690b490946021303210a3b884a7a1b598b39083825343a2a532a8b174b154b1a2b142b1a0b140b1b78194b0b4a0b46021307120b3103210a3b8a1b598b38053a3b2a5327132a0b140b1b351b251b051b4a0b46021505310
private theorem box21995_14_gram29_checked : box21995_14_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram29_run (by decide +kernel)

def box21995_14_gram27 : Tree 12 := .split 19 0xa0514051a5b154b1b4a0a1b5a532a3b2a0b2a2b1a0b14051b690b310a1b8a8b154b1b251b051 0 5 (171733176178350) box21995_14_gram28 box21995_14_gram29
private theorem box21995_14_gram27_checked : box21995_14_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram27_run box21995_14_gram27_left_eq box21995_14_gram27_right_eq box21995_14_gram28_checked box21995_14_gram29_checked

private def box21995_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram26_right.bind (run row21995Orientation.signs 22 0x54b1b4a0405154b1b4a0405154b1b4a0405154b1b4a0a0b2a0b14051a3b8a1b8a8b185b154b1b251b051b321))).map Grid.toRows)
private def box21995_14_gram30_run0 : Option (Grid 12) := box21995_14_gram30_run0Rows.map Grid.ofRows
private theorem box21995_14_gram30_run0_eq : (box21995_14_gram26_right.bind (run row21995Orientation.signs 22 0x54b1b4a0405154b1b4a0405154b1b4a0405154b1b4a0a0b2a0b14051a3b8a1b8a8b185b154b1b251b051b321)) = box21995_14_gram30_run0 := by decide +kernel

private theorem box21995_14_gram30_run : box21995_14_gram26_right.bind (run row21995Orientation.signs 22 0x54b1b4a0405154b1b4a0405154b1b4a0405154b1b4a0a0b2a0b14051a3b8a1b8a8b185b154b1b251b051b321) = box21995_14_gram30_run0 :=
  box21995_14_gram30_run0_eq

private def box21995_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram30_run0 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box21995_14_gram30_left : Option (Grid 12) := box21995_14_gram30_leftRows.map Grid.ofRows
private theorem box21995_14_gram30_left_eq : splitChild? row21995Orientation.signs box21995_14_gram30_run0 0 0 0 5 (171733176178350) false = box21995_14_gram30_left := by decide +kernel

private def box21995_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram30_run0 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box21995_14_gram30_right : Option (Grid 12) := box21995_14_gram30_rightRows.map Grid.ofRows
private theorem box21995_14_gram30_right_eq : splitChild? row21995Orientation.signs box21995_14_gram30_run0 0 0 0 5 (171733176178350) true = box21995_14_gram30_right := by decide +kernel

private def box21995_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram30_left.bind (run row21995Orientation.signs 9 0x325121305320325153203210213032102150))).map Grid.toRows)
private def box21995_14_gram31_run0 : Option (Grid 12) := box21995_14_gram31_run0Rows.map Grid.ofRows
private theorem box21995_14_gram31_run0_eq : (box21995_14_gram30_left.bind (run row21995Orientation.signs 9 0x325121305320325153203210213032102150)) = box21995_14_gram31_run0 := by decide +kernel

private theorem box21995_14_gram31_run : box21995_14_gram30_left.bind (run row21995Orientation.signs 9 0x325121305320325153203210213032102150) = box21995_14_gram31_run0 :=
  box21995_14_gram31_run0_eq

def box21995_14_gram31 : Tree 12 := .close 9 0x325121305320325153203210213032102150
private theorem box21995_14_gram31_checked : box21995_14_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram31_run (by decide +kernel)

private def box21995_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram30_right.bind (run row21995Orientation.signs 32 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132a8b174b182b1a0b140b1b781b251a6b0b4a0b690b460213071203210a1b8a1649083825361b281327132a0b140b1b251a6b0b4a0b690b490946021303210a3b8a1b8a1b5738598b390838253a0b2a53275328132a2b140b1b251b4a02130b3103210a1b5738598b382538053a3b2a0b2a532a0b1b351b251b051405121505310))).map Grid.toRows)
private def box21995_14_gram32_run0 : Option (Grid 12) := box21995_14_gram32_run0Rows.map Grid.ofRows
private theorem box21995_14_gram32_run0_eq : (box21995_14_gram30_right.bind (run row21995Orientation.signs 32 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132a8b174b182b1a0b140b1b781b251a6b0b4a0b690b460213071203210a1b8a1649083825361b281327132a0b140b1b251a6b0b4a0b690b490946021303210a3b8a1b8a1b5738598b390838253a0b2a53275328132a2b140b1b251b4a02130b3103210a1b5738598b382538053a3b2a0b2a532a0b1b351b251b051405121505310)) = box21995_14_gram32_run0 := by decide +kernel

private def box21995_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram32_run0.bind (run row21995Orientation.signs 32 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132a8b174b182b1a0b140b1b781b251a6b0b4a0b690b460213071203210a1b8a1649083825361b281327132a0b140b1b251a6b0b4a0b690b490946021303210a3b8))).map Grid.toRows)
private def box21995_14_gram32_run32 : Option (Grid 12) := box21995_14_gram32_run32Rows.map Grid.ofRows
private theorem box21995_14_gram32_run32_eq : (box21995_14_gram32_run0.bind (run row21995Orientation.signs 32 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132a8b174b182b1a0b140b1b781b251a6b0b4a0b690b460213071203210a1b8a1649083825361b281327132a0b140b1b251a6b0b4a0b690b490946021303210a3b8)) = box21995_14_gram32_run32 := by decide +kernel

private def box21995_14_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram32_run32.bind (run row21995Orientation.signs 32 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132))).map Grid.toRows)
private def box21995_14_gram32_run64 : Option (Grid 12) := box21995_14_gram32_run64Rows.map Grid.ofRows
private theorem box21995_14_gram32_run64_eq : (box21995_14_gram32_run32.bind (run row21995Orientation.signs 32 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132)) = box21995_14_gram32_run64 := by decide +kernel

private def box21995_14_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram32_run64.bind (run row21995Orientation.signs 32 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1))).map Grid.toRows)
private def box21995_14_gram32_run96 : Option (Grid 12) := box21995_14_gram32_run96Rows.map Grid.ofRows
private theorem box21995_14_gram32_run96_eq : (box21995_14_gram32_run64.bind (run row21995Orientation.signs 32 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1)) = box21995_14_gram32_run96 := by decide +kernel

private def box21995_14_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram32_run96.bind (run row21995Orientation.signs 11 0x84ba429692a3a273a342a2b1b4814231432194b0b490))).map Grid.toRows)
private def box21995_14_gram32_run128 : Option (Grid 12) := box21995_14_gram32_run128Rows.map Grid.ofRows
private theorem box21995_14_gram32_run128_eq : (box21995_14_gram32_run96.bind (run row21995Orientation.signs 11 0x84ba429692a3a273a342a2b1b4814231432194b0b490)) = box21995_14_gram32_run128 := by decide +kernel

private theorem box21995_14_gram32_run : box21995_14_gram30_right.bind (run row21995Orientation.signs 139 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132a8b174b182b1a0b140b1b781b251a6b0b4a0b690b460213071203210a1b8a1649083825361b281327132a0b140b1b251a6b0b4a0b690b490946021303210a3b8a1b8a1b5738598b390838253a0b2a53275328132a2b140b1b251b4a02130b3103210a1b5738598b382538053a3b2a0b2a532a0b1b351b251b051405121505310) = box21995_14_gram32_run128 :=
  run_from_eq row21995Orientation.signs 32 107 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132a8b174b182b1a0b140b1b781b251a6b0b4a0b690b460213071203210a1b8a1649083825361b281327132a0b140b1b251a6b0b4a0b690b490946021303210a3b8a1b8a1b5738598b390838253a0b2a53275328132a2b140b1b251b4a02130b3103210a1b5738598b382538053a3b2a0b2a532a0b1b351b251b051405121505310 box21995_14_gram32_run0_eq (run_from_eq row21995Orientation.signs 32 75 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132a8b174b182b1a0b140b1b781b251a6b0b4a0b690b460213071203210a1b8a1649083825361b281327132a0b140b1b251a6b0b4a0b690b490946021303210a3b8 box21995_14_gram32_run32_eq (run_from_eq row21995Orientation.signs 32 43 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132 box21995_14_gram32_run64_eq (run_from_eq row21995Orientation.signs 32 11 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1 box21995_14_gram32_run96_eq (box21995_14_gram32_run128_eq))))

private def box21995_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram32_run128 0 0 1 11 (69326100743125) false).map Grid.toRows)
private def box21995_14_gram32_left : Option (Grid 12) := box21995_14_gram32_leftRows.map Grid.ofRows
private theorem box21995_14_gram32_left_eq : splitChild? row21995Orientation.signs box21995_14_gram32_run128 0 0 1 11 (69326100743125) false = box21995_14_gram32_left := by decide +kernel

private def box21995_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram32_run128 0 0 1 11 (69326100743125) true).map Grid.toRows)
private def box21995_14_gram32_right : Option (Grid 12) := box21995_14_gram32_rightRows.map Grid.ofRows
private theorem box21995_14_gram32_right_eq : splitChild? row21995Orientation.signs box21995_14_gram32_run128 0 0 1 11 (69326100743125) true = box21995_14_gram32_right := by decide +kernel

private def box21995_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram32_left.bind (run row21995Orientation.signs 6 0xa34242b1b481b251a2414321))).map Grid.toRows)
private def box21995_14_gram33_run0 : Option (Grid 12) := box21995_14_gram33_run0Rows.map Grid.ofRows
private theorem box21995_14_gram33_run0_eq : (box21995_14_gram32_left.bind (run row21995Orientation.signs 6 0xa34242b1b481b251a2414321)) = box21995_14_gram33_run0 := by decide +kernel

private theorem box21995_14_gram33_run : box21995_14_gram32_left.bind (run row21995Orientation.signs 6 0xa34242b1b481b251a2414321) = box21995_14_gram33_run0 :=
  box21995_14_gram33_run0_eq

def box21995_14_gram33 : Tree 12 := .close 6 0xa34242b1b481b251a2414321
private theorem box21995_14_gram33_checked : box21995_14_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram33_run (by decide +kernel)

private def box21995_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram32_right.bind (run row21995Orientation.signs 6 0xa34242b1b481b251a2414321))).map Grid.toRows)
private def box21995_14_gram34_run0 : Option (Grid 12) := box21995_14_gram34_run0Rows.map Grid.ofRows
private theorem box21995_14_gram34_run0_eq : (box21995_14_gram32_right.bind (run row21995Orientation.signs 6 0xa34242b1b481b251a2414321)) = box21995_14_gram34_run0 := by decide +kernel

private theorem box21995_14_gram34_run : box21995_14_gram32_right.bind (run row21995Orientation.signs 6 0xa34242b1b481b251a2414321) = box21995_14_gram34_run0 :=
  box21995_14_gram34_run0_eq

def box21995_14_gram34 : Tree 12 := .close 6 0xa34242b1b481b251a2414321
private theorem box21995_14_gram34_checked : box21995_14_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram34_run (by decide +kernel)

def box21995_14_gram32 : Tree 12 := .split 139 0x84ba429692a3a273a342a2b1b4814231432194b0b490946084ba43b8a1b84296a1b481b484b140b1b48194b0b490946084ba40b1b481732194b0b490946084ba9283825340b1b481b25194b0b4607120321084ba40b1b481b4602130321084bab4814051b4602130321084ba84b154b14051b4a0b4602130321054b1a0b140b1b4a0b46021303210a1b884a77385a16461b275328132a8b174b182b1a0b140b1b781b251a6b0b4a0b690b460213071203210a1b8a1649083825361b281327132a0b140b1b251a6b0b4a0b690b490946021303210a3b8a1b8a1b5738598b390838253a0b2a53275328132a2b140b1b251b4a02130b3103210a1b5738598b382538053a3b2a0b2a532a0b1b351b251b051405121505310 1 11 (69326100743125) box21995_14_gram33 box21995_14_gram34
private theorem box21995_14_gram32_checked : box21995_14_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram32_run box21995_14_gram32_left_eq box21995_14_gram32_right_eq box21995_14_gram33_checked box21995_14_gram34_checked

def box21995_14_gram30 : Tree 12 := .split 22 0x54b1b4a0405154b1b4a0405154b1b4a0405154b1b4a0a0b2a0b14051a3b8a1b8a8b185b154b1b251b051b321 0 5 (171733176178350) box21995_14_gram31 box21995_14_gram32
private theorem box21995_14_gram30_checked : box21995_14_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram30_run box21995_14_gram30_left_eq box21995_14_gram30_right_eq box21995_14_gram31_checked box21995_14_gram32_checked

def box21995_14_gram26 : Tree 12 := .split 15 0xa1b5a532b46021303210a1b8a8b2a3b27032b25154212130321021505310 1 11 (66622918177497) box21995_14_gram27 box21995_14_gram30
private theorem box21995_14_gram26_checked : box21995_14_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram26_run box21995_14_gram26_left_eq box21995_14_gram26_right_eq box21995_14_gram27_checked box21995_14_gram30_checked

private def box21995_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram25_right.bind (run row21995Orientation.signs 18 0xa1b8a8b7a1b5a532a2b1b7817120a3b2713270323210b3107385a0b2b251b05121505310))).map Grid.toRows)
private def box21995_14_gram35_run0 : Option (Grid 12) := box21995_14_gram35_run0Rows.map Grid.ofRows
private theorem box21995_14_gram35_run0_eq : (box21995_14_gram25_right.bind (run row21995Orientation.signs 18 0xa1b8a8b7a1b5a532a2b1b7817120a3b2713270323210b3107385a0b2b251b05121505310)) = box21995_14_gram35_run0 := by decide +kernel

private theorem box21995_14_gram35_run : box21995_14_gram25_right.bind (run row21995Orientation.signs 18 0xa1b8a8b7a1b5a532a2b1b7817120a3b2713270323210b3107385a0b2b251b05121505310) = box21995_14_gram35_run0 :=
  box21995_14_gram35_run0_eq

private def box21995_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram35_run0 0 0 1 11 (66622918177497) false).map Grid.toRows)
private def box21995_14_gram35_left : Option (Grid 12) := box21995_14_gram35_leftRows.map Grid.ofRows
private theorem box21995_14_gram35_left_eq : splitChild? row21995Orientation.signs box21995_14_gram35_run0 0 0 1 11 (66622918177497) false = box21995_14_gram35_left := by decide +kernel

private def box21995_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram35_run0 0 0 1 11 (66622918177497) true).map Grid.toRows)
private def box21995_14_gram35_right : Option (Grid 12) := box21995_14_gram35_rightRows.map Grid.ofRows
private theorem box21995_14_gram35_right_eq : splitChild? row21995Orientation.signs box21995_14_gram35_run0 0 0 1 11 (66622918177497) true = box21995_14_gram35_right := by decide +kernel

private def box21995_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram35_left.bind (run row21995Orientation.signs 13 0x40b1b4a040b1b4a040b1b4a0a0b1b690b460a1b8a1b5a8b1b051))).map Grid.toRows)
private def box21995_14_gram36_run0 : Option (Grid 12) := box21995_14_gram36_run0Rows.map Grid.ofRows
private theorem box21995_14_gram36_run0_eq : (box21995_14_gram35_left.bind (run row21995Orientation.signs 13 0x40b1b4a040b1b4a040b1b4a0a0b1b690b460a1b8a1b5a8b1b051)) = box21995_14_gram36_run0 := by decide +kernel

private theorem box21995_14_gram36_run : box21995_14_gram35_left.bind (run row21995Orientation.signs 13 0x40b1b4a040b1b4a040b1b4a0a0b1b690b460a1b8a1b5a8b1b051) = box21995_14_gram36_run0 :=
  box21995_14_gram36_run0_eq

private def box21995_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram36_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram36_left : Option (Grid 12) := box21995_14_gram36_leftRows.map Grid.ofRows
private theorem box21995_14_gram36_left_eq : splitChild? row21995Orientation.signs box21995_14_gram36_run0 0 0 0 5 (182474960625252) false = box21995_14_gram36_left := by decide +kernel

private def box21995_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram36_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram36_right : Option (Grid 12) := box21995_14_gram36_rightRows.map Grid.ofRows
private theorem box21995_14_gram36_right_eq : splitChild? row21995Orientation.signs box21995_14_gram36_run0 0 0 0 5 (182474960625252) true = box21995_14_gram36_right := by decide +kernel

private def box21995_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram36_left.bind (run row21995Orientation.signs 32 0xb8a4a8b184b1b481b490946084ba81baa1b8a1b481b440b1b48194b0b4a0b490946084ba908384b140b194b0b4a0b490946084a798b39083a8b174b140b1b78194b0b4a0b49094607120b31098b38053a0b140b1b351b05194b0b4a0b46021505310))).map Grid.toRows)
private def box21995_14_gram37_run0 : Option (Grid 12) := box21995_14_gram37_run0Rows.map Grid.ofRows
private theorem box21995_14_gram37_run0_eq : (box21995_14_gram36_left.bind (run row21995Orientation.signs 32 0xb8a4a8b184b1b481b490946084ba81baa1b8a1b481b440b1b48194b0b4a0b490946084ba908384b140b194b0b4a0b490946084a798b39083a8b174b140b1b78194b0b4a0b49094607120b31098b38053a0b140b1b351b05194b0b4a0b46021505310)) = box21995_14_gram37_run0 := by decide +kernel

private def box21995_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram37_run0.bind (run row21995Orientation.signs 17 0xb8a4a8b184b1b481b490946084ba81baa1b8a1b481b440b1b48194b0b4a0b4909460))).map Grid.toRows)
private def box21995_14_gram37_run32 : Option (Grid 12) := box21995_14_gram37_run32Rows.map Grid.ofRows
private theorem box21995_14_gram37_run32_eq : (box21995_14_gram37_run0.bind (run row21995Orientation.signs 17 0xb8a4a8b184b1b481b490946084ba81baa1b8a1b481b440b1b48194b0b4a0b4909460)) = box21995_14_gram37_run32 := by decide +kernel

private theorem box21995_14_gram37_run : box21995_14_gram36_left.bind (run row21995Orientation.signs 49 0xb8a4a8b184b1b481b490946084ba81baa1b8a1b481b440b1b48194b0b4a0b490946084ba908384b140b194b0b4a0b490946084a798b39083a8b174b140b1b78194b0b4a0b49094607120b31098b38053a0b140b1b351b05194b0b4a0b46021505310) = box21995_14_gram37_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb8a4a8b184b1b481b490946084ba81baa1b8a1b481b440b1b48194b0b4a0b490946084ba908384b140b194b0b4a0b490946084a798b39083a8b174b140b1b78194b0b4a0b49094607120b31098b38053a0b140b1b351b05194b0b4a0b46021505310 box21995_14_gram37_run0_eq (box21995_14_gram37_run32_eq)

def box21995_14_gram37 : Tree 12 := .close 49 0xb8a4a8b184b1b481b490946084ba81baa1b8a1b481b440b1b48194b0b4a0b490946084ba908384b140b194b0b4a0b490946084a798b39083a8b174b140b1b78194b0b4a0b49094607120b31098b38053a0b140b1b351b05194b0b4a0b46021505310
private theorem box21995_14_gram37_checked : box21995_14_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram37_run (by decide +kernel)

private def box21995_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram36_right.bind (run row21995Orientation.signs 30 0xb8a4a8b184b1b481b490946084ba81baa1b484b140b1b4a0b490946084a79083a8b174b140b1b781b4a0b46098b38053a0b140b1b351b051b4a05310))).map Grid.toRows)
private def box21995_14_gram38_run0 : Option (Grid 12) := box21995_14_gram38_run0Rows.map Grid.ofRows
private theorem box21995_14_gram38_run0_eq : (box21995_14_gram36_right.bind (run row21995Orientation.signs 30 0xb8a4a8b184b1b481b490946084ba81baa1b484b140b1b4a0b490946084a79083a8b174b140b1b781b4a0b46098b38053a0b140b1b351b051b4a05310)) = box21995_14_gram38_run0 := by decide +kernel

private theorem box21995_14_gram38_run : box21995_14_gram36_right.bind (run row21995Orientation.signs 30 0xb8a4a8b184b1b481b490946084ba81baa1b484b140b1b4a0b490946084a79083a8b174b140b1b781b4a0b46098b38053a0b140b1b351b051b4a05310) = box21995_14_gram38_run0 :=
  box21995_14_gram38_run0_eq

def box21995_14_gram38 : Tree 12 := .close 30 0xb8a4a8b184b1b481b490946084ba81baa1b484b140b1b4a0b490946084a79083a8b174b140b1b781b4a0b46098b38053a0b140b1b351b051b4a05310
private theorem box21995_14_gram38_checked : box21995_14_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram38_run (by decide +kernel)

def box21995_14_gram36 : Tree 12 := .split 13 0x40b1b4a040b1b4a040b1b4a0a0b1b690b460a1b8a1b5a8b1b051 0 5 (182474960625252) box21995_14_gram37 box21995_14_gram38
private theorem box21995_14_gram36_checked : box21995_14_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram36_run box21995_14_gram36_left_eq box21995_14_gram36_right_eq box21995_14_gram37_checked box21995_14_gram38_checked

private def box21995_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram35_right.bind (run row21995Orientation.signs 18 0x40b1b4a040b1b4a040b1b4a040b1b4a0a8b1a0b1b690b460a1b8a1b5a532a8b1a2b1b051))).map Grid.toRows)
private def box21995_14_gram39_run0 : Option (Grid 12) := box21995_14_gram39_run0Rows.map Grid.ofRows
private theorem box21995_14_gram39_run0_eq : (box21995_14_gram35_right.bind (run row21995Orientation.signs 18 0x40b1b4a040b1b4a040b1b4a040b1b4a0a8b1a0b1b690b460a1b8a1b5a532a8b1a2b1b051)) = box21995_14_gram39_run0 := by decide +kernel

private theorem box21995_14_gram39_run : box21995_14_gram35_right.bind (run row21995Orientation.signs 18 0x40b1b4a040b1b4a040b1b4a040b1b4a0a8b1a0b1b690b460a1b8a1b5a532a8b1a2b1b051) = box21995_14_gram39_run0 :=
  box21995_14_gram39_run0_eq

private def box21995_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram39_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram39_left : Option (Grid 12) := box21995_14_gram39_leftRows.map Grid.ofRows
private theorem box21995_14_gram39_left_eq : splitChild? row21995Orientation.signs box21995_14_gram39_run0 0 0 0 5 (182474960625252) false = box21995_14_gram39_left := by decide +kernel

private def box21995_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram39_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram39_right : Option (Grid 12) := box21995_14_gram39_rightRows.map Grid.ofRows
private theorem box21995_14_gram39_right_eq : splitChild? row21995Orientation.signs box21995_14_gram39_run0 0 0 0 5 (182474960625252) true = box21995_14_gram39_right := by decide +kernel

private def box21995_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram39_left.bind (run row21995Orientation.signs 32 0x312032b9219661b4b264926491a39283b4819841a341423194b0b4609460b64084ba81ba43b8a1b84296a1b481b492839083825384b140b1b481435194b0b4909460984084ba40b1b481b460946084ba84b154b140b194b091b061b0b4a0b690b4609083a0b140b1b4a0b690b4909460a3b8a1b598b39083a53240b1849194b091b0b4a09460b310321084a798b38053a3b2a0b274b1a2b1a0b140b1b351b251b051b4a021505310))).map Grid.toRows)
private def box21995_14_gram40_run0 : Option (Grid 12) := box21995_14_gram40_run0Rows.map Grid.ofRows
private theorem box21995_14_gram40_run0_eq : (box21995_14_gram39_left.bind (run row21995Orientation.signs 32 0x312032b9219661b4b264926491a39283b4819841a341423194b0b4609460b64084ba81ba43b8a1b84296a1b481b492839083825384b140b1b481435194b0b4909460984084ba40b1b481b460946084ba84b154b140b194b091b061b0b4a0b690b4609083a0b140b1b4a0b690b4909460a3b8a1b598b39083a53240b1849194b091b0b4a09460b310321084a798b38053a3b2a0b274b1a2b1a0b140b1b351b251b051b4a021505310)) = box21995_14_gram40_run0 := by decide +kernel

private def box21995_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram40_run0.bind (run row21995Orientation.signs 32 0x312032b9219661b4b264926491a39283b4819841a341423194b0b4609460b64084ba81ba43b8a1b84296a1b481b492839083825384b140b1b481435194b0b4909460984084ba40b1b481b460946084ba84b154b140b194b091b061b0b4a0b690b4609083a0b140b1))).map Grid.toRows)
private def box21995_14_gram40_run32 : Option (Grid 12) := box21995_14_gram40_run32Rows.map Grid.ofRows
private theorem box21995_14_gram40_run32_eq : (box21995_14_gram40_run0.bind (run row21995Orientation.signs 32 0x312032b9219661b4b264926491a39283b4819841a341423194b0b4609460b64084ba81ba43b8a1b84296a1b481b492839083825384b140b1b481435194b0b4909460984084ba40b1b481b460946084ba84b154b140b194b091b061b0b4a0b690b4609083a0b140b1)) = box21995_14_gram40_run32 := by decide +kernel

private def box21995_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram40_run32.bind (run row21995Orientation.signs 20 0x312032b9219661b4b264926491a39283b4819841a341423194b0b4609460b64084ba81ba43b8a1b8))).map Grid.toRows)
private def box21995_14_gram40_run64 : Option (Grid 12) := box21995_14_gram40_run64Rows.map Grid.ofRows
private theorem box21995_14_gram40_run64_eq : (box21995_14_gram40_run32.bind (run row21995Orientation.signs 20 0x312032b9219661b4b264926491a39283b4819841a341423194b0b4609460b64084ba81ba43b8a1b8)) = box21995_14_gram40_run64 := by decide +kernel

private theorem box21995_14_gram40_run : box21995_14_gram39_left.bind (run row21995Orientation.signs 84 0x312032b9219661b4b264926491a39283b4819841a341423194b0b4609460b64084ba81ba43b8a1b84296a1b481b492839083825384b140b1b481435194b0b4909460984084ba40b1b481b460946084ba84b154b140b194b091b061b0b4a0b690b4609083a0b140b1b4a0b690b4909460a3b8a1b598b39083a53240b1849194b091b0b4a09460b310321084a798b38053a3b2a0b274b1a2b1a0b140b1b351b251b051b4a021505310) = box21995_14_gram40_run64 :=
  run_from_eq row21995Orientation.signs 32 52 0x312032b9219661b4b264926491a39283b4819841a341423194b0b4609460b64084ba81ba43b8a1b84296a1b481b492839083825384b140b1b481435194b0b4909460984084ba40b1b481b460946084ba84b154b140b194b091b061b0b4a0b690b4609083a0b140b1b4a0b690b4909460a3b8a1b598b39083a53240b1849194b091b0b4a09460b310321084a798b38053a3b2a0b274b1a2b1a0b140b1b351b251b051b4a021505310 box21995_14_gram40_run0_eq (run_from_eq row21995Orientation.signs 32 20 0x312032b9219661b4b264926491a39283b4819841a341423194b0b4609460b64084ba81ba43b8a1b84296a1b481b492839083825384b140b1b481435194b0b4909460984084ba40b1b481b460946084ba84b154b140b194b091b061b0b4a0b690b4609083a0b140b1 box21995_14_gram40_run32_eq (box21995_14_gram40_run64_eq))

def box21995_14_gram40 : Tree 12 := .close 84 0x312032b9219661b4b264926491a39283b4819841a341423194b0b4609460b64084ba81ba43b8a1b84296a1b481b492839083825384b140b1b481435194b0b4909460984084ba40b1b481b460946084ba84b154b140b194b091b061b0b4a0b690b4609083a0b140b1b4a0b690b4909460a3b8a1b598b39083a53240b1849194b091b0b4a09460b310321084a798b38053a3b2a0b274b1a2b1a0b140b1b351b251b051b4a021505310
private theorem box21995_14_gram40_checked : box21995_14_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram40_run (by decide +kernel)

private def box21995_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram39_right.bind (run row21995Orientation.signs 32 0xb62161b0b690b640b240429661b492839083825340b1b48194b0b49094609840b64084ba40b1b48194b061b0b690b490946084ba908384b140b1b4a0b490946098b3908340b1849194b091b0b4a0b4609460b310321084a798b3805374b1a0b140b1b351b251b051b4a021505310))).map Grid.toRows)
private def box21995_14_gram41_run0 : Option (Grid 12) := box21995_14_gram41_run0Rows.map Grid.ofRows
private theorem box21995_14_gram41_run0_eq : (box21995_14_gram39_right.bind (run row21995Orientation.signs 32 0xb62161b0b690b640b240429661b492839083825340b1b48194b0b49094609840b64084ba40b1b48194b061b0b690b490946084ba908384b140b1b4a0b490946098b3908340b1849194b091b0b4a0b4609460b310321084a798b3805374b1a0b140b1b351b251b051b4a021505310)) = box21995_14_gram41_run0 := by decide +kernel

private def box21995_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram41_run0.bind (run row21995Orientation.signs 23 0xb62161b0b690b640b240429661b492839083825340b1b48194b0b49094609840b64084ba40b1b48194b061b0b690))).map Grid.toRows)
private def box21995_14_gram41_run32 : Option (Grid 12) := box21995_14_gram41_run32Rows.map Grid.ofRows
private theorem box21995_14_gram41_run32_eq : (box21995_14_gram41_run0.bind (run row21995Orientation.signs 23 0xb62161b0b690b640b240429661b492839083825340b1b48194b0b49094609840b64084ba40b1b48194b061b0b690)) = box21995_14_gram41_run32 := by decide +kernel

private theorem box21995_14_gram41_run : box21995_14_gram39_right.bind (run row21995Orientation.signs 55 0xb62161b0b690b640b240429661b492839083825340b1b48194b0b49094609840b64084ba40b1b48194b061b0b690b490946084ba908384b140b1b4a0b490946098b3908340b1849194b091b0b4a0b4609460b310321084a798b3805374b1a0b140b1b351b251b051b4a021505310) = box21995_14_gram41_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xb62161b0b690b640b240429661b492839083825340b1b48194b0b49094609840b64084ba40b1b48194b061b0b690b490946084ba908384b140b1b4a0b490946098b3908340b1849194b091b0b4a0b4609460b310321084a798b3805374b1a0b140b1b351b251b051b4a021505310 box21995_14_gram41_run0_eq (box21995_14_gram41_run32_eq)

def box21995_14_gram41 : Tree 12 := .close 55 0xb62161b0b690b640b240429661b492839083825340b1b48194b0b49094609840b64084ba40b1b48194b061b0b690b490946084ba908384b140b1b4a0b490946098b3908340b1849194b091b0b4a0b4609460b310321084a798b3805374b1a0b140b1b351b251b051b4a021505310
private theorem box21995_14_gram41_checked : box21995_14_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram41_run (by decide +kernel)

def box21995_14_gram39 : Tree 12 := .split 18 0x40b1b4a040b1b4a040b1b4a040b1b4a0a8b1a0b1b690b460a1b8a1b5a532a8b1a2b1b051 0 5 (182474960625252) box21995_14_gram40 box21995_14_gram41
private theorem box21995_14_gram39_checked : box21995_14_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram39_run box21995_14_gram39_left_eq box21995_14_gram39_right_eq box21995_14_gram40_checked box21995_14_gram41_checked

def box21995_14_gram35 : Tree 12 := .split 18 0xa1b8a8b7a1b5a532a2b1b7817120a3b2713270323210b3107385a0b2b251b05121505310 1 11 (66622918177497) box21995_14_gram36 box21995_14_gram39
private theorem box21995_14_gram35_checked : box21995_14_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram35_run box21995_14_gram35_left_eq box21995_14_gram35_right_eq box21995_14_gram36_checked box21995_14_gram39_checked

def box21995_14_gram25 : Tree 12 := .split 0 0x0 0 5 (177104068401801) box21995_14_gram26 box21995_14_gram35
theorem box21995_14_gram25_checked : box21995_14_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram25_run box21995_14_gram25_left_eq box21995_14_gram25_right_eq box21995_14_gram26_checked box21995_14_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
