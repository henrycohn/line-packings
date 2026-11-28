module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.Bounds

/-! # Gram checks for row 21995 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_1_gram10_run : box21995_1_gram9_left.bind (run row21995Orientation.signs 0 0x0) = box21995_1_gram9_left :=
  run_from_zero row21995Orientation.signs 0 box21995_1_gram9_left

private def box21995_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram9_left 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box21995_1_gram10_left : Option (Grid 12) := box21995_1_gram10_leftRows.map Grid.ofRows
private theorem box21995_1_gram10_left_eq : splitChild? row21995Orientation.signs box21995_1_gram9_left 0 0 0 5 (182928770499391) false = box21995_1_gram10_left := by decide +kernel

private def box21995_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram9_left 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box21995_1_gram10_right : Option (Grid 12) := box21995_1_gram10_rightRows.map Grid.ofRows
private theorem box21995_1_gram10_right_eq : splitChild? row21995Orientation.signs box21995_1_gram9_left 0 0 0 5 (182928770499391) true = box21995_1_gram10_right := by decide +kernel

private def box21995_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram10_left.bind (run row21995Orientation.signs 25 0x738571537532b75121303210738571857153215375322130321086b973857532b690b490b460213032107385b05121505310))).map Grid.toRows)
private def box21995_1_gram11_run0 : Option (Grid 12) := box21995_1_gram11_run0Rows.map Grid.ofRows
private theorem box21995_1_gram11_run0_eq : (box21995_1_gram10_left.bind (run row21995Orientation.signs 25 0x738571537532b75121303210738571857153215375322130321086b973857532b690b490b460213032107385b05121505310)) = box21995_1_gram11_run0 := by decide +kernel

private theorem box21995_1_gram11_run : box21995_1_gram10_left.bind (run row21995Orientation.signs 25 0x738571537532b75121303210738571857153215375322130321086b973857532b690b490b460213032107385b05121505310) = box21995_1_gram11_run0 :=
  box21995_1_gram11_run0_eq

private def box21995_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram11_run0 0 0 1 11 (74007615705495) false).map Grid.toRows)
private def box21995_1_gram11_left : Option (Grid 12) := box21995_1_gram11_leftRows.map Grid.ofRows
private theorem box21995_1_gram11_left_eq : splitChild? row21995Orientation.signs box21995_1_gram11_run0 0 0 1 11 (74007615705495) false = box21995_1_gram11_left := by decide +kernel

private def box21995_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram11_run0 0 0 1 11 (74007615705495) true).map Grid.toRows)
private def box21995_1_gram11_right : Option (Grid 12) := box21995_1_gram11_rightRows.map Grid.ofRows
private theorem box21995_1_gram11_right_eq : splitChild? row21995Orientation.signs box21995_1_gram11_run0 0 0 1 11 (74007615705495) true = box21995_1_gram11_right := by decide +kernel

private def box21995_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram11_left.bind (run row21995Orientation.signs 4 0xb1a4a1b8a8b7b781))).map Grid.toRows)
private def box21995_1_gram12_run0 : Option (Grid 12) := box21995_1_gram12_run0Rows.map Grid.ofRows
private theorem box21995_1_gram12_run0_eq : (box21995_1_gram11_left.bind (run row21995Orientation.signs 4 0xb1a4a1b8a8b7b781)) = box21995_1_gram12_run0 := by decide +kernel

private theorem box21995_1_gram12_run : box21995_1_gram11_left.bind (run row21995Orientation.signs 4 0xb1a4a1b8a8b7b781) = box21995_1_gram12_run0 :=
  box21995_1_gram12_run0_eq

def box21995_1_gram12 : Tree 12 := .close 4 0xb1a4a1b8a8b7b781
private theorem box21995_1_gram12_checked : box21995_1_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram12_run (by decide +kernel)

private def box21995_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram11_right.bind (run row21995Orientation.signs 32 0xa1b8a187a194a854a5b154b154818451b490946084a7a1b454b174514051b490b460946074ba6072703254b1b78154818451405176b0b690b490946084baa8b784b67385718560727532703286b154b1b781405176b091b061b0b690b490b4607385715370537532703254b1b781b0513210))).map Grid.toRows)
private def box21995_1_gram13_run0 : Option (Grid 12) := box21995_1_gram13_run0Rows.map Grid.ofRows
private theorem box21995_1_gram13_run0_eq : (box21995_1_gram11_right.bind (run row21995Orientation.signs 32 0xa1b8a187a194a854a5b154b154818451b490946084a7a1b454b174514051b490b460946074ba6072703254b1b78154818451405176b0b690b490946084baa8b784b67385718560727532703286b154b1b781405176b091b061b0b690b490b4607385715370537532703254b1b781b0513210)) = box21995_1_gram13_run0 := by decide +kernel

private def box21995_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram13_run0.bind (run row21995Orientation.signs 25 0xa1b8a187a194a854a5b154b154818451b490946084a7a1b454b174514051b490b460946074ba6072703254b1b78154818451))).map Grid.toRows)
private def box21995_1_gram13_run32 : Option (Grid 12) := box21995_1_gram13_run32Rows.map Grid.ofRows
private theorem box21995_1_gram13_run32_eq : (box21995_1_gram13_run0.bind (run row21995Orientation.signs 25 0xa1b8a187a194a854a5b154b154818451b490946084a7a1b454b174514051b490b460946074ba6072703254b1b78154818451)) = box21995_1_gram13_run32 := by decide +kernel

private theorem box21995_1_gram13_run : box21995_1_gram11_right.bind (run row21995Orientation.signs 57 0xa1b8a187a194a854a5b154b154818451b490946084a7a1b454b174514051b490b460946074ba6072703254b1b78154818451405176b0b690b490946084baa8b784b67385718560727532703286b154b1b781405176b091b061b0b690b490b4607385715370537532703254b1b781b0513210) = box21995_1_gram13_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa1b8a187a194a854a5b154b154818451b490946084a7a1b454b174514051b490b460946074ba6072703254b1b78154818451405176b0b690b490946084baa8b784b67385718560727532703286b154b1b781405176b091b061b0b690b490b4607385715370537532703254b1b781b0513210 box21995_1_gram13_run0_eq (box21995_1_gram13_run32_eq)

def box21995_1_gram13 : Tree 12 := .close 57 0xa1b8a187a194a854a5b154b154818451b490946084a7a1b454b174514051b490b460946074ba6072703254b1b78154818451405176b0b690b490946084baa8b784b67385718560727532703286b154b1b781405176b091b061b0b690b490b4607385715370537532703254b1b781b0513210
private theorem box21995_1_gram13_checked : box21995_1_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram13_run (by decide +kernel)

def box21995_1_gram11 : Tree 12 := .split 25 0x738571537532b75121303210738571857153215375322130321086b973857532b690b490b460213032107385b05121505310 1 11 (74007615705495) box21995_1_gram12 box21995_1_gram13
private theorem box21995_1_gram11_checked : box21995_1_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box21995_1_gram11_run box21995_1_gram11_left_eq box21995_1_gram11_right_eq box21995_1_gram12_checked box21995_1_gram13_checked

private def box21995_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram10_right.bind (run row21995Orientation.signs 8 0x32107385215375323210215321505310))).map Grid.toRows)
private def box21995_1_gram14_run0 : Option (Grid 12) := box21995_1_gram14_run0Rows.map Grid.ofRows
private theorem box21995_1_gram14_run0_eq : (box21995_1_gram10_right.bind (run row21995Orientation.signs 8 0x32107385215375323210215321505310)) = box21995_1_gram14_run0 := by decide +kernel

private theorem box21995_1_gram14_run : box21995_1_gram10_right.bind (run row21995Orientation.signs 8 0x32107385215375323210215321505310) = box21995_1_gram14_run0 :=
  box21995_1_gram14_run0_eq

private def box21995_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram14_run0 0 0 1 11 (74007615705495) false).map Grid.toRows)
private def box21995_1_gram14_left : Option (Grid 12) := box21995_1_gram14_leftRows.map Grid.ofRows
private theorem box21995_1_gram14_left_eq : splitChild? row21995Orientation.signs box21995_1_gram14_run0 0 0 1 11 (74007615705495) false = box21995_1_gram14_left := by decide +kernel

private def box21995_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram14_run0 0 0 1 11 (74007615705495) true).map Grid.toRows)
private def box21995_1_gram14_right : Option (Grid 12) := box21995_1_gram14_rightRows.map Grid.ofRows
private theorem box21995_1_gram14_right_eq : splitChild? row21995Orientation.signs box21995_1_gram14_run0 0 0 1 11 (74007615705495) true = box21995_1_gram14_right := by decide +kernel

private def box21995_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram14_left.bind (run row21995Orientation.signs 9 0xa8b7b781718571537532b690b720b251b051))).map Grid.toRows)
private def box21995_1_gram15_run0 : Option (Grid 12) := box21995_1_gram15_run0Rows.map Grid.ofRows
private theorem box21995_1_gram15_run0_eq : (box21995_1_gram14_left.bind (run row21995Orientation.signs 9 0xa8b7b781718571537532b690b720b251b051)) = box21995_1_gram15_run0 := by decide +kernel

private theorem box21995_1_gram15_run : box21995_1_gram14_left.bind (run row21995Orientation.signs 9 0xa8b7b781718571537532b690b720b251b051) = box21995_1_gram15_run0 :=
  box21995_1_gram15_run0_eq

private def box21995_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram15_run0 0 0 0 5 (193727762725885) false).map Grid.toRows)
private def box21995_1_gram15_left : Option (Grid 12) := box21995_1_gram15_leftRows.map Grid.ofRows
private theorem box21995_1_gram15_left_eq : splitChild? row21995Orientation.signs box21995_1_gram15_run0 0 0 0 5 (193727762725885) false = box21995_1_gram15_left := by decide +kernel

private def box21995_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram15_run0 0 0 0 5 (193727762725885) true).map Grid.toRows)
private def box21995_1_gram15_right : Option (Grid 12) := box21995_1_gram15_rightRows.map Grid.ofRows
private theorem box21995_1_gram15_right_eq : splitChild? row21995Orientation.signs box21995_1_gram15_run0 0 0 0 5 (193727762725885) true = box21995_1_gram15_right := by decide +kernel

private def box21995_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram15_left.bind (run row21995Orientation.signs 30 0xb4a1b460a1b8a854a5b15481845184baa8b784b6a16486b154b1b78161b0b690a690b490b46086b9a087715380537053a0b280b1b251b05121505310))).map Grid.toRows)
private def box21995_1_gram16_run0 : Option (Grid 12) := box21995_1_gram16_run0Rows.map Grid.ofRows
private theorem box21995_1_gram16_run0_eq : (box21995_1_gram15_left.bind (run row21995Orientation.signs 30 0xb4a1b460a1b8a854a5b15481845184baa8b784b6a16486b154b1b78161b0b690a690b490b46086b9a087715380537053a0b280b1b251b05121505310)) = box21995_1_gram16_run0 := by decide +kernel

private theorem box21995_1_gram16_run : box21995_1_gram15_left.bind (run row21995Orientation.signs 30 0xb4a1b460a1b8a854a5b15481845184baa8b784b6a16486b154b1b78161b0b690a690b490b46086b9a087715380537053a0b280b1b251b05121505310) = box21995_1_gram16_run0 :=
  box21995_1_gram16_run0_eq

def box21995_1_gram16 : Tree 12 := .close 30 0xb4a1b460a1b8a854a5b15481845184baa8b784b6a16486b154b1b78161b0b690a690b490b46086b9a087715380537053a0b280b1b251b05121505310
private theorem box21995_1_gram16_checked : box21995_1_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram16_run (by decide +kernel)

private def box21995_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram15_right.bind (run row21995Orientation.signs 24 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a1b471532153a8b2b4603210a3b5738582532153b351b251b05121505310))).map Grid.toRows)
private def box21995_1_gram17_run0 : Option (Grid 12) := box21995_1_gram17_run0Rows.map Grid.ofRows
private theorem box21995_1_gram17_run0_eq : (box21995_1_gram15_right.bind (run row21995Orientation.signs 24 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a1b471532153a8b2b4603210a3b5738582532153b351b251b05121505310)) = box21995_1_gram17_run0 := by decide +kernel

private theorem box21995_1_gram17_run : box21995_1_gram15_right.bind (run row21995Orientation.signs 24 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a1b471532153a8b2b4603210a3b5738582532153b351b251b05121505310) = box21995_1_gram17_run0 :=
  box21995_1_gram17_run0_eq

def box21995_1_gram17 : Tree 12 := .close 24 0xb1a4a1b8a8b7a132a2b1b781b2513210a3b8a1b471532153a8b2b4603210a3b5738582532153b351b251b05121505310
private theorem box21995_1_gram17_checked : box21995_1_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram17_run (by decide +kernel)

def box21995_1_gram15 : Tree 12 := .split 9 0xa8b7b781718571537532b690b720b251b051 0 5 (193727762725885) box21995_1_gram16 box21995_1_gram17
private theorem box21995_1_gram15_checked : box21995_1_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box21995_1_gram15_run box21995_1_gram15_left_eq box21995_1_gram15_right_eq box21995_1_gram16_checked box21995_1_gram17_checked

private def box21995_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram14_right.bind (run row21995Orientation.signs 10 0x738575327385753273857532b69073857532b051))).map Grid.toRows)
private def box21995_1_gram18_run0 : Option (Grid 12) := box21995_1_gram18_run0Rows.map Grid.ofRows
private theorem box21995_1_gram18_run0_eq : (box21995_1_gram14_right.bind (run row21995Orientation.signs 10 0x738575327385753273857532b69073857532b051)) = box21995_1_gram18_run0 := by decide +kernel

private theorem box21995_1_gram18_run : box21995_1_gram14_right.bind (run row21995Orientation.signs 10 0x738575327385753273857532b69073857532b051) = box21995_1_gram18_run0 :=
  box21995_1_gram18_run0_eq

private def box21995_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram18_run0 0 0 0 5 (193727762725885) false).map Grid.toRows)
private def box21995_1_gram18_left : Option (Grid 12) := box21995_1_gram18_leftRows.map Grid.ofRows
private theorem box21995_1_gram18_left_eq : splitChild? row21995Orientation.signs box21995_1_gram18_run0 0 0 0 5 (193727762725885) false = box21995_1_gram18_left := by decide +kernel

private def box21995_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram18_run0 0 0 0 5 (193727762725885) true).map Grid.toRows)
private def box21995_1_gram18_right : Option (Grid 12) := box21995_1_gram18_rightRows.map Grid.ofRows
private theorem box21995_1_gram18_right_eq : splitChild? row21995Orientation.signs box21995_1_gram18_run0 0 0 0 5 (193727762725885) true = box21995_1_gram18_right := by decide +kernel

private def box21995_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram18_left.bind (run row21995Orientation.signs 32 0xb4a1b481b460a1b884a7a1877164a854745343727532a5b154b142b15481428184514351405143b0b46074ba84a774b154b1b781548184514051b46074baa8b784a7a164713274b154b17491b7814051a690b46074baa08784b67385978371537053a8b2976276527532713286b165b154b1b78192b091b061b0b690b490b460321086b992b6738598b382538053a0b27532713280b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_1_gram19_run0 : Option (Grid 12) := box21995_1_gram19_run0Rows.map Grid.ofRows
private theorem box21995_1_gram19_run0_eq : (box21995_1_gram18_left.bind (run row21995Orientation.signs 32 0xb4a1b481b460a1b884a7a1877164a854745343727532a5b154b142b15481428184514351405143b0b46074ba84a774b154b1b781548184514051b46074baa8b784a7a164713274b154b17491b7814051a690b46074baa08784b67385978371537053a8b2976276527532713286b165b154b1b78192b091b061b0b690b490b460321086b992b6738598b382538053a0b27532713280b1b351b251b051325021505310)) = box21995_1_gram19_run0 := by decide +kernel

private def box21995_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram19_run0.bind (run row21995Orientation.signs 32 0xb4a1b481b460a1b884a7a1877164a854745343727532a5b154b142b15481428184514351405143b0b46074ba84a774b154b1b781548184514051b46074baa8b784a7a164713274b154b17491b7814051a690b46074baa08784b67385978371537053))).map Grid.toRows)
private def box21995_1_gram19_run32 : Option (Grid 12) := box21995_1_gram19_run32Rows.map Grid.ofRows
private theorem box21995_1_gram19_run32_eq : (box21995_1_gram19_run0.bind (run row21995Orientation.signs 32 0xb4a1b481b460a1b884a7a1877164a854745343727532a5b154b142b15481428184514351405143b0b46074ba84a774b154b1b781548184514051b46074baa8b784a7a164713274b154b17491b7814051a690b46074baa08784b67385978371537053)) = box21995_1_gram19_run32 := by decide +kernel

private def box21995_1_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram19_run32.bind (run row21995Orientation.signs 17 0xb4a1b481b460a1b884a7a1877164a854745343727532a5b154b142b1548142818451))).map Grid.toRows)
private def box21995_1_gram19_run64 : Option (Grid 12) := box21995_1_gram19_run64Rows.map Grid.ofRows
private theorem box21995_1_gram19_run64_eq : (box21995_1_gram19_run32.bind (run row21995Orientation.signs 17 0xb4a1b481b460a1b884a7a1877164a854745343727532a5b154b142b1548142818451)) = box21995_1_gram19_run64 := by decide +kernel

private theorem box21995_1_gram19_run : box21995_1_gram18_left.bind (run row21995Orientation.signs 81 0xb4a1b481b460a1b884a7a1877164a854745343727532a5b154b142b15481428184514351405143b0b46074ba84a774b154b1b781548184514051b46074baa8b784a7a164713274b154b17491b7814051a690b46074baa08784b67385978371537053a8b2976276527532713286b165b154b1b78192b091b061b0b690b490b460321086b992b6738598b382538053a0b27532713280b1b351b251b051325021505310) = box21995_1_gram19_run64 :=
  run_from_eq row21995Orientation.signs 32 49 0xb4a1b481b460a1b884a7a1877164a854745343727532a5b154b142b15481428184514351405143b0b46074ba84a774b154b1b781548184514051b46074baa8b784a7a164713274b154b17491b7814051a690b46074baa08784b67385978371537053a8b2976276527532713286b165b154b1b78192b091b061b0b690b490b460321086b992b6738598b382538053a0b27532713280b1b351b251b051325021505310 box21995_1_gram19_run0_eq (run_from_eq row21995Orientation.signs 32 17 0xb4a1b481b460a1b884a7a1877164a854745343727532a5b154b142b15481428184514351405143b0b46074ba84a774b154b1b781548184514051b46074baa8b784a7a164713274b154b17491b7814051a690b46074baa08784b67385978371537053 box21995_1_gram19_run32_eq (box21995_1_gram19_run64_eq))

def box21995_1_gram19 : Tree 12 := .close 81 0xb4a1b481b460a1b884a7a1877164a854745343727532a5b154b142b15481428184514351405143b0b46074ba84a774b154b1b781548184514051b46074baa8b784a7a164713274b154b17491b7814051a690b46074baa08784b67385978371537053a8b2976276527532713286b165b154b1b78192b091b061b0b690b490b460321086b992b6738598b382538053a0b27532713280b1b351b251b051325021505310
private theorem box21995_1_gram19_checked : box21995_1_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram19_run (by decide +kernel)

private def box21995_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram18_right.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a1b4b7a47453437254814281b4514231b46074ba84a77453b7815481405184a774537532713254818451321074ba84a77385849374532153a8b27532b7814351b251321074ba7385825321537532713254b1b78143b0b4603210738598b3215375327132b351b051325021505310))).map Grid.toRows)
private def box21995_1_gram20_run0 : Option (Grid 12) := box21995_1_gram20_run0Rows.map Grid.ofRows
private theorem box21995_1_gram20_run0_eq : (box21995_1_gram18_right.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a1b4b7a47453437254814281b4514231b46074ba84a77453b7815481405184a774537532713254818451321074ba84a77385849374532153a8b27532b7814351b251321074ba7385825321537532713254b1b78143b0b4603210738598b3215375327132b351b051325021505310)) = box21995_1_gram20_run0 := by decide +kernel

private def box21995_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram20_run0.bind (run row21995Orientation.signs 26 0x41baa1b8a8b7a1b4b7a47453437254814281b4514231b46074ba84a77453b7815481405184a774537532713254818451321074ba))).map Grid.toRows)
private def box21995_1_gram20_run32 : Option (Grid 12) := box21995_1_gram20_run32Rows.map Grid.ofRows
private theorem box21995_1_gram20_run32_eq : (box21995_1_gram20_run0.bind (run row21995Orientation.signs 26 0x41baa1b8a8b7a1b4b7a47453437254814281b4514231b46074ba84a77453b7815481405184a774537532713254818451321074ba)) = box21995_1_gram20_run32 := by decide +kernel

private theorem box21995_1_gram20_run : box21995_1_gram18_right.bind (run row21995Orientation.signs 58 0x41baa1b8a8b7a1b4b7a47453437254814281b4514231b46074ba84a77453b7815481405184a774537532713254818451321074ba84a77385849374532153a8b27532b7814351b251321074ba7385825321537532713254b1b78143b0b4603210738598b3215375327132b351b051325021505310) = box21995_1_gram20_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0x41baa1b8a8b7a1b4b7a47453437254814281b4514231b46074ba84a77453b7815481405184a774537532713254818451321074ba84a77385849374532153a8b27532b7814351b251321074ba7385825321537532713254b1b78143b0b4603210738598b3215375327132b351b051325021505310 box21995_1_gram20_run0_eq (box21995_1_gram20_run32_eq)

def box21995_1_gram20 : Tree 12 := .close 58 0x41baa1b8a8b7a1b4b7a47453437254814281b4514231b46074ba84a77453b7815481405184a774537532713254818451321074ba84a77385849374532153a8b27532b7814351b251321074ba7385825321537532713254b1b78143b0b4603210738598b3215375327132b351b051325021505310
private theorem box21995_1_gram20_checked : box21995_1_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram20_run (by decide +kernel)

def box21995_1_gram18 : Tree 12 := .split 10 0x738575327385753273857532b69073857532b051 0 5 (193727762725885) box21995_1_gram19 box21995_1_gram20
private theorem box21995_1_gram18_checked : box21995_1_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram18_run box21995_1_gram18_left_eq box21995_1_gram18_right_eq box21995_1_gram19_checked box21995_1_gram20_checked

def box21995_1_gram14 : Tree 12 := .split 8 0x32107385215375323210215321505310 1 11 (74007615705495) box21995_1_gram15 box21995_1_gram18
private theorem box21995_1_gram14_checked : box21995_1_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram14_run box21995_1_gram14_left_eq box21995_1_gram14_right_eq box21995_1_gram15_checked box21995_1_gram18_checked

def box21995_1_gram10 : Tree 12 := .split 0 0x0 0 5 (182928770499391) box21995_1_gram11 box21995_1_gram14
theorem box21995_1_gram10_checked : box21995_1_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box21995_1_gram10_run box21995_1_gram10_left_eq box21995_1_gram10_right_eq box21995_1_gram11_checked box21995_1_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
