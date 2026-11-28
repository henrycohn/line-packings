module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds

/-! # Gram checks for row 21995 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_4_gram14_run : box21995_4_gram13_left.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram13_left :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram13_left

private def box21995_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram13_left 0 0 0 5 (184088319233202) false).map Grid.toRows)
private def box21995_4_gram14_left : Option (Grid 12) := box21995_4_gram14_leftRows.map Grid.ofRows
private theorem box21995_4_gram14_left_eq : splitChild? row21995Orientation.signs box21995_4_gram13_left 0 0 0 5 (184088319233202) false = box21995_4_gram14_left := by decide +kernel

private def box21995_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram13_left 0 0 0 5 (184088319233202) true).map Grid.toRows)
private def box21995_4_gram14_right : Option (Grid 12) := box21995_4_gram14_rightRows.map Grid.ofRows
private theorem box21995_4_gram14_right_eq : splitChild? row21995Orientation.signs box21995_4_gram13_left 0 0 0 5 (184088319233202) true = box21995_4_gram14_right := by decide +kernel

private def box21995_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram14_left.bind (run row21995Orientation.signs 26 0x7153713221303210738521537532213032107385215375322130321086b973857532b690b490b460213032107385b05121505310))).map Grid.toRows)
private def box21995_4_gram15_run0 : Option (Grid 12) := box21995_4_gram15_run0Rows.map Grid.ofRows
private theorem box21995_4_gram15_run0_eq : (box21995_4_gram14_left.bind (run row21995Orientation.signs 26 0x7153713221303210738521537532213032107385215375322130321086b973857532b690b490b460213032107385b05121505310)) = box21995_4_gram15_run0 := by decide +kernel

private theorem box21995_4_gram15_run : box21995_4_gram14_left.bind (run row21995Orientation.signs 26 0x7153713221303210738521537532213032107385215375322130321086b973857532b690b490b460213032107385b05121505310) = box21995_4_gram15_run0 :=
  box21995_4_gram15_run0_eq

private def box21995_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram15_run0 0 0 1 11 (76570603285805) false).map Grid.toRows)
private def box21995_4_gram15_left : Option (Grid 12) := box21995_4_gram15_leftRows.map Grid.ofRows
private theorem box21995_4_gram15_left_eq : splitChild? row21995Orientation.signs box21995_4_gram15_run0 0 0 1 11 (76570603285805) false = box21995_4_gram15_left := by decide +kernel

private def box21995_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram15_run0 0 0 1 11 (76570603285805) true).map Grid.toRows)
private def box21995_4_gram15_right : Option (Grid 12) := box21995_4_gram15_rightRows.map Grid.ofRows
private theorem box21995_4_gram15_right_eq : splitChild? row21995Orientation.signs box21995_4_gram15_run0 0 0 1 11 (76570603285805) true = box21995_4_gram15_right := by decide +kernel

private def box21995_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram15_left.bind (run row21995Orientation.signs 32 0x84ba54b1b4514051b49094605481405184ba54b1b490946040515481845184baa8b784b654b1b781b4909460713240517385753254b1b490946073857153753240517385753254b1b4607385753286b1405161b0b6907385753254b1b751b05121303210))).map Grid.toRows)
private def box21995_4_gram16_run0 : Option (Grid 12) := box21995_4_gram16_run0Rows.map Grid.ofRows
private theorem box21995_4_gram16_run0_eq : (box21995_4_gram15_left.bind (run row21995Orientation.signs 32 0x84ba54b1b4514051b49094605481405184ba54b1b490946040515481845184baa8b784b654b1b781b4909460713240517385753254b1b490946073857153753240517385753254b1b4607385753286b1405161b0b6907385753254b1b751b05121303210)) = box21995_4_gram16_run0 := by decide +kernel

private def box21995_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram16_run0.bind (run row21995Orientation.signs 18 0x84ba54b1b4514051b49094605481405184ba54b1b490946040515481845184baa8b784b6))).map Grid.toRows)
private def box21995_4_gram16_run32 : Option (Grid 12) := box21995_4_gram16_run32Rows.map Grid.ofRows
private theorem box21995_4_gram16_run32_eq : (box21995_4_gram16_run0.bind (run row21995Orientation.signs 18 0x84ba54b1b4514051b49094605481405184ba54b1b490946040515481845184baa8b784b6)) = box21995_4_gram16_run32 := by decide +kernel

private theorem box21995_4_gram16_run : box21995_4_gram15_left.bind (run row21995Orientation.signs 50 0x84ba54b1b4514051b49094605481405184ba54b1b490946040515481845184baa8b784b654b1b781b4909460713240517385753254b1b490946073857153753240517385753254b1b4607385753286b1405161b0b6907385753254b1b751b05121303210) = box21995_4_gram16_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x84ba54b1b4514051b49094605481405184ba54b1b490946040515481845184baa8b784b654b1b781b4909460713240517385753254b1b490946073857153753240517385753254b1b4607385753286b1405161b0b6907385753254b1b751b05121303210 box21995_4_gram16_run0_eq (box21995_4_gram16_run32_eq)

private def box21995_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram16_run32 0 0 0 5 (173314947513215) false).map Grid.toRows)
private def box21995_4_gram16_left : Option (Grid 12) := box21995_4_gram16_leftRows.map Grid.ofRows
private theorem box21995_4_gram16_left_eq : splitChild? row21995Orientation.signs box21995_4_gram16_run32 0 0 0 5 (173314947513215) false = box21995_4_gram16_left := by decide +kernel

private def box21995_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram16_run32 0 0 0 5 (173314947513215) true).map Grid.toRows)
private def box21995_4_gram16_right : Option (Grid 12) := box21995_4_gram16_rightRows.map Grid.ofRows
private theorem box21995_4_gram16_right_eq : splitChild? row21995Orientation.signs box21995_4_gram16_run32 0 0 0 5 (173314947513215) true = box21995_4_gram16_right := by decide +kernel

private def box21995_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram16_left.bind (run row21995Orientation.signs 29 0xa194a184a8b184b1b4a194b091b0b4a0b490a1909460a94084baa1b8a187a087a0948153715380537053a0b2b251b0514051b490946021505310))).map Grid.toRows)
private def box21995_4_gram17_run0 : Option (Grid 12) := box21995_4_gram17_run0Rows.map Grid.ofRows
private theorem box21995_4_gram17_run0_eq : (box21995_4_gram16_left.bind (run row21995Orientation.signs 29 0xa194a184a8b184b1b4a194b091b0b4a0b490a1909460a94084baa1b8a187a087a0948153715380537053a0b2b251b0514051b490946021505310)) = box21995_4_gram17_run0 := by decide +kernel

private theorem box21995_4_gram17_run : box21995_4_gram16_left.bind (run row21995Orientation.signs 29 0xa194a184a8b184b1b4a194b091b0b4a0b490a1909460a94084baa1b8a187a087a0948153715380537053a0b2b251b0514051b490946021505310) = box21995_4_gram17_run0 :=
  box21995_4_gram17_run0_eq

def box21995_4_gram17 : Tree 12 := .close 29 0xa194a184a8b184b1b4a194b091b0b4a0b490a1909460a94084baa1b8a187a087a0948153715380537053a0b2b251b0514051b490946021505310
private theorem box21995_4_gram17_checked : box21995_4_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram17_run (by decide +kernel)

private def box21995_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram16_right.bind (run row21995Orientation.signs 15 0x41baa1b8a187a1b4a854715384b154b1b4518451b4605481b05140515310))).map Grid.toRows)
private def box21995_4_gram18_run0 : Option (Grid 12) := box21995_4_gram18_run0Rows.map Grid.ofRows
private theorem box21995_4_gram18_run0_eq : (box21995_4_gram16_right.bind (run row21995Orientation.signs 15 0x41baa1b8a187a1b4a854715384b154b1b4518451b4605481b05140515310)) = box21995_4_gram18_run0 := by decide +kernel

private theorem box21995_4_gram18_run : box21995_4_gram16_right.bind (run row21995Orientation.signs 15 0x41baa1b8a187a1b4a854715384b154b1b4518451b4605481b05140515310) = box21995_4_gram18_run0 :=
  box21995_4_gram18_run0_eq

def box21995_4_gram18 : Tree 12 := .close 15 0x41baa1b8a187a1b4a854715384b154b1b4518451b4605481b05140515310
private theorem box21995_4_gram18_checked : box21995_4_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram18_run (by decide +kernel)

def box21995_4_gram16 : Tree 12 := .split 50 0x84ba54b1b4514051b49094605481405184ba54b1b490946040515481845184baa8b784b654b1b781b4909460713240517385753254b1b490946073857153753240517385753254b1b4607385753286b1405161b0b6907385753254b1b751b05121303210 0 5 (173314947513215) box21995_4_gram17 box21995_4_gram18
private theorem box21995_4_gram16_checked : box21995_4_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram16_run box21995_4_gram16_left_eq box21995_4_gram16_right_eq box21995_4_gram17_checked box21995_4_gram18_checked

private def box21995_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram15_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_4_gram19_run0 : Option (Grid 12) := box21995_4_gram19_run0Rows.map Grid.ofRows
private theorem box21995_4_gram19_run0_eq : (box21995_4_gram15_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_4_gram19_run0 := by decide +kernel

private theorem box21995_4_gram19_run : box21995_4_gram15_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_4_gram19_run0 :=
  box21995_4_gram19_run0_eq

private def box21995_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram19_run0 0 0 0 5 (173314947513215) false).map Grid.toRows)
private def box21995_4_gram19_left : Option (Grid 12) := box21995_4_gram19_leftRows.map Grid.ofRows
private theorem box21995_4_gram19_left_eq : splitChild? row21995Orientation.signs box21995_4_gram19_run0 0 0 0 5 (173314947513215) false = box21995_4_gram19_left := by decide +kernel

private def box21995_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram19_run0 0 0 0 5 (173314947513215) true).map Grid.toRows)
private def box21995_4_gram19_right : Option (Grid 12) := box21995_4_gram19_rightRows.map Grid.ofRows
private theorem box21995_4_gram19_right_eq : splitChild? row21995Orientation.signs box21995_4_gram19_run0 0 0 0 5 (173314947513215) true = box21995_4_gram19_right := by decide +kernel

private def box21995_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram19_left.bind (run row21995Orientation.signs 32 0xb7417431b4a0b490946074ba71ba40baa0874375a194a094a164a0646072b732753271327032b7815481b251a6b076b0b46094602130321084ba74baa8b7a0877385715380537053a8b261b2a0b2b732753285b1b7818451b251405191b0b6902130712084103210738582538153715380537053753254b1b351b051b46021505310))).map Grid.toRows)
private def box21995_4_gram20_run0 : Option (Grid 12) := box21995_4_gram20_run0Rows.map Grid.ofRows
private theorem box21995_4_gram20_run0_eq : (box21995_4_gram19_left.bind (run row21995Orientation.signs 32 0xb7417431b4a0b490946074ba71ba40baa0874375a194a094a164a0646072b732753271327032b7815481b251a6b076b0b46094602130321084ba74baa8b7a0877385715380537053a8b261b2a0b2b732753285b1b7818451b251405191b0b6902130712084103210738582538153715380537053753254b1b351b051b46021505310)) = box21995_4_gram20_run0 := by decide +kernel

private def box21995_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram20_run0.bind (run row21995Orientation.signs 32 0xb7417431b4a0b490946074ba71ba40baa0874375a194a094a164a0646072b732753271327032b7815481b251a6b076b0b46094602130321084ba74baa8b7a0877385))).map Grid.toRows)
private def box21995_4_gram20_run32 : Option (Grid 12) := box21995_4_gram20_run32Rows.map Grid.ofRows
private theorem box21995_4_gram20_run32_eq : (box21995_4_gram20_run0.bind (run row21995Orientation.signs 32 0xb7417431b4a0b490946074ba71ba40baa0874375a194a094a164a0646072b732753271327032b7815481b251a6b076b0b46094602130321084ba74baa8b7a0877385)) = box21995_4_gram20_run32 := by decide +kernel

private def box21995_4_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram20_run32.bind (run row21995Orientation.signs 1 0xb741))).map Grid.toRows)
private def box21995_4_gram20_run64 : Option (Grid 12) := box21995_4_gram20_run64Rows.map Grid.ofRows
private theorem box21995_4_gram20_run64_eq : (box21995_4_gram20_run32.bind (run row21995Orientation.signs 1 0xb741)) = box21995_4_gram20_run64 := by decide +kernel

private theorem box21995_4_gram20_run : box21995_4_gram19_left.bind (run row21995Orientation.signs 65 0xb7417431b4a0b490946074ba71ba40baa0874375a194a094a164a0646072b732753271327032b7815481b251a6b076b0b46094602130321084ba74baa8b7a0877385715380537053a8b261b2a0b2b732753285b1b7818451b251405191b0b6902130712084103210738582538153715380537053753254b1b351b051b46021505310) = box21995_4_gram20_run64 :=
  run_from_eq row21995Orientation.signs 32 33 0xb7417431b4a0b490946074ba71ba40baa0874375a194a094a164a0646072b732753271327032b7815481b251a6b076b0b46094602130321084ba74baa8b7a0877385715380537053a8b261b2a0b2b732753285b1b7818451b251405191b0b6902130712084103210738582538153715380537053753254b1b351b051b46021505310 box21995_4_gram20_run0_eq (run_from_eq row21995Orientation.signs 32 1 0xb7417431b4a0b490946074ba71ba40baa0874375a194a094a164a0646072b732753271327032b7815481b251a6b076b0b46094602130321084ba74baa8b7a0877385 box21995_4_gram20_run32_eq (box21995_4_gram20_run64_eq))

def box21995_4_gram20 : Tree 12 := .close 65 0xb7417431b4a0b490946074ba71ba40baa0874375a194a094a164a0646072b732753271327032b7815481b251a6b076b0b46094602130321084ba74baa8b7a0877385715380537053a8b261b2a0b2b732753285b1b7818451b251405191b0b6902130712084103210738582538153715380537053753254b1b351b051b46021505310
private theorem box21995_4_gram20_checked : box21995_4_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram20_run (by decide +kernel)

private def box21995_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram19_right.bind (run row21995Orientation.signs 32 0x84a7a287a087a16471537053703254b1548174514051a6b0b46074baa3b884a7a08773857532703254b1548174514051b46084ba74baa8b77385b7327532713254b1b78154814051b46084baa8b7738571537053b732753254b1b78154814051b46084ba73857153753254b1548184514051b46084baa8b784b67385753254b1b7814051b4607153713254b14051b4607385b732753286b154b1405161b0b4603210738582538053a0b2753254b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_4_gram21_run0 : Option (Grid 12) := box21995_4_gram21_run0Rows.map Grid.ofRows
private theorem box21995_4_gram21_run0_eq : (box21995_4_gram19_right.bind (run row21995Orientation.signs 32 0x84a7a287a087a16471537053703254b1548174514051a6b0b46074baa3b884a7a08773857532703254b1548174514051b46084ba74baa8b77385b7327532713254b1b78154814051b46084baa8b7738571537053b732753254b1b78154814051b46084ba73857153753254b1548184514051b46084baa8b784b67385753254b1b7814051b4607153713254b14051b4607385b732753286b154b1405161b0b4603210738582538053a0b2753254b1b351b251b051b460325021505310)) = box21995_4_gram21_run0 := by decide +kernel

private def box21995_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram21_run0.bind (run row21995Orientation.signs 32 0x84a7a287a087a16471537053703254b1548174514051a6b0b46074baa3b884a7a08773857532703254b1548174514051b46084ba74baa8b77385b7327532713254b1b78154814051b46084baa8b7738571537053b732753254b1b78154814051b46084ba73857153753254b1548184514051b46084baa8b784b67385))).map Grid.toRows)
private def box21995_4_gram21_run32 : Option (Grid 12) := box21995_4_gram21_run32Rows.map Grid.ofRows
private theorem box21995_4_gram21_run32_eq : (box21995_4_gram21_run0.bind (run row21995Orientation.signs 32 0x84a7a287a087a16471537053703254b1548174514051a6b0b46074baa3b884a7a08773857532703254b1548174514051b46084ba74baa8b77385b7327532713254b1b78154814051b46084baa8b7738571537053b732753254b1b78154814051b46084ba73857153753254b1548184514051b46084baa8b784b67385)) = box21995_4_gram21_run32 := by decide +kernel

private def box21995_4_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram21_run32.bind (run row21995Orientation.signs 30 0x84a7a287a087a16471537053703254b1548174514051a6b0b46074baa3b884a7a08773857532703254b1548174514051b46084ba74baa8b77385b732))).map Grid.toRows)
private def box21995_4_gram21_run64 : Option (Grid 12) := box21995_4_gram21_run64Rows.map Grid.ofRows
private theorem box21995_4_gram21_run64_eq : (box21995_4_gram21_run32.bind (run row21995Orientation.signs 30 0x84a7a287a087a16471537053703254b1548174514051a6b0b46074baa3b884a7a08773857532703254b1548174514051b46084ba74baa8b77385b732)) = box21995_4_gram21_run64 := by decide +kernel

private theorem box21995_4_gram21_run : box21995_4_gram19_right.bind (run row21995Orientation.signs 94 0x84a7a287a087a16471537053703254b1548174514051a6b0b46074baa3b884a7a08773857532703254b1548174514051b46084ba74baa8b77385b7327532713254b1b78154814051b46084baa8b7738571537053b732753254b1b78154814051b46084ba73857153753254b1548184514051b46084baa8b784b67385753254b1b7814051b4607153713254b14051b4607385b732753286b154b1405161b0b4603210738582538053a0b2753254b1b351b251b051b460325021505310) = box21995_4_gram21_run64 :=
  run_from_eq row21995Orientation.signs 32 62 0x84a7a287a087a16471537053703254b1548174514051a6b0b46074baa3b884a7a08773857532703254b1548174514051b46084ba74baa8b77385b7327532713254b1b78154814051b46084baa8b7738571537053b732753254b1b78154814051b46084ba73857153753254b1548184514051b46084baa8b784b67385753254b1b7814051b4607153713254b14051b4607385b732753286b154b1405161b0b4603210738582538053a0b2753254b1b351b251b051b460325021505310 box21995_4_gram21_run0_eq (run_from_eq row21995Orientation.signs 32 30 0x84a7a287a087a16471537053703254b1548174514051a6b0b46074baa3b884a7a08773857532703254b1548174514051b46084ba74baa8b77385b7327532713254b1b78154814051b46084baa8b7738571537053b732753254b1b78154814051b46084ba73857153753254b1548184514051b46084baa8b784b67385 box21995_4_gram21_run32_eq (box21995_4_gram21_run64_eq))

private def box21995_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram21_run64 0 0 1 11 (82437169621594) false).map Grid.toRows)
private def box21995_4_gram21_left : Option (Grid 12) := box21995_4_gram21_leftRows.map Grid.ofRows
private theorem box21995_4_gram21_left_eq : splitChild? row21995Orientation.signs box21995_4_gram21_run64 0 0 1 11 (82437169621594) false = box21995_4_gram21_left := by decide +kernel

private def box21995_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram21_run64 0 0 1 11 (82437169621594) true).map Grid.toRows)
private def box21995_4_gram21_right : Option (Grid 12) := box21995_4_gram21_rightRows.map Grid.ofRows
private theorem box21995_4_gram21_right_eq : splitChild? row21995Orientation.signs box21995_4_gram21_run64 0 0 1 11 (82437169621594) true = box21995_4_gram21_right := by decide +kernel

private def box21995_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram21_left.bind (run row21995Orientation.signs 32 0xa1b881a771a4a194a164a854a573a1327132a5b185b154b1a3b1548184517451a6b091b0b4609460b31084ba74baa3b8a8b77385a164a2738153b732753285b154b1a3b1b7815481b351b251b0514051a6b061b0b460))).map Grid.toRows)
private def box21995_4_gram22_run0 : Option (Grid 12) := box21995_4_gram22_run0Rows.map Grid.ofRows
private theorem box21995_4_gram22_run0_eq : (box21995_4_gram21_left.bind (run row21995Orientation.signs 32 0xa1b881a771a4a194a164a854a573a1327132a5b185b154b1a3b1548184517451a6b091b0b4609460b31084ba74baa3b8a8b77385a164a2738153b732753285b154b1a3b1b7815481b351b251b0514051a6b061b0b460)) = box21995_4_gram22_run0 := by decide +kernel

private def box21995_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram22_run0.bind (run row21995Orientation.signs 11 0xa1b881a771a4a194a164a854a573a1327132a5b185b1))).map Grid.toRows)
private def box21995_4_gram22_run32 : Option (Grid 12) := box21995_4_gram22_run32Rows.map Grid.ofRows
private theorem box21995_4_gram22_run32_eq : (box21995_4_gram22_run0.bind (run row21995Orientation.signs 11 0xa1b881a771a4a194a164a854a573a1327132a5b185b1)) = box21995_4_gram22_run32 := by decide +kernel

private theorem box21995_4_gram22_run : box21995_4_gram21_left.bind (run row21995Orientation.signs 43 0xa1b881a771a4a194a164a854a573a1327132a5b185b154b1a3b1548184517451a6b091b0b4609460b31084ba74baa3b8a8b77385a164a2738153b732753285b154b1a3b1b7815481b351b251b0514051a6b061b0b460) = box21995_4_gram22_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa1b881a771a4a194a164a854a573a1327132a5b185b154b1a3b1548184517451a6b091b0b4609460b31084ba74baa3b8a8b77385a164a2738153b732753285b154b1a3b1b7815481b351b251b0514051a6b061b0b460 box21995_4_gram22_run0_eq (box21995_4_gram22_run32_eq)

def box21995_4_gram22 : Tree 12 := .close 43 0xa1b881a771a4a194a164a854a573a1327132a5b185b154b1a3b1548184517451a6b091b0b4609460b31084ba74baa3b8a8b77385a164a2738153b732753285b154b1a3b1b7815481b351b251b0514051a6b061b0b460
private theorem box21995_4_gram22_checked : box21995_4_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram22_run (by decide +kernel)

private def box21995_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram21_right.bind (run row21995Orientation.signs 26 0x41baa1b881a7a18771a4a194a164a132a3b1a89191b061b0b4609460b31074baa3b898b3a273b732a3b17451b351b251b0514051))).map Grid.toRows)
private def box21995_4_gram23_run0 : Option (Grid 12) := box21995_4_gram23_run0Rows.map Grid.ofRows
private theorem box21995_4_gram23_run0_eq : (box21995_4_gram21_right.bind (run row21995Orientation.signs 26 0x41baa1b881a7a18771a4a194a164a132a3b1a89191b061b0b4609460b31074baa3b898b3a273b732a3b17451b351b251b0514051)) = box21995_4_gram23_run0 := by decide +kernel

private theorem box21995_4_gram23_run : box21995_4_gram21_right.bind (run row21995Orientation.signs 26 0x41baa1b881a7a18771a4a194a164a132a3b1a89191b061b0b4609460b31074baa3b898b3a273b732a3b17451b351b251b0514051) = box21995_4_gram23_run0 :=
  box21995_4_gram23_run0_eq

def box21995_4_gram23 : Tree 12 := .close 26 0x41baa1b881a7a18771a4a194a164a132a3b1a89191b061b0b4609460b31074baa3b898b3a273b732a3b17451b351b251b0514051
private theorem box21995_4_gram23_checked : box21995_4_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram23_run (by decide +kernel)

def box21995_4_gram21 : Tree 12 := .split 94 0x84a7a287a087a16471537053703254b1548174514051a6b0b46074baa3b884a7a08773857532703254b1548174514051b46084ba74baa8b77385b7327532713254b1b78154814051b46084baa8b7738571537053b732753254b1b78154814051b46084ba73857153753254b1548184514051b46084baa8b784b67385753254b1b7814051b4607153713254b14051b4607385b732753286b154b1405161b0b4603210738582538053a0b2753254b1b351b251b051b460325021505310 1 11 (82437169621594) box21995_4_gram22 box21995_4_gram23
private theorem box21995_4_gram21_checked : box21995_4_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram21_run box21995_4_gram21_left_eq box21995_4_gram21_right_eq box21995_4_gram22_checked box21995_4_gram23_checked

def box21995_4_gram19 : Tree 12 := .split 2 0xb690b051 0 5 (173314947513215) box21995_4_gram20 box21995_4_gram21
private theorem box21995_4_gram19_checked : box21995_4_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram19_run box21995_4_gram19_left_eq box21995_4_gram19_right_eq box21995_4_gram20_checked box21995_4_gram21_checked

def box21995_4_gram15 : Tree 12 := .split 26 0x7153713221303210738521537532213032107385215375322130321086b973857532b690b490b460213032107385b05121505310 1 11 (76570603285805) box21995_4_gram16 box21995_4_gram19
private theorem box21995_4_gram15_checked : box21995_4_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram15_run box21995_4_gram15_left_eq box21995_4_gram15_right_eq box21995_4_gram16_checked box21995_4_gram19_checked

private theorem box21995_4_gram24_run : box21995_4_gram14_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram14_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram14_right

private def box21995_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram14_right 0 0 1 11 (76570603285805) false).map Grid.toRows)
private def box21995_4_gram24_left : Option (Grid 12) := box21995_4_gram24_leftRows.map Grid.ofRows
private theorem box21995_4_gram24_left_eq : splitChild? row21995Orientation.signs box21995_4_gram14_right 0 0 1 11 (76570603285805) false = box21995_4_gram24_left := by decide +kernel

private def box21995_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram14_right 0 0 1 11 (76570603285805) true).map Grid.toRows)
private def box21995_4_gram24_right : Option (Grid 12) := box21995_4_gram24_rightRows.map Grid.ofRows
private theorem box21995_4_gram24_right_eq : splitChild? row21995Orientation.signs box21995_4_gram14_right 0 0 1 11 (76570603285805) true = box21995_4_gram24_right := by decide +kernel

private theorem box21995_4_gram25_run : box21995_4_gram24_left.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram24_left :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram24_left

private def box21995_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram24_left 0 0 0 5 (194861690953189) false).map Grid.toRows)
private def box21995_4_gram25_left : Option (Grid 12) := box21995_4_gram25_leftRows.map Grid.ofRows
private theorem box21995_4_gram25_left_eq : splitChild? row21995Orientation.signs box21995_4_gram24_left 0 0 0 5 (194861690953189) false = box21995_4_gram25_left := by decide +kernel

private def box21995_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram24_left 0 0 0 5 (194861690953189) true).map Grid.toRows)
private def box21995_4_gram25_right : Option (Grid 12) := box21995_4_gram25_rightRows.map Grid.ofRows
private theorem box21995_4_gram25_right_eq : splitChild? row21995Orientation.signs box21995_4_gram24_left 0 0 0 5 (194861690953189) true = box21995_4_gram25_right := by decide +kernel

private def box21995_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram25_left.bind (run row21995Orientation.signs 20 0x7385715375327132738575327385753273857532b690b490b460b72032107385b251b05121505310))).map Grid.toRows)
private def box21995_4_gram26_run0 : Option (Grid 12) := box21995_4_gram26_run0Rows.map Grid.ofRows
private theorem box21995_4_gram26_run0_eq : (box21995_4_gram25_left.bind (run row21995Orientation.signs 20 0x7385715375327132738575327385753273857532b690b490b460b72032107385b251b05121505310)) = box21995_4_gram26_run0 := by decide +kernel

private theorem box21995_4_gram26_run : box21995_4_gram25_left.bind (run row21995Orientation.signs 20 0x7385715375327132738575327385753273857532b690b490b460b72032107385b251b05121505310) = box21995_4_gram26_run0 :=
  box21995_4_gram26_run0_eq

private def box21995_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram26_run0 0 0 1 11 (70704036950015) false).map Grid.toRows)
private def box21995_4_gram26_left : Option (Grid 12) := box21995_4_gram26_leftRows.map Grid.ofRows
private theorem box21995_4_gram26_left_eq : splitChild? row21995Orientation.signs box21995_4_gram26_run0 0 0 1 11 (70704036950015) false = box21995_4_gram26_left := by decide +kernel

private def box21995_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram26_run0 0 0 1 11 (70704036950015) true).map Grid.toRows)
private def box21995_4_gram26_right : Option (Grid 12) := box21995_4_gram26_rightRows.map Grid.ofRows
private theorem box21995_4_gram26_right_eq : splitChild? row21995Orientation.signs box21995_4_gram26_run0 0 0 1 11 (70704036950015) true = box21995_4_gram26_right := by decide +kernel

private def box21995_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram26_left.bind (run row21995Orientation.signs 4 0xb1a4a1b8a8b7b781))).map Grid.toRows)
private def box21995_4_gram27_run0 : Option (Grid 12) := box21995_4_gram27_run0Rows.map Grid.ofRows
private theorem box21995_4_gram27_run0_eq : (box21995_4_gram26_left.bind (run row21995Orientation.signs 4 0xb1a4a1b8a8b7b781)) = box21995_4_gram27_run0 := by decide +kernel

private theorem box21995_4_gram27_run : box21995_4_gram26_left.bind (run row21995Orientation.signs 4 0xb1a4a1b8a8b7b781) = box21995_4_gram27_run0 :=
  box21995_4_gram27_run0_eq

def box21995_4_gram27 : Tree 12 := .close 4 0xb1a4a1b8a8b7b781
private theorem box21995_4_gram27_checked : box21995_4_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram27_run (by decide +kernel)

private def box21995_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram26_right.bind (run row21995Orientation.signs 32 0xb06440b1b4a1b460a1b8a164a132a2b1a8914051a6b091b061b0b690a164a0b39083a13254b1a2b154818451a6b0b46084baa3b8a8b798b3a0b38493a3b2a13298b154b14391b781405191b061b0b690b460b310a3b8a8b771538053a3b2a0b2713285b154b1a2b1b781b351b251b051))).map Grid.toRows)
private def box21995_4_gram28_run0 : Option (Grid 12) := box21995_4_gram28_run0Rows.map Grid.ofRows
private theorem box21995_4_gram28_run0_eq : (box21995_4_gram26_right.bind (run row21995Orientation.signs 32 0xb06440b1b4a1b460a1b8a164a132a2b1a8914051a6b091b061b0b690a164a0b39083a13254b1a2b154818451a6b0b46084baa3b8a8b798b3a0b38493a3b2a13298b154b14391b781405191b061b0b690b460b310a3b8a8b771538053a3b2a0b2713285b154b1a2b1b781b351b251b051)) = box21995_4_gram28_run0 := by decide +kernel

private def box21995_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram28_run0.bind (run row21995Orientation.signs 24 0xb06440b1b4a1b460a1b8a164a132a2b1a8914051a6b091b061b0b690a164a0b39083a13254b1a2b154818451a6b0b460))).map Grid.toRows)
private def box21995_4_gram28_run32 : Option (Grid 12) := box21995_4_gram28_run32Rows.map Grid.ofRows
private theorem box21995_4_gram28_run32_eq : (box21995_4_gram28_run0.bind (run row21995Orientation.signs 24 0xb06440b1b4a1b460a1b8a164a132a2b1a8914051a6b091b061b0b690a164a0b39083a13254b1a2b154818451a6b0b460)) = box21995_4_gram28_run32 := by decide +kernel

private theorem box21995_4_gram28_run : box21995_4_gram26_right.bind (run row21995Orientation.signs 56 0xb06440b1b4a1b460a1b8a164a132a2b1a8914051a6b091b061b0b690a164a0b39083a13254b1a2b154818451a6b0b46084baa3b8a8b798b3a0b38493a3b2a13298b154b14391b781405191b061b0b690b460b310a3b8a8b771538053a3b2a0b2713285b154b1a2b1b781b351b251b051) = box21995_4_gram28_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xb06440b1b4a1b460a1b8a164a132a2b1a8914051a6b091b061b0b690a164a0b39083a13254b1a2b154818451a6b0b46084baa3b8a8b798b3a0b38493a3b2a13298b154b14391b781405191b061b0b690b460b310a3b8a8b771538053a3b2a0b2713285b154b1a2b1b781b351b251b051 box21995_4_gram28_run0_eq (box21995_4_gram28_run32_eq)

def box21995_4_gram28 : Tree 12 := .close 56 0xb06440b1b4a1b460a1b8a164a132a2b1a8914051a6b091b061b0b690a164a0b39083a13254b1a2b154818451a6b0b46084baa3b8a8b798b3a0b38493a3b2a13298b154b14391b781405191b061b0b690b460b310a3b8a8b771538053a3b2a0b2713285b154b1a2b1b781b351b251b051
private theorem box21995_4_gram28_checked : box21995_4_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram28_run (by decide +kernel)

def box21995_4_gram26 : Tree 12 := .split 20 0x7385715375327132738575327385753273857532b690b490b460b72032107385b251b05121505310 1 11 (70704036950015) box21995_4_gram27 box21995_4_gram28
private theorem box21995_4_gram26_checked : box21995_4_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram26_run box21995_4_gram26_left_eq box21995_4_gram26_right_eq box21995_4_gram27_checked box21995_4_gram28_checked

private def box21995_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram25_right.bind (run row21995Orientation.signs 8 0xb690321082532153b051325021505310))).map Grid.toRows)
private def box21995_4_gram29_run0 : Option (Grid 12) := box21995_4_gram29_run0Rows.map Grid.ofRows
private theorem box21995_4_gram29_run0_eq : (box21995_4_gram25_right.bind (run row21995Orientation.signs 8 0xb690321082532153b051325021505310)) = box21995_4_gram29_run0 := by decide +kernel

private theorem box21995_4_gram29_run : box21995_4_gram25_right.bind (run row21995Orientation.signs 8 0xb690321082532153b051325021505310) = box21995_4_gram29_run0 :=
  box21995_4_gram29_run0_eq

private def box21995_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram29_run0 0 0 1 11 (70704036950015) false).map Grid.toRows)
private def box21995_4_gram29_left : Option (Grid 12) := box21995_4_gram29_leftRows.map Grid.ofRows
private theorem box21995_4_gram29_left_eq : splitChild? row21995Orientation.signs box21995_4_gram29_run0 0 0 1 11 (70704036950015) false = box21995_4_gram29_left := by decide +kernel

private def box21995_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram29_run0 0 0 1 11 (70704036950015) true).map Grid.toRows)
private def box21995_4_gram29_right : Option (Grid 12) := box21995_4_gram29_rightRows.map Grid.ofRows
private theorem box21995_4_gram29_right_eq : splitChild? row21995Orientation.signs box21995_4_gram29_run0 0 0 1 11 (70704036950015) true = box21995_4_gram29_right := by decide +kernel

private def box21995_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram29_left.bind (run row21995Orientation.signs 5 0xb1a4b460a1b8a8b2b251))).map Grid.toRows)
private def box21995_4_gram30_run0 : Option (Grid 12) := box21995_4_gram30_run0Rows.map Grid.ofRows
private theorem box21995_4_gram30_run0_eq : (box21995_4_gram29_left.bind (run row21995Orientation.signs 5 0xb1a4b460a1b8a8b2b251)) = box21995_4_gram30_run0 := by decide +kernel

private theorem box21995_4_gram30_run : box21995_4_gram29_left.bind (run row21995Orientation.signs 5 0xb1a4b460a1b8a8b2b251) = box21995_4_gram30_run0 :=
  box21995_4_gram30_run0_eq

def box21995_4_gram30 : Tree 12 := .close 5 0xb1a4b460a1b8a8b2b251
private theorem box21995_4_gram30_checked : box21995_4_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram30_run (by decide +kernel)

private def box21995_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram29_right.bind (run row21995Orientation.signs 18 0xb1a4b4909460a1b89083a8b2a132a3b898b38253a8b2a3b285b1a2b180b1b351b251b051))).map Grid.toRows)
private def box21995_4_gram31_run0 : Option (Grid 12) := box21995_4_gram31_run0Rows.map Grid.ofRows
private theorem box21995_4_gram31_run0_eq : (box21995_4_gram29_right.bind (run row21995Orientation.signs 18 0xb1a4b4909460a1b89083a8b2a132a3b898b38253a8b2a3b285b1a2b180b1b351b251b051)) = box21995_4_gram31_run0 := by decide +kernel

private theorem box21995_4_gram31_run : box21995_4_gram29_right.bind (run row21995Orientation.signs 18 0xb1a4b4909460a1b89083a8b2a132a3b898b38253a8b2a3b285b1a2b180b1b351b251b051) = box21995_4_gram31_run0 :=
  box21995_4_gram31_run0_eq

def box21995_4_gram31 : Tree 12 := .close 18 0xb1a4b4909460a1b89083a8b2a132a3b898b38253a8b2a3b285b1a2b180b1b351b251b051
private theorem box21995_4_gram31_checked : box21995_4_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram31_run (by decide +kernel)

def box21995_4_gram29 : Tree 12 := .split 8 0xb690321082532153b051325021505310 1 11 (70704036950015) box21995_4_gram30 box21995_4_gram31
private theorem box21995_4_gram29_checked : box21995_4_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram29_run box21995_4_gram29_left_eq box21995_4_gram29_right_eq box21995_4_gram30_checked box21995_4_gram31_checked

def box21995_4_gram25 : Tree 12 := .split 0 0x0 0 5 (194861690953189) box21995_4_gram26 box21995_4_gram29
private theorem box21995_4_gram25_checked : box21995_4_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram25_run box21995_4_gram25_left_eq box21995_4_gram25_right_eq box21995_4_gram26_checked box21995_4_gram29_checked

private theorem box21995_4_gram32_run : box21995_4_gram24_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram24_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram24_right

private def box21995_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram24_right 0 0 0 5 (194861690953189) false).map Grid.toRows)
private def box21995_4_gram32_left : Option (Grid 12) := box21995_4_gram32_leftRows.map Grid.ofRows
private theorem box21995_4_gram32_left_eq : splitChild? row21995Orientation.signs box21995_4_gram24_right 0 0 0 5 (194861690953189) false = box21995_4_gram32_left := by decide +kernel

private def box21995_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram24_right 0 0 0 5 (194861690953189) true).map Grid.toRows)
private def box21995_4_gram32_right : Option (Grid 12) := box21995_4_gram32_rightRows.map Grid.ofRows
private theorem box21995_4_gram32_right_eq : splitChild? row21995Orientation.signs box21995_4_gram24_right 0 0 0 5 (194861690953189) true = box21995_4_gram32_right := by decide +kernel

private def box21995_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram32_left.bind (run row21995Orientation.signs 24 0x738575327385753273857532738575327385753273857532b46086b992b673857532b690b7203210b251b05121505310))).map Grid.toRows)
private def box21995_4_gram33_run0 : Option (Grid 12) := box21995_4_gram33_run0Rows.map Grid.ofRows
private theorem box21995_4_gram33_run0_eq : (box21995_4_gram32_left.bind (run row21995Orientation.signs 24 0x738575327385753273857532738575327385753273857532b46086b992b673857532b690b7203210b251b05121505310)) = box21995_4_gram33_run0 := by decide +kernel

private theorem box21995_4_gram33_run : box21995_4_gram32_left.bind (run row21995Orientation.signs 24 0x738575327385753273857532738575327385753273857532b46086b992b673857532b690b7203210b251b05121505310) = box21995_4_gram33_run0 :=
  box21995_4_gram33_run0_eq

private def box21995_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram33_run0 0 0 1 11 (82437169621594) false).map Grid.toRows)
private def box21995_4_gram33_left : Option (Grid 12) := box21995_4_gram33_leftRows.map Grid.ofRows
private theorem box21995_4_gram33_left_eq : splitChild? row21995Orientation.signs box21995_4_gram33_run0 0 0 1 11 (82437169621594) false = box21995_4_gram33_left := by decide +kernel

private def box21995_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram33_run0 0 0 1 11 (82437169621594) true).map Grid.toRows)
private def box21995_4_gram33_right : Option (Grid 12) := box21995_4_gram33_rightRows.map Grid.ofRows
private theorem box21995_4_gram33_right_eq : splitChild? row21995Orientation.signs box21995_4_gram33_run0 0 0 1 11 (82437169621594) true = box21995_4_gram33_right := by decide +kernel

private def box21995_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram33_left.bind (run row21995Orientation.signs 32 0xb4a1a1b0b460a1b8a094a854a5b154b1a09154818451a0514051b460946084a7a164a854a5b37453a5b154b15481845143514051a6b0b46074ba84a7a0b374537532a13254b15481845143514051b46084ba74baa3b854b1a3b1a2b1a891b7814051b4607385a1647532713254b14051a6b091b061b0b690b4607385a0b39083753254b1405143b0b460a3b884b6738598b3a8b2753286b154b161b0b690b460b310738582538053a0b285b1b251b051))).map Grid.toRows)
private def box21995_4_gram34_run0 : Option (Grid 12) := box21995_4_gram34_run0Rows.map Grid.ofRows
private theorem box21995_4_gram34_run0_eq : (box21995_4_gram33_left.bind (run row21995Orientation.signs 32 0xb4a1a1b0b460a1b8a094a854a5b154b1a09154818451a0514051b460946084a7a164a854a5b37453a5b154b15481845143514051a6b0b46074ba84a7a0b374537532a13254b15481845143514051b46084ba74baa3b854b1a3b1a2b1a891b7814051b4607385a1647532713254b14051a6b091b061b0b690b4607385a0b39083753254b1405143b0b460a3b884b6738598b3a8b2753286b154b161b0b690b460b310738582538053a0b285b1b251b051)) = box21995_4_gram34_run0 := by decide +kernel

private def box21995_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram34_run0.bind (run row21995Orientation.signs 32 0xb4a1a1b0b460a1b8a094a854a5b154b1a09154818451a0514051b460946084a7a164a854a5b37453a5b154b15481845143514051a6b0b46074ba84a7a0b374537532a13254b15481845143514051b46084ba74baa3b854b1a3b1a2b1a891b7814051b4607385a1647532713254b14051))).map Grid.toRows)
private def box21995_4_gram34_run32 : Option (Grid 12) := box21995_4_gram34_run32Rows.map Grid.ofRows
private theorem box21995_4_gram34_run32_eq : (box21995_4_gram34_run0.bind (run row21995Orientation.signs 32 0xb4a1a1b0b460a1b8a094a854a5b154b1a09154818451a0514051b460946084a7a164a854a5b37453a5b154b15481845143514051a6b0b46074ba84a7a0b374537532a13254b15481845143514051b46084ba74baa3b854b1a3b1a2b1a891b7814051b4607385a1647532713254b14051)) = box21995_4_gram34_run32 := by decide +kernel

private def box21995_4_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram34_run32.bind (run row21995Orientation.signs 24 0xb4a1a1b0b460a1b8a094a854a5b154b1a09154818451a0514051b460946084a7a164a854a5b37453a5b154b154818451))).map Grid.toRows)
private def box21995_4_gram34_run64 : Option (Grid 12) := box21995_4_gram34_run64Rows.map Grid.ofRows
private theorem box21995_4_gram34_run64_eq : (box21995_4_gram34_run32.bind (run row21995Orientation.signs 24 0xb4a1a1b0b460a1b8a094a854a5b154b1a09154818451a0514051b460946084a7a164a854a5b37453a5b154b154818451)) = box21995_4_gram34_run64 := by decide +kernel

private theorem box21995_4_gram34_run : box21995_4_gram33_left.bind (run row21995Orientation.signs 88 0xb4a1a1b0b460a1b8a094a854a5b154b1a09154818451a0514051b460946084a7a164a854a5b37453a5b154b15481845143514051a6b0b46074ba84a7a0b374537532a13254b15481845143514051b46084ba74baa3b854b1a3b1a2b1a891b7814051b4607385a1647532713254b14051a6b091b061b0b690b4607385a0b39083753254b1405143b0b460a3b884b6738598b3a8b2753286b154b161b0b690b460b310738582538053a0b285b1b251b051) = box21995_4_gram34_run64 :=
  run_from_eq row21995Orientation.signs 32 56 0xb4a1a1b0b460a1b8a094a854a5b154b1a09154818451a0514051b460946084a7a164a854a5b37453a5b154b15481845143514051a6b0b46074ba84a7a0b374537532a13254b15481845143514051b46084ba74baa3b854b1a3b1a2b1a891b7814051b4607385a1647532713254b14051a6b091b061b0b690b4607385a0b39083753254b1405143b0b460a3b884b6738598b3a8b2753286b154b161b0b690b460b310738582538053a0b285b1b251b051 box21995_4_gram34_run0_eq (run_from_eq row21995Orientation.signs 32 24 0xb4a1a1b0b460a1b8a094a854a5b154b1a09154818451a0514051b460946084a7a164a854a5b37453a5b154b15481845143514051a6b0b46074ba84a7a0b374537532a13254b15481845143514051b46084ba74baa3b854b1a3b1a2b1a891b7814051b4607385a1647532713254b14051 box21995_4_gram34_run32_eq (box21995_4_gram34_run64_eq))

def box21995_4_gram34 : Tree 12 := .close 88 0xb4a1a1b0b460a1b8a094a854a5b154b1a09154818451a0514051b460946084a7a164a854a5b37453a5b154b15481845143514051a6b0b46074ba84a7a0b374537532a13254b15481845143514051b46084ba74baa3b854b1a3b1a2b1a891b7814051b4607385a1647532713254b14051a6b091b061b0b690b4607385a0b39083753254b1405143b0b460a3b884b6738598b3a8b2753286b154b161b0b690b460b310738582538053a0b285b1b251b051
private theorem box21995_4_gram34_checked : box21995_4_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram34_run (by decide +kernel)

private def box21995_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram33_right.bind (run row21995Orientation.signs 32 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074baa3b884a77385a1b474b154b1a891b7814051b46074baa1b47532713254b1b7814051b460738571537532713254b1405191b061b0b690b46073859083753254b17451405143b0b46084b6738598b37153753286b154b17491405191b0b690b460b3107385978371538053976276527532713298b185b165b154b1b05191b061b0))).map Grid.toRows)
private def box21995_4_gram35_run0 : Option (Grid 12) := box21995_4_gram35_run0Rows.map Grid.ofRows
private theorem box21995_4_gram35_run0_eq : (box21995_4_gram33_right.bind (run row21995Orientation.signs 32 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074baa3b884a77385a1b474b154b1a891b7814051b46074baa1b47532713254b1b7814051b460738571537532713254b1405191b061b0b690b46073859083753254b17451405143b0b46084b6738598b37153753286b154b17491405191b0b690b460b3107385978371538053976276527532713298b185b165b154b1b05191b061b0)) = box21995_4_gram35_run0 := by decide +kernel

private def box21995_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram35_run0.bind (run row21995Orientation.signs 32 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074baa3b884a77385a1b474b154b1a891b7814051b46074baa1b47532713254b1b7814051b460738571537532713254b1405191b061b0b690b46073859083753254b1))).map Grid.toRows)
private def box21995_4_gram35_run32 : Option (Grid 12) := box21995_4_gram35_run32Rows.map Grid.ofRows
private theorem box21995_4_gram35_run32_eq : (box21995_4_gram35_run0.bind (run row21995Orientation.signs 32 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074baa3b884a77385a1b474b154b1a891b7814051b46074baa1b47532713254b1b7814051b460738571537532713254b1405191b061b0b690b46073859083753254b1)) = box21995_4_gram35_run32 := by decide +kernel

private def box21995_4_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram35_run32.bind (run row21995Orientation.signs 32 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074ba))).map Grid.toRows)
private def box21995_4_gram35_run64 : Option (Grid 12) := box21995_4_gram35_run64Rows.map Grid.ofRows
private theorem box21995_4_gram35_run64_eq : (box21995_4_gram35_run32.bind (run row21995Orientation.signs 32 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074ba)) = box21995_4_gram35_run64 := by decide +kernel

private def box21995_4_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram35_run64.bind (run row21995Orientation.signs 4 0xb164b4a1a1b8a187))).map Grid.toRows)
private def box21995_4_gram35_run96 : Option (Grid 12) := box21995_4_gram35_run96Rows.map Grid.ofRows
private theorem box21995_4_gram35_run96_eq : (box21995_4_gram35_run64.bind (run row21995Orientation.signs 4 0xb164b4a1a1b8a187)) = box21995_4_gram35_run96 := by decide +kernel

private theorem box21995_4_gram35_run : box21995_4_gram33_right.bind (run row21995Orientation.signs 100 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074baa3b884a77385a1b474b154b1a891b7814051b46074baa1b47532713254b1b7814051b460738571537532713254b1405191b061b0b690b46073859083753254b17451405143b0b46084b6738598b37153753286b154b17491405191b0b690b460b3107385978371538053976276527532713298b185b165b154b1b05191b061b0) = box21995_4_gram35_run96 :=
  run_from_eq row21995Orientation.signs 32 68 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074baa3b884a77385a1b474b154b1a891b7814051b46074baa1b47532713254b1b7814051b460738571537532713254b1405191b061b0b690b46073859083753254b17451405143b0b46084b6738598b37153753286b154b17491405191b0b690b460b3107385978371538053976276527532713298b185b165b154b1b05191b061b0 box21995_4_gram35_run0_eq (run_from_eq row21995Orientation.signs 32 36 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074baa3b884a77385a1b474b154b1a891b7814051b46074baa1b47532713254b1b7814051b460738571537532713254b1405191b061b0b690b46073859083753254b1 box21995_4_gram35_run32_eq (run_from_eq row21995Orientation.signs 32 4 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074ba box21995_4_gram35_run64_eq (box21995_4_gram35_run96_eq)))

def box21995_4_gram35 : Tree 12 := .close 100 0xb164b4a1a1b8a187a1b4a854a5b154b15481b4518451b46084a7a1b4a854a5b154b15481b451845174514051b46074ba84a7a1b4a5b3745354b1a8915481845143514051b46074baa3b884a77385a1b474b154b1a891b7814051b46074baa1b47532713254b1b7814051b460738571537532713254b1405191b061b0b690b46073859083753254b17451405143b0b46084b6738598b37153753286b154b17491405191b0b690b460b3107385978371538053976276527532713298b185b165b154b1b05191b061b0
private theorem box21995_4_gram35_checked : box21995_4_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram35_run (by decide +kernel)

def box21995_4_gram33 : Tree 12 := .split 24 0x738575327385753273857532738575327385753273857532b46086b992b673857532b690b7203210b251b05121505310 1 11 (82437169621594) box21995_4_gram34 box21995_4_gram35
private theorem box21995_4_gram33_checked : box21995_4_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram33_run box21995_4_gram33_left_eq box21995_4_gram33_right_eq box21995_4_gram34_checked box21995_4_gram35_checked

private def box21995_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram32_right.bind (run row21995Orientation.signs 12 0x215332102153321082532153b7203210b251b05121505310))).map Grid.toRows)
private def box21995_4_gram36_run0 : Option (Grid 12) := box21995_4_gram36_run0Rows.map Grid.ofRows
private theorem box21995_4_gram36_run0_eq : (box21995_4_gram32_right.bind (run row21995Orientation.signs 12 0x215332102153321082532153b7203210b251b05121505310)) = box21995_4_gram36_run0 := by decide +kernel

private theorem box21995_4_gram36_run : box21995_4_gram32_right.bind (run row21995Orientation.signs 12 0x215332102153321082532153b7203210b251b05121505310) = box21995_4_gram36_run0 :=
  box21995_4_gram36_run0_eq

private def box21995_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram36_run0 0 0 1 11 (82437169621594) false).map Grid.toRows)
private def box21995_4_gram36_left : Option (Grid 12) := box21995_4_gram36_leftRows.map Grid.ofRows
private theorem box21995_4_gram36_left_eq : splitChild? row21995Orientation.signs box21995_4_gram36_run0 0 0 1 11 (82437169621594) false = box21995_4_gram36_left := by decide +kernel

private def box21995_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram36_run0 0 0 1 11 (82437169621594) true).map Grid.toRows)
private def box21995_4_gram36_right : Option (Grid 12) := box21995_4_gram36_rightRows.map Grid.ofRows
private theorem box21995_4_gram36_right_eq : splitChild? row21995Orientation.signs box21995_4_gram36_run0 0 0 1 11 (82437169621594) true = box21995_4_gram36_right := by decide +kernel

private def box21995_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram36_left.bind (run row21995Orientation.signs 20 0xa8b1a821a194a164a6b091b061b0b6909460a2b3a0b39083a3b898b38053a8b2a0b2b351b251b051))).map Grid.toRows)
private def box21995_4_gram37_run0 : Option (Grid 12) := box21995_4_gram37_run0Rows.map Grid.ofRows
private theorem box21995_4_gram37_run0_eq : (box21995_4_gram36_left.bind (run row21995Orientation.signs 20 0xa8b1a821a194a164a6b091b061b0b6909460a2b3a0b39083a3b898b38053a8b2a0b2b351b251b051)) = box21995_4_gram37_run0 := by decide +kernel

private theorem box21995_4_gram37_run : box21995_4_gram36_left.bind (run row21995Orientation.signs 20 0xa8b1a821a194a164a6b091b061b0b6909460a2b3a0b39083a3b898b38053a8b2a0b2b351b251b051) = box21995_4_gram37_run0 :=
  box21995_4_gram37_run0_eq

def box21995_4_gram37 : Tree 12 := .close 20 0xa8b1a821a194a164a6b091b061b0b6909460a2b3a0b39083a3b898b38053a8b2a0b2b351b251b051
private theorem box21995_4_gram37_checked : box21995_4_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram37_run (by decide +kernel)

private def box21995_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram36_right.bind (run row21995Orientation.signs 29 0xa072a0b170b1a091a281a27171baa194a164a2b1b78191b061b0b690a6909460a0b390837132a3b8738598b38053a8b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_4_gram38_run0 : Option (Grid 12) := box21995_4_gram38_run0Rows.map Grid.ofRows
private theorem box21995_4_gram38_run0_eq : (box21995_4_gram36_right.bind (run row21995Orientation.signs 29 0xa072a0b170b1a091a281a27171baa194a164a2b1b78191b061b0b690a6909460a0b390837132a3b8738598b38053a8b2a0b285b1b351b251b051)) = box21995_4_gram38_run0 := by decide +kernel

private theorem box21995_4_gram38_run : box21995_4_gram36_right.bind (run row21995Orientation.signs 29 0xa072a0b170b1a091a281a27171baa194a164a2b1b78191b061b0b690a6909460a0b390837132a3b8738598b38053a8b2a0b285b1b351b251b051) = box21995_4_gram38_run0 :=
  box21995_4_gram38_run0_eq

def box21995_4_gram38 : Tree 12 := .close 29 0xa072a0b170b1a091a281a27171baa194a164a2b1b78191b061b0b690a6909460a0b390837132a3b8738598b38053a8b2a0b285b1b351b251b051
private theorem box21995_4_gram38_checked : box21995_4_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram38_run (by decide +kernel)

def box21995_4_gram36 : Tree 12 := .split 12 0x215332102153321082532153b7203210b251b05121505310 1 11 (82437169621594) box21995_4_gram37 box21995_4_gram38
private theorem box21995_4_gram36_checked : box21995_4_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram36_run box21995_4_gram36_left_eq box21995_4_gram36_right_eq box21995_4_gram37_checked box21995_4_gram38_checked

def box21995_4_gram32 : Tree 12 := .split 0 0x0 0 5 (194861690953189) box21995_4_gram33 box21995_4_gram36
private theorem box21995_4_gram32_checked : box21995_4_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram32_run box21995_4_gram32_left_eq box21995_4_gram32_right_eq box21995_4_gram33_checked box21995_4_gram36_checked

def box21995_4_gram24 : Tree 12 := .split 0 0x0 1 11 (76570603285805) box21995_4_gram25 box21995_4_gram32
private theorem box21995_4_gram24_checked : box21995_4_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram24_run box21995_4_gram24_left_eq box21995_4_gram24_right_eq box21995_4_gram25_checked box21995_4_gram32_checked

def box21995_4_gram14 : Tree 12 := .split 0 0x0 0 5 (184088319233202) box21995_4_gram15 box21995_4_gram24
theorem box21995_4_gram14_checked : box21995_4_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram14_run box21995_4_gram14_left_eq box21995_4_gram14_right_eq box21995_4_gram15_checked box21995_4_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
