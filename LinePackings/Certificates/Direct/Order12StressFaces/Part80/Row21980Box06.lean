module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21980_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box21980_6_start : Option (Grid 12) := box21980_6_startRows.map Grid.ofRows
private theorem box21980_6_start_eq : (some (angleStart row21980Pattern row21980Cuts (207112806300908, 207482242207841))) = box21980_6_start := by decide +kernel

private def box21980_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_start.bind (run row21980Orientation.signs 12 0x2153213032102153213032102153213032102130618543a2))).map Grid.toRows)
private def box21980_6_gram0_run0 : Option (Grid 12) := box21980_6_gram0_run0Rows.map Grid.ofRows
private theorem box21980_6_gram0_run0_eq : (box21980_6_start.bind (run row21980Orientation.signs 12 0x2153213032102153213032102153213032102130618543a2)) = box21980_6_gram0_run0 := by decide +kernel

private theorem box21980_6_gram0_run : box21980_6_start.bind (run row21980Orientation.signs 12 0x2153213032102153213032102153213032102130618543a2) = box21980_6_gram0_run0 :=
  box21980_6_gram0_run0_eq

private def box21980_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram0_run0 0 0 1 6 (-97364249259653) false).map Grid.toRows)
private def box21980_6_gram0_left : Option (Grid 12) := box21980_6_gram0_leftRows.map Grid.ofRows
private theorem box21980_6_gram0_left_eq : splitChild? row21980Orientation.signs box21980_6_gram0_run0 0 0 1 6 (-97364249259653) false = box21980_6_gram0_left := by decide +kernel

private def box21980_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram0_run0 0 0 1 6 (-97364249259653) true).map Grid.toRows)
private def box21980_6_gram0_right : Option (Grid 12) := box21980_6_gram0_rightRows.map Grid.ofRows
private theorem box21980_6_gram0_right_eq : splitChild? row21980Orientation.signs box21980_6_gram0_run0 0 0 1 6 (-97364249259653) true = box21980_6_gram0_right := by decide +kernel

private def box21980_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram0_left.bind (run row21980Orientation.signs 5 0x21533210215321303210))).map Grid.toRows)
private def box21980_6_gram1_run0 : Option (Grid 12) := box21980_6_gram1_run0Rows.map Grid.ofRows
private theorem box21980_6_gram1_run0_eq : (box21980_6_gram0_left.bind (run row21980Orientation.signs 5 0x21533210215321303210)) = box21980_6_gram1_run0 := by decide +kernel

private theorem box21980_6_gram1_run : box21980_6_gram0_left.bind (run row21980Orientation.signs 5 0x21533210215321303210) = box21980_6_gram1_run0 :=
  box21980_6_gram1_run0_eq

private def box21980_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram1_run0 0 0 1 6 (-134387670458522) false).map Grid.toRows)
private def box21980_6_gram1_left : Option (Grid 12) := box21980_6_gram1_leftRows.map Grid.ofRows
private theorem box21980_6_gram1_left_eq : splitChild? row21980Orientation.signs box21980_6_gram1_run0 0 0 1 6 (-134387670458522) false = box21980_6_gram1_left := by decide +kernel

private def box21980_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram1_run0 0 0 1 6 (-134387670458522) true).map Grid.toRows)
private def box21980_6_gram1_right : Option (Grid 12) := box21980_6_gram1_rightRows.map Grid.ofRows
private theorem box21980_6_gram1_right_eq : splitChild? row21980Orientation.signs box21980_6_gram1_run0 0 0 1 6 (-134387670458522) true = box21980_6_gram1_right := by decide +kernel

private def box21980_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram1_left.bind (run row21980Orientation.signs 17 0x65b99563653163b9b352b64153103210b1a5b265a1652165a164658150616351b641))).map Grid.toRows)
private def box21980_6_gram2_run0 : Option (Grid 12) := box21980_6_gram2_run0Rows.map Grid.ofRows
private theorem box21980_6_gram2_run0_eq : (box21980_6_gram1_left.bind (run row21980Orientation.signs 17 0x65b99563653163b9b352b64153103210b1a5b265a1652165a164658150616351b641)) = box21980_6_gram2_run0 := by decide +kernel

private theorem box21980_6_gram2_run : box21980_6_gram1_left.bind (run row21980Orientation.signs 17 0x65b99563653163b9b352b64153103210b1a5b265a1652165a164658150616351b641) = box21980_6_gram2_run0 :=
  box21980_6_gram2_run0_eq

def box21980_6_gram2 : Tree 12 := .close 17 0x65b99563653163b9b352b64153103210b1a5b265a1652165a164658150616351b641
private theorem box21980_6_gram2_checked : box21980_6_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box21980_6_gram2_run (by decide +kernel)

private def box21980_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram1_right.bind (run row21980Orientation.signs 1 0xb641))).map Grid.toRows)
private def box21980_6_gram3_run0 : Option (Grid 12) := box21980_6_gram3_run0Rows.map Grid.ofRows
private theorem box21980_6_gram3_run0_eq : (box21980_6_gram1_right.bind (run row21980Orientation.signs 1 0xb641)) = box21980_6_gram3_run0 := by decide +kernel

private theorem box21980_6_gram3_run : box21980_6_gram1_right.bind (run row21980Orientation.signs 1 0xb641) = box21980_6_gram3_run0 :=
  box21980_6_gram3_run0_eq

private def box21980_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram3_run0 0 0 1 2 (83508573179076) false).map Grid.toRows)
private def box21980_6_gram3_left : Option (Grid 12) := box21980_6_gram3_leftRows.map Grid.ofRows
private theorem box21980_6_gram3_left_eq : splitChild? row21980Orientation.signs box21980_6_gram3_run0 0 0 1 2 (83508573179076) false = box21980_6_gram3_left := by decide +kernel

private def box21980_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram3_run0 0 0 1 2 (83508573179076) true).map Grid.toRows)
private def box21980_6_gram3_right : Option (Grid 12) := box21980_6_gram3_rightRows.map Grid.ofRows
private theorem box21980_6_gram3_right_eq : splitChild? row21980Orientation.signs box21980_6_gram3_run0 0 0 1 2 (83508573179076) true = box21980_6_gram3_right := by decide +kernel

private def box21980_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram3_left.bind (run row21980Orientation.signs 32 0x63b9b1a5b352a15240b1b251a051b6413210a2b5b1a52153a152b052b25153213210a2b5b1a52153a152b2513210a2b5b1a52153a152b251532150213210b1a521a5a152a142))).map Grid.toRows)
private def box21980_6_gram4_run0 : Option (Grid 12) := box21980_6_gram4_run0Rows.map Grid.ofRows
private theorem box21980_6_gram4_run0_eq : (box21980_6_gram3_left.bind (run row21980Orientation.signs 32 0x63b9b1a5b352a15240b1b251a051b6413210a2b5b1a52153a152b052b25153213210a2b5b1a52153a152b2513210a2b5b1a52153a152b251532150213210b1a521a5a152a142)) = box21980_6_gram4_run0 := by decide +kernel

private def box21980_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram4_run0.bind (run row21980Orientation.signs 3 0x63b9b1a5b352))).map Grid.toRows)
private def box21980_6_gram4_run32 : Option (Grid 12) := box21980_6_gram4_run32Rows.map Grid.ofRows
private theorem box21980_6_gram4_run32_eq : (box21980_6_gram4_run0.bind (run row21980Orientation.signs 3 0x63b9b1a5b352)) = box21980_6_gram4_run32 := by decide +kernel

private theorem box21980_6_gram4_run : box21980_6_gram3_left.bind (run row21980Orientation.signs 35 0x63b9b1a5b352a15240b1b251a051b6413210a2b5b1a52153a152b052b25153213210a2b5b1a52153a152b2513210a2b5b1a52153a152b251532150213210b1a521a5a152a142) = box21980_6_gram4_run32 :=
  run_from_eq row21980Orientation.signs 32 3 0x63b9b1a5b352a15240b1b251a051b6413210a2b5b1a52153a152b052b25153213210a2b5b1a52153a152b2513210a2b5b1a52153a152b251532150213210b1a521a5a152a142 box21980_6_gram4_run0_eq (box21980_6_gram4_run32_eq)

private def box21980_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram4_run32 0 0 1 6 (-115875959859088) false).map Grid.toRows)
private def box21980_6_gram4_left : Option (Grid 12) := box21980_6_gram4_leftRows.map Grid.ofRows
private theorem box21980_6_gram4_left_eq : splitChild? row21980Orientation.signs box21980_6_gram4_run32 0 0 1 6 (-115875959859088) false = box21980_6_gram4_left := by decide +kernel

private def box21980_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram4_run32 0 0 1 6 (-115875959859088) true).map Grid.toRows)
private def box21980_6_gram4_right : Option (Grid 12) := box21980_6_gram4_rightRows.map Grid.ofRows
private theorem box21980_6_gram4_right_eq : splitChild? row21980Orientation.signs box21980_6_gram4_run32 0 0 1 6 (-115875959859088) true = box21980_6_gram4_right := by decide +kernel

private def box21980_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram4_left.bind (run row21980Orientation.signs 32 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063865321539043b352b0527532536143614351b641653160319460a640321063b9a086b1a586757365b26580658063865321539043b352a1527532536143514051653154319460a6403210a086a2b586757365b2658065806386532153904375625361436143514051a641653154316031946063b98675546143616351b6416531))).map Grid.toRows)
private def box21980_6_gram5_run0 : Option (Grid 12) := box21980_6_gram5_run0Rows.map Grid.ofRows
private theorem box21980_6_gram5_run0_eq : (box21980_6_gram4_left.bind (run row21980Orientation.signs 32 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063865321539043b352b0527532536143614351b641653160319460a640321063b9a086b1a586757365b26580658063865321539043b352a1527532536143514051653154319460a6403210a086a2b586757365b2658065806386532153904375625361436143514051a641653154316031946063b98675546143616351b6416531)) = box21980_6_gram5_run0 := by decide +kernel

private def box21980_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram5_run0.bind (run row21980Orientation.signs 32 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063865321539043b352b0527532536143614351b641653160319460a640321063b9a086b1a586757365b26580658063865321539043b352a1527532536143514051))).map Grid.toRows)
private def box21980_6_gram5_run32 : Option (Grid 12) := box21980_6_gram5_run32Rows.map Grid.ofRows
private theorem box21980_6_gram5_run32_eq : (box21980_6_gram5_run0.bind (run row21980Orientation.signs 32 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063865321539043b352b0527532536143614351b641653160319460a640321063b9a086b1a586757365b26580658063865321539043b352a1527532536143514051)) = box21980_6_gram5_run32 := by decide +kernel

private def box21980_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram5_run32.bind (run row21980Orientation.signs 32 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063))).map Grid.toRows)
private def box21980_6_gram5_run64 : Option (Grid 12) := box21980_6_gram5_run64Rows.map Grid.ofRows
private theorem box21980_6_gram5_run64_eq : (box21980_6_gram5_run32.bind (run row21980Orientation.signs 32 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063)) = box21980_6_gram5_run64 := by decide +kernel

private def box21980_6_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram5_run64.bind (run row21980Orientation.signs 32 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460))).map Grid.toRows)
private def box21980_6_gram5_run96 : Option (Grid 12) := box21980_6_gram5_run96Rows.map Grid.ofRows
private theorem box21980_6_gram5_run96_eq : (box21980_6_gram5_run64.bind (run row21980Orientation.signs 32 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460)) = box21980_6_gram5_run96 := by decide +kernel

private def box21980_6_gram5_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram5_run96.bind (run row21980Orientation.signs 26 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a1648563426380638653))).map Grid.toRows)
private def box21980_6_gram5_run128 : Option (Grid 12) := box21980_6_gram5_run128Rows.map Grid.ofRows
private theorem box21980_6_gram5_run128_eq : (box21980_6_gram5_run96.bind (run row21980Orientation.signs 26 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a1648563426380638653)) = box21980_6_gram5_run128 := by decide +kernel

private theorem box21980_6_gram5_run : box21980_6_gram4_left.bind (run row21980Orientation.signs 154 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063865321539043b352b0527532536143614351b641653160319460a640321063b9a086b1a586757365b26580658063865321539043b352a1527532536143514051653154319460a6403210a086a2b586757365b2658065806386532153904375625361436143514051a641653154316031946063b98675546143616351b6416531) = box21980_6_gram5_run128 :=
  run_from_eq row21980Orientation.signs 32 122 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063865321539043b352b0527532536143614351b641653160319460a640321063b9a086b1a586757365b26580658063865321539043b352a1527532536143514051653154319460a6403210a086a2b586757365b2658065806386532153904375625361436143514051a641653154316031946063b98675546143616351b6416531 box21980_6_gram5_run0_eq (run_from_eq row21980Orientation.signs 32 90 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063865321539043b352b0527532536143614351b641653160319460a640321063b9a086b1a586757365b26580658063865321539043b352a1527532536143514051 box21980_6_gram5_run32_eq (run_from_eq row21980Orientation.signs 32 58 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063 box21980_6_gram5_run64_eq (run_from_eq row21980Orientation.signs 32 26 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460 box21980_6_gram5_run96_eq (box21980_6_gram5_run128_eq))))

def box21980_6_gram5 : Tree 12 := .close 154 0xa64363a243a2a362a6324360a640321063b9a386a086a6b5a2b5b6a521a58675b365a365b265a0658065a164856342638063865375625361436143514051653154316031b690a640321063b9a086a6b5b6a58675b365b065806386532153904353614361435140516531543160315021b6909460a64063b9a086a6b5b6a58675b06580658063865321539043b352753253614361435140516531543160315021b6909460a640321063b9a08686757365b2658063865321539043b352b0527532536143614351b641653160319460a640321063b9a086b1a586757365b26580658063865321539043b352a1527532536143514051653154319460a6403210a086a2b586757365b2658065806386532153904375625361436143514051a641653154316031946063b98675546143616351b6416531
private theorem box21980_6_gram5_checked : box21980_6_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box21980_6_gram5_run (by decide +kernel)

private def box21980_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram4_right.bind (run row21980Orientation.signs 12 0x6021216061b9b6939163631063b9b396b6416031b6906310))).map Grid.toRows)
private def box21980_6_gram6_run0 : Option (Grid 12) := box21980_6_gram6_run0Rows.map Grid.ofRows
private theorem box21980_6_gram6_run0_eq : (box21980_6_gram4_right.bind (run row21980Orientation.signs 12 0x6021216061b9b6939163631063b9b396b6416031b6906310)) = box21980_6_gram6_run0 := by decide +kernel

private theorem box21980_6_gram6_run : box21980_6_gram4_right.bind (run row21980Orientation.signs 12 0x6021216061b9b6939163631063b9b396b6416031b6906310) = box21980_6_gram6_run0 :=
  box21980_6_gram6_run0_eq

def box21980_6_gram6 : Tree 12 := .close 12 0x6021216061b9b6939163631063b9b396b6416031b6906310
private theorem box21980_6_gram6_checked : box21980_6_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box21980_6_gram6_run (by decide +kernel)

def box21980_6_gram4 : Tree 12 := .split 35 0x63b9b1a5b352a15240b1b251a051b6413210a2b5b1a52153a152b052b25153213210a2b5b1a52153a152b2513210a2b5b1a52153a152b251532150213210b1a521a5a152a142 1 6 (-115875959859088) box21980_6_gram5 box21980_6_gram6
private theorem box21980_6_gram4_checked : box21980_6_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box21980_6_gram4_run box21980_6_gram4_left_eq box21980_6_gram4_right_eq box21980_6_gram5_checked box21980_6_gram6_checked

private def box21980_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram3_right.bind (run row21980Orientation.signs 25 0x43219460213063b9b352b052a142703240515421b32153213210502121303210b24121303210213032105432432121303210))).map Grid.toRows)
private def box21980_6_gram7_run0 : Option (Grid 12) := box21980_6_gram7_run0Rows.map Grid.ofRows
private theorem box21980_6_gram7_run0_eq : (box21980_6_gram3_right.bind (run row21980Orientation.signs 25 0x43219460213063b9b352b052a142703240515421b32153213210502121303210b24121303210213032105432432121303210)) = box21980_6_gram7_run0 := by decide +kernel

private theorem box21980_6_gram7_run : box21980_6_gram3_right.bind (run row21980Orientation.signs 25 0x43219460213063b9b352b052a142703240515421b32153213210502121303210b24121303210213032105432432121303210) = box21980_6_gram7_run0 :=
  box21980_6_gram7_run0_eq

private def box21980_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram7_run0 0 0 1 6 (-115875959859088) false).map Grid.toRows)
private def box21980_6_gram7_left : Option (Grid 12) := box21980_6_gram7_leftRows.map Grid.ofRows
private theorem box21980_6_gram7_left_eq : splitChild? row21980Orientation.signs box21980_6_gram7_run0 0 0 1 6 (-115875959859088) false = box21980_6_gram7_left := by decide +kernel

private def box21980_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram7_run0 0 0 1 6 (-115875959859088) true).map Grid.toRows)
private def box21980_6_gram7_right : Option (Grid 12) := box21980_6_gram7_rightRows.map Grid.ofRows
private theorem box21980_6_gram7_right_eq : splitChild? row21980Orientation.signs box21980_6_gram7_run0 0 0 1 6 (-115875959859088) true = box21980_6_gram7_right := by decide +kernel

private def box21980_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram7_left.bind (run row21980Orientation.signs 32 0x65b3b693b653b352536165316321b210321063b9b3962196b1a5a165b065b094b693926391639043b352653243614051b64194b0946063b9b396b296b096b1a5a165b69392639043b3526532543243614051b641b02163b9b396b296b1a5a165b69392435432658154614361b6416321))).map Grid.toRows)
private def box21980_6_gram8_run0 : Option (Grid 12) := box21980_6_gram8_run0Rows.map Grid.ofRows
private theorem box21980_6_gram8_run0_eq : (box21980_6_gram7_left.bind (run row21980Orientation.signs 32 0x65b3b693b653b352536165316321b210321063b9b3962196b1a5a165b065b094b693926391639043b352653243614051b64194b0946063b9b396b296b096b1a5a165b69392639043b3526532543243614051b641b02163b9b396b296b1a5a165b69392435432658154614361b6416321)) = box21980_6_gram8_run0 := by decide +kernel

private def box21980_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram8_run0.bind (run row21980Orientation.signs 24 0x65b3b693b653b352536165316321b210321063b9b3962196b1a5a165b065b094b693926391639043b352653243614051))).map Grid.toRows)
private def box21980_6_gram8_run32 : Option (Grid 12) := box21980_6_gram8_run32Rows.map Grid.ofRows
private theorem box21980_6_gram8_run32_eq : (box21980_6_gram8_run0.bind (run row21980Orientation.signs 24 0x65b3b693b653b352536165316321b210321063b9b3962196b1a5a165b065b094b693926391639043b352653243614051)) = box21980_6_gram8_run32 := by decide +kernel

private theorem box21980_6_gram8_run : box21980_6_gram7_left.bind (run row21980Orientation.signs 56 0x65b3b693b653b352536165316321b210321063b9b3962196b1a5a165b065b094b693926391639043b352653243614051b64194b0946063b9b396b296b096b1a5a165b69392639043b3526532543243614051b641b02163b9b396b296b1a5a165b69392435432658154614361b6416321) = box21980_6_gram8_run32 :=
  run_from_eq row21980Orientation.signs 32 24 0x65b3b693b653b352536165316321b210321063b9b3962196b1a5a165b065b094b693926391639043b352653243614051b64194b0946063b9b396b296b096b1a5a165b69392639043b3526532543243614051b641b02163b9b396b296b1a5a165b69392435432658154614361b6416321 box21980_6_gram8_run0_eq (box21980_6_gram8_run32_eq)

def box21980_6_gram8 : Tree 12 := .close 56 0x65b3b693b653b352536165316321b210321063b9b3962196b1a5a165b065b094b693926391639043b352653243614051b64194b0946063b9b396b296b096b1a5a165b69392639043b3526532543243614051b641b02163b9b396b296b1a5a165b69392435432658154614361b6416321
private theorem box21980_6_gram8_checked : box21980_6_gram8.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box21980_6_gram8_run (by decide +kernel)

private def box21980_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram7_right.bind (run row21980Orientation.signs 7 0x9460b0964051603163b95461b641))).map Grid.toRows)
private def box21980_6_gram9_run0 : Option (Grid 12) := box21980_6_gram9_run0Rows.map Grid.ofRows
private theorem box21980_6_gram9_run0_eq : (box21980_6_gram7_right.bind (run row21980Orientation.signs 7 0x9460b0964051603163b95461b641)) = box21980_6_gram9_run0 := by decide +kernel

private theorem box21980_6_gram9_run : box21980_6_gram7_right.bind (run row21980Orientation.signs 7 0x9460b0964051603163b95461b641) = box21980_6_gram9_run0 :=
  box21980_6_gram9_run0_eq

private def box21980_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram9_run0 0 0 1 2 (93633564996845) false).map Grid.toRows)
private def box21980_6_gram9_left : Option (Grid 12) := box21980_6_gram9_leftRows.map Grid.ofRows
private theorem box21980_6_gram9_left_eq : splitChild? row21980Orientation.signs box21980_6_gram9_run0 0 0 1 2 (93633564996845) false = box21980_6_gram9_left := by decide +kernel

private def box21980_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram9_run0 0 0 1 2 (93633564996845) true).map Grid.toRows)
private def box21980_6_gram9_right : Option (Grid 12) := box21980_6_gram9_rightRows.map Grid.ofRows
private theorem box21980_6_gram9_right_eq : splitChild? row21980Orientation.signs box21980_6_gram9_run0 0 0 1 2 (93633564996845) true = box21980_6_gram9_right := by decide +kernel

private def box21980_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram9_left.bind (run row21980Orientation.signs 32 0xb064b693b3526310b21063b9b396b065b0949043b35265324361603194b0b6909460b640b24063b9b1a5b09490436372b352a152b052a1424051b2415421732153214321502171203210))).map Grid.toRows)
private def box21980_6_gram10_run0 : Option (Grid 12) := box21980_6_gram10_run0Rows.map Grid.ofRows
private theorem box21980_6_gram10_run0_eq : (box21980_6_gram9_left.bind (run row21980Orientation.signs 32 0xb064b693b3526310b21063b9b396b065b0949043b35265324361603194b0b6909460b640b24063b9b1a5b09490436372b352a152b052a1424051b2415421732153214321502171203210)) = box21980_6_gram10_run0 := by decide +kernel

private def box21980_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram10_run0.bind (run row21980Orientation.signs 5 0xb064b693b3526310b210))).map Grid.toRows)
private def box21980_6_gram10_run32 : Option (Grid 12) := box21980_6_gram10_run32Rows.map Grid.ofRows
private theorem box21980_6_gram10_run32_eq : (box21980_6_gram10_run0.bind (run row21980Orientation.signs 5 0xb064b693b3526310b210)) = box21980_6_gram10_run32 := by decide +kernel

private theorem box21980_6_gram10_run : box21980_6_gram9_left.bind (run row21980Orientation.signs 37 0xb064b693b3526310b21063b9b396b065b0949043b35265324361603194b0b6909460b640b24063b9b1a5b09490436372b352a152b052a1424051b2415421732153214321502171203210) = box21980_6_gram10_run32 :=
  run_from_eq row21980Orientation.signs 32 5 0xb064b693b3526310b21063b9b396b065b0949043b35265324361603194b0b6909460b640b24063b9b1a5b09490436372b352a152b052a1424051b2415421732153214321502171203210 box21980_6_gram10_run0_eq (box21980_6_gram10_run32_eq)

def box21980_6_gram10 : Tree 12 := .close 37 0xb064b693b3526310b21063b9b396b065b0949043b35265324361603194b0b6909460b640b24063b9b1a5b09490436372b352a152b052a1424051b2415421732153214321502171203210
private theorem box21980_6_gram10_checked : box21980_6_gram10.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box21980_6_gram10_run (by decide +kernel)

private def box21980_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram9_right.bind (run row21980Orientation.signs 30 0xb094b064b69390436372b35243614051542173219460b24021307120321063b9b0946372b3524051b2415421732153214321b0215021213071203210))).map Grid.toRows)
private def box21980_6_gram11_run0 : Option (Grid 12) := box21980_6_gram11_run0Rows.map Grid.ofRows
private theorem box21980_6_gram11_run0_eq : (box21980_6_gram9_right.bind (run row21980Orientation.signs 30 0xb094b064b69390436372b35243614051542173219460b24021307120321063b9b0946372b3524051b2415421732153214321b0215021213071203210)) = box21980_6_gram11_run0 := by decide +kernel

private theorem box21980_6_gram11_run : box21980_6_gram9_right.bind (run row21980Orientation.signs 30 0xb094b064b69390436372b35243614051542173219460b24021307120321063b9b0946372b3524051b2415421732153214321b0215021213071203210) = box21980_6_gram11_run0 :=
  box21980_6_gram11_run0_eq

def box21980_6_gram11 : Tree 12 := .close 30 0xb094b064b69390436372b35243614051542173219460b24021307120321063b9b0946372b3524051b2415421732153214321b0215021213071203210
private theorem box21980_6_gram11_checked : box21980_6_gram11.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box21980_6_gram11_run (by decide +kernel)

def box21980_6_gram9 : Tree 12 := .split 7 0x9460b0964051603163b95461b641 1 2 (93633564996845) box21980_6_gram10 box21980_6_gram11
private theorem box21980_6_gram9_checked : box21980_6_gram9.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box21980_6_gram9_run box21980_6_gram9_left_eq box21980_6_gram9_right_eq box21980_6_gram10_checked box21980_6_gram11_checked

def box21980_6_gram7 : Tree 12 := .split 25 0x43219460213063b9b352b052a142703240515421b32153213210502121303210b24121303210213032105432432121303210 1 6 (-115875959859088) box21980_6_gram8 box21980_6_gram9
private theorem box21980_6_gram7_checked : box21980_6_gram7.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box21980_6_gram7_run box21980_6_gram7_left_eq box21980_6_gram7_right_eq box21980_6_gram8_checked box21980_6_gram9_checked

def box21980_6_gram3 : Tree 12 := .split 1 0xb641 1 2 (83508573179076) box21980_6_gram4 box21980_6_gram7
private theorem box21980_6_gram3_checked : box21980_6_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_6_gram3_run box21980_6_gram3_left_eq box21980_6_gram3_right_eq box21980_6_gram4_checked box21980_6_gram7_checked

def box21980_6_gram1 : Tree 12 := .split 5 0x21533210215321303210 1 6 (-134387670458522) box21980_6_gram2 box21980_6_gram3
private theorem box21980_6_gram1_checked : box21980_6_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_6_gram1_run box21980_6_gram1_left_eq box21980_6_gram1_right_eq box21980_6_gram2_checked box21980_6_gram3_checked

private def box21980_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram0_right.bind (run row21980Orientation.signs 11 0x21533210215321303210215321303210215321303210))).map Grid.toRows)
private def box21980_6_gram12_run0 : Option (Grid 12) := box21980_6_gram12_run0Rows.map Grid.ofRows
private theorem box21980_6_gram12_run0_eq : (box21980_6_gram0_right.bind (run row21980Orientation.signs 11 0x21533210215321303210215321303210215321303210)) = box21980_6_gram12_run0 := by decide +kernel

private theorem box21980_6_gram12_run : box21980_6_gram0_right.bind (run row21980Orientation.signs 11 0x21533210215321303210215321303210215321303210) = box21980_6_gram12_run0 :=
  box21980_6_gram12_run0_eq

private def box21980_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram12_run0 0 0 1 6 (-60340828060784) false).map Grid.toRows)
private def box21980_6_gram12_left : Option (Grid 12) := box21980_6_gram12_leftRows.map Grid.ofRows
private theorem box21980_6_gram12_left_eq : splitChild? row21980Orientation.signs box21980_6_gram12_run0 0 0 1 6 (-60340828060784) false = box21980_6_gram12_left := by decide +kernel

private def box21980_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram12_run0 0 0 1 6 (-60340828060784) true).map Grid.toRows)
private def box21980_6_gram12_right : Option (Grid 12) := box21980_6_gram12_rightRows.map Grid.ofRows
private theorem box21980_6_gram12_right_eq : splitChild? row21980Orientation.signs box21980_6_gram12_run0 0 0 1 6 (-60340828060784) true = box21980_6_gram12_right := by decide +kernel

private def box21980_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram12_left.bind (run row21980Orientation.signs 1 0x6310))).map Grid.toRows)
private def box21980_6_gram13_run0 : Option (Grid 12) := box21980_6_gram13_run0Rows.map Grid.ofRows
private theorem box21980_6_gram13_run0_eq : (box21980_6_gram12_left.bind (run row21980Orientation.signs 1 0x6310)) = box21980_6_gram13_run0 := by decide +kernel

private theorem box21980_6_gram13_run : box21980_6_gram12_left.bind (run row21980Orientation.signs 1 0x6310) = box21980_6_gram13_run0 :=
  box21980_6_gram13_run0_eq

private def box21980_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram13_run0 0 0 1 2 (83508573179076) false).map Grid.toRows)
private def box21980_6_gram13_left : Option (Grid 12) := box21980_6_gram13_leftRows.map Grid.ofRows
private theorem box21980_6_gram13_left_eq : splitChild? row21980Orientation.signs box21980_6_gram13_run0 0 0 1 2 (83508573179076) false = box21980_6_gram13_left := by decide +kernel

private def box21980_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram13_run0 0 0 1 2 (83508573179076) true).map Grid.toRows)
private def box21980_6_gram13_right : Option (Grid 12) := box21980_6_gram13_rightRows.map Grid.ofRows
private theorem box21980_6_gram13_right_eq : splitChild? row21980Orientation.signs box21980_6_gram13_run0 0 0 1 2 (83508573179076) true = box21980_6_gram13_right := by decide +kernel

private def box21980_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram13_left.bind (run row21980Orientation.signs 8 0x31202163326132516341632143213210))).map Grid.toRows)
private def box21980_6_gram14_run0 : Option (Grid 12) := box21980_6_gram14_run0Rows.map Grid.ofRows
private theorem box21980_6_gram14_run0_eq : (box21980_6_gram13_left.bind (run row21980Orientation.signs 8 0x31202163326132516341632143213210)) = box21980_6_gram14_run0 := by decide +kernel

private theorem box21980_6_gram14_run : box21980_6_gram13_left.bind (run row21980Orientation.signs 8 0x31202163326132516341632143213210) = box21980_6_gram14_run0 :=
  box21980_6_gram14_run0_eq

def box21980_6_gram14 : Tree 12 := .close 8 0x31202163326132516341632143213210
private theorem box21980_6_gram14_checked : box21980_6_gram14.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box21980_6_gram14_run (by decide +kernel)

private def box21980_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram13_right.bind (run row21980Orientation.signs 15 0x742032107032405154214321502121303210213032105431432121303210))).map Grid.toRows)
private def box21980_6_gram15_run0 : Option (Grid 12) := box21980_6_gram15_run0Rows.map Grid.ofRows
private theorem box21980_6_gram15_run0_eq : (box21980_6_gram13_right.bind (run row21980Orientation.signs 15 0x742032107032405154214321502121303210213032105431432121303210)) = box21980_6_gram15_run0 := by decide +kernel

private theorem box21980_6_gram15_run : box21980_6_gram13_right.bind (run row21980Orientation.signs 15 0x742032107032405154214321502121303210213032105431432121303210) = box21980_6_gram15_run0 :=
  box21980_6_gram15_run0_eq

private def box21980_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram15_run0 0 0 1 6 (-78852538660219) false).map Grid.toRows)
private def box21980_6_gram15_left : Option (Grid 12) := box21980_6_gram15_leftRows.map Grid.ofRows
private theorem box21980_6_gram15_left_eq : splitChild? row21980Orientation.signs box21980_6_gram15_run0 0 0 1 6 (-78852538660219) false = box21980_6_gram15_left := by decide +kernel

private def box21980_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram15_run0 0 0 1 6 (-78852538660219) true).map Grid.toRows)
private def box21980_6_gram15_right : Option (Grid 12) := box21980_6_gram15_rightRows.map Grid.ofRows
private theorem box21980_6_gram15_right_eq : splitChild? row21980Orientation.signs box21980_6_gram15_run0 0 0 1 6 (-78852538660219) true = box21980_6_gram15_right := by decide +kernel

private def box21980_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram15_left.bind (run row21980Orientation.signs 2 0x7164b641))).map Grid.toRows)
private def box21980_6_gram16_run0 : Option (Grid 12) := box21980_6_gram16_run0Rows.map Grid.ofRows
private theorem box21980_6_gram16_run0_eq : (box21980_6_gram15_left.bind (run row21980Orientation.signs 2 0x7164b641)) = box21980_6_gram16_run0 := by decide +kernel

private theorem box21980_6_gram16_run : box21980_6_gram15_left.bind (run row21980Orientation.signs 2 0x7164b641) = box21980_6_gram16_run0 :=
  box21980_6_gram16_run0_eq

private def box21980_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram16_run0 0 0 1 2 (93633564996845) false).map Grid.toRows)
private def box21980_6_gram16_left : Option (Grid 12) := box21980_6_gram16_leftRows.map Grid.ofRows
private theorem box21980_6_gram16_left_eq : splitChild? row21980Orientation.signs box21980_6_gram16_run0 0 0 1 2 (93633564996845) false = box21980_6_gram16_left := by decide +kernel

private def box21980_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_6_gram16_run0 0 0 1 2 (93633564996845) true).map Grid.toRows)
private def box21980_6_gram16_right : Option (Grid 12) := box21980_6_gram16_rightRows.map Grid.ofRows
private theorem box21980_6_gram16_right_eq : splitChild? row21980Orientation.signs box21980_6_gram16_run0 0 0 1 2 (93633564996845) true = box21980_6_gram16_right := by decide +kernel

private def box21980_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram16_left.bind (run row21980Orientation.signs 4 0x6431632143213210))).map Grid.toRows)
private def box21980_6_gram17_run0 : Option (Grid 12) := box21980_6_gram17_run0Rows.map Grid.ofRows
private theorem box21980_6_gram17_run0_eq : (box21980_6_gram16_left.bind (run row21980Orientation.signs 4 0x6431632143213210)) = box21980_6_gram17_run0 := by decide +kernel

private theorem box21980_6_gram17_run : box21980_6_gram16_left.bind (run row21980Orientation.signs 4 0x6431632143213210) = box21980_6_gram17_run0 :=
  box21980_6_gram17_run0_eq

def box21980_6_gram17 : Tree 12 := .close 4 0x6431632143213210
private theorem box21980_6_gram17_checked : box21980_6_gram17.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box21980_6_gram17_run (by decide +kernel)

private def box21980_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram16_right.bind (run row21980Orientation.signs 15 0x632121306310321063b92176716461727162b352b2415321213071203210))).map Grid.toRows)
private def box21980_6_gram18_run0 : Option (Grid 12) := box21980_6_gram18_run0Rows.map Grid.ofRows
private theorem box21980_6_gram18_run0_eq : (box21980_6_gram16_right.bind (run row21980Orientation.signs 15 0x632121306310321063b92176716461727162b352b2415321213071203210)) = box21980_6_gram18_run0 := by decide +kernel

private theorem box21980_6_gram18_run : box21980_6_gram16_right.bind (run row21980Orientation.signs 15 0x632121306310321063b92176716461727162b352b2415321213071203210) = box21980_6_gram18_run0 :=
  box21980_6_gram18_run0_eq

def box21980_6_gram18 : Tree 12 := .close 15 0x632121306310321063b92176716461727162b352b2415321213071203210
private theorem box21980_6_gram18_checked : box21980_6_gram18.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box21980_6_gram18_run (by decide +kernel)

def box21980_6_gram16 : Tree 12 := .split 2 0x7164b641 1 2 (93633564996845) box21980_6_gram17 box21980_6_gram18
private theorem box21980_6_gram16_checked : box21980_6_gram16.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box21980_6_gram16_run box21980_6_gram16_left_eq box21980_6_gram16_right_eq box21980_6_gram17_checked box21980_6_gram18_checked

private def box21980_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram15_right.bind (run row21980Orientation.signs 2 0x63416321))).map Grid.toRows)
private def box21980_6_gram19_run0 : Option (Grid 12) := box21980_6_gram19_run0Rows.map Grid.ofRows
private theorem box21980_6_gram19_run0_eq : (box21980_6_gram15_right.bind (run row21980Orientation.signs 2 0x63416321)) = box21980_6_gram19_run0 := by decide +kernel

private theorem box21980_6_gram19_run : box21980_6_gram15_right.bind (run row21980Orientation.signs 2 0x63416321) = box21980_6_gram19_run0 :=
  box21980_6_gram19_run0_eq

def box21980_6_gram19 : Tree 12 := .close 2 0x63416321
private theorem box21980_6_gram19_checked : box21980_6_gram19.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box21980_6_gram19_run (by decide +kernel)

def box21980_6_gram15 : Tree 12 := .split 15 0x742032107032405154214321502121303210213032105431432121303210 1 6 (-78852538660219) box21980_6_gram16 box21980_6_gram19
private theorem box21980_6_gram15_checked : box21980_6_gram15.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box21980_6_gram15_run box21980_6_gram15_left_eq box21980_6_gram15_right_eq box21980_6_gram16_checked box21980_6_gram19_checked

def box21980_6_gram13 : Tree 12 := .split 1 0x6310 1 2 (83508573179076) box21980_6_gram14 box21980_6_gram15
private theorem box21980_6_gram13_checked : box21980_6_gram13.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box21980_6_gram13_run box21980_6_gram13_left_eq box21980_6_gram13_right_eq box21980_6_gram14_checked box21980_6_gram15_checked

private def box21980_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_6_gram12_right.bind (run row21980Orientation.signs 13 0x4032326163414231403143212130321021868276436186316310))).map Grid.toRows)
private def box21980_6_gram20_run0 : Option (Grid 12) := box21980_6_gram20_run0Rows.map Grid.ofRows
private theorem box21980_6_gram20_run0_eq : (box21980_6_gram12_right.bind (run row21980Orientation.signs 13 0x4032326163414231403143212130321021868276436186316310)) = box21980_6_gram20_run0 := by decide +kernel

private theorem box21980_6_gram20_run : box21980_6_gram12_right.bind (run row21980Orientation.signs 13 0x4032326163414231403143212130321021868276436186316310) = box21980_6_gram20_run0 :=
  box21980_6_gram20_run0_eq

def box21980_6_gram20 : Tree 12 := .close 13 0x4032326163414231403143212130321021868276436186316310
private theorem box21980_6_gram20_checked : box21980_6_gram20.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box21980_6_gram20_run (by decide +kernel)

def box21980_6_gram12 : Tree 12 := .split 11 0x21533210215321303210215321303210215321303210 1 6 (-60340828060784) box21980_6_gram13 box21980_6_gram20
private theorem box21980_6_gram12_checked : box21980_6_gram12.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_6_gram12_run box21980_6_gram12_left_eq box21980_6_gram12_right_eq box21980_6_gram13_checked box21980_6_gram20_checked

def box21980_6_gram0 : Tree 12 := .split 12 0x2153213032102153213032102153213032102130618543a2 1 6 (-97364249259653) box21980_6_gram1 box21980_6_gram12
private theorem box21980_6_gram0_checked : box21980_6_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_6_start = true :=
  Tree.checkToFrom_split_eq box21980_6_gram0_run box21980_6_gram0_left_eq box21980_6_gram0_right_eq box21980_6_gram1_checked box21980_6_gram12_checked

def box21980_6 : CoherenceTree 12 := .box box21980_6_gram0

theorem box21980_6_checked : box21980_6.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21980_6_gram0)
    box21980_6_start_eq box21980_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
