module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds

/-! # Gram checks for row 27919 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram1_left.bind (run row27919Orientation.signs 27 0xa54185414350b287b47576b254b182b1b4815471b751b4515021321097b8b28771b521b5b1755471b75171b5b175a17485b2b7818271))).map Grid.toRows)
private def box27919_14_gram2_run0 : Option (Grid 12) := box27919_14_gram2_run0Rows.map Grid.ofRows
private theorem box27919_14_gram2_run0_eq : (box27919_14_gram1_left.bind (run row27919Orientation.signs 27 0xa54185414350b287b47576b254b182b1b4815471b751b4515021321097b8b28771b521b5b1755471b75171b5b175a17485b2b7818271)) = box27919_14_gram2_run0 := by decide +kernel

private theorem box27919_14_gram2_run : box27919_14_gram1_left.bind (run row27919Orientation.signs 27 0xa54185414350b287b47576b254b182b1b4815471b751b4515021321097b8b28771b521b5b1755471b75171b5b175a17485b2b7818271) = box27919_14_gram2_run0 :=
  box27919_14_gram2_run0_eq

private def box27919_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram2_run0 0 0 3 7 (60909340463470) false).map Grid.toRows)
private def box27919_14_gram2_left : Option (Grid 12) := box27919_14_gram2_leftRows.map Grid.ofRows
private theorem box27919_14_gram2_left_eq : splitChild? row27919Orientation.signs box27919_14_gram2_run0 0 0 3 7 (60909340463470) false = box27919_14_gram2_left := by decide +kernel

private def box27919_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram2_run0 0 0 3 7 (60909340463470) true).map Grid.toRows)
private def box27919_14_gram2_right : Option (Grid 12) := box27919_14_gram2_rightRows.map Grid.ofRows
private theorem box27919_14_gram2_right_eq : splitChild? row27919Orientation.signs box27919_14_gram2_run0 0 0 3 7 (60909340463470) true = box27919_14_gram2_right := by decide +kernel

private def box27919_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram2_left.bind (run row27919Orientation.signs 1 0x5287))).map Grid.toRows)
private def box27919_14_gram3_run0 : Option (Grid 12) := box27919_14_gram3_run0Rows.map Grid.ofRows
private theorem box27919_14_gram3_run0_eq : (box27919_14_gram2_left.bind (run row27919Orientation.signs 1 0x5287)) = box27919_14_gram3_run0 := by decide +kernel

private theorem box27919_14_gram3_run : box27919_14_gram2_left.bind (run row27919Orientation.signs 1 0x5287) = box27919_14_gram3_run0 :=
  box27919_14_gram3_run0_eq

private def box27919_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram3_run0 0 0 3 7 (45511871702100) false).map Grid.toRows)
private def box27919_14_gram3_left : Option (Grid 12) := box27919_14_gram3_leftRows.map Grid.ofRows
private theorem box27919_14_gram3_left_eq : splitChild? row27919Orientation.signs box27919_14_gram3_run0 0 0 3 7 (45511871702100) false = box27919_14_gram3_left := by decide +kernel

private def box27919_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram3_run0 0 0 3 7 (45511871702100) true).map Grid.toRows)
private def box27919_14_gram3_right : Option (Grid 12) := box27919_14_gram3_rightRows.map Grid.ofRows
private theorem box27919_14_gram3_right_eq : splitChild? row27919Orientation.signs box27919_14_gram3_run0 0 0 3 7 (45511871702100) true = box27919_14_gram3_right := by decide +kernel

private def box27919_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram3_left.bind (run row27919Orientation.signs 8 0x63b9b3523271b3876387528782b58573))).map Grid.toRows)
private def box27919_14_gram4_run0 : Option (Grid 12) := box27919_14_gram4_run0Rows.map Grid.ofRows
private theorem box27919_14_gram4_run0_eq : (box27919_14_gram3_left.bind (run row27919Orientation.signs 8 0x63b9b3523271b3876387528782b58573)) = box27919_14_gram4_run0 := by decide +kernel

private theorem box27919_14_gram4_run : box27919_14_gram3_left.bind (run row27919Orientation.signs 8 0x63b9b3523271b3876387528782b58573) = box27919_14_gram4_run0 :=
  box27919_14_gram4_run0_eq

private def box27919_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram4_run0 0 0 1 7 (-126980916505614) false).map Grid.toRows)
private def box27919_14_gram4_left : Option (Grid 12) := box27919_14_gram4_leftRows.map Grid.ofRows
private theorem box27919_14_gram4_left_eq : splitChild? row27919Orientation.signs box27919_14_gram4_run0 0 0 1 7 (-126980916505614) false = box27919_14_gram4_left := by decide +kernel

private def box27919_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram4_run0 0 0 1 7 (-126980916505614) true).map Grid.toRows)
private def box27919_14_gram4_right : Option (Grid 12) := box27919_14_gram4_rightRows.map Grid.ofRows
private theorem box27919_14_gram4_right_eq : splitChild? row27919Orientation.signs box27919_14_gram4_run0 0 0 1 7 (-126980916505614) true = box27919_14_gram4_right := by decide +kernel

private def box27919_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram4_left.bind (run row27919Orientation.signs 2 0x87b28271))).map Grid.toRows)
private def box27919_14_gram5_run0 : Option (Grid 12) := box27919_14_gram5_run0Rows.map Grid.ofRows
private theorem box27919_14_gram5_run0_eq : (box27919_14_gram4_left.bind (run row27919Orientation.signs 2 0x87b28271)) = box27919_14_gram5_run0 := by decide +kernel

private theorem box27919_14_gram5_run : box27919_14_gram4_left.bind (run row27919Orientation.signs 2 0x87b28271) = box27919_14_gram5_run0 :=
  box27919_14_gram5_run0_eq

def box27919_14_gram5 : Tree 12 := .close 2 0x87b28271
private theorem box27919_14_gram5_checked : box27919_14_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram5_run (by decide +kernel)

private def box27919_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram4_right.bind (run row27919Orientation.signs 32 0xb2a1ba61ba90213032b961a961b592a5a095a574a1749073a763a56391b2a562a0629152b052638792a6a395a2957683967360735073975376539253a54395b265b260b26352a541a3b963b943b8528792b682b5b375a194b0848573917396539453925365b291b2b352ba4284b142b1b481327142515341703163b973b843b8b387b287528782b5b47581b4967380739753b471547153714371b7517031))).map Grid.toRows)
private def box27919_14_gram6_run0 : Option (Grid 12) := box27919_14_gram6_run0Rows.map Grid.ofRows
private theorem box27919_14_gram6_run0_eq : (box27919_14_gram4_right.bind (run row27919Orientation.signs 32 0xb2a1ba61ba90213032b961a961b592a5a095a574a1749073a763a56391b2a562a0629152b052638792a6a395a2957683967360735073975376539253a54395b265b260b26352a541a3b963b943b8528792b682b5b375a194b0848573917396539453925365b291b2b352ba4284b142b1b481327142515341703163b973b843b8b387b287528782b5b47581b4967380739753b471547153714371b7517031)) = box27919_14_gram6_run0 := by decide +kernel

private def box27919_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram6_run0.bind (run row27919Orientation.signs 32 0xb2a1ba61ba90213032b961a961b592a5a095a574a1749073a763a56391b2a562a0629152b052638792a6a395a2957683967360735073975376539253a54395b265b260b26352a541a3b963b943b8528792b682b5b375a194b08485739173))).map Grid.toRows)
private def box27919_14_gram6_run32 : Option (Grid 12) := box27919_14_gram6_run32Rows.map Grid.ofRows
private theorem box27919_14_gram6_run32_eq : (box27919_14_gram6_run0.bind (run row27919Orientation.signs 32 0xb2a1ba61ba90213032b961a961b592a5a095a574a1749073a763a56391b2a562a0629152b052638792a6a395a2957683967360735073975376539253a54395b265b260b26352a541a3b963b943b8528792b682b5b375a194b08485739173)) = box27919_14_gram6_run32 := by decide +kernel

private def box27919_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram6_run32.bind (run row27919Orientation.signs 15 0xb2a1ba61ba90213032b961a961b592a5a095a574a1749073a763a56391b2))).map Grid.toRows)
private def box27919_14_gram6_run64 : Option (Grid 12) := box27919_14_gram6_run64Rows.map Grid.ofRows
private theorem box27919_14_gram6_run64_eq : (box27919_14_gram6_run32.bind (run row27919Orientation.signs 15 0xb2a1ba61ba90213032b961a961b592a5a095a574a1749073a763a56391b2)) = box27919_14_gram6_run64 := by decide +kernel

private theorem box27919_14_gram6_run : box27919_14_gram4_right.bind (run row27919Orientation.signs 79 0xb2a1ba61ba90213032b961a961b592a5a095a574a1749073a763a56391b2a562a0629152b052638792a6a395a2957683967360735073975376539253a54395b265b260b26352a541a3b963b943b8528792b682b5b375a194b0848573917396539453925365b291b2b352ba4284b142b1b481327142515341703163b973b843b8b387b287528782b5b47581b4967380739753b471547153714371b7517031) = box27919_14_gram6_run64 :=
  run_from_eq row27919Orientation.signs 32 47 0xb2a1ba61ba90213032b961a961b592a5a095a574a1749073a763a56391b2a562a0629152b052638792a6a395a2957683967360735073975376539253a54395b265b260b26352a541a3b963b943b8528792b682b5b375a194b0848573917396539453925365b291b2b352ba4284b142b1b481327142515341703163b973b843b8b387b287528782b5b47581b4967380739753b471547153714371b7517031 box27919_14_gram6_run0_eq (run_from_eq row27919Orientation.signs 32 15 0xb2a1ba61ba90213032b961a961b592a5a095a574a1749073a763a56391b2a562a0629152b052638792a6a395a2957683967360735073975376539253a54395b265b260b26352a541a3b963b943b8528792b682b5b375a194b08485739173 box27919_14_gram6_run32_eq (box27919_14_gram6_run64_eq))

def box27919_14_gram6 : Tree 12 := .close 79 0xb2a1ba61ba90213032b961a961b592a5a095a574a1749073a763a56391b2a562a0629152b052638792a6a395a2957683967360735073975376539253a54395b265b260b26352a541a3b963b943b8528792b682b5b375a194b0848573917396539453925365b291b2b352ba4284b142b1b481327142515341703163b973b843b8b387b287528782b5b47581b4967380739753b471547153714371b7517031
private theorem box27919_14_gram6_checked : box27919_14_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram6_run (by decide +kernel)

def box27919_14_gram4 : Tree 12 := .split 8 0x63b9b3523271b3876387528782b58573 1 7 (-126980916505614) box27919_14_gram5 box27919_14_gram6
private theorem box27919_14_gram4_checked : box27919_14_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram4_run box27919_14_gram4_left_eq box27919_14_gram4_right_eq box27919_14_gram5_checked box27919_14_gram6_checked

private def box27919_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram3_right.bind (run row27919Orientation.signs 32 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287b4758175967385738273925395b2b3526352ba4254b142b1b4814251532150212130321063b95287b47581759673857382739753a253925395b265b254b1b4815321213063203210a3b952878175857360739253705395b2ba4282b142b14251b32153212130632032105287925361b2635282b1532121303210217332717031))).map Grid.toRows)
private def box27919_14_gram7_run0 : Option (Grid 12) := box27919_14_gram7_run0Rows.map Grid.ofRows
private theorem box27919_14_gram7_run0_eq : (box27919_14_gram3_right.bind (run row27919Orientation.signs 32 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287b4758175967385738273925395b2b3526352ba4254b142b1b4814251532150212130321063b95287b47581759673857382739753a253925395b265b254b1b4815321213063203210a3b952878175857360739253705395b2ba4282b142b14251b32153212130632032105287925361b2635282b1532121303210217332717031)) = box27919_14_gram7_run0 := by decide +kernel

private def box27919_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram7_run0.bind (run row27919Orientation.signs 32 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287b4758175967385738273925395b2b3526352ba4254b142b1b4814251532150212130321063b95287b47581759673857382739753a253925395b265b254b1b481))).map Grid.toRows)
private def box27919_14_gram7_run32 : Option (Grid 12) := box27919_14_gram7_run32Rows.map Grid.ofRows
private theorem box27919_14_gram7_run32_eq : (box27919_14_gram7_run0.bind (run row27919Orientation.signs 32 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287b4758175967385738273925395b2b3526352ba4254b142b1b4814251532150212130321063b95287b47581759673857382739753a253925395b265b254b1b481)) = box27919_14_gram7_run32 := by decide +kernel

private def box27919_14_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram7_run32.bind (run row27919Orientation.signs 32 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287))).map Grid.toRows)
private def box27919_14_gram7_run64 : Option (Grid 12) := box27919_14_gram7_run64Rows.map Grid.ofRows
private theorem box27919_14_gram7_run64_eq : (box27919_14_gram7_run32.bind (run row27919Orientation.signs 32 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287)) = box27919_14_gram7_run64 := by decide +kernel

private def box27919_14_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram7_run64.bind (run row27919Orientation.signs 32 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba4276326132))).map Grid.toRows)
private def box27919_14_gram7_run96 : Option (Grid 12) := box27919_14_gram7_run96Rows.map Grid.ofRows
private theorem box27919_14_gram7_run96_eq : (box27919_14_gram7_run64.bind (run row27919Orientation.signs 32 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba4276326132)) = box27919_14_gram7_run96 := by decide +kernel

private def box27919_14_gram7_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram7_run96.bind (run row27919Orientation.signs 6 0xb1a661b5a174ba93a7939753))).map Grid.toRows)
private def box27919_14_gram7_run128 : Option (Grid 12) := box27919_14_gram7_run128Rows.map Grid.ofRows
private theorem box27919_14_gram7_run128_eq : (box27919_14_gram7_run96.bind (run row27919Orientation.signs 6 0xb1a661b5a174ba93a7939753)) = box27919_14_gram7_run128 := by decide +kernel

private theorem box27919_14_gram7_run : box27919_14_gram3_right.bind (run row27919Orientation.signs 134 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287b4758175967385738273925395b2b3526352ba4254b142b1b4814251532150212130321063b95287b47581759673857382739753a253925395b265b254b1b4815321213063203210a3b952878175857360739253705395b2ba4282b142b14251b32153212130632032105287925361b2635282b1532121303210217332717031) = box27919_14_gram7_run128 :=
  run_from_eq row27919Orientation.signs 32 102 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287b4758175967385738273925395b2b3526352ba4254b142b1b4814251532150212130321063b95287b47581759673857382739753a253925395b265b254b1b4815321213063203210a3b952878175857360739253705395b2ba4282b142b14251b32153212130632032105287925361b2635282b1532121303210217332717031 box27919_14_gram7_run0_eq (run_from_eq row27919Orientation.signs 32 70 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287b4758175967385738273925395b2b3526352ba4254b142b1b4814251532150212130321063b95287b47581759673857382739753a253925395b265b254b1b481 box27919_14_gram7_run32_eq (run_from_eq row27919Orientation.signs 32 38 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287 box27919_14_gram7_run64_eq (run_from_eq row27919Orientation.signs 32 6 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba4276326132 box27919_14_gram7_run96_eq (box27919_14_gram7_run128_eq))))

def box27919_14_gram7 : Tree 12 := .close 134 0xb1a661b5a174ba93a793975395b265b2a352ba21a5215321a5903210a3b9528792a6a295a574a1749673857382739073a763a56397539253705395b2a562a362a162a0626352ba427632613254b142b15321502121303210a3b963b9a2b9528761b58573827360739253705395b265b260b2b352ba4242b1b4814251b051b32153212130321063b9a2b95287b4758175967385738273925395b2b3526352ba4254b142b1b4814251532150212130321063b95287b47581759673857382739753a253925395b265b254b1b4815321213063203210a3b952878175857360739253705395b2ba4282b142b14251b32153212130632032105287925361b2635282b1532121303210217332717031
private theorem box27919_14_gram7_checked : box27919_14_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram7_run (by decide +kernel)

def box27919_14_gram3 : Tree 12 := .split 1 0x5287 3 7 (45511871702100) box27919_14_gram4 box27919_14_gram7
private theorem box27919_14_gram3_checked : box27919_14_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram3_run box27919_14_gram3_left_eq box27919_14_gram3_right_eq box27919_14_gram4_checked box27919_14_gram7_checked

private def box27919_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram2_right.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_14_gram8_run0 : Option (Grid 12) := box27919_14_gram8_run0Rows.map Grid.ofRows
private theorem box27919_14_gram8_run0_eq : (box27919_14_gram2_right.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_14_gram8_run0 := by decide +kernel

private theorem box27919_14_gram8_run : box27919_14_gram2_right.bind (run row27919Orientation.signs 2 0x31203271) = box27919_14_gram8_run0 :=
  box27919_14_gram8_run0_eq

def box27919_14_gram8 : Tree 12 := .close 2 0x31203271
private theorem box27919_14_gram8_checked : box27919_14_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram8_run (by decide +kernel)

def box27919_14_gram2 : Tree 12 := .split 27 0xa54185414350b287b47576b254b182b1b4815471b751b4515021321097b8b28771b521b5b1755471b75171b5b175a17485b2b7818271 3 7 (60909340463470) box27919_14_gram3 box27919_14_gram8
theorem box27919_14_gram2_checked : box27919_14_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram2_run box27919_14_gram2_left_eq box27919_14_gram2_right_eq box27919_14_gram3_checked box27919_14_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
