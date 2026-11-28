module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds

/-! # Gram checks for row 30493 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram95_left.bind (run row30493Orientation.signs 5 0x90325073907298327032))).map Grid.toRows)
private def box30493_4_gram96_run0 : Option (Grid 12) := box30493_4_gram96_run0Rows.map Grid.ofRows
private theorem box30493_4_gram96_run0_eq : (box30493_4_gram95_left.bind (run row30493Orientation.signs 5 0x90325073907298327032)) = box30493_4_gram96_run0 := by decide +kernel

private theorem box30493_4_gram96_run : box30493_4_gram95_left.bind (run row30493Orientation.signs 5 0x90325073907298327032) = box30493_4_gram96_run0 :=
  box30493_4_gram96_run0_eq

private def box30493_4_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram96_run0 0 0 3 5 (-41371205271069) false).map Grid.toRows)
private def box30493_4_gram96_left : Option (Grid 12) := box30493_4_gram96_leftRows.map Grid.ofRows
private theorem box30493_4_gram96_left_eq : splitChild? row30493Orientation.signs box30493_4_gram96_run0 0 0 3 5 (-41371205271069) false = box30493_4_gram96_left := by decide +kernel

private def box30493_4_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram96_run0 0 0 3 5 (-41371205271069) true).map Grid.toRows)
private def box30493_4_gram96_right : Option (Grid 12) := box30493_4_gram96_rightRows.map Grid.ofRows
private theorem box30493_4_gram96_right_eq : splitChild? row30493Orientation.signs box30493_4_gram96_run0 0 0 3 5 (-41371205271069) true = box30493_4_gram96_right := by decide +kernel

private def box30493_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram96_left.bind (run row30493Orientation.signs 3 0x879295636352))).map Grid.toRows)
private def box30493_4_gram97_run0 : Option (Grid 12) := box30493_4_gram97_run0Rows.map Grid.ofRows
private theorem box30493_4_gram97_run0_eq : (box30493_4_gram96_left.bind (run row30493Orientation.signs 3 0x879295636352)) = box30493_4_gram97_run0 := by decide +kernel

private theorem box30493_4_gram97_run : box30493_4_gram96_left.bind (run row30493Orientation.signs 3 0x879295636352) = box30493_4_gram97_run0 :=
  box30493_4_gram97_run0_eq

private def box30493_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram97_run0 0 0 2 3 (76570603285805) false).map Grid.toRows)
private def box30493_4_gram97_left : Option (Grid 12) := box30493_4_gram97_leftRows.map Grid.ofRows
private theorem box30493_4_gram97_left_eq : splitChild? row30493Orientation.signs box30493_4_gram97_run0 0 0 2 3 (76570603285805) false = box30493_4_gram97_left := by decide +kernel

private def box30493_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram97_run0 0 0 2 3 (76570603285805) true).map Grid.toRows)
private def box30493_4_gram97_right : Option (Grid 12) := box30493_4_gram97_rightRows.map Grid.ofRows
private theorem box30493_4_gram97_right_eq : splitChild? row30493Orientation.signs box30493_4_gram97_run0 0 0 2 3 (76570603285805) true = box30493_4_gram97_right := by decide +kernel

private def box30493_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram97_left.bind (run row30493Orientation.signs 32 0x71602160215092b676b563b5b3755093b563b95360529532a2b792b663b5b375a7b35093b563b95376329532903292b663b5b375b953b253635290529532753270325032))).map Grid.toRows)
private def box30493_4_gram98_run0 : Option (Grid 12) := box30493_4_gram98_run0Rows.map Grid.ofRows
private theorem box30493_4_gram98_run0_eq : (box30493_4_gram97_left.bind (run row30493Orientation.signs 32 0x71602160215092b676b563b5b3755093b563b95360529532a2b792b663b5b375a7b35093b563b95376329532903292b663b5b375b953b253635290529532753270325032)) = box30493_4_gram98_run0 := by decide +kernel

private def box30493_4_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram98_run0.bind (run row30493Orientation.signs 2 0x71602160))).map Grid.toRows)
private def box30493_4_gram98_run32 : Option (Grid 12) := box30493_4_gram98_run32Rows.map Grid.ofRows
private theorem box30493_4_gram98_run32_eq : (box30493_4_gram98_run0.bind (run row30493Orientation.signs 2 0x71602160)) = box30493_4_gram98_run32 := by decide +kernel

private theorem box30493_4_gram98_run : box30493_4_gram97_left.bind (run row30493Orientation.signs 34 0x71602160215092b676b563b5b3755093b563b95360529532a2b792b663b5b375a7b35093b563b95376329532903292b663b5b375b953b253635290529532753270325032) = box30493_4_gram98_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x71602160215092b676b563b5b3755093b563b95360529532a2b792b663b5b375a7b35093b563b95376329532903292b663b5b375b953b253635290529532753270325032 box30493_4_gram98_run0_eq (box30493_4_gram98_run32_eq)

private def box30493_4_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram98_run32 0 0 3 5 (-53104337942648) false).map Grid.toRows)
private def box30493_4_gram98_left : Option (Grid 12) := box30493_4_gram98_leftRows.map Grid.ofRows
private theorem box30493_4_gram98_left_eq : splitChild? row30493Orientation.signs box30493_4_gram98_run32 0 0 3 5 (-53104337942648) false = box30493_4_gram98_left := by decide +kernel

private def box30493_4_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram98_run32 0 0 3 5 (-53104337942648) true).map Grid.toRows)
private def box30493_4_gram98_right : Option (Grid 12) := box30493_4_gram98_rightRows.map Grid.ofRows
private theorem box30493_4_gram98_right_eq : splitChild? row30493Orientation.signs box30493_4_gram98_run32 0 0 3 5 (-53104337942648) true = box30493_4_gram98_right := by decide +kernel

private def box30493_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram98_left.bind (run row30493Orientation.signs 32 0xa17676b57195a685617591a4a194a5b3a1b37683b5638653a982a38298329532a76171607120312092b676b563b5a685a185b375b175917561758265b194a194a5b3a2b3b563b95397538653b2539253605295328160716021602150a3b892b6b89676b563b5b37591756175509376838073b563b953b85398539753875386536352905260529532753250327120))).map Grid.toRows)
private def box30493_4_gram99_run0 : Option (Grid 12) := box30493_4_gram99_run0Rows.map Grid.ofRows
private theorem box30493_4_gram99_run0_eq : (box30493_4_gram98_left.bind (run row30493Orientation.signs 32 0xa17676b57195a685617591a4a194a5b3a1b37683b5638653a982a38298329532a76171607120312092b676b563b5a685a185b375b175917561758265b194a194a5b3a2b3b563b95397538653b2539253605295328160716021602150a3b892b6b89676b563b5b37591756175509376838073b563b953b85398539753875386536352905260529532753250327120)) = box30493_4_gram99_run0 := by decide +kernel

private def box30493_4_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram99_run0.bind (run row30493Orientation.signs 32 0xa17676b57195a685617591a4a194a5b3a1b37683b5638653a982a38298329532a76171607120312092b676b563b5a685a185b375b175917561758265b194a194a5b3a2b3b563b95397538653b253))).map Grid.toRows)
private def box30493_4_gram99_run32 : Option (Grid 12) := box30493_4_gram99_run32Rows.map Grid.ofRows
private theorem box30493_4_gram99_run32_eq : (box30493_4_gram99_run0.bind (run row30493Orientation.signs 32 0xa17676b57195a685617591a4a194a5b3a1b37683b5638653a982a38298329532a76171607120312092b676b563b5a685a185b375b175917561758265b194a194a5b3a2b3b563b95397538653b253)) = box30493_4_gram99_run32 := by decide +kernel

private def box30493_4_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram99_run32.bind (run row30493Orientation.signs 7 0xa17676b57195a685617591a4a194))).map Grid.toRows)
private def box30493_4_gram99_run64 : Option (Grid 12) := box30493_4_gram99_run64Rows.map Grid.ofRows
private theorem box30493_4_gram99_run64_eq : (box30493_4_gram99_run32.bind (run row30493Orientation.signs 7 0xa17676b57195a685617591a4a194)) = box30493_4_gram99_run64 := by decide +kernel

private theorem box30493_4_gram99_run : box30493_4_gram98_left.bind (run row30493Orientation.signs 71 0xa17676b57195a685617591a4a194a5b3a1b37683b5638653a982a38298329532a76171607120312092b676b563b5a685a185b375b175917561758265b194a194a5b3a2b3b563b95397538653b2539253605295328160716021602150a3b892b6b89676b563b5b37591756175509376838073b563b953b85398539753875386536352905260529532753250327120) = box30493_4_gram99_run64 :=
  run_from_eq row30493Orientation.signs 32 39 0xa17676b57195a685617591a4a194a5b3a1b37683b5638653a982a38298329532a76171607120312092b676b563b5a685a185b375b175917561758265b194a194a5b3a2b3b563b95397538653b2539253605295328160716021602150a3b892b6b89676b563b5b37591756175509376838073b563b953b85398539753875386536352905260529532753250327120 box30493_4_gram99_run0_eq (run_from_eq row30493Orientation.signs 32 7 0xa17676b57195a685617591a4a194a5b3a1b37683b5638653a982a38298329532a76171607120312092b676b563b5a685a185b375b175917561758265b194a194a5b3a2b3b563b95397538653b253 box30493_4_gram99_run32_eq (box30493_4_gram99_run64_eq))

def box30493_4_gram99 : Tree 12 := .close 71 0xa17676b57195a685617591a4a194a5b3a1b37683b5638653a982a38298329532a76171607120312092b676b563b5a685a185b375b175917561758265b194a194a5b3a2b3b563b95397538653b2539253605295328160716021602150a3b892b6b89676b563b5b37591756175509376838073b563b953b85398539753875386536352905260529532753250327120
private theorem box30493_4_gram99_checked : box30493_4_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram98_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram99_run (by decide +kernel)

private def box30493_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram98_right.bind (run row30493Orientation.signs 32 0x90434392905243b14051b4314231316021603120421054b9b9539253b1532153605295324391b1603160312092b663b591756175b3655093b563b063b95363526052b532953275325032))).map Grid.toRows)
private def box30493_4_gram100_run0 : Option (Grid 12) := box30493_4_gram100_run0Rows.map Grid.ofRows
private theorem box30493_4_gram100_run0_eq : (box30493_4_gram98_right.bind (run row30493Orientation.signs 32 0x90434392905243b14051b4314231316021603120421054b9b9539253b1532153605295324391b1603160312092b663b591756175b3655093b563b063b95363526052b532953275325032)) = box30493_4_gram100_run0 := by decide +kernel

private def box30493_4_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram100_run0.bind (run row30493Orientation.signs 5 0x90434392905243b14051))).map Grid.toRows)
private def box30493_4_gram100_run32 : Option (Grid 12) := box30493_4_gram100_run32Rows.map Grid.ofRows
private theorem box30493_4_gram100_run32_eq : (box30493_4_gram100_run0.bind (run row30493Orientation.signs 5 0x90434392905243b14051)) = box30493_4_gram100_run32 := by decide +kernel

private theorem box30493_4_gram100_run : box30493_4_gram98_right.bind (run row30493Orientation.signs 37 0x90434392905243b14051b4314231316021603120421054b9b9539253b1532153605295324391b1603160312092b663b591756175b3655093b563b063b95363526052b532953275325032) = box30493_4_gram100_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x90434392905243b14051b4314231316021603120421054b9b9539253b1532153605295324391b1603160312092b663b591756175b3655093b563b063b95363526052b532953275325032 box30493_4_gram100_run0_eq (box30493_4_gram100_run32_eq)

def box30493_4_gram100 : Tree 12 := .close 37 0x90434392905243b14051b4314231316021603120421054b9b9539253b1532153605295324391b1603160312092b663b591756175b3655093b563b063b95363526052b532953275325032
private theorem box30493_4_gram100_checked : box30493_4_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram98_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram100_run (by decide +kernel)

def box30493_4_gram98 : Tree 12 := .split 34 0x71602160215092b676b563b5b3755093b563b95360529532a2b792b663b5b375a7b35093b563b95376329532903292b663b5b375b953b253635290529532753270325032 3 5 (-53104337942648) box30493_4_gram99 box30493_4_gram100
private theorem box30493_4_gram98_checked : box30493_4_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram97_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram98_run box30493_4_gram98_left_eq box30493_4_gram98_right_eq box30493_4_gram99_checked box30493_4_gram100_checked

private def box30493_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram97_right.bind (run row30493Orientation.signs 12 0xa2b7a7b33120b25340512160b37560528732753270325032))).map Grid.toRows)
private def box30493_4_gram101_run0 : Option (Grid 12) := box30493_4_gram101_run0Rows.map Grid.ofRows
private theorem box30493_4_gram101_run0_eq : (box30493_4_gram97_right.bind (run row30493Orientation.signs 12 0xa2b7a7b33120b25340512160b37560528732753270325032)) = box30493_4_gram101_run0 := by decide +kernel

private theorem box30493_4_gram101_run : box30493_4_gram97_right.bind (run row30493Orientation.signs 12 0xa2b7a7b33120b25340512160b37560528732753270325032) = box30493_4_gram101_run0 :=
  box30493_4_gram101_run0_eq

private def box30493_4_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram101_run0 0 0 3 5 (-53104337942648) false).map Grid.toRows)
private def box30493_4_gram101_left : Option (Grid 12) := box30493_4_gram101_leftRows.map Grid.ofRows
private theorem box30493_4_gram101_left_eq : splitChild? row30493Orientation.signs box30493_4_gram101_run0 0 0 3 5 (-53104337942648) false = box30493_4_gram101_left := by decide +kernel

private def box30493_4_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram101_run0 0 0 3 5 (-53104337942648) true).map Grid.toRows)
private def box30493_4_gram101_right : Option (Grid 12) := box30493_4_gram101_rightRows.map Grid.ofRows
private theorem box30493_4_gram101_right_eq : splitChild? row30493Orientation.signs box30493_4_gram101_run0 0 0 3 5 (-53104337942648) true = box30493_4_gram101_right := by decide +kernel

private def box30493_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram101_left.bind (run row30493Orientation.signs 24 0xa680a5b3a2b3a083a3b8b860816092b6b953b853b0727160b3758073b563956387538653765382536352605275325032))).map Grid.toRows)
private def box30493_4_gram102_run0 : Option (Grid 12) := box30493_4_gram102_run0Rows.map Grid.ofRows
private theorem box30493_4_gram102_run0_eq : (box30493_4_gram101_left.bind (run row30493Orientation.signs 24 0xa680a5b3a2b3a083a3b8b860816092b6b953b853b0727160b3758073b563956387538653765382536352605275325032)) = box30493_4_gram102_run0 := by decide +kernel

private theorem box30493_4_gram102_run : box30493_4_gram101_left.bind (run row30493Orientation.signs 24 0xa680a5b3a2b3a083a3b8b860816092b6b953b853b0727160b3758073b563956387538653765382536352605275325032) = box30493_4_gram102_run0 :=
  box30493_4_gram102_run0_eq

private def box30493_4_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram102_run0 0 0 2 3 (82437169621594) false).map Grid.toRows)
private def box30493_4_gram102_left : Option (Grid 12) := box30493_4_gram102_leftRows.map Grid.ofRows
private theorem box30493_4_gram102_left_eq : splitChild? row30493Orientation.signs box30493_4_gram102_run0 0 0 2 3 (82437169621594) false = box30493_4_gram102_left := by decide +kernel

private def box30493_4_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram102_run0 0 0 2 3 (82437169621594) true).map Grid.toRows)
private def box30493_4_gram102_right : Option (Grid 12) := box30493_4_gram102_rightRows.map Grid.ofRows
private theorem box30493_4_gram102_right_eq : splitChild? row30493Orientation.signs box30493_4_gram102_run0 0 0 2 3 (82437169621594) true = box30493_4_gram102_right := by decide +kernel

private def box30493_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram102_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3b853a982a3829832b86081607160812092b6b37591756175a2b376838073b5639563b953975387538653b25382532153a382b072635260529532753270325032))).map Grid.toRows)
private def box30493_4_gram103_run0 : Option (Grid 12) := box30493_4_gram103_run0Rows.map Grid.ofRows
private theorem box30493_4_gram103_run0_eq : (box30493_4_gram102_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3b853a982a3829832b86081607160812092b6b37591756175a2b376838073b5639563b953975387538653b25382532153a382b072635260529532753270325032)) = box30493_4_gram103_run0 := by decide +kernel

private def box30493_4_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram103_run0.bind (run row30493Orientation.signs 6 0x81bab1a8a185b175a194a5b3))).map Grid.toRows)
private def box30493_4_gram103_run32 : Option (Grid 12) := box30493_4_gram103_run32Rows.map Grid.ofRows
private theorem box30493_4_gram103_run32_eq : (box30493_4_gram103_run0.bind (run row30493Orientation.signs 6 0x81bab1a8a185b175a194a5b3)) = box30493_4_gram103_run32 := by decide +kernel

private theorem box30493_4_gram103_run : box30493_4_gram102_left.bind (run row30493Orientation.signs 38 0x81bab1a8a185b175a194a5b3b853a982a3829832b86081607160812092b6b37591756175a2b376838073b5639563b953975387538653b25382532153a382b072635260529532753270325032) = box30493_4_gram103_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x81bab1a8a185b175a194a5b3b853a982a3829832b86081607160812092b6b37591756175a2b376838073b5639563b953975387538653b25382532153a382b072635260529532753270325032 box30493_4_gram103_run0_eq (box30493_4_gram103_run32_eq)

def box30493_4_gram103 : Tree 12 := .close 38 0x81bab1a8a185b175a194a5b3b853a982a3829832b86081607160812092b6b37591756175a2b376838073b5639563b953975387538653b25382532153a382b072635260529532753270325032
private theorem box30493_4_gram103_checked : box30493_4_gram103.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram102_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram103_run (by decide +kernel)

private def box30493_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram102_right.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982a382b431b480a280b860312092b6b375b1759175b194a2b3b563b9539853b2538492a3824391a0514051716031602160215031204210a5b7a07676b5a1856185b3759175a2b37683a0838073b5639563b063975387538653825321536352605298327532703250323120))).map Grid.toRows)
private def box30493_4_gram104_run0 : Option (Grid 12) := box30493_4_gram104_run0Rows.map Grid.ofRows
private theorem box30493_4_gram104_run0_eq : (box30493_4_gram102_right.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982a382b431b480a280b860312092b6b375b1759175b194a2b3b563b9539853b2538492a3824391a0514051716031602160215031204210a5b7a07676b5a1856185b3759175a2b37683a0838073b5639563b063975387538653825321536352605298327532703250323120)) = box30493_4_gram104_run0 := by decide +kernel

private def box30493_4_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram104_run0.bind (run row30493Orientation.signs 25 0xb1a4a194a1b3a982a382b431b480a280b860312092b6b375b1759175b194a2b3b563b9539853b2538492a3824391a0514051))).map Grid.toRows)
private def box30493_4_gram104_run32 : Option (Grid 12) := box30493_4_gram104_run32Rows.map Grid.ofRows
private theorem box30493_4_gram104_run32_eq : (box30493_4_gram104_run0.bind (run row30493Orientation.signs 25 0xb1a4a194a1b3a982a382b431b480a280b860312092b6b375b1759175b194a2b3b563b9539853b2538492a3824391a0514051)) = box30493_4_gram104_run32 := by decide +kernel

private theorem box30493_4_gram104_run : box30493_4_gram102_right.bind (run row30493Orientation.signs 57 0xb1a4a194a1b3a982a382b431b480a280b860312092b6b375b1759175b194a2b3b563b9539853b2538492a3824391a0514051716031602160215031204210a5b7a07676b5a1856185b3759175a2b37683a0838073b5639563b063975387538653825321536352605298327532703250323120) = box30493_4_gram104_run32 :=
  run_from_eq row30493Orientation.signs 32 25 0xb1a4a194a1b3a982a382b431b480a280b860312092b6b375b1759175b194a2b3b563b9539853b2538492a3824391a0514051716031602160215031204210a5b7a07676b5a1856185b3759175a2b37683a0838073b5639563b063975387538653825321536352605298327532703250323120 box30493_4_gram104_run0_eq (box30493_4_gram104_run32_eq)

def box30493_4_gram104 : Tree 12 := .close 57 0xb1a4a194a1b3a982a382b431b480a280b860312092b6b375b1759175b194a2b3b563b9539853b2538492a3824391a0514051716031602160215031204210a5b7a07676b5a1856185b3759175a2b37683a0838073b5639563b063975387538653825321536352605298327532703250323120
private theorem box30493_4_gram104_checked : box30493_4_gram104.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram102_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram104_run (by decide +kernel)

def box30493_4_gram102 : Tree 12 := .split 24 0xa680a5b3a2b3a083a3b8b860816092b6b953b853b0727160b3758073b563956387538653765382536352605275325032 2 3 (82437169621594) box30493_4_gram103 box30493_4_gram104
private theorem box30493_4_gram102_checked : box30493_4_gram102.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram101_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram102_run box30493_4_gram102_left_eq box30493_4_gram102_right_eq box30493_4_gram103_checked box30493_4_gram104_checked

private def box30493_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram101_right.bind (run row30493Orientation.signs 32 0xb32131b0213021b66175b1943194b953b253b072953243b1b43192b671b531b5b3759175b194b563b063b9539753b253b15395324391b480b8607160312092b6b37591756175b953b85397538492b07295324051716021607120421092b676b563b582658073b563b9539853875386537653b2534253215363526052953275325032))).map Grid.toRows)
private def box30493_4_gram105_run0 : Option (Grid 12) := box30493_4_gram105_run0Rows.map Grid.ofRows
private theorem box30493_4_gram105_run0_eq : (box30493_4_gram101_right.bind (run row30493Orientation.signs 32 0xb32131b0213021b66175b1943194b953b253b072953243b1b43192b671b531b5b3759175b194b563b063b9539753b253b15395324391b480b8607160312092b6b37591756175b953b85397538492b07295324051716021607120421092b676b563b582658073b563b9539853875386537653b2534253215363526052953275325032)) = box30493_4_gram105_run0 := by decide +kernel

private def box30493_4_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram105_run0.bind (run row30493Orientation.signs 32 0xb32131b0213021b66175b1943194b953b253b072953243b1b43192b671b531b5b3759175b194b563b063b9539753b253b15395324391b480b8607160312092b6b375))).map Grid.toRows)
private def box30493_4_gram105_run32 : Option (Grid 12) := box30493_4_gram105_run32Rows.map Grid.ofRows
private theorem box30493_4_gram105_run32_eq : (box30493_4_gram105_run0.bind (run row30493Orientation.signs 32 0xb32131b0213021b66175b1943194b953b253b072953243b1b43192b671b531b5b3759175b194b563b063b9539753b253b15395324391b480b8607160312092b6b375)) = box30493_4_gram105_run32 := by decide +kernel

private def box30493_4_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram105_run32.bind (run row30493Orientation.signs 1 0xb321))).map Grid.toRows)
private def box30493_4_gram105_run64 : Option (Grid 12) := box30493_4_gram105_run64Rows.map Grid.ofRows
private theorem box30493_4_gram105_run64_eq : (box30493_4_gram105_run32.bind (run row30493Orientation.signs 1 0xb321)) = box30493_4_gram105_run64 := by decide +kernel

private theorem box30493_4_gram105_run : box30493_4_gram101_right.bind (run row30493Orientation.signs 65 0xb32131b0213021b66175b1943194b953b253b072953243b1b43192b671b531b5b3759175b194b563b063b9539753b253b15395324391b480b8607160312092b6b37591756175b953b85397538492b07295324051716021607120421092b676b563b582658073b563b9539853875386537653b2534253215363526052953275325032) = box30493_4_gram105_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0xb32131b0213021b66175b1943194b953b253b072953243b1b43192b671b531b5b3759175b194b563b063b9539753b253b15395324391b480b8607160312092b6b37591756175b953b85397538492b07295324051716021607120421092b676b563b582658073b563b9539853875386537653b2534253215363526052953275325032 box30493_4_gram105_run0_eq (run_from_eq row30493Orientation.signs 32 1 0xb32131b0213021b66175b1943194b953b253b072953243b1b43192b671b531b5b3759175b194b563b063b9539753b253b15395324391b480b8607160312092b6b375 box30493_4_gram105_run32_eq (box30493_4_gram105_run64_eq))

def box30493_4_gram105 : Tree 12 := .close 65 0xb32131b0213021b66175b1943194b953b253b072953243b1b43192b671b531b5b3759175b194b563b063b9539753b253b15395324391b480b8607160312092b6b37591756175b953b85397538492b07295324051716021607120421092b676b563b582658073b563b9539853875386537653b2534253215363526052953275325032
private theorem box30493_4_gram105_checked : box30493_4_gram105.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram101_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram105_run (by decide +kernel)

def box30493_4_gram101 : Tree 12 := .split 12 0xa2b7a7b33120b25340512160b37560528732753270325032 3 5 (-53104337942648) box30493_4_gram102 box30493_4_gram105
private theorem box30493_4_gram101_checked : box30493_4_gram101.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram97_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram101_run box30493_4_gram101_left_eq box30493_4_gram101_right_eq box30493_4_gram102_checked box30493_4_gram105_checked

def box30493_4_gram97 : Tree 12 := .split 3 0x879295636352 2 3 (76570603285805) box30493_4_gram98 box30493_4_gram101
private theorem box30493_4_gram97_checked : box30493_4_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram96_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram97_run box30493_4_gram97_left_eq box30493_4_gram97_right_eq box30493_4_gram98_checked box30493_4_gram101_checked

private def box30493_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram96_right.bind (run row30493Orientation.signs 32 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160312092b6b375917580935093b563b953b85397539253215375928492b072905260529532405171603160421092b6b37582655093b563b953975386537653b25392532153759260529532903240513160312092b686b563b5b3755093b563b9539753b25392539532216063b5b3755493b5639563985342536352605275325032))).map Grid.toRows)
private def box30493_4_gram106_run0 : Option (Grid 12) := box30493_4_gram106_run0Rows.map Grid.ofRows
private theorem box30493_4_gram106_run0_eq : (box30493_4_gram96_right.bind (run row30493Orientation.signs 32 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160312092b6b375917580935093b563b953b85397539253215375928492b072905260529532405171603160421092b6b37582655093b563b953975386537653b25392532153759260529532903240513160312092b686b563b5b3755093b563b9539753b25392539532216063b5b3755493b5639563985342536352605275325032)) = box30493_4_gram106_run0 := by decide +kernel

private def box30493_4_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram106_run0.bind (run row30493Orientation.signs 32 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160312092b6b375917580935093b563b953b85397539253215375928492b072905260529532405171603160421092b6b37582655093b563b953975386537653b253))).map Grid.toRows)
private def box30493_4_gram106_run32 : Option (Grid 12) := box30493_4_gram106_run32Rows.map Grid.ofRows
private theorem box30493_4_gram106_run32_eq : (box30493_4_gram106_run0.bind (run row30493Orientation.signs 32 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160312092b6b375917580935093b563b953b85397539253215375928492b072905260529532405171603160421092b6b37582655093b563b953975386537653b253)) = box30493_4_gram106_run32 := by decide +kernel

private def box30493_4_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram106_run32.bind (run row30493Orientation.signs 32 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160))).map Grid.toRows)
private def box30493_4_gram106_run64 : Option (Grid 12) := box30493_4_gram106_run64Rows.map Grid.ofRows
private theorem box30493_4_gram106_run64_eq : (box30493_4_gram106_run32.bind (run row30493Orientation.signs 32 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160)) = box30493_4_gram106_run64 := by decide +kernel

private def box30493_4_gram106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram106_run64.bind (run row30493Orientation.signs 24 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b0))).map Grid.toRows)
private def box30493_4_gram106_run96 : Option (Grid 12) := box30493_4_gram106_run96Rows.map Grid.ofRows
private theorem box30493_4_gram106_run96_eq : (box30493_4_gram106_run64.bind (run row30493Orientation.signs 24 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b0)) = box30493_4_gram106_run96 := by decide +kernel

private theorem box30493_4_gram106_run : box30493_4_gram96_right.bind (run row30493Orientation.signs 120 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160312092b6b375917580935093b563b953b85397539253215375928492b072905260529532405171603160421092b6b37582655093b563b953975386537653b25392532153759260529532903240513160312092b686b563b5b3755093b563b9539753b25392539532216063b5b3755493b5639563985342536352605275325032) = box30493_4_gram106_run96 :=
  run_from_eq row30493Orientation.signs 32 88 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160312092b6b375917580935093b563b953b85397539253215375928492b072905260529532405171603160421092b6b37582655093b563b953975386537653b25392532153759260529532903240513160312092b686b563b5b3755093b563b9539753b25392539532216063b5b3755493b5639563985342536352605275325032 box30493_4_gram106_run0_eq (run_from_eq row30493Orientation.signs 32 56 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160312092b6b375917580935093b563b953b85397539253215375928492b072905260529532405171603160421092b6b37582655093b563b953975386537653b253 box30493_4_gram106_run32_eq (run_from_eq row30493Orientation.signs 32 24 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160 box30493_4_gram106_run64_eq (box30493_4_gram106_run96_eq)))

def box30493_4_gram106 : Tree 12 := .close 120 0x764164b07460b43074307130431074ba64b931b56175b194a7b3b9537653b06260529532a3b150b1b481b051405131b08160b130713054b9a3b8549792b686b576b581b571b531b5b975b375b194a194749380935093b563b953b85397537592b0629052605295324391b48071603160312092b6b375917580935093b563b953b85397539253215375928492b072905260529532405171603160421092b6b37582655093b563b953975386537653b25392532153759260529532903240513160312092b686b563b5b3755093b563b9539753b25392539532216063b5b3755493b5639563985342536352605275325032
private theorem box30493_4_gram106_checked : box30493_4_gram106.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram96_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram106_run (by decide +kernel)

def box30493_4_gram96 : Tree 12 := .split 5 0x90325073907298327032 3 5 (-41371205271069) box30493_4_gram97 box30493_4_gram106
theorem box30493_4_gram96_checked : box30493_4_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram95_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram96_run box30493_4_gram96_left_eq box30493_4_gram96_right_eq box30493_4_gram97_checked box30493_4_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
