module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds

/-! # Gram checks for row 27702 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram0_right.bind (run row27702Orientation.signs 9 0xa1b561b5b184849398b184b143b1ba81b041))).map Grid.toRows)
private def box27702_9_gram92_run0 : Option (Grid 12) := box27702_9_gram92_run0Rows.map Grid.ofRows
private theorem box27702_9_gram92_run0_eq : (box27702_9_gram0_right.bind (run row27702Orientation.signs 9 0xa1b561b5b184849398b184b143b1ba81b041)) = box27702_9_gram92_run0 := by decide +kernel

private theorem box27702_9_gram92_run : box27702_9_gram0_right.bind (run row27702Orientation.signs 9 0xa1b561b5b184849398b184b143b1ba81b041) = box27702_9_gram92_run0 :=
  box27702_9_gram92_run0_eq

private def box27702_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram92_run0 0 0 3 11 (-99096542473227) false).map Grid.toRows)
private def box27702_9_gram92_left : Option (Grid 12) := box27702_9_gram92_leftRows.map Grid.ofRows
private theorem box27702_9_gram92_left_eq : splitChild? row27702Orientation.signs box27702_9_gram92_run0 0 0 3 11 (-99096542473227) false = box27702_9_gram92_left := by decide +kernel

private def box27702_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram92_run0 0 0 3 11 (-99096542473227) true).map Grid.toRows)
private def box27702_9_gram92_right : Option (Grid 12) := box27702_9_gram92_rightRows.map Grid.ofRows
private theorem box27702_9_gram92_right_eq : splitChild? row27702Orientation.signs box27702_9_gram92_run0 0 0 3 11 (-99096542473227) true = box27702_9_gram92_right := by decide +kernel

private def box27702_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram92_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_9_gram93_run0 : Option (Grid 12) := box27702_9_gram93_run0Rows.map Grid.ofRows
private theorem box27702_9_gram93_run0_eq : (box27702_9_gram92_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_9_gram93_run0 := by decide +kernel

private theorem box27702_9_gram93_run : box27702_9_gram92_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_9_gram93_run0 :=
  box27702_9_gram93_run0_eq

def box27702_9_gram93 : Tree 12 := .close 1 0xb031
private theorem box27702_9_gram93_checked : box27702_9_gram93.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram92_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram93_run (by decide +kernel)

private theorem box27702_9_gram94_run : box27702_9_gram92_right.bind (run row27702Orientation.signs 0 0x0) = box27702_9_gram92_right :=
  run_from_zero row27702Orientation.signs 0 box27702_9_gram92_right

private def box27702_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram92_right 0 0 1 11 (137693340388118) false).map Grid.toRows)
private def box27702_9_gram94_left : Option (Grid 12) := box27702_9_gram94_leftRows.map Grid.ofRows
private theorem box27702_9_gram94_left_eq : splitChild? row27702Orientation.signs box27702_9_gram92_right 0 0 1 11 (137693340388118) false = box27702_9_gram94_left := by decide +kernel

private def box27702_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram92_right 0 0 1 11 (137693340388118) true).map Grid.toRows)
private def box27702_9_gram94_right : Option (Grid 12) := box27702_9_gram94_rightRows.map Grid.ofRows
private theorem box27702_9_gram94_right_eq : splitChild? row27702Orientation.signs box27702_9_gram92_right 0 0 1 11 (137693340388118) true = box27702_9_gram94_right := by decide +kernel

private theorem box27702_9_gram95_run : box27702_9_gram94_left.bind (run row27702Orientation.signs 0 0x0) = box27702_9_gram94_left :=
  run_from_zero row27702Orientation.signs 0 box27702_9_gram94_left

private def box27702_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram94_left 0 0 3 11 (-73850652096601) false).map Grid.toRows)
private def box27702_9_gram95_left : Option (Grid 12) := box27702_9_gram95_leftRows.map Grid.ofRows
private theorem box27702_9_gram95_left_eq : splitChild? row27702Orientation.signs box27702_9_gram94_left 0 0 3 11 (-73850652096601) false = box27702_9_gram95_left := by decide +kernel

private def box27702_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram94_left 0 0 3 11 (-73850652096601) true).map Grid.toRows)
private def box27702_9_gram95_right : Option (Grid 12) := box27702_9_gram95_rightRows.map Grid.ofRows
private theorem box27702_9_gram95_right_eq : splitChild? row27702Orientation.signs box27702_9_gram94_left 0 0 3 11 (-73850652096601) true = box27702_9_gram95_right := by decide +kernel

private def box27702_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram95_left.bind (run row27702Orientation.signs 9 0x4031549063b9a4b8a3b8849343b150b1b031))).map Grid.toRows)
private def box27702_9_gram96_run0 : Option (Grid 12) := box27702_9_gram96_run0Rows.map Grid.ofRows
private theorem box27702_9_gram96_run0_eq : (box27702_9_gram95_left.bind (run row27702Orientation.signs 9 0x4031549063b9a4b8a3b8849343b150b1b031)) = box27702_9_gram96_run0 := by decide +kernel

private theorem box27702_9_gram96_run : box27702_9_gram95_left.bind (run row27702Orientation.signs 9 0x4031549063b9a4b8a3b8849343b150b1b031) = box27702_9_gram96_run0 :=
  box27702_9_gram96_run0_eq

private def box27702_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram96_run0 0 0 1 11 (121995881613680) false).map Grid.toRows)
private def box27702_9_gram96_left : Option (Grid 12) := box27702_9_gram96_leftRows.map Grid.ofRows
private theorem box27702_9_gram96_left_eq : splitChild? row27702Orientation.signs box27702_9_gram96_run0 0 0 1 11 (121995881613680) false = box27702_9_gram96_left := by decide +kernel

private def box27702_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram96_run0 0 0 1 11 (121995881613680) true).map Grid.toRows)
private def box27702_9_gram96_right : Option (Grid 12) := box27702_9_gram96_rightRows.map Grid.ofRows
private theorem box27702_9_gram96_right_eq : splitChild? row27702Orientation.signs box27702_9_gram96_run0 0 0 1 11 (121995881613680) true = box27702_9_gram96_right := by decide +kernel

private def box27702_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram96_left.bind (run row27702Orientation.signs 3 0x321021b0b031))).map Grid.toRows)
private def box27702_9_gram97_run0 : Option (Grid 12) := box27702_9_gram97_run0Rows.map Grid.ofRows
private theorem box27702_9_gram97_run0_eq : (box27702_9_gram96_left.bind (run row27702Orientation.signs 3 0x321021b0b031)) = box27702_9_gram97_run0 := by decide +kernel

private theorem box27702_9_gram97_run : box27702_9_gram96_left.bind (run row27702Orientation.signs 3 0x321021b0b031) = box27702_9_gram97_run0 :=
  box27702_9_gram97_run0_eq

private def box27702_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram97_run0 0 0 3 11 (-86473597284914) false).map Grid.toRows)
private def box27702_9_gram97_left : Option (Grid 12) := box27702_9_gram97_leftRows.map Grid.ofRows
private theorem box27702_9_gram97_left_eq : splitChild? row27702Orientation.signs box27702_9_gram97_run0 0 0 3 11 (-86473597284914) false = box27702_9_gram97_left := by decide +kernel

private def box27702_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram97_run0 0 0 3 11 (-86473597284914) true).map Grid.toRows)
private def box27702_9_gram97_right : Option (Grid 12) := box27702_9_gram97_rightRows.map Grid.ofRows
private theorem box27702_9_gram97_right_eq : splitChild? row27702Orientation.signs box27702_9_gram97_run0 0 0 3 11 (-86473597284914) true = box27702_9_gram97_right := by decide +kernel

private def box27702_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram97_left.bind (run row27702Orientation.signs 28 0xb42042a7b263a291a98132b021b09140a9b8a4b892b681b484939083b2638091b261403121b063b9618498b364b391b361b3b49343b1b031))).map Grid.toRows)
private def box27702_9_gram98_run0 : Option (Grid 12) := box27702_9_gram98_run0Rows.map Grid.ofRows
private theorem box27702_9_gram98_run0_eq : (box27702_9_gram97_left.bind (run row27702Orientation.signs 28 0xb42042a7b263a291a98132b021b09140a9b8a4b892b681b484939083b2638091b261403121b063b9618498b364b391b361b3b49343b1b031)) = box27702_9_gram98_run0 := by decide +kernel

private theorem box27702_9_gram98_run : box27702_9_gram97_left.bind (run row27702Orientation.signs 28 0xb42042a7b263a291a98132b021b09140a9b8a4b892b681b484939083b2638091b261403121b063b9618498b364b391b361b3b49343b1b031) = box27702_9_gram98_run0 :=
  box27702_9_gram98_run0_eq

def box27702_9_gram98 : Tree 12 := .close 28 0xb42042a7b263a291a98132b021b09140a9b8a4b892b681b484939083b2638091b261403121b063b9618498b364b391b361b3b49343b1b031
private theorem box27702_9_gram98_checked : box27702_9_gram98.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram97_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram98_run (by decide +kernel)

private def box27702_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram97_right.bind (run row27702Orientation.signs 6 0x61b363b9618498b364b391b3))).map Grid.toRows)
private def box27702_9_gram99_run0 : Option (Grid 12) := box27702_9_gram99_run0Rows.map Grid.ofRows
private theorem box27702_9_gram99_run0_eq : (box27702_9_gram97_right.bind (run row27702Orientation.signs 6 0x61b363b9618498b364b391b3)) = box27702_9_gram99_run0 := by decide +kernel

private theorem box27702_9_gram99_run : box27702_9_gram97_right.bind (run row27702Orientation.signs 6 0x61b363b9618498b364b391b3) = box27702_9_gram99_run0 :=
  box27702_9_gram99_run0_eq

private def box27702_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram99_run0 0 0 1 11 (114147152226461) false).map Grid.toRows)
private def box27702_9_gram99_left : Option (Grid 12) := box27702_9_gram99_leftRows.map Grid.ofRows
private theorem box27702_9_gram99_left_eq : splitChild? row27702Orientation.signs box27702_9_gram99_run0 0 0 1 11 (114147152226461) false = box27702_9_gram99_left := by decide +kernel

private def box27702_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram99_run0 0 0 1 11 (114147152226461) true).map Grid.toRows)
private def box27702_9_gram99_right : Option (Grid 12) := box27702_9_gram99_rightRows.map Grid.ofRows
private theorem box27702_9_gram99_right_eq : splitChild? row27702Orientation.signs box27702_9_gram99_run0 0 0 1 11 (114147152226461) true = box27702_9_gram99_right := by decide +kernel

private def box27702_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram99_left.bind (run row27702Orientation.signs 32 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4b794b26370627642a2b121b075909740321042a732b4b263706297427642a2b142b021b0321042a792b632b4b263a2b142b021b0321042a732b4b263a2b142b021b0321042a7b263a2b121b03210b26321b03210b2639053645121b03210a9b895b365b38563b263ba536053534121b0321065b354b153b150b1b261b03121b0))).map Grid.toRows)
private def box27702_9_gram100_run0 : Option (Grid 12) := box27702_9_gram100_run0Rows.map Grid.ofRows
private theorem box27702_9_gram100_run0_eq : (box27702_9_gram99_left.bind (run row27702Orientation.signs 32 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4b794b26370627642a2b121b075909740321042a732b4b263706297427642a2b142b021b0321042a792b632b4b263a2b142b021b0321042a732b4b263a2b142b021b0321042a7b263a2b121b03210b26321b03210b2639053645121b03210a9b895b365b38563b263ba536053534121b0321065b354b153b150b1b261b03121b0)) = box27702_9_gram100_run0 := by decide +kernel

private def box27702_9_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram100_run0.bind (run row27702Orientation.signs 32 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4b794b26370627642a2b121b075909740321042a732b4b263706297427642a2b142b021b0321042a792b632b4b263a2b142b021b0321042a732b4b263a2b142b0))).map Grid.toRows)
private def box27702_9_gram100_run32 : Option (Grid 12) := box27702_9_gram100_run32Rows.map Grid.ofRows
private theorem box27702_9_gram100_run32_eq : (box27702_9_gram100_run0.bind (run row27702Orientation.signs 32 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4b794b26370627642a2b121b075909740321042a732b4b263706297427642a2b142b021b0321042a792b632b4b263a2b142b021b0321042a732b4b263a2b142b0)) = box27702_9_gram100_run32 := by decide +kernel

private def box27702_9_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram100_run32.bind (run row27702Orientation.signs 32 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4))).map Grid.toRows)
private def box27702_9_gram100_run64 : Option (Grid 12) := box27702_9_gram100_run64Rows.map Grid.ofRows
private theorem box27702_9_gram100_run64_eq : (box27702_9_gram100_run32.bind (run row27702Orientation.signs 32 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4)) = box27702_9_gram100_run64 := by decide +kernel

private def box27702_9_gram100_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram100_run64.bind (run row27702Orientation.signs 28 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b2637653))).map Grid.toRows)
private def box27702_9_gram100_run96 : Option (Grid 12) := box27702_9_gram100_run96Rows.map Grid.ofRows
private theorem box27702_9_gram100_run96_eq : (box27702_9_gram100_run64.bind (run row27702Orientation.signs 28 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b2637653)) = box27702_9_gram100_run96 := by decide +kernel

private theorem box27702_9_gram100_run : box27702_9_gram99_left.bind (run row27702Orientation.signs 124 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4b794b26370627642a2b121b075909740321042a732b4b263706297427642a2b142b021b0321042a792b632b4b263a2b142b021b0321042a732b4b263a2b142b021b0321042a7b263a2b121b03210b26321b03210b2639053645121b03210a9b895b365b38563b263ba536053534121b0321065b354b153b150b1b261b03121b0) = box27702_9_gram100_run96 :=
  run_from_eq row27702Orientation.signs 32 92 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4b794b26370627642a2b121b075909740321042a732b4b263706297427642a2b142b021b0321042a792b632b4b263a2b142b021b0321042a732b4b263a2b142b021b0321042a7b263a2b121b03210b26321b03210b2639053645121b03210a9b895b365b38563b263ba536053534121b0321065b354b153b150b1b261b03121b0 box27702_9_gram100_run0_eq (run_from_eq row27702Orientation.signs 32 60 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4b794b26370627642a2b121b075909740321042a732b4b263706297427642a2b142b021b0321042a792b632b4b263a2b142b021b0321042a732b4b263a2b142b0 box27702_9_gram100_run32_eq (run_from_eq row27702Orientation.signs 32 28 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4 box27702_9_gram100_run64_eq (box27702_9_gram100_run96_eq)))

private def box27702_9_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram100_run96 0 0 3 11 (-80162124690758) false).map Grid.toRows)
private def box27702_9_gram100_left : Option (Grid 12) := box27702_9_gram100_leftRows.map Grid.ofRows
private theorem box27702_9_gram100_left_eq : splitChild? row27702Orientation.signs box27702_9_gram100_run96 0 0 3 11 (-80162124690758) false = box27702_9_gram100_left := by decide +kernel

private def box27702_9_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram100_run96 0 0 3 11 (-80162124690758) true).map Grid.toRows)
private def box27702_9_gram100_right : Option (Grid 12) := box27702_9_gram100_rightRows.map Grid.ofRows
private theorem box27702_9_gram100_right_eq : splitChild? row27702Orientation.signs box27702_9_gram100_run96 0 0 3 11 (-80162124690758) true = box27702_9_gram100_right := by decide +kernel

private def box27702_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram100_left.bind (run row27702Orientation.signs 24 0x21a882a7a297a19781b597a587a57195926582b47194a974a27495b385b391b3a47242b021b0759097408740b2409140))).map Grid.toRows)
private def box27702_9_gram101_run0 : Option (Grid 12) := box27702_9_gram101_run0Rows.map Grid.ofRows
private theorem box27702_9_gram101_run0_eq : (box27702_9_gram100_left.bind (run row27702Orientation.signs 24 0x21a882a7a297a19781b597a587a57195926582b47194a974a27495b385b391b3a47242b021b0759097408740b2409140)) = box27702_9_gram101_run0 := by decide +kernel

private theorem box27702_9_gram101_run : box27702_9_gram100_left.bind (run row27702Orientation.signs 24 0x21a882a7a297a19781b597a587a57195926582b47194a974a27495b385b391b3a47242b021b0759097408740b2409140) = box27702_9_gram101_run0 :=
  box27702_9_gram101_run0_eq

def box27702_9_gram101 : Tree 12 := .close 24 0x21a882a7a297a19781b597a587a57195926582b47194a974a27495b385b391b3a47242b021b0759097408740b2409140
private theorem box27702_9_gram101_checked : box27702_9_gram101.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram100_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram101_run (by decide +kernel)

private def box27702_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram100_right.bind (run row27702Orientation.signs 17 0xa29797a59265a974a27495b365b3a47253b1a2b152b1ba2142b021b075909740b240))).map Grid.toRows)
private def box27702_9_gram102_run0 : Option (Grid 12) := box27702_9_gram102_run0Rows.map Grid.ofRows
private theorem box27702_9_gram102_run0_eq : (box27702_9_gram100_right.bind (run row27702Orientation.signs 17 0xa29797a59265a974a27495b365b3a47253b1a2b152b1ba2142b021b075909740b240)) = box27702_9_gram102_run0 := by decide +kernel

private theorem box27702_9_gram102_run : box27702_9_gram100_right.bind (run row27702Orientation.signs 17 0xa29797a59265a974a27495b365b3a47253b1a2b152b1ba2142b021b075909740b240) = box27702_9_gram102_run0 :=
  box27702_9_gram102_run0_eq

def box27702_9_gram102 : Tree 12 := .close 17 0xa29797a59265a974a27495b365b3a47253b1a2b152b1ba2142b021b075909740b240
private theorem box27702_9_gram102_checked : box27702_9_gram102.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram100_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram102_run (by decide +kernel)

def box27702_9_gram100 : Tree 12 := .split 124 0x52a742a797a5a295a974a27480b39053a47270627642b042a2b152b150b1809142b021b075909740b24052a742a792b697a5a274b26376539053605373b270b2a472b042a2b150b142b021b075909740321042a7b7a532b47394b26370b2b742b042a2b142b021b0b79075909740321042a7b7a597a532b4b794b26370627642a2b121b075909740321042a732b4b263706297427642a2b142b021b0321042a792b632b4b263a2b142b021b0321042a732b4b263a2b142b021b0321042a7b263a2b121b03210b26321b03210b2639053645121b03210a9b895b365b38563b263ba536053534121b0321065b354b153b150b1b261b03121b0 3 11 (-80162124690758) box27702_9_gram101 box27702_9_gram102
private theorem box27702_9_gram100_checked : box27702_9_gram100.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram99_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram100_run box27702_9_gram100_left_eq box27702_9_gram100_right_eq box27702_9_gram101_checked box27702_9_gram102_checked

private def box27702_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram99_right.bind (run row27702Orientation.signs 26 0xb42042a7b263a2b1b26132b021b0b263ba53b2615341a4b8a3b8a1b5618464b361b3b493849384b154b143b1ba81b041b431b031))).map Grid.toRows)
private def box27702_9_gram103_run0 : Option (Grid 12) := box27702_9_gram103_run0Rows.map Grid.ofRows
private theorem box27702_9_gram103_run0_eq : (box27702_9_gram99_right.bind (run row27702Orientation.signs 26 0xb42042a7b263a2b1b26132b021b0b263ba53b2615341a4b8a3b8a1b5618464b361b3b493849384b154b143b1ba81b041b431b031)) = box27702_9_gram103_run0 := by decide +kernel

private theorem box27702_9_gram103_run : box27702_9_gram99_right.bind (run row27702Orientation.signs 26 0xb42042a7b263a2b1b26132b021b0b263ba53b2615341a4b8a3b8a1b5618464b361b3b493849384b154b143b1ba81b041b431b031) = box27702_9_gram103_run0 :=
  box27702_9_gram103_run0_eq

def box27702_9_gram103 : Tree 12 := .close 26 0xb42042a7b263a2b1b26132b021b0b263ba53b2615341a4b8a3b8a1b5618464b361b3b493849384b154b143b1ba81b041b431b031
private theorem box27702_9_gram103_checked : box27702_9_gram103.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram103_run (by decide +kernel)

def box27702_9_gram99 : Tree 12 := .split 6 0x61b363b9618498b364b391b3 1 11 (114147152226461) box27702_9_gram100 box27702_9_gram103
private theorem box27702_9_gram99_checked : box27702_9_gram99.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram97_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram99_run box27702_9_gram99_left_eq box27702_9_gram99_right_eq box27702_9_gram100_checked box27702_9_gram103_checked

def box27702_9_gram97 : Tree 12 := .split 3 0x321021b0b031 3 11 (-86473597284914) box27702_9_gram98 box27702_9_gram99
private theorem box27702_9_gram97_checked : box27702_9_gram97.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram96_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram97_run box27702_9_gram97_left_eq box27702_9_gram97_right_eq box27702_9_gram98_checked box27702_9_gram99_checked

private def box27702_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram96_right.bind (run row27702Orientation.signs 32 0x32a5a2745263a47265b1a281428182615341a23152b042b032b021b0b2605410b310821061b960b9a4b8a3b8a1b581b480b461b384939143904384b154b143b150b140b1ba81b041b431b031))).map Grid.toRows)
private def box27702_9_gram104_run0 : Option (Grid 12) := box27702_9_gram104_run0Rows.map Grid.ofRows
private theorem box27702_9_gram104_run0_eq : (box27702_9_gram96_right.bind (run row27702Orientation.signs 32 0x32a5a2745263a47265b1a281428182615341a23152b042b032b021b0b2605410b310821061b960b9a4b8a3b8a1b581b480b461b384939143904384b154b143b150b140b1ba81b041b431b031)) = box27702_9_gram104_run0 := by decide +kernel

private def box27702_9_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram104_run0.bind (run row27702Orientation.signs 6 0x32a5a2745263a47265b1a281))).map Grid.toRows)
private def box27702_9_gram104_run32 : Option (Grid 12) := box27702_9_gram104_run32Rows.map Grid.ofRows
private theorem box27702_9_gram104_run32_eq : (box27702_9_gram104_run0.bind (run row27702Orientation.signs 6 0x32a5a2745263a47265b1a281)) = box27702_9_gram104_run32 := by decide +kernel

private theorem box27702_9_gram104_run : box27702_9_gram96_right.bind (run row27702Orientation.signs 38 0x32a5a2745263a47265b1a281428182615341a23152b042b032b021b0b2605410b310821061b960b9a4b8a3b8a1b581b480b461b384939143904384b154b143b150b140b1ba81b041b431b031) = box27702_9_gram104_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0x32a5a2745263a47265b1a281428182615341a23152b042b032b021b0b2605410b310821061b960b9a4b8a3b8a1b581b480b461b384939143904384b154b143b150b140b1ba81b041b431b031 box27702_9_gram104_run0_eq (box27702_9_gram104_run32_eq)

def box27702_9_gram104 : Tree 12 := .close 38 0x32a5a2745263a47265b1a281428182615341a23152b042b032b021b0b2605410b310821061b960b9a4b8a3b8a1b581b480b461b384939143904384b154b143b150b140b1ba81b041b431b031
private theorem box27702_9_gram104_checked : box27702_9_gram104.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram96_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram104_run (by decide +kernel)

def box27702_9_gram96 : Tree 12 := .split 9 0x4031549063b9a4b8a3b8849343b150b1b031 1 11 (121995881613680) box27702_9_gram97 box27702_9_gram104
private theorem box27702_9_gram96_checked : box27702_9_gram96.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram95_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram96_run box27702_9_gram96_left_eq box27702_9_gram96_right_eq box27702_9_gram97_checked box27702_9_gram104_checked

private def box27702_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram95_right.bind (run row27702Orientation.signs 9 0xb38686b9a9b863b8a6b5618498b365b364b3))).map Grid.toRows)
private def box27702_9_gram105_run0 : Option (Grid 12) := box27702_9_gram105_run0Rows.map Grid.ofRows
private theorem box27702_9_gram105_run0_eq : (box27702_9_gram95_right.bind (run row27702Orientation.signs 9 0xb38686b9a9b863b8a6b5618498b365b364b3)) = box27702_9_gram105_run0 := by decide +kernel

private theorem box27702_9_gram105_run : box27702_9_gram95_right.bind (run row27702Orientation.signs 9 0xb38686b9a9b863b8a6b5618498b365b364b3) = box27702_9_gram105_run0 :=
  box27702_9_gram105_run0_eq

private def box27702_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram105_run0 0 0 1 11 (121995881613680) false).map Grid.toRows)
private def box27702_9_gram105_left : Option (Grid 12) := box27702_9_gram105_leftRows.map Grid.ofRows
private theorem box27702_9_gram105_left_eq : splitChild? row27702Orientation.signs box27702_9_gram105_run0 0 0 1 11 (121995881613680) false = box27702_9_gram105_left := by decide +kernel

private def box27702_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram105_run0 0 0 1 11 (121995881613680) true).map Grid.toRows)
private def box27702_9_gram105_right : Option (Grid 12) := box27702_9_gram105_rightRows.map Grid.ofRows
private theorem box27702_9_gram105_right_eq : splitChild? row27702Orientation.signs box27702_9_gram105_run0 0 0 1 11 (121995881613680) true = box27702_9_gram105_right := by decide +kernel

private def box27702_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram105_left.bind (run row27702Orientation.signs 23 0x21b0914092b69083b26380913210b386403152b021b086b9a4b861b598b365b391b380b3849353b143b150b1b031))).map Grid.toRows)
private def box27702_9_gram106_run0 : Option (Grid 12) := box27702_9_gram106_run0Rows.map Grid.ofRows
private theorem box27702_9_gram106_run0_eq : (box27702_9_gram105_left.bind (run row27702Orientation.signs 23 0x21b0914092b69083b26380913210b386403152b021b086b9a4b861b598b365b391b380b3849353b143b150b1b031)) = box27702_9_gram106_run0 := by decide +kernel

private theorem box27702_9_gram106_run : box27702_9_gram105_left.bind (run row27702Orientation.signs 23 0x21b0914092b69083b26380913210b386403152b021b086b9a4b861b598b365b391b380b3849353b143b150b1b031) = box27702_9_gram106_run0 :=
  box27702_9_gram106_run0_eq

private def box27702_9_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram106_run0 0 0 1 11 (114147152226461) false).map Grid.toRows)
private def box27702_9_gram106_left : Option (Grid 12) := box27702_9_gram106_leftRows.map Grid.ofRows
private theorem box27702_9_gram106_left_eq : splitChild? row27702Orientation.signs box27702_9_gram106_run0 0 0 1 11 (114147152226461) false = box27702_9_gram106_left := by decide +kernel

private def box27702_9_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram106_run0 0 0 1 11 (114147152226461) true).map Grid.toRows)
private def box27702_9_gram106_right : Option (Grid 12) := box27702_9_gram106_rightRows.map Grid.ofRows
private theorem box27702_9_gram106_right_eq : splitChild? row27702Orientation.signs box27702_9_gram106_run0 0 0 1 11 (114147152226461) true = box27702_9_gram106_right := by decide +kernel

private def box27702_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram106_left.bind (run row27702Orientation.signs 32 0x8074849387a27082804282a1a2818261423143212130321061b842a7816387a2a47282a1a2818261326142b021b0a4b861b842a781b5a29582b361b380b384938563b263526353b143b1a2b152b1b0313210))).map Grid.toRows)
private def box27702_9_gram107_run0 : Option (Grid 12) := box27702_9_gram107_run0Rows.map Grid.ofRows
private theorem box27702_9_gram107_run0_eq : (box27702_9_gram106_left.bind (run row27702Orientation.signs 32 0x8074849387a27082804282a1a2818261423143212130321061b842a7816387a2a47282a1a2818261326142b021b0a4b861b842a781b5a29582b361b380b384938563b263526353b143b1a2b152b1b0313210)) = box27702_9_gram107_run0 := by decide +kernel

private def box27702_9_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram107_run0.bind (run row27702Orientation.signs 9 0x8074849387a27082804282a1a28182614231))).map Grid.toRows)
private def box27702_9_gram107_run32 : Option (Grid 12) := box27702_9_gram107_run32Rows.map Grid.ofRows
private theorem box27702_9_gram107_run32_eq : (box27702_9_gram107_run0.bind (run row27702Orientation.signs 9 0x8074849387a27082804282a1a28182614231)) = box27702_9_gram107_run32 := by decide +kernel

private theorem box27702_9_gram107_run : box27702_9_gram106_left.bind (run row27702Orientation.signs 41 0x8074849387a27082804282a1a2818261423143212130321061b842a7816387a2a47282a1a2818261326142b021b0a4b861b842a781b5a29582b361b380b384938563b263526353b143b1a2b152b1b0313210) = box27702_9_gram107_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0x8074849387a27082804282a1a2818261423143212130321061b842a7816387a2a47282a1a2818261326142b021b0a4b861b842a781b5a29582b361b380b384938563b263526353b143b1a2b152b1b0313210 box27702_9_gram107_run0_eq (box27702_9_gram107_run32_eq)

def box27702_9_gram107 : Tree 12 := .close 41 0x8074849387a27082804282a1a2818261423143212130321061b842a7816387a2a47282a1a2818261326142b021b0a4b861b842a781b5a29582b361b380b384938563b263526353b143b1a2b152b1b0313210
private theorem box27702_9_gram107_checked : box27702_9_gram107.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram106_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram107_run (by decide +kernel)

private def box27702_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram106_right.bind (run row27702Orientation.signs 31 0x924121b0b290b240924042a79083a4b18091a2818261403142b021b0a4b861b8a1b581b582b391b361b380b384938563b26353b143b1a2b1ba81b0313210))).map Grid.toRows)
private def box27702_9_gram108_run0 : Option (Grid 12) := box27702_9_gram108_run0Rows.map Grid.ofRows
private theorem box27702_9_gram108_run0_eq : (box27702_9_gram106_right.bind (run row27702Orientation.signs 31 0x924121b0b290b240924042a79083a4b18091a2818261403142b021b0a4b861b8a1b581b582b391b361b380b384938563b26353b143b1a2b1ba81b0313210)) = box27702_9_gram108_run0 := by decide +kernel

private theorem box27702_9_gram108_run : box27702_9_gram106_right.bind (run row27702Orientation.signs 31 0x924121b0b290b240924042a79083a4b18091a2818261403142b021b0a4b861b8a1b581b582b391b361b380b384938563b26353b143b1a2b1ba81b0313210) = box27702_9_gram108_run0 :=
  box27702_9_gram108_run0_eq

def box27702_9_gram108 : Tree 12 := .close 31 0x924121b0b290b240924042a79083a4b18091a2818261403142b021b0a4b861b8a1b581b582b391b361b380b384938563b26353b143b1a2b1ba81b0313210
private theorem box27702_9_gram108_checked : box27702_9_gram108.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram106_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram108_run (by decide +kernel)

def box27702_9_gram106 : Tree 12 := .split 23 0x21b0914092b69083b26380913210b386403152b021b086b9a4b861b598b365b391b380b3849353b143b150b1b031 1 11 (114147152226461) box27702_9_gram107 box27702_9_gram108
private theorem box27702_9_gram106_checked : box27702_9_gram106.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram105_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram106_run box27702_9_gram106_left_eq box27702_9_gram106_right_eq box27702_9_gram107_checked box27702_9_gram108_checked

private def box27702_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram105_right.bind (run row27702Orientation.signs 32 0x82a1a28121b0b240824042a78091b481a281b261a261826121b08230a6b8a4b861b8a1b5a69581b48094618464b391b380b3849384b143b1ba81a681b041b031))).map Grid.toRows)
private def box27702_9_gram109_run0 : Option (Grid 12) := box27702_9_gram109_run0Rows.map Grid.ofRows
private theorem box27702_9_gram109_run0_eq : (box27702_9_gram105_right.bind (run row27702Orientation.signs 32 0x82a1a28121b0b240824042a78091b481a281b261a261826121b08230a6b8a4b861b8a1b5a69581b48094618464b391b380b3849384b143b1ba81a681b041b031)) = box27702_9_gram109_run0 := by decide +kernel

private theorem box27702_9_gram109_run : box27702_9_gram105_right.bind (run row27702Orientation.signs 32 0x82a1a28121b0b240824042a78091b481a281b261a261826121b08230a6b8a4b861b8a1b5a69581b48094618464b391b380b3849384b143b1ba81a681b041b031) = box27702_9_gram109_run0 :=
  box27702_9_gram109_run0_eq

def box27702_9_gram109 : Tree 12 := .close 32 0x82a1a28121b0b240824042a78091b481a281b261a261826121b08230a6b8a4b861b8a1b5a69581b48094618464b391b380b3849384b143b1ba81a681b041b031
private theorem box27702_9_gram109_checked : box27702_9_gram109.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram105_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram109_run (by decide +kernel)

def box27702_9_gram105 : Tree 12 := .split 9 0xb38686b9a9b863b8a6b5618498b365b364b3 1 11 (121995881613680) box27702_9_gram106 box27702_9_gram109
private theorem box27702_9_gram105_checked : box27702_9_gram105.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram95_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram105_run box27702_9_gram105_left_eq box27702_9_gram105_right_eq box27702_9_gram106_checked box27702_9_gram109_checked

def box27702_9_gram95 : Tree 12 := .split 0 0x0 3 11 (-73850652096601) box27702_9_gram96 box27702_9_gram105
private theorem box27702_9_gram95_checked : box27702_9_gram95.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram94_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram95_run box27702_9_gram95_left_eq box27702_9_gram95_right_eq box27702_9_gram96_checked box27702_9_gram105_checked

private def box27702_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram94_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_9_gram110_run0 : Option (Grid 12) := box27702_9_gram110_run0Rows.map Grid.ofRows
private theorem box27702_9_gram110_run0_eq : (box27702_9_gram94_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_9_gram110_run0 := by decide +kernel

private theorem box27702_9_gram110_run : box27702_9_gram94_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_9_gram110_run0 :=
  box27702_9_gram110_run0_eq

def box27702_9_gram110 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_9_gram110_checked : box27702_9_gram110.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram94_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram110_run (by decide +kernel)

def box27702_9_gram94 : Tree 12 := .split 0 0x0 1 11 (137693340388118) box27702_9_gram95 box27702_9_gram110
private theorem box27702_9_gram94_checked : box27702_9_gram94.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram92_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram94_run box27702_9_gram94_left_eq box27702_9_gram94_right_eq box27702_9_gram95_checked box27702_9_gram110_checked

def box27702_9_gram92 : Tree 12 := .split 9 0xa1b561b5b184849398b184b143b1ba81b041 3 11 (-99096542473227) box27702_9_gram93 box27702_9_gram94
theorem box27702_9_gram92_checked : box27702_9_gram92.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram92_run box27702_9_gram92_left_eq box27702_9_gram92_right_eq box27702_9_gram93_checked box27702_9_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
