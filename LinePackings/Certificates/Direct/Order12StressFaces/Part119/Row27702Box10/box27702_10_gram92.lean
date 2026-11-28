module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.Bounds

/-! # Gram checks for row 27702 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041))).map Grid.toRows)
private def box27702_10_gram92_run0 : Option (Grid 12) := box27702_10_gram92_run0Rows.map Grid.ofRows
private theorem box27702_10_gram92_run0_eq : (box27702_10_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041)) = box27702_10_gram92_run0 := by decide +kernel

private theorem box27702_10_gram92_run : box27702_10_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041) = box27702_10_gram92_run0 :=
  box27702_10_gram92_run0_eq

private def box27702_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram92_run0 0 0 3 11 (-98197145275236) false).map Grid.toRows)
private def box27702_10_gram92_left : Option (Grid 12) := box27702_10_gram92_leftRows.map Grid.ofRows
private theorem box27702_10_gram92_left_eq : splitChild? row27702Orientation.signs box27702_10_gram92_run0 0 0 3 11 (-98197145275236) false = box27702_10_gram92_left := by decide +kernel

private def box27702_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram92_run0 0 0 3 11 (-98197145275236) true).map Grid.toRows)
private def box27702_10_gram92_right : Option (Grid 12) := box27702_10_gram92_rightRows.map Grid.ofRows
private theorem box27702_10_gram92_right_eq : splitChild? row27702Orientation.signs box27702_10_gram92_run0 0 0 3 11 (-98197145275236) true = box27702_10_gram92_right := by decide +kernel

private def box27702_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram92_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_10_gram93_run0 : Option (Grid 12) := box27702_10_gram93_run0Rows.map Grid.ofRows
private theorem box27702_10_gram93_run0_eq : (box27702_10_gram92_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_10_gram93_run0 := by decide +kernel

private theorem box27702_10_gram93_run : box27702_10_gram92_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_10_gram93_run0 :=
  box27702_10_gram93_run0_eq

def box27702_10_gram93 : Tree 12 := .close 1 0xb031
private theorem box27702_10_gram93_checked : box27702_10_gram93.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram92_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram93_run (by decide +kernel)

private def box27702_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram92_right.bind (run row27702Orientation.signs 1 0xb386))).map Grid.toRows)
private def box27702_10_gram94_run0 : Option (Grid 12) := box27702_10_gram94_run0Rows.map Grid.ofRows
private theorem box27702_10_gram94_run0_eq : (box27702_10_gram92_right.bind (run row27702Orientation.signs 1 0xb386)) = box27702_10_gram94_run0 := by decide +kernel

private theorem box27702_10_gram94_run : box27702_10_gram92_right.bind (run row27702Orientation.signs 1 0xb386) = box27702_10_gram94_run0 :=
  box27702_10_gram94_run0_eq

private def box27702_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram94_run0 0 0 1 11 (136240763841542) false).map Grid.toRows)
private def box27702_10_gram94_left : Option (Grid 12) := box27702_10_gram94_leftRows.map Grid.ofRows
private theorem box27702_10_gram94_left_eq : splitChild? row27702Orientation.signs box27702_10_gram94_run0 0 0 1 11 (136240763841542) false = box27702_10_gram94_left := by decide +kernel

private def box27702_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram94_run0 0 0 1 11 (136240763841542) true).map Grid.toRows)
private def box27702_10_gram94_right : Option (Grid 12) := box27702_10_gram94_rightRows.map Grid.ofRows
private theorem box27702_10_gram94_right_eq : splitChild? row27702Orientation.signs box27702_10_gram94_run0 0 0 1 11 (136240763841542) true = box27702_10_gram94_right := by decide +kernel

private theorem box27702_10_gram95_run : box27702_10_gram94_left.bind (run row27702Orientation.signs 0 0x0) = box27702_10_gram94_left :=
  run_from_zero row27702Orientation.signs 0 box27702_10_gram94_left

private def box27702_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram94_left 0 0 3 11 (-73833070579430) false).map Grid.toRows)
private def box27702_10_gram95_left : Option (Grid 12) := box27702_10_gram95_leftRows.map Grid.ofRows
private theorem box27702_10_gram95_left_eq : splitChild? row27702Orientation.signs box27702_10_gram94_left 0 0 3 11 (-73833070579430) false = box27702_10_gram95_left := by decide +kernel

private def box27702_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram94_left 0 0 3 11 (-73833070579430) true).map Grid.toRows)
private def box27702_10_gram95_right : Option (Grid 12) := box27702_10_gram95_rightRows.map Grid.ofRows
private theorem box27702_10_gram95_right_eq : splitChild? row27702Orientation.signs box27702_10_gram94_left 0 0 3 11 (-73833070579430) true = box27702_10_gram95_right := by decide +kernel

private def box27702_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram95_left.bind (run row27702Orientation.signs 12 0x54903210a6b565b3403163b9a4b8a3b8849343b150b1b031))).map Grid.toRows)
private def box27702_10_gram96_run0 : Option (Grid 12) := box27702_10_gram96_run0Rows.map Grid.ofRows
private theorem box27702_10_gram96_run0_eq : (box27702_10_gram95_left.bind (run row27702Orientation.signs 12 0x54903210a6b565b3403163b9a4b8a3b8849343b150b1b031)) = box27702_10_gram96_run0 := by decide +kernel

private theorem box27702_10_gram96_run : box27702_10_gram95_left.bind (run row27702Orientation.signs 12 0x54903210a6b565b3403163b9a4b8a3b8849343b150b1b031) = box27702_10_gram96_run0 :=
  box27702_10_gram96_run0_eq

private def box27702_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram96_run0 0 0 1 11 (121348343055707) false).map Grid.toRows)
private def box27702_10_gram96_left : Option (Grid 12) := box27702_10_gram96_leftRows.map Grid.ofRows
private theorem box27702_10_gram96_left_eq : splitChild? row27702Orientation.signs box27702_10_gram96_run0 0 0 1 11 (121348343055707) false = box27702_10_gram96_left := by decide +kernel

private def box27702_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram96_run0 0 0 1 11 (121348343055707) true).map Grid.toRows)
private def box27702_10_gram96_right : Option (Grid 12) := box27702_10_gram96_rightRows.map Grid.ofRows
private theorem box27702_10_gram96_right_eq : splitChild? row27702Orientation.signs box27702_10_gram96_run0 0 0 1 11 (121348343055707) true = box27702_10_gram96_right := by decide +kernel

private def box27702_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram96_left.bind (run row27702Orientation.signs 3 0x321021b0b031))).map Grid.toRows)
private def box27702_10_gram97_run0 : Option (Grid 12) := box27702_10_gram97_run0Rows.map Grid.ofRows
private theorem box27702_10_gram97_run0_eq : (box27702_10_gram96_left.bind (run row27702Orientation.signs 3 0x321021b0b031)) = box27702_10_gram97_run0 := by decide +kernel

private theorem box27702_10_gram97_run : box27702_10_gram96_left.bind (run row27702Orientation.signs 3 0x321021b0b031) = box27702_10_gram97_run0 :=
  box27702_10_gram97_run0_eq

private def box27702_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram97_run0 0 0 3 11 (-86015107927333) false).map Grid.toRows)
private def box27702_10_gram97_left : Option (Grid 12) := box27702_10_gram97_leftRows.map Grid.ofRows
private theorem box27702_10_gram97_left_eq : splitChild? row27702Orientation.signs box27702_10_gram97_run0 0 0 3 11 (-86015107927333) false = box27702_10_gram97_left := by decide +kernel

private def box27702_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram97_run0 0 0 3 11 (-86015107927333) true).map Grid.toRows)
private def box27702_10_gram97_right : Option (Grid 12) := box27702_10_gram97_rightRows.map Grid.ofRows
private theorem box27702_10_gram97_right_eq : splitChild? row27702Orientation.signs box27702_10_gram97_run0 0 0 3 11 (-86015107927333) true = box27702_10_gram97_right := by decide +kernel

private def box27702_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram97_left.bind (run row27702Orientation.signs 29 0xb42042a7a263a291a981a68132b021b09140a9b8a4b892b681b486b361b38493b263b26163b9a3b8618498b364b391b361b3b493849343b1b031))).map Grid.toRows)
private def box27702_10_gram98_run0 : Option (Grid 12) := box27702_10_gram98_run0Rows.map Grid.ofRows
private theorem box27702_10_gram98_run0_eq : (box27702_10_gram97_left.bind (run row27702Orientation.signs 29 0xb42042a7a263a291a981a68132b021b09140a9b8a4b892b681b486b361b38493b263b26163b9a3b8618498b364b391b361b3b493849343b1b031)) = box27702_10_gram98_run0 := by decide +kernel

private theorem box27702_10_gram98_run : box27702_10_gram97_left.bind (run row27702Orientation.signs 29 0xb42042a7a263a291a981a68132b021b09140a9b8a4b892b681b486b361b38493b263b26163b9a3b8618498b364b391b361b3b493849343b1b031) = box27702_10_gram98_run0 :=
  box27702_10_gram98_run0_eq

def box27702_10_gram98 : Tree 12 := .close 29 0xb42042a7a263a291a981a68132b021b09140a9b8a4b892b681b486b361b38493b263b26163b9a3b8618498b364b391b361b3b493849343b1b031
private theorem box27702_10_gram98_checked : box27702_10_gram98.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram97_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram98_run (by decide +kernel)

private def box27702_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram97_right.bind (run row27702Orientation.signs 6 0x61b363b9618498b364b391b3))).map Grid.toRows)
private def box27702_10_gram99_run0 : Option (Grid 12) := box27702_10_gram99_run0Rows.map Grid.ofRows
private theorem box27702_10_gram99_run0_eq : (box27702_10_gram97_right.bind (run row27702Orientation.signs 6 0x61b363b9618498b364b391b3)) = box27702_10_gram99_run0 := by decide +kernel

private theorem box27702_10_gram99_run : box27702_10_gram97_right.bind (run row27702Orientation.signs 6 0x61b363b9618498b364b391b3) = box27702_10_gram99_run0 :=
  box27702_10_gram99_run0_eq

private def box27702_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram99_run0 0 0 1 11 (113902132662790) false).map Grid.toRows)
private def box27702_10_gram99_left : Option (Grid 12) := box27702_10_gram99_leftRows.map Grid.ofRows
private theorem box27702_10_gram99_left_eq : splitChild? row27702Orientation.signs box27702_10_gram99_run0 0 0 1 11 (113902132662790) false = box27702_10_gram99_left := by decide +kernel

private def box27702_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram99_run0 0 0 1 11 (113902132662790) true).map Grid.toRows)
private def box27702_10_gram99_right : Option (Grid 12) := box27702_10_gram99_rightRows.map Grid.ofRows
private theorem box27702_10_gram99_right_eq : splitChild? row27702Orientation.signs box27702_10_gram99_run0 0 0 1 11 (113902132662790) true = box27702_10_gram99_right := by decide +kernel

private def box27702_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram99_left.bind (run row27702Orientation.signs 32 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b075909740321042a732b47394b26370627642a2b142b021b0b790321042a797a532b4b263a2b1b78121b075907190974032b4b263706297427642321042a792b632b4b263a2b142b021b0321042a7b263a2b121b03210b26321b091403210b2639053605321b03210a9b895b365b3b263ba535341504132b021b0b26354b150b1b261b03121b0))).map Grid.toRows)
private def box27702_10_gram100_run0 : Option (Grid 12) := box27702_10_gram100_run0Rows.map Grid.ofRows
private theorem box27702_10_gram100_run0_eq : (box27702_10_gram99_left.bind (run row27702Orientation.signs 32 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b075909740321042a732b47394b26370627642a2b142b021b0b790321042a797a532b4b263a2b1b78121b075907190974032b4b263706297427642321042a792b632b4b263a2b142b021b0321042a7b263a2b121b03210b26321b091403210b2639053605321b03210a9b895b365b3b263ba535341504132b021b0b26354b150b1b261b03121b0)) = box27702_10_gram100_run0 := by decide +kernel

private def box27702_10_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram100_run0.bind (run row27702Orientation.signs 32 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b075909740321042a732b47394b26370627642a2b142b021b0b790321042a797a532b4b263a2b1b78121b075907190974032b4b263706297427642321042a792b632b4b263a2b1))).map Grid.toRows)
private def box27702_10_gram100_run32 : Option (Grid 12) := box27702_10_gram100_run32Rows.map Grid.ofRows
private theorem box27702_10_gram100_run32_eq : (box27702_10_gram100_run0.bind (run row27702Orientation.signs 32 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b075909740321042a732b47394b26370627642a2b142b021b0b790321042a797a532b4b263a2b1b78121b075907190974032b4b263706297427642321042a792b632b4b263a2b1)) = box27702_10_gram100_run32 := by decide +kernel

private def box27702_10_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram100_run32.bind (run row27702Orientation.signs 32 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b0759097403210))).map Grid.toRows)
private def box27702_10_gram100_run64 : Option (Grid 12) := box27702_10_gram100_run64Rows.map Grid.ofRows
private theorem box27702_10_gram100_run64_eq : (box27702_10_gram100_run32.bind (run row27702Orientation.signs 32 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b0759097403210)) = box27702_10_gram100_run64 := by decide +kernel

private def box27702_10_gram100_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram100_run64.bind (run row27702Orientation.signs 3 0x52a742a792b6))).map Grid.toRows)
private def box27702_10_gram100_run96 : Option (Grid 12) := box27702_10_gram100_run96Rows.map Grid.ofRows
private theorem box27702_10_gram100_run96_eq : (box27702_10_gram100_run64.bind (run row27702Orientation.signs 3 0x52a742a792b6)) = box27702_10_gram100_run96 := by decide +kernel

private theorem box27702_10_gram100_run : box27702_10_gram99_left.bind (run row27702Orientation.signs 99 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b075909740321042a732b47394b26370627642a2b142b021b0b790321042a797a532b4b263a2b1b78121b075907190974032b4b263706297427642321042a792b632b4b263a2b142b021b0321042a7b263a2b121b03210b26321b091403210b2639053605321b03210a9b895b365b3b263ba535341504132b021b0b26354b150b1b261b03121b0) = box27702_10_gram100_run96 :=
  run_from_eq row27702Orientation.signs 32 67 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b075909740321042a732b47394b26370627642a2b142b021b0b790321042a797a532b4b263a2b1b78121b075907190974032b4b263706297427642321042a792b632b4b263a2b142b021b0321042a7b263a2b121b03210b26321b091403210b2639053605321b03210a9b895b365b3b263ba535341504132b021b0b26354b150b1b261b03121b0 box27702_10_gram100_run0_eq (run_from_eq row27702Orientation.signs 32 35 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b075909740321042a732b47394b26370627642a2b142b021b0b790321042a797a532b4b263a2b1b78121b075907190974032b4b263706297427642321042a792b632b4b263a2b1 box27702_10_gram100_run32_eq (run_from_eq row27702Orientation.signs 32 3 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b0759097403210 box27702_10_gram100_run64_eq (box27702_10_gram100_run96_eq)))

private def box27702_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram100_run96 0 0 3 11 (-79924089253382) false).map Grid.toRows)
private def box27702_10_gram100_left : Option (Grid 12) := box27702_10_gram100_leftRows.map Grid.ofRows
private theorem box27702_10_gram100_left_eq : splitChild? row27702Orientation.signs box27702_10_gram100_run96 0 0 3 11 (-79924089253382) false = box27702_10_gram100_left := by decide +kernel

private def box27702_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram100_run96 0 0 3 11 (-79924089253382) true).map Grid.toRows)
private def box27702_10_gram100_right : Option (Grid 12) := box27702_10_gram100_rightRows.map Grid.ofRows
private theorem box27702_10_gram100_right_eq : splitChild? row27702Orientation.signs box27702_10_gram100_run96 0 0 3 11 (-79924089253382) true = box27702_10_gram100_right := by decide +kernel

private def box27702_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram100_left.bind (run row27702Orientation.signs 32 0xa074a0547054a07370b240b2a4725472b742b04254b1a2b152b150b142b021b0b240b42075a9a9b8a4b8a3b852a742a7b7a597a5a295ba8573b4a27498b395b385b3b49384938563a472b742b04253b143b1a2b152b1b431b03142b021b075909740b240))).map Grid.toRows)
private def box27702_10_gram101_run0 : Option (Grid 12) := box27702_10_gram101_run0Rows.map Grid.ofRows
private theorem box27702_10_gram101_run0_eq : (box27702_10_gram100_left.bind (run row27702Orientation.signs 32 0xa074a0547054a07370b240b2a4725472b742b04254b1a2b152b150b142b021b0b240b42075a9a9b8a4b8a3b852a742a7b7a597a5a295ba8573b4a27498b395b385b3b49384938563a472b742b04253b143b1a2b152b1b431b03142b021b075909740b240)) = box27702_10_gram101_run0 := by decide +kernel

private def box27702_10_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram101_run0.bind (run row27702Orientation.signs 18 0xa074a0547054a07370b240b2a4725472b742b04254b1a2b152b150b142b021b0b240b420))).map Grid.toRows)
private def box27702_10_gram101_run32 : Option (Grid 12) := box27702_10_gram101_run32Rows.map Grid.ofRows
private theorem box27702_10_gram101_run32_eq : (box27702_10_gram101_run0.bind (run row27702Orientation.signs 18 0xa074a0547054a07370b240b2a4725472b742b04254b1a2b152b150b142b021b0b240b420)) = box27702_10_gram101_run32 := by decide +kernel

private theorem box27702_10_gram101_run : box27702_10_gram100_left.bind (run row27702Orientation.signs 50 0xa074a0547054a07370b240b2a4725472b742b04254b1a2b152b150b142b021b0b240b42075a9a9b8a4b8a3b852a742a7b7a597a5a295ba8573b4a27498b395b385b3b49384938563a472b742b04253b143b1a2b152b1b431b03142b021b075909740b240) = box27702_10_gram101_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0xa074a0547054a07370b240b2a4725472b742b04254b1a2b152b150b142b021b0b240b42075a9a9b8a4b8a3b852a742a7b7a597a5a295ba8573b4a27498b395b385b3b49384938563a472b742b04253b143b1a2b152b1b431b03142b021b075909740b240 box27702_10_gram101_run0_eq (box27702_10_gram101_run32_eq)

def box27702_10_gram101 : Tree 12 := .close 50 0xa074a0547054a07370b240b2a4725472b742b04254b1a2b152b150b142b021b0b240b42075a9a9b8a4b8a3b852a742a7b7a597a5a295ba8573b4a27498b395b385b3b49384938563a472b742b04253b143b1a2b152b1b431b03142b021b075909740b240
private theorem box27702_10_gram101_checked : box27702_10_gram101.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram100_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram101_run (by decide +kernel)

private def box27702_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram100_right.bind (run row27702Orientation.signs 21 0x804282a18091826121b0b240824042a7a2959265a27486b395b365b391b381b361b380b353b152b1b031))).map Grid.toRows)
private def box27702_10_gram102_run0 : Option (Grid 12) := box27702_10_gram102_run0Rows.map Grid.ofRows
private theorem box27702_10_gram102_run0_eq : (box27702_10_gram100_right.bind (run row27702Orientation.signs 21 0x804282a18091826121b0b240824042a7a2959265a27486b395b365b391b381b361b380b353b152b1b031)) = box27702_10_gram102_run0 := by decide +kernel

private theorem box27702_10_gram102_run : box27702_10_gram100_right.bind (run row27702Orientation.signs 21 0x804282a18091826121b0b240824042a7a2959265a27486b395b365b391b381b361b380b353b152b1b031) = box27702_10_gram102_run0 :=
  box27702_10_gram102_run0_eq

def box27702_10_gram102 : Tree 12 := .close 21 0x804282a18091826121b0b240824042a7a2959265a27486b395b365b391b381b361b380b353b152b1b031
private theorem box27702_10_gram102_checked : box27702_10_gram102.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram100_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram102_run (by decide +kernel)

def box27702_10_gram100 : Tree 12 := .split 99 0x52a742a792b6b7a5a274a4727062b042a2b142b021b07590974042a7a274b263765373b2a4727062b7427642a2b142b021b0321042a7b7a532b4b263a2b121b075909740321042a732b47394b26370627642a2b142b021b0b790321042a797a532b4b263a2b1b78121b075907190974032b4b263706297427642321042a792b632b4b263a2b142b021b0321042a7b263a2b121b03210b26321b091403210b2639053605321b03210a9b895b365b3b263ba535341504132b021b0b26354b150b1b261b03121b0 3 11 (-79924089253382) box27702_10_gram101 box27702_10_gram102
private theorem box27702_10_gram100_checked : box27702_10_gram100.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram99_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram100_run box27702_10_gram100_left_eq box27702_10_gram100_right_eq box27702_10_gram101_checked box27702_10_gram102_checked

private def box27702_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram99_right.bind (run row27702Orientation.signs 25 0xb42042a7b263a2b1b26132b021b0b263ba53b2615341a4b8a3b8a1b5618461b3b493849384b154b143b1ba81b041b431b031))).map Grid.toRows)
private def box27702_10_gram103_run0 : Option (Grid 12) := box27702_10_gram103_run0Rows.map Grid.ofRows
private theorem box27702_10_gram103_run0_eq : (box27702_10_gram99_right.bind (run row27702Orientation.signs 25 0xb42042a7b263a2b1b26132b021b0b263ba53b2615341a4b8a3b8a1b5618461b3b493849384b154b143b1ba81b041b431b031)) = box27702_10_gram103_run0 := by decide +kernel

private theorem box27702_10_gram103_run : box27702_10_gram99_right.bind (run row27702Orientation.signs 25 0xb42042a7b263a2b1b26132b021b0b263ba53b2615341a4b8a3b8a1b5618461b3b493849384b154b143b1ba81b041b431b031) = box27702_10_gram103_run0 :=
  box27702_10_gram103_run0_eq

def box27702_10_gram103 : Tree 12 := .close 25 0xb42042a7b263a2b1b26132b021b0b263ba53b2615341a4b8a3b8a1b5618461b3b493849384b154b143b1ba81b041b431b031
private theorem box27702_10_gram103_checked : box27702_10_gram103.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram99_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram103_run (by decide +kernel)

def box27702_10_gram99 : Tree 12 := .split 6 0x61b363b9618498b364b391b3 1 11 (113902132662790) box27702_10_gram100 box27702_10_gram103
private theorem box27702_10_gram99_checked : box27702_10_gram99.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram97_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram99_run box27702_10_gram99_left_eq box27702_10_gram99_right_eq box27702_10_gram100_checked box27702_10_gram103_checked

def box27702_10_gram97 : Tree 12 := .split 3 0x321021b0b031 3 11 (-86015107927333) box27702_10_gram98 box27702_10_gram99
private theorem box27702_10_gram97_checked : box27702_10_gram97.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram96_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram97_run box27702_10_gram97_left_eq box27702_10_gram97_right_eq box27702_10_gram98_checked box27702_10_gram99_checked

private def box27702_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram96_right.bind (run row27702Orientation.signs 32 0x106360a2a082a06282a1a091a981a681a281a0818261a23132b021b0b260821086b961b960b9a3b8a1b581b480b461b3849398439143904384b143b140b1ba81b041b431b031))).map Grid.toRows)
private def box27702_10_gram104_run0 : Option (Grid 12) := box27702_10_gram104_run0Rows.map Grid.ofRows
private theorem box27702_10_gram104_run0_eq : (box27702_10_gram96_right.bind (run row27702Orientation.signs 32 0x106360a2a082a06282a1a091a981a681a281a0818261a23132b021b0b260821086b961b960b9a3b8a1b581b480b461b3849398439143904384b143b140b1ba81b041b431b031)) = box27702_10_gram104_run0 := by decide +kernel

private def box27702_10_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram104_run0.bind (run row27702Orientation.signs 3 0x106360a2a082))).map Grid.toRows)
private def box27702_10_gram104_run32 : Option (Grid 12) := box27702_10_gram104_run32Rows.map Grid.ofRows
private theorem box27702_10_gram104_run32_eq : (box27702_10_gram104_run0.bind (run row27702Orientation.signs 3 0x106360a2a082)) = box27702_10_gram104_run32 := by decide +kernel

private theorem box27702_10_gram104_run : box27702_10_gram96_right.bind (run row27702Orientation.signs 35 0x106360a2a082a06282a1a091a981a681a281a0818261a23132b021b0b260821086b961b960b9a3b8a1b581b480b461b3849398439143904384b143b140b1ba81b041b431b031) = box27702_10_gram104_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0x106360a2a082a06282a1a091a981a681a281a0818261a23132b021b0b260821086b961b960b9a3b8a1b581b480b461b3849398439143904384b143b140b1ba81b041b431b031 box27702_10_gram104_run0_eq (box27702_10_gram104_run32_eq)

def box27702_10_gram104 : Tree 12 := .close 35 0x106360a2a082a06282a1a091a981a681a281a0818261a23132b021b0b260821086b961b960b9a3b8a1b581b480b461b3849398439143904384b143b140b1ba81b041b431b031
private theorem box27702_10_gram104_checked : box27702_10_gram104.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram96_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram104_run (by decide +kernel)

def box27702_10_gram96 : Tree 12 := .split 12 0x54903210a6b565b3403163b9a4b8a3b8849343b150b1b031 1 11 (121348343055707) box27702_10_gram97 box27702_10_gram104
private theorem box27702_10_gram96_checked : box27702_10_gram96.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram95_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram96_run box27702_10_gram96_left_eq box27702_10_gram96_right_eq box27702_10_gram97_checked box27702_10_gram104_checked

private def box27702_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram95_right.bind (run row27702Orientation.signs 15 0x61b8b38686b9618498b3b38686b998b3b38686b963b8a6b598b365b364b3))).map Grid.toRows)
private def box27702_10_gram105_run0 : Option (Grid 12) := box27702_10_gram105_run0Rows.map Grid.ofRows
private theorem box27702_10_gram105_run0_eq : (box27702_10_gram95_right.bind (run row27702Orientation.signs 15 0x61b8b38686b9618498b3b38686b998b3b38686b963b8a6b598b365b364b3)) = box27702_10_gram105_run0 := by decide +kernel

private theorem box27702_10_gram105_run : box27702_10_gram95_right.bind (run row27702Orientation.signs 15 0x61b8b38686b9618498b3b38686b998b3b38686b963b8a6b598b365b364b3) = box27702_10_gram105_run0 :=
  box27702_10_gram105_run0_eq

private def box27702_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram105_run0 0 0 1 11 (121348343055707) false).map Grid.toRows)
private def box27702_10_gram105_left : Option (Grid 12) := box27702_10_gram105_leftRows.map Grid.ofRows
private theorem box27702_10_gram105_left_eq : splitChild? row27702Orientation.signs box27702_10_gram105_run0 0 0 1 11 (121348343055707) false = box27702_10_gram105_left := by decide +kernel

private def box27702_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram105_run0 0 0 1 11 (121348343055707) true).map Grid.toRows)
private def box27702_10_gram105_right : Option (Grid 12) := box27702_10_gram105_rightRows.map Grid.ofRows
private theorem box27702_10_gram105_right_eq : splitChild? row27702Orientation.signs box27702_10_gram105_run0 0 0 1 11 (121348343055707) true = box27702_10_gram105_right := by decide +kernel

private def box27702_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram105_left.bind (run row27702Orientation.signs 32 0xa9709740a9b8a0959083ba53a0827082804250b182a18091914021303210a9b842a7a38632b480b387a2a472b04282a1ba81a2818261a621b2402130321042a732b4b2638163a28182612130321042a732b4b263a472a681a481a2818261326121b0b240321061b842a78163a481a281a2618261403142b021b061b88493b263816343b1321091b361b321b0823061b565b353b1a681b031))).map Grid.toRows)
private def box27702_10_gram106_run0 : Option (Grid 12) := box27702_10_gram106_run0Rows.map Grid.ofRows
private theorem box27702_10_gram106_run0_eq : (box27702_10_gram105_left.bind (run row27702Orientation.signs 32 0xa9709740a9b8a0959083ba53a0827082804250b182a18091914021303210a9b842a7a38632b480b387a2a472b04282a1ba81a2818261a621b2402130321042a732b4b2638163a28182612130321042a732b4b263a472a681a481a2818261326121b0b240321061b842a78163a481a281a2618261403142b021b061b88493b263816343b1321091b361b321b0823061b565b353b1a681b031)) = box27702_10_gram106_run0 := by decide +kernel

private def box27702_10_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram106_run0.bind (run row27702Orientation.signs 32 0xa9709740a9b8a0959083ba53a0827082804250b182a18091914021303210a9b842a7a38632b480b387a2a472b04282a1ba81a2818261a621b2402130321042a732b4b2638163a28182612130321042a732b4b263a472a681))).map Grid.toRows)
private def box27702_10_gram106_run32 : Option (Grid 12) := box27702_10_gram106_run32Rows.map Grid.ofRows
private theorem box27702_10_gram106_run32_eq : (box27702_10_gram106_run0.bind (run row27702Orientation.signs 32 0xa9709740a9b8a0959083ba53a0827082804250b182a18091914021303210a9b842a7a38632b480b387a2a472b04282a1ba81a2818261a621b2402130321042a732b4b2638163a28182612130321042a732b4b263a472a681)) = box27702_10_gram106_run32 := by decide +kernel

private def box27702_10_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram106_run32.bind (run row27702Orientation.signs 12 0xa9709740a9b8a0959083ba53a0827082804250b182a18091))).map Grid.toRows)
private def box27702_10_gram106_run64 : Option (Grid 12) := box27702_10_gram106_run64Rows.map Grid.ofRows
private theorem box27702_10_gram106_run64_eq : (box27702_10_gram106_run32.bind (run row27702Orientation.signs 12 0xa9709740a9b8a0959083ba53a0827082804250b182a18091)) = box27702_10_gram106_run64 := by decide +kernel

private theorem box27702_10_gram106_run : box27702_10_gram105_left.bind (run row27702Orientation.signs 76 0xa9709740a9b8a0959083ba53a0827082804250b182a18091914021303210a9b842a7a38632b480b387a2a472b04282a1ba81a2818261a621b2402130321042a732b4b2638163a28182612130321042a732b4b263a472a681a481a2818261326121b0b240321061b842a78163a481a281a2618261403142b021b061b88493b263816343b1321091b361b321b0823061b565b353b1a681b031) = box27702_10_gram106_run64 :=
  run_from_eq row27702Orientation.signs 32 44 0xa9709740a9b8a0959083ba53a0827082804250b182a18091914021303210a9b842a7a38632b480b387a2a472b04282a1ba81a2818261a621b2402130321042a732b4b2638163a28182612130321042a732b4b263a472a681a481a2818261326121b0b240321061b842a78163a481a281a2618261403142b021b061b88493b263816343b1321091b361b321b0823061b565b353b1a681b031 box27702_10_gram106_run0_eq (run_from_eq row27702Orientation.signs 32 12 0xa9709740a9b8a0959083ba53a0827082804250b182a18091914021303210a9b842a7a38632b480b387a2a472b04282a1ba81a2818261a621b2402130321042a732b4b2638163a28182612130321042a732b4b263a472a681 box27702_10_gram106_run32_eq (box27702_10_gram106_run64_eq))

def box27702_10_gram106 : Tree 12 := .close 76 0xa9709740a9b8a0959083ba53a0827082804250b182a18091914021303210a9b842a7a38632b480b387a2a472b04282a1ba81a2818261a621b2402130321042a732b4b2638163a28182612130321042a732b4b263a472a681a481a2818261326121b0b240321061b842a78163a481a281a2618261403142b021b061b88493b263816343b1321091b361b321b0823061b565b353b1a681b031
private theorem box27702_10_gram106_checked : box27702_10_gram106.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram106_run (by decide +kernel)

private def box27702_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram105_right.bind (run row27702Orientation.signs 24 0xb42042a7b481a281b261a261826121b08230a4b861b8a1b581b48094618464b3849384b143b1ba81a681b041b431b031))).map Grid.toRows)
private def box27702_10_gram107_run0 : Option (Grid 12) := box27702_10_gram107_run0Rows.map Grid.ofRows
private theorem box27702_10_gram107_run0_eq : (box27702_10_gram105_right.bind (run row27702Orientation.signs 24 0xb42042a7b481a281b261a261826121b08230a4b861b8a1b581b48094618464b3849384b143b1ba81a681b041b431b031)) = box27702_10_gram107_run0 := by decide +kernel

private theorem box27702_10_gram107_run : box27702_10_gram105_right.bind (run row27702Orientation.signs 24 0xb42042a7b481a281b261a261826121b08230a4b861b8a1b581b48094618464b3849384b143b1ba81a681b041b431b031) = box27702_10_gram107_run0 :=
  box27702_10_gram107_run0_eq

def box27702_10_gram107 : Tree 12 := .close 24 0xb42042a7b481a281b261a261826121b08230a4b861b8a1b581b48094618464b3849384b143b1ba81a681b041b431b031
private theorem box27702_10_gram107_checked : box27702_10_gram107.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram107_run (by decide +kernel)

def box27702_10_gram105 : Tree 12 := .split 15 0x61b8b38686b9618498b3b38686b998b3b38686b963b8a6b598b365b364b3 1 11 (121348343055707) box27702_10_gram106 box27702_10_gram107
private theorem box27702_10_gram105_checked : box27702_10_gram105.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram95_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram105_run box27702_10_gram105_left_eq box27702_10_gram105_right_eq box27702_10_gram106_checked box27702_10_gram107_checked

def box27702_10_gram95 : Tree 12 := .split 0 0x0 3 11 (-73833070579430) box27702_10_gram96 box27702_10_gram105
private theorem box27702_10_gram95_checked : box27702_10_gram95.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram94_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram95_run box27702_10_gram95_left_eq box27702_10_gram95_right_eq box27702_10_gram96_checked box27702_10_gram105_checked

private def box27702_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram94_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_10_gram108_run0 : Option (Grid 12) := box27702_10_gram108_run0Rows.map Grid.ofRows
private theorem box27702_10_gram108_run0_eq : (box27702_10_gram94_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_10_gram108_run0 := by decide +kernel

private theorem box27702_10_gram108_run : box27702_10_gram94_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_10_gram108_run0 :=
  box27702_10_gram108_run0_eq

def box27702_10_gram108 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_10_gram108_checked : box27702_10_gram108.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram94_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram108_run (by decide +kernel)

def box27702_10_gram94 : Tree 12 := .split 1 0xb386 1 11 (136240763841542) box27702_10_gram95 box27702_10_gram108
private theorem box27702_10_gram94_checked : box27702_10_gram94.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram92_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram94_run box27702_10_gram94_left_eq box27702_10_gram94_right_eq box27702_10_gram95_checked box27702_10_gram108_checked

def box27702_10_gram92 : Tree 12 := .split 8 0xa1b5b184849398b184b143b1ba81b041 3 11 (-98197145275236) box27702_10_gram93 box27702_10_gram94
theorem box27702_10_gram92_checked : box27702_10_gram92.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram92_run box27702_10_gram92_left_eq box27702_10_gram92_right_eq box27702_10_gram93_checked box27702_10_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
