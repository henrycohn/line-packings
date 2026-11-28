module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds

/-! # Gram checks for row 27702 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041))).map Grid.toRows)
private def box27702_8_gram86_run0 : Option (Grid 12) := box27702_8_gram86_run0Rows.map Grid.ofRows
private theorem box27702_8_gram86_run0_eq : (box27702_8_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041)) = box27702_8_gram86_run0 := by decide +kernel

private theorem box27702_8_gram86_run : box27702_8_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041) = box27702_8_gram86_run0 :=
  box27702_8_gram86_run0_eq

private def box27702_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram86_run0 0 0 3 11 (-99735798691028) false).map Grid.toRows)
private def box27702_8_gram86_left : Option (Grid 12) := box27702_8_gram86_leftRows.map Grid.ofRows
private theorem box27702_8_gram86_left_eq : splitChild? row27702Orientation.signs box27702_8_gram86_run0 0 0 3 11 (-99735798691028) false = box27702_8_gram86_left := by decide +kernel

private def box27702_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram86_run0 0 0 3 11 (-99735798691028) true).map Grid.toRows)
private def box27702_8_gram86_right : Option (Grid 12) := box27702_8_gram86_rightRows.map Grid.ofRows
private theorem box27702_8_gram86_right_eq : splitChild? row27702Orientation.signs box27702_8_gram86_run0 0 0 3 11 (-99735798691028) true = box27702_8_gram86_right := by decide +kernel

private def box27702_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram86_left.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_8_gram87_run0 : Option (Grid 12) := box27702_8_gram87_run0Rows.map Grid.ofRows
private theorem box27702_8_gram87_run0_eq : (box27702_8_gram86_left.bind (run row27702Orientation.signs 1 0xb031)) = box27702_8_gram87_run0 := by decide +kernel

private theorem box27702_8_gram87_run : box27702_8_gram86_left.bind (run row27702Orientation.signs 1 0xb031) = box27702_8_gram87_run0 :=
  box27702_8_gram87_run0_eq

def box27702_8_gram87 : Tree 12 := .close 1 0xb031
private theorem box27702_8_gram87_checked : box27702_8_gram87.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram86_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram87_run (by decide +kernel)

private theorem box27702_8_gram88_run : box27702_8_gram86_right.bind (run row27702Orientation.signs 0 0x0) = box27702_8_gram86_right :=
  run_from_zero row27702Orientation.signs 0 box27702_8_gram86_right

private def box27702_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram86_right 0 0 1 11 (139126772676974) false).map Grid.toRows)
private def box27702_8_gram88_left : Option (Grid 12) := box27702_8_gram88_leftRows.map Grid.ofRows
private theorem box27702_8_gram88_left_eq : splitChild? row27702Orientation.signs box27702_8_gram86_right 0 0 1 11 (139126772676974) false = box27702_8_gram88_left := by decide +kernel

private def box27702_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram86_right 0 0 1 11 (139126772676974) true).map Grid.toRows)
private def box27702_8_gram88_right : Option (Grid 12) := box27702_8_gram88_rightRows.map Grid.ofRows
private theorem box27702_8_gram88_right_eq : splitChild? row27702Orientation.signs box27702_8_gram86_right 0 0 1 11 (139126772676974) true = box27702_8_gram88_right := by decide +kernel

private theorem box27702_8_gram89_run : box27702_8_gram88_left.bind (run row27702Orientation.signs 0 0x0) = box27702_8_gram88_left :=
  run_from_zero row27702Orientation.signs 0 box27702_8_gram88_left

private def box27702_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram88_left 0 0 3 11 (-73749858928787) false).map Grid.toRows)
private def box27702_8_gram89_left : Option (Grid 12) := box27702_8_gram89_leftRows.map Grid.ofRows
private theorem box27702_8_gram89_left_eq : splitChild? row27702Orientation.signs box27702_8_gram88_left 0 0 3 11 (-73749858928787) false = box27702_8_gram89_left := by decide +kernel

private def box27702_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram88_left 0 0 3 11 (-73749858928787) true).map Grid.toRows)
private def box27702_8_gram89_right : Option (Grid 12) := box27702_8_gram89_rightRows.map Grid.ofRows
private theorem box27702_8_gram89_right_eq : splitChild? row27702Orientation.signs box27702_8_gram88_left 0 0 3 11 (-73749858928787) true = box27702_8_gram89_right := by decide +kernel

private def box27702_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram89_left.bind (run row27702Orientation.signs 7 0x4031549063b9a3b843b150b1b031))).map Grid.toRows)
private def box27702_8_gram90_run0 : Option (Grid 12) := box27702_8_gram90_run0Rows.map Grid.ofRows
private theorem box27702_8_gram90_run0_eq : (box27702_8_gram89_left.bind (run row27702Orientation.signs 7 0x4031549063b9a3b843b150b1b031)) = box27702_8_gram90_run0 := by decide +kernel

private theorem box27702_8_gram90_run : box27702_8_gram89_left.bind (run row27702Orientation.signs 7 0x4031549063b9a3b843b150b1b031) = box27702_8_gram90_run0 :=
  box27702_8_gram90_run0_eq

private def box27702_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram90_run0 0 0 1 11 (122631167646723) false).map Grid.toRows)
private def box27702_8_gram90_left : Option (Grid 12) := box27702_8_gram90_leftRows.map Grid.ofRows
private theorem box27702_8_gram90_left_eq : splitChild? row27702Orientation.signs box27702_8_gram90_run0 0 0 1 11 (122631167646723) false = box27702_8_gram90_left := by decide +kernel

private def box27702_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram90_run0 0 0 1 11 (122631167646723) true).map Grid.toRows)
private def box27702_8_gram90_right : Option (Grid 12) := box27702_8_gram90_rightRows.map Grid.ofRows
private theorem box27702_8_gram90_right_eq : splitChild? row27702Orientation.signs box27702_8_gram90_run0 0 0 1 11 (122631167646723) true = box27702_8_gram90_right := by decide +kernel

private def box27702_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram90_left.bind (run row27702Orientation.signs 3 0x321021b0b031))).map Grid.toRows)
private def box27702_8_gram91_run0 : Option (Grid 12) := box27702_8_gram91_run0Rows.map Grid.ofRows
private theorem box27702_8_gram91_run0_eq : (box27702_8_gram90_left.bind (run row27702Orientation.signs 3 0x321021b0b031)) = box27702_8_gram91_run0 := by decide +kernel

private theorem box27702_8_gram91_run : box27702_8_gram90_left.bind (run row27702Orientation.signs 3 0x321021b0b031) = box27702_8_gram91_run0 :=
  box27702_8_gram91_run0_eq

private def box27702_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram91_run0 0 0 3 11 (-86742828809908) false).map Grid.toRows)
private def box27702_8_gram91_left : Option (Grid 12) := box27702_8_gram91_leftRows.map Grid.ofRows
private theorem box27702_8_gram91_left_eq : splitChild? row27702Orientation.signs box27702_8_gram91_run0 0 0 3 11 (-86742828809908) false = box27702_8_gram91_left := by decide +kernel

private def box27702_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram91_run0 0 0 3 11 (-86742828809908) true).map Grid.toRows)
private def box27702_8_gram91_right : Option (Grid 12) := box27702_8_gram91_rightRows.map Grid.ofRows
private theorem box27702_8_gram91_right_eq : splitChild? row27702Orientation.signs box27702_8_gram91_run0 0 0 3 11 (-86742828809908) true = box27702_8_gram91_right := by decide +kernel

private def box27702_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram91_left.bind (run row27702Orientation.signs 30 0xb42042a7b263a291a98132b021b0a4b892b681b48493b263ba53b261534121b0914063b9a9b8a3b8618498b364b391b361b3b493849354b143b1b031))).map Grid.toRows)
private def box27702_8_gram92_run0 : Option (Grid 12) := box27702_8_gram92_run0Rows.map Grid.ofRows
private theorem box27702_8_gram92_run0_eq : (box27702_8_gram91_left.bind (run row27702Orientation.signs 30 0xb42042a7b263a291a98132b021b0a4b892b681b48493b263ba53b261534121b0914063b9a9b8a3b8618498b364b391b361b3b493849354b143b1b031)) = box27702_8_gram92_run0 := by decide +kernel

private theorem box27702_8_gram92_run : box27702_8_gram91_left.bind (run row27702Orientation.signs 30 0xb42042a7b263a291a98132b021b0a4b892b681b48493b263ba53b261534121b0914063b9a9b8a3b8618498b364b391b361b3b493849354b143b1b031) = box27702_8_gram92_run0 :=
  box27702_8_gram92_run0_eq

def box27702_8_gram92 : Tree 12 := .close 30 0xb42042a7b263a291a98132b021b0a4b892b681b48493b263ba53b261534121b0914063b9a9b8a3b8618498b364b391b361b3b493849354b143b1b031
private theorem box27702_8_gram92_checked : box27702_8_gram92.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram91_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram92_run (by decide +kernel)

private def box27702_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram91_right.bind (run row27702Orientation.signs 6 0xa4b861b3849363b998b364b3))).map Grid.toRows)
private def box27702_8_gram93_run0 : Option (Grid 12) := box27702_8_gram93_run0Rows.map Grid.ofRows
private theorem box27702_8_gram93_run0_eq : (box27702_8_gram91_right.bind (run row27702Orientation.signs 6 0xa4b861b3849363b998b364b3)) = box27702_8_gram93_run0 := by decide +kernel

private theorem box27702_8_gram93_run : box27702_8_gram91_right.bind (run row27702Orientation.signs 6 0xa4b861b3849363b998b364b3) = box27702_8_gram93_run0 :=
  box27702_8_gram93_run0_eq

private def box27702_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram93_run0 0 0 1 11 (114383365131598) false).map Grid.toRows)
private def box27702_8_gram93_left : Option (Grid 12) := box27702_8_gram93_leftRows.map Grid.ofRows
private theorem box27702_8_gram93_left_eq : splitChild? row27702Orientation.signs box27702_8_gram93_run0 0 0 1 11 (114383365131598) false = box27702_8_gram93_left := by decide +kernel

private def box27702_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram93_run0 0 0 1 11 (114383365131598) true).map Grid.toRows)
private def box27702_8_gram93_right : Option (Grid 12) := box27702_8_gram93_rightRows.map Grid.ofRows
private theorem box27702_8_gram93_right_eq : splitChild? row27702Orientation.signs box27702_8_gram93_run0 0 0 1 11 (114383365131598) true = box27702_8_gram93_right := by decide +kernel

private def box27702_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram93_left.bind (run row27702Orientation.signs 32 0xb42042a7a29792b697a5a295a974a472a2b152b142b021b075909740b24052a742a792b697a5a974b26370b2a472b042a2b121b07590b7409740b72042a7b7a597a532b4b26370627642b042a2b121b075909740321042a732b4b263706297427642a2b121b0321042a792b632b4b263a2b142b021b032b4b263321042a7a2b142b021b0b263321090536053645121b0a9b861b595b365b3b263ba535341321054b150b1b03121b0))).map Grid.toRows)
private def box27702_8_gram94_run0 : Option (Grid 12) := box27702_8_gram94_run0Rows.map Grid.ofRows
private theorem box27702_8_gram94_run0_eq : (box27702_8_gram93_left.bind (run row27702Orientation.signs 32 0xb42042a7a29792b697a5a295a974a472a2b152b142b021b075909740b24052a742a792b697a5a974b26370b2a472b042a2b121b07590b7409740b72042a7b7a597a532b4b26370627642b042a2b121b075909740321042a732b4b263706297427642a2b121b0321042a792b632b4b263a2b142b021b032b4b263321042a7a2b142b021b0b263321090536053645121b0a9b861b595b365b3b263ba535341321054b150b1b03121b0)) = box27702_8_gram94_run0 := by decide +kernel

private def box27702_8_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram94_run0.bind (run row27702Orientation.signs 32 0xb42042a7a29792b697a5a295a974a472a2b152b142b021b075909740b24052a742a792b697a5a974b26370b2a472b042a2b121b07590b7409740b72042a7b7a597a532b4b26370627642b042a2b121b075909740321042a732b4b263706297427642a2b121b03210))).map Grid.toRows)
private def box27702_8_gram94_run32 : Option (Grid 12) := box27702_8_gram94_run32Rows.map Grid.ofRows
private theorem box27702_8_gram94_run32_eq : (box27702_8_gram94_run0.bind (run row27702Orientation.signs 32 0xb42042a7a29792b697a5a295a974a472a2b152b142b021b075909740b24052a742a792b697a5a974b26370b2a472b042a2b121b07590b7409740b72042a7b7a597a532b4b26370627642b042a2b121b075909740321042a732b4b263706297427642a2b121b03210)) = box27702_8_gram94_run32 := by decide +kernel

private def box27702_8_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram94_run32.bind (run row27702Orientation.signs 20 0xb42042a7a29792b697a5a295a974a472a2b152b142b021b075909740b24052a742a792b697a5a974))).map Grid.toRows)
private def box27702_8_gram94_run64 : Option (Grid 12) := box27702_8_gram94_run64Rows.map Grid.ofRows
private theorem box27702_8_gram94_run64_eq : (box27702_8_gram94_run32.bind (run row27702Orientation.signs 20 0xb42042a7a29792b697a5a295a974a472a2b152b142b021b075909740b24052a742a792b697a5a974)) = box27702_8_gram94_run64 := by decide +kernel

private theorem box27702_8_gram94_run : box27702_8_gram93_left.bind (run row27702Orientation.signs 84 0xb42042a7a29792b697a5a295a974a472a2b152b142b021b075909740b24052a742a792b697a5a974b26370b2a472b042a2b121b07590b7409740b72042a7b7a597a532b4b26370627642b042a2b121b075909740321042a732b4b263706297427642a2b121b0321042a792b632b4b263a2b142b021b032b4b263321042a7a2b142b021b0b263321090536053645121b0a9b861b595b365b3b263ba535341321054b150b1b03121b0) = box27702_8_gram94_run64 :=
  run_from_eq row27702Orientation.signs 32 52 0xb42042a7a29792b697a5a295a974a472a2b152b142b021b075909740b24052a742a792b697a5a974b26370b2a472b042a2b121b07590b7409740b72042a7b7a597a532b4b26370627642b042a2b121b075909740321042a732b4b263706297427642a2b121b0321042a792b632b4b263a2b142b021b032b4b263321042a7a2b142b021b0b263321090536053645121b0a9b861b595b365b3b263ba535341321054b150b1b03121b0 box27702_8_gram94_run0_eq (run_from_eq row27702Orientation.signs 32 20 0xb42042a7a29792b697a5a295a974a472a2b152b142b021b075909740b24052a742a792b697a5a974b26370b2a472b042a2b121b07590b7409740b72042a7b7a597a532b4b26370627642b042a2b121b075909740321042a732b4b263706297427642a2b121b03210 box27702_8_gram94_run32_eq (box27702_8_gram94_run64_eq))

def box27702_8_gram94 : Tree 12 := .close 84 0xb42042a7a29792b697a5a295a974a472a2b152b142b021b075909740b24052a742a792b697a5a974b26370b2a472b042a2b121b07590b7409740b72042a7b7a597a532b4b26370627642b042a2b121b075909740321042a732b4b263706297427642a2b121b0321042a792b632b4b263a2b142b021b032b4b263321042a7a2b142b021b0b263321090536053645121b0a9b861b595b365b3b263ba535341321054b150b1b03121b0
private theorem box27702_8_gram94_checked : box27702_8_gram94.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram93_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram94_run (by decide +kernel)

private def box27702_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram93_right.bind (run row27702Orientation.signs 27 0xb42042a7b263a2b1b26132b021b0b263ba53b26153415410a4b8a3b8a1b5618464b361b3b493849384b154b143b150b1ba81b041b031))).map Grid.toRows)
private def box27702_8_gram95_run0 : Option (Grid 12) := box27702_8_gram95_run0Rows.map Grid.ofRows
private theorem box27702_8_gram95_run0_eq : (box27702_8_gram93_right.bind (run row27702Orientation.signs 27 0xb42042a7b263a2b1b26132b021b0b263ba53b26153415410a4b8a3b8a1b5618464b361b3b493849384b154b143b150b1ba81b041b031)) = box27702_8_gram95_run0 := by decide +kernel

private theorem box27702_8_gram95_run : box27702_8_gram93_right.bind (run row27702Orientation.signs 27 0xb42042a7b263a2b1b26132b021b0b263ba53b26153415410a4b8a3b8a1b5618464b361b3b493849384b154b143b150b1ba81b041b031) = box27702_8_gram95_run0 :=
  box27702_8_gram95_run0_eq

def box27702_8_gram95 : Tree 12 := .close 27 0xb42042a7b263a2b1b26132b021b0b263ba53b26153415410a4b8a3b8a1b5618464b361b3b493849384b154b143b150b1ba81b041b031
private theorem box27702_8_gram95_checked : box27702_8_gram95.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram93_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram95_run (by decide +kernel)

def box27702_8_gram93 : Tree 12 := .split 6 0xa4b861b3849363b998b364b3 1 11 (114383365131598) box27702_8_gram94 box27702_8_gram95
private theorem box27702_8_gram93_checked : box27702_8_gram93.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram91_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram93_run box27702_8_gram93_left_eq box27702_8_gram93_right_eq box27702_8_gram94_checked box27702_8_gram95_checked

def box27702_8_gram91 : Tree 12 := .split 3 0x321021b0b031 3 11 (-86742828809908) box27702_8_gram92 box27702_8_gram93
private theorem box27702_8_gram91_checked : box27702_8_gram91.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram90_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram91_run box27702_8_gram91_left_eq box27702_8_gram91_right_eq box27702_8_gram92_checked box27702_8_gram93_checked

private def box27702_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram90_right.bind (run row27702Orientation.signs 22 0x42a7a291a98142b021b0b26060b9a9b8a4b8a1b581b4849398439143904384b143b140b1ba81b041b431b031))).map Grid.toRows)
private def box27702_8_gram96_run0 : Option (Grid 12) := box27702_8_gram96_run0Rows.map Grid.ofRows
private theorem box27702_8_gram96_run0_eq : (box27702_8_gram90_right.bind (run row27702Orientation.signs 22 0x42a7a291a98142b021b0b26060b9a9b8a4b8a1b581b4849398439143904384b143b140b1ba81b041b431b031)) = box27702_8_gram96_run0 := by decide +kernel

private theorem box27702_8_gram96_run : box27702_8_gram90_right.bind (run row27702Orientation.signs 22 0x42a7a291a98142b021b0b26060b9a9b8a4b8a1b581b4849398439143904384b143b140b1ba81b041b431b031) = box27702_8_gram96_run0 :=
  box27702_8_gram96_run0_eq

def box27702_8_gram96 : Tree 12 := .close 22 0x42a7a291a98142b021b0b26060b9a9b8a4b8a1b581b4849398439143904384b143b140b1ba81b041b431b031
private theorem box27702_8_gram96_checked : box27702_8_gram96.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram90_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram96_run (by decide +kernel)

def box27702_8_gram90 : Tree 12 := .split 7 0x4031549063b9a3b843b150b1b031 1 11 (122631167646723) box27702_8_gram91 box27702_8_gram96
private theorem box27702_8_gram90_checked : box27702_8_gram90.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram89_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram90_run box27702_8_gram90_left_eq box27702_8_gram90_right_eq box27702_8_gram91_checked box27702_8_gram96_checked

private def box27702_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram89_right.bind (run row27702Orientation.signs 8 0xb38686b998b3b38663b8a6b586b365b3))).map Grid.toRows)
private def box27702_8_gram97_run0 : Option (Grid 12) := box27702_8_gram97_run0Rows.map Grid.ofRows
private theorem box27702_8_gram97_run0_eq : (box27702_8_gram89_right.bind (run row27702Orientation.signs 8 0xb38686b998b3b38663b8a6b586b365b3)) = box27702_8_gram97_run0 := by decide +kernel

private theorem box27702_8_gram97_run : box27702_8_gram89_right.bind (run row27702Orientation.signs 8 0xb38686b998b3b38663b8a6b586b365b3) = box27702_8_gram97_run0 :=
  box27702_8_gram97_run0_eq

private def box27702_8_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram97_run0 0 0 1 11 (122631167646723) false).map Grid.toRows)
private def box27702_8_gram97_left : Option (Grid 12) := box27702_8_gram97_leftRows.map Grid.ofRows
private theorem box27702_8_gram97_left_eq : splitChild? row27702Orientation.signs box27702_8_gram97_run0 0 0 1 11 (122631167646723) false = box27702_8_gram97_left := by decide +kernel

private def box27702_8_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram97_run0 0 0 1 11 (122631167646723) true).map Grid.toRows)
private def box27702_8_gram97_right : Option (Grid 12) := box27702_8_gram97_rightRows.map Grid.ofRows
private theorem box27702_8_gram97_right_eq : splitChild? row27702Orientation.signs box27702_8_gram97_run0 0 0 1 11 (122631167646723) true = box27702_8_gram97_right := by decide +kernel

private def box27702_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram97_left.bind (run row27702Orientation.signs 6 0x21b0b2639140321021b0b031))).map Grid.toRows)
private def box27702_8_gram98_run0 : Option (Grid 12) := box27702_8_gram98_run0Rows.map Grid.ofRows
private theorem box27702_8_gram98_run0_eq : (box27702_8_gram97_left.bind (run row27702Orientation.signs 6 0x21b0b2639140321021b0b031)) = box27702_8_gram98_run0 := by decide +kernel

private theorem box27702_8_gram98_run : box27702_8_gram97_left.bind (run row27702Orientation.signs 6 0x21b0b2639140321021b0b031) = box27702_8_gram98_run0 :=
  box27702_8_gram98_run0_eq

private def box27702_8_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram98_run0 0 0 3 11 (-65416615853716) false).map Grid.toRows)
private def box27702_8_gram98_left : Option (Grid 12) := box27702_8_gram98_leftRows.map Grid.ofRows
private theorem box27702_8_gram98_left_eq : splitChild? row27702Orientation.signs box27702_8_gram98_run0 0 0 3 11 (-65416615853716) false = box27702_8_gram98_left := by decide +kernel

private def box27702_8_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram98_run0 0 0 3 11 (-65416615853716) true).map Grid.toRows)
private def box27702_8_gram98_right : Option (Grid 12) := box27702_8_gram98_rightRows.map Grid.ofRows
private theorem box27702_8_gram98_right_eq : splitChild? row27702Orientation.signs box27702_8_gram98_run0 0 0 3 11 (-65416615853716) true = box27702_8_gram98_right := by decide +kernel

private def box27702_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram98_left.bind (run row27702Orientation.signs 32 0x4290924042a792b640b2a472a281826121b0b240824042a7a472a481a281826121b061b842a781b361b381939083b263a2b18091403142b021b086b963b9a4b861b5ba8598b385b365b382b391b380b384938563b26353b143b1b0313210))).map Grid.toRows)
private def box27702_8_gram99_run0 : Option (Grid 12) := box27702_8_gram99_run0Rows.map Grid.ofRows
private theorem box27702_8_gram99_run0_eq : (box27702_8_gram98_left.bind (run row27702Orientation.signs 32 0x4290924042a792b640b2a472a281826121b0b240824042a7a472a481a281826121b061b842a781b361b381939083b263a2b18091403142b021b086b963b9a4b861b5ba8598b385b365b382b391b380b384938563b26353b143b1b0313210)) = box27702_8_gram99_run0 := by decide +kernel

private def box27702_8_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram99_run0.bind (run row27702Orientation.signs 15 0x4290924042a792b640b2a472a281826121b0b240824042a7a472a481a281))).map Grid.toRows)
private def box27702_8_gram99_run32 : Option (Grid 12) := box27702_8_gram99_run32Rows.map Grid.ofRows
private theorem box27702_8_gram99_run32_eq : (box27702_8_gram99_run0.bind (run row27702Orientation.signs 15 0x4290924042a792b640b2a472a281826121b0b240824042a7a472a481a281)) = box27702_8_gram99_run32 := by decide +kernel

private theorem box27702_8_gram99_run : box27702_8_gram98_left.bind (run row27702Orientation.signs 47 0x4290924042a792b640b2a472a281826121b0b240824042a7a472a481a281826121b061b842a781b361b381939083b263a2b18091403142b021b086b963b9a4b861b5ba8598b385b365b382b391b380b384938563b26353b143b1b0313210) = box27702_8_gram99_run32 :=
  run_from_eq row27702Orientation.signs 32 15 0x4290924042a792b640b2a472a281826121b0b240824042a7a472a481a281826121b061b842a781b361b381939083b263a2b18091403142b021b086b963b9a4b861b5ba8598b385b365b382b391b380b384938563b26353b143b1b0313210 box27702_8_gram99_run0_eq (box27702_8_gram99_run32_eq)

def box27702_8_gram99 : Tree 12 := .close 47 0x4290924042a792b640b2a472a281826121b0b240824042a7a472a481a281826121b061b842a781b361b381939083b263a2b18091403142b021b086b963b9a4b861b5ba8598b385b365b382b391b380b384938563b26353b143b1b0313210
private theorem box27702_8_gram99_checked : box27702_8_gram99.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram98_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram99_run (by decide +kernel)

private def box27702_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram98_right.bind (run row27702Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27702_8_gram100_run0 : Option (Grid 12) := box27702_8_gram100_run0Rows.map Grid.ofRows
private theorem box27702_8_gram100_run0_eq : (box27702_8_gram98_right.bind (run row27702Orientation.signs 1 0x98b3)) = box27702_8_gram100_run0 := by decide +kernel

private theorem box27702_8_gram100_run : box27702_8_gram98_right.bind (run row27702Orientation.signs 1 0x98b3) = box27702_8_gram100_run0 :=
  box27702_8_gram100_run0_eq

def box27702_8_gram100 : Tree 12 := .close 1 0x98b3
private theorem box27702_8_gram100_checked : box27702_8_gram100.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram98_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram100_run (by decide +kernel)

def box27702_8_gram98 : Tree 12 := .split 6 0x21b0b2639140321021b0b031 3 11 (-65416615853716) box27702_8_gram99 box27702_8_gram100
private theorem box27702_8_gram98_checked : box27702_8_gram98.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram97_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram98_run box27702_8_gram98_left_eq box27702_8_gram98_right_eq box27702_8_gram99_checked box27702_8_gram100_checked

private def box27702_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram97_right.bind (run row27702Orientation.signs 27 0xb42042a7b481a281b261a261826121b0a4b881b4a681b481b26121b0823061b8a1b581b48094618464b3849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_8_gram101_run0 : Option (Grid 12) := box27702_8_gram101_run0Rows.map Grid.ofRows
private theorem box27702_8_gram101_run0_eq : (box27702_8_gram97_right.bind (run row27702Orientation.signs 27 0xb42042a7b481a281b261a261826121b0a4b881b4a681b481b26121b0823061b8a1b581b48094618464b3849384b143b1ba81b041b031)) = box27702_8_gram101_run0 := by decide +kernel

private theorem box27702_8_gram101_run : box27702_8_gram97_right.bind (run row27702Orientation.signs 27 0xb42042a7b481a281b261a261826121b0a4b881b4a681b481b26121b0823061b8a1b581b48094618464b3849384b143b1ba81b041b031) = box27702_8_gram101_run0 :=
  box27702_8_gram101_run0_eq

def box27702_8_gram101 : Tree 12 := .close 27 0xb42042a7b481a281b261a261826121b0a4b881b4a681b481b26121b0823061b8a1b581b48094618464b3849384b143b1ba81b041b031
private theorem box27702_8_gram101_checked : box27702_8_gram101.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram97_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram101_run (by decide +kernel)

def box27702_8_gram97 : Tree 12 := .split 8 0xb38686b998b3b38663b8a6b586b365b3 1 11 (122631167646723) box27702_8_gram98 box27702_8_gram101
private theorem box27702_8_gram97_checked : box27702_8_gram97.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram89_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram97_run box27702_8_gram97_left_eq box27702_8_gram97_right_eq box27702_8_gram98_checked box27702_8_gram101_checked

def box27702_8_gram89 : Tree 12 := .split 0 0x0 3 11 (-73749858928787) box27702_8_gram90 box27702_8_gram97
private theorem box27702_8_gram89_checked : box27702_8_gram89.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram88_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram89_run box27702_8_gram89_left_eq box27702_8_gram89_right_eq box27702_8_gram90_checked box27702_8_gram97_checked

private def box27702_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram88_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_8_gram102_run0 : Option (Grid 12) := box27702_8_gram102_run0Rows.map Grid.ofRows
private theorem box27702_8_gram102_run0_eq : (box27702_8_gram88_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_8_gram102_run0 := by decide +kernel

private theorem box27702_8_gram102_run : box27702_8_gram88_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_8_gram102_run0 :=
  box27702_8_gram102_run0_eq

def box27702_8_gram102 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_8_gram102_checked : box27702_8_gram102.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram88_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram102_run (by decide +kernel)

def box27702_8_gram88 : Tree 12 := .split 0 0x0 1 11 (139126772676974) box27702_8_gram89 box27702_8_gram102
private theorem box27702_8_gram88_checked : box27702_8_gram88.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram86_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram88_run box27702_8_gram88_left_eq box27702_8_gram88_right_eq box27702_8_gram89_checked box27702_8_gram102_checked

def box27702_8_gram86 : Tree 12 := .split 8 0xa1b5b184849398b184b143b1ba81b041 3 11 (-99735798691028) box27702_8_gram87 box27702_8_gram88
theorem box27702_8_gram86_checked : box27702_8_gram86.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram86_run box27702_8_gram86_left_eq box27702_8_gram86_right_eq box27702_8_gram87_checked box27702_8_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
