module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box01.Bounds

/-! # Gram checks for row 27923 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram4_left.bind (run row27923Orientation.signs 3 0x73b8b973b753))).map Grid.toRows)
private def box27923_1_gram5_run0 : Option (Grid 12) := box27923_1_gram5_run0Rows.map Grid.ofRows
private theorem box27923_1_gram5_run0_eq : (box27923_1_gram4_left.bind (run row27923Orientation.signs 3 0x73b8b973b753)) = box27923_1_gram5_run0 := by decide +kernel

private theorem box27923_1_gram5_run : box27923_1_gram4_left.bind (run row27923Orientation.signs 3 0x73b8b973b753) = box27923_1_gram5_run0 :=
  box27923_1_gram5_run0_eq

private def box27923_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram5_run0 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27923_1_gram5_left : Option (Grid 12) := box27923_1_gram5_leftRows.map Grid.ofRows
private theorem box27923_1_gram5_left_eq : splitChild? row27923Orientation.signs box27923_1_gram5_run0 0 0 1 7 (-62142239410325) false = box27923_1_gram5_left := by decide +kernel

private def box27923_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram5_run0 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27923_1_gram5_right : Option (Grid 12) := box27923_1_gram5_rightRows.map Grid.ofRows
private theorem box27923_1_gram5_right_eq : splitChild? row27923Orientation.signs box27923_1_gram5_run0 0 0 1 7 (-62142239410325) true = box27923_1_gram5_right := by decide +kernel

private def box27923_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram5_left.bind (run row27923Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27923_1_gram6_run0 : Option (Grid 12) := box27923_1_gram6_run0Rows.map Grid.ofRows
private theorem box27923_1_gram6_run0_eq : (box27923_1_gram5_left.bind (run row27923Orientation.signs 1 0x8271)) = box27923_1_gram6_run0 := by decide +kernel

private theorem box27923_1_gram6_run : box27923_1_gram5_left.bind (run row27923Orientation.signs 1 0x8271) = box27923_1_gram6_run0 :=
  box27923_1_gram6_run0_eq

private def box27923_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram6_run0 0 0 3 7 (76078411895914) false).map Grid.toRows)
private def box27923_1_gram6_left : Option (Grid 12) := box27923_1_gram6_leftRows.map Grid.ofRows
private theorem box27923_1_gram6_left_eq : splitChild? row27923Orientation.signs box27923_1_gram6_run0 0 0 3 7 (76078411895914) false = box27923_1_gram6_left := by decide +kernel

private def box27923_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram6_run0 0 0 3 7 (76078411895914) true).map Grid.toRows)
private def box27923_1_gram6_right : Option (Grid 12) := box27923_1_gram6_rightRows.map Grid.ofRows
private theorem box27923_1_gram6_right_eq : splitChild? row27923Orientation.signs box27923_1_gram6_run0 0 0 3 7 (76078411895914) true = box27923_1_gram6_right := by decide +kernel

private def box27923_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram6_left.bind (run row27923Orientation.signs 10 0xb051b031503153b7b09773b5b175b783b7537031))).map Grid.toRows)
private def box27923_1_gram7_run0 : Option (Grid 12) := box27923_1_gram7_run0Rows.map Grid.ofRows
private theorem box27923_1_gram7_run0_eq : (box27923_1_gram6_left.bind (run row27923Orientation.signs 10 0xb051b031503153b7b09773b5b175b783b7537031)) = box27923_1_gram7_run0 := by decide +kernel

private theorem box27923_1_gram7_run : box27923_1_gram6_left.bind (run row27923Orientation.signs 10 0xb051b031503153b7b09773b5b175b783b7537031) = box27923_1_gram7_run0 :=
  box27923_1_gram7_run0_eq

def box27923_1_gram7 : Tree 12 := .close 10 0xb051b031503153b7b09773b5b175b783b7537031
private theorem box27923_1_gram7_checked : box27923_1_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27923_1_gram7_run (by decide +kernel)

private def box27923_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram6_right.bind (run row27923Orientation.signs 3 0xb78392838273))).map Grid.toRows)
private def box27923_1_gram8_run0 : Option (Grid 12) := box27923_1_gram8_run0Rows.map Grid.ofRows
private theorem box27923_1_gram8_run0_eq : (box27923_1_gram6_right.bind (run row27923Orientation.signs 3 0xb78392838273)) = box27923_1_gram8_run0 := by decide +kernel

private theorem box27923_1_gram8_run : box27923_1_gram6_right.bind (run row27923Orientation.signs 3 0xb78392838273) = box27923_1_gram8_run0 :=
  box27923_1_gram8_run0_eq

private def box27923_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram8_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27923_1_gram8_left : Option (Grid 12) := box27923_1_gram8_leftRows.map Grid.ofRows
private theorem box27923_1_gram8_left_eq : splitChild? row27923Orientation.signs box27923_1_gram8_run0 0 0 1 7 (-85872992000668) false = box27923_1_gram8_left := by decide +kernel

private def box27923_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram8_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27923_1_gram8_right : Option (Grid 12) := box27923_1_gram8_rightRows.map Grid.ofRows
private theorem box27923_1_gram8_right_eq : splitChild? row27923Orientation.signs box27923_1_gram8_run0 0 0 1 7 (-85872992000668) true = box27923_1_gram8_right := by decide +kernel

private def box27923_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram8_left.bind (run row27923Orientation.signs 11 0x5321213032102130321095b885412130547182713271))).map Grid.toRows)
private def box27923_1_gram9_run0 : Option (Grid 12) := box27923_1_gram9_run0Rows.map Grid.ofRows
private theorem box27923_1_gram9_run0_eq : (box27923_1_gram8_left.bind (run row27923Orientation.signs 11 0x5321213032102130321095b885412130547182713271)) = box27923_1_gram9_run0 := by decide +kernel

private theorem box27923_1_gram9_run : box27923_1_gram8_left.bind (run row27923Orientation.signs 11 0x5321213032102130321095b885412130547182713271) = box27923_1_gram9_run0 :=
  box27923_1_gram9_run0_eq

private def box27923_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram9_run0 0 0 3 7 (94041787373065) false).map Grid.toRows)
private def box27923_1_gram9_left : Option (Grid 12) := box27923_1_gram9_leftRows.map Grid.ofRows
private theorem box27923_1_gram9_left_eq : splitChild? row27923Orientation.signs box27923_1_gram9_run0 0 0 3 7 (94041787373065) false = box27923_1_gram9_left := by decide +kernel

private def box27923_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram9_run0 0 0 3 7 (94041787373065) true).map Grid.toRows)
private def box27923_1_gram9_right : Option (Grid 12) := box27923_1_gram9_rightRows.map Grid.ofRows
private theorem box27923_1_gram9_right_eq : splitChild? row27923Orientation.signs box27923_1_gram9_run0 0 0 3 7 (94041787373065) true = box27923_1_gram9_right := by decide +kernel

private def box27923_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram9_left.bind (run row27923Orientation.signs 32 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b153212130b398b175b783b973b27332b1b398b175b783b973b273b152b231b398b175b783b973b398b7839783b973b073b7537031))).map Grid.toRows)
private def box27923_1_gram10_run0 : Option (Grid 12) := box27923_1_gram10_run0Rows.map Grid.ofRows
private theorem box27923_1_gram10_run0_eq : (box27923_1_gram9_left.bind (run row27923Orientation.signs 32 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b153212130b398b175b783b973b27332b1b398b175b783b973b273b152b231b398b175b783b973b398b7839783b973b073b7537031)) = box27923_1_gram10_run0 := by decide +kernel

private def box27923_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram10_run0.bind (run row27923Orientation.signs 32 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398))).map Grid.toRows)
private def box27923_1_gram10_run32 : Option (Grid 12) := box27923_1_gram10_run32Rows.map Grid.ofRows
private theorem box27923_1_gram10_run32_eq : (box27923_1_gram10_run0.bind (run row27923Orientation.signs 32 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398)) = box27923_1_gram10_run32 := by decide +kernel

private def box27923_1_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram10_run32.bind (run row27923Orientation.signs 32 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783))).map Grid.toRows)
private def box27923_1_gram10_run64 : Option (Grid 12) := box27923_1_gram10_run64Rows.map Grid.ofRows
private theorem box27923_1_gram10_run64_eq : (box27923_1_gram10_run32.bind (run row27923Orientation.signs 32 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783)) = box27923_1_gram10_run64 := by decide +kernel

private def box27923_1_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram10_run64.bind (run row27923Orientation.signs 32 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573))).map Grid.toRows)
private def box27923_1_gram10_run96 : Option (Grid 12) := box27923_1_gram10_run96Rows.map Grid.ofRows
private theorem box27923_1_gram10_run96_eq : (box27923_1_gram10_run64.bind (run row27923Orientation.signs 32 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573)) = box27923_1_gram10_run96 := by decide +kernel

private def box27923_1_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram10_run96.bind (run row27923Orientation.signs 7 0x5297329792b665b3b973b2739273))).map Grid.toRows)
private def box27923_1_gram10_run128 : Option (Grid 12) := box27923_1_gram10_run128Rows.map Grid.ofRows
private theorem box27923_1_gram10_run128_eq : (box27923_1_gram10_run96.bind (run row27923Orientation.signs 7 0x5297329792b665b3b973b2739273)) = box27923_1_gram10_run128 := by decide +kernel

private theorem box27923_1_gram10_run : box27923_1_gram9_left.bind (run row27923Orientation.signs 135 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b153212130b398b175b783b973b27332b1b398b175b783b973b273b152b231b398b175b783b973b398b7839783b973b073b7537031) = box27923_1_gram10_run128 :=
  run_from_eq row27923Orientation.signs 32 103 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b153212130b398b175b783b973b27332b1b398b175b783b973b273b152b231b398b175b783b973b398b7839783b973b073b7537031 box27923_1_gram10_run0_eq (run_from_eq row27923Orientation.signs 32 71 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398 box27923_1_gram10_run32_eq (run_from_eq row27923Orientation.signs 32 39 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783 box27923_1_gram10_run64_eq (run_from_eq row27923Orientation.signs 32 7 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573 box27923_1_gram10_run96_eq (box27923_1_gram10_run128_eq))))

private def box27923_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram10_run128 0 0 1 7 (-97738368295839) false).map Grid.toRows)
private def box27923_1_gram10_left : Option (Grid 12) := box27923_1_gram10_leftRows.map Grid.ofRows
private theorem box27923_1_gram10_left_eq : splitChild? row27923Orientation.signs box27923_1_gram10_run128 0 0 1 7 (-97738368295839) false = box27923_1_gram10_left := by decide +kernel

private def box27923_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram10_run128 0 0 1 7 (-97738368295839) true).map Grid.toRows)
private def box27923_1_gram10_right : Option (Grid 12) := box27923_1_gram10_rightRows.map Grid.ofRows
private theorem box27923_1_gram10_right_eq : splitChild? row27923Orientation.signs box27923_1_gram10_run128 0 0 1 7 (-97738368295839) true = box27923_1_gram10_right := by decide +kernel

private def box27923_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram10_left.bind (run row27923Orientation.signs 8 0x65b36592635295325271532121309620))).map Grid.toRows)
private def box27923_1_gram11_run0 : Option (Grid 12) := box27923_1_gram11_run0Rows.map Grid.ofRows
private theorem box27923_1_gram11_run0_eq : (box27923_1_gram10_left.bind (run row27923Orientation.signs 8 0x65b36592635295325271532121309620)) = box27923_1_gram11_run0 := by decide +kernel

private theorem box27923_1_gram11_run : box27923_1_gram10_left.bind (run row27923Orientation.signs 8 0x65b36592635295325271532121309620) = box27923_1_gram11_run0 :=
  box27923_1_gram11_run0_eq

def box27923_1_gram11 : Tree 12 := .close 8 0x65b36592635295325271532121309620
private theorem box27923_1_gram11_checked : box27923_1_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27923_1_gram11_run (by decide +kernel)

private def box27923_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram10_right.bind (run row27923Orientation.signs 12 0x61b2619291729652615295329132b2715271532121303210))).map Grid.toRows)
private def box27923_1_gram12_run0 : Option (Grid 12) := box27923_1_gram12_run0Rows.map Grid.ofRows
private theorem box27923_1_gram12_run0_eq : (box27923_1_gram10_right.bind (run row27923Orientation.signs 12 0x61b2619291729652615295329132b2715271532121303210)) = box27923_1_gram12_run0 := by decide +kernel

private theorem box27923_1_gram12_run : box27923_1_gram10_right.bind (run row27923Orientation.signs 12 0x61b2619291729652615295329132b2715271532121303210) = box27923_1_gram12_run0 :=
  box27923_1_gram12_run0_eq

def box27923_1_gram12 : Tree 12 := .close 12 0x61b2619291729652615295329132b2715271532121303210
private theorem box27923_1_gram12_checked : box27923_1_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27923_1_gram12_run (by decide +kernel)

def box27923_1_gram10 : Tree 12 := .split 135 0x5297329792b665b3b973b2739273635232b1965021303210b3986095b17565b3b783b973b75365b260b26352b15232b150b1b051b231b031532121306320321095b8b398b175b783b97395738573b2739073b75360b2b1526052703232b1b051b23153212130321095b8b398b175b783b973b273b753b15232b150b1b231b0315321502121303210b398b175b783b973b273b75332b1532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b75332b153212130b398b175b783b973b27332b1b398b175b783b973b273b152b231b398b175b783b973b398b7839783b973b073b7537031 1 7 (-97738368295839) box27923_1_gram11 box27923_1_gram12
private theorem box27923_1_gram10_checked : box27923_1_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box27923_1_gram10_run box27923_1_gram10_left_eq box27923_1_gram10_right_eq box27923_1_gram11_checked box27923_1_gram12_checked

private def box27923_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram9_right.bind (run row27923Orientation.signs 32 0x926596a465b364b392839573827396526352b481527194809650435065b3b45365b2b281532150214350213063203210b398b475b1759283b973957390738073b753b253635260528132703252715321213032109783827321735043437132717031))).map Grid.toRows)
private def box27923_1_gram13_run0 : Option (Grid 12) := box27923_1_gram13_run0Rows.map Grid.ofRows
private theorem box27923_1_gram13_run0_eq : (box27923_1_gram9_right.bind (run row27923Orientation.signs 32 0x926596a465b364b392839573827396526352b481527194809650435065b3b45365b2b281532150214350213063203210b398b475b1759283b973957390738073b753b253635260528132703252715321213032109783827321735043437132717031)) = box27923_1_gram13_run0 := by decide +kernel

private def box27923_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram13_run0.bind (run row27923Orientation.signs 17 0x926596a465b364b392839573827396526352b481527194809650435065b3b45365b2))).map Grid.toRows)
private def box27923_1_gram13_run32 : Option (Grid 12) := box27923_1_gram13_run32Rows.map Grid.ofRows
private theorem box27923_1_gram13_run32_eq : (box27923_1_gram13_run0.bind (run row27923Orientation.signs 17 0x926596a465b364b392839573827396526352b481527194809650435065b3b45365b2)) = box27923_1_gram13_run32 := by decide +kernel

private theorem box27923_1_gram13_run : box27923_1_gram9_right.bind (run row27923Orientation.signs 49 0x926596a465b364b392839573827396526352b481527194809650435065b3b45365b2b281532150214350213063203210b398b475b1759283b973957390738073b753b253635260528132703252715321213032109783827321735043437132717031) = box27923_1_gram13_run32 :=
  run_from_eq row27923Orientation.signs 32 17 0x926596a465b364b392839573827396526352b481527194809650435065b3b45365b2b281532150214350213063203210b398b475b1759283b973957390738073b753b253635260528132703252715321213032109783827321735043437132717031 box27923_1_gram13_run0_eq (box27923_1_gram13_run32_eq)

def box27923_1_gram13 : Tree 12 := .close 49 0x926596a465b364b392839573827396526352b481527194809650435065b3b45365b2b281532150214350213063203210b398b475b1759283b973957390738073b753b253635260528132703252715321213032109783827321735043437132717031
private theorem box27923_1_gram13_checked : box27923_1_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box27923_1_gram13_run (by decide +kernel)

def box27923_1_gram9 : Tree 12 := .split 11 0x5321213032102130321095b885412130547182713271 3 7 (94041787373065) box27923_1_gram10 box27923_1_gram13
private theorem box27923_1_gram9_checked : box27923_1_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box27923_1_gram9_run box27923_1_gram9_left_eq box27923_1_gram9_right_eq box27923_1_gram10_checked box27923_1_gram13_checked

private def box27923_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram8_right.bind (run row27923Orientation.signs 3 0x95b885415471))).map Grid.toRows)
private def box27923_1_gram14_run0 : Option (Grid 12) := box27923_1_gram14_run0Rows.map Grid.ofRows
private theorem box27923_1_gram14_run0_eq : (box27923_1_gram8_right.bind (run row27923Orientation.signs 3 0x95b885415471)) = box27923_1_gram14_run0 := by decide +kernel

private theorem box27923_1_gram14_run : box27923_1_gram8_right.bind (run row27923Orientation.signs 3 0x95b885415471) = box27923_1_gram14_run0 :=
  box27923_1_gram14_run0_eq

private def box27923_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram14_run0 0 0 3 7 (94041787373065) false).map Grid.toRows)
private def box27923_1_gram14_left : Option (Grid 12) := box27923_1_gram14_leftRows.map Grid.ofRows
private theorem box27923_1_gram14_left_eq : splitChild? row27923Orientation.signs box27923_1_gram14_run0 0 0 3 7 (94041787373065) false = box27923_1_gram14_left := by decide +kernel

private def box27923_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram14_run0 0 0 3 7 (94041787373065) true).map Grid.toRows)
private def box27923_1_gram14_right : Option (Grid 12) := box27923_1_gram14_rightRows.map Grid.ofRows
private theorem box27923_1_gram14_right_eq : splitChild? row27923Orientation.signs box27923_1_gram14_run0 0 0 3 7 (94041787373065) true = box27923_1_gram14_right := by decide +kernel

private def box27923_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram14_left.bind (run row27923Orientation.signs 32 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273a7918091b981b4719271b0312180321091b8b398b198b475b17580b4a1748193b783a791b981b031218091b8b398b198b17580b4a1948193b7838273b9819471b031321094b891b8b398b475b175b0848193b783b9732180b39891b7b475b175b783b973b398b783b973b398b198b7839783b973917381738073b75353717031))).map Grid.toRows)
private def box27923_1_gram15_run0 : Option (Grid 12) := box27923_1_gram15_run0Rows.map Grid.ofRows
private theorem box27923_1_gram15_run0_eq : (box27923_1_gram14_left.bind (run row27923Orientation.signs 32 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273a7918091b981b4719271b0312180321091b8b398b198b475b17580b4a1748193b783a791b981b031218091b8b398b198b17580b4a1948193b7838273b9819471b031321094b891b8b398b475b175b0848193b783b9732180b39891b7b475b175b783b973b398b783b973b398b198b7839783b973917381738073b75353717031)) = box27923_1_gram15_run0 := by decide +kernel

private def box27923_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram15_run0.bind (run row27923Orientation.signs 32 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273a7918091b981b4719271b0312180321091b8b398b198b475b17580b4a1748193b783a791b981b031218091b8b398b198b17580b4a1948193b7838273b9819471))).map Grid.toRows)
private def box27923_1_gram15_run32 : Option (Grid 12) := box27923_1_gram15_run32Rows.map Grid.ofRows
private theorem box27923_1_gram15_run32_eq : (box27923_1_gram15_run0.bind (run row27923Orientation.signs 32 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273a7918091b981b4719271b0312180321091b8b398b198b475b17580b4a1748193b783a791b981b031218091b8b398b198b17580b4a1948193b7838273b9819471)) = box27923_1_gram15_run32 := by decide +kernel

private def box27923_1_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram15_run32.bind (run row27923Orientation.signs 32 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273))).map Grid.toRows)
private def box27923_1_gram15_run64 : Option (Grid 12) := box27923_1_gram15_run64Rows.map Grid.ofRows
private theorem box27923_1_gram15_run64_eq : (box27923_1_gram15_run32.bind (run row27923Orientation.signs 32 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273)) = box27923_1_gram15_run64 := by decide +kernel

private def box27923_1_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram15_run64.bind (run row27923Orientation.signs 32 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8))).map Grid.toRows)
private def box27923_1_gram15_run96 : Option (Grid 12) := box27923_1_gram15_run96Rows.map Grid.ofRows
private theorem box27923_1_gram15_run96_eq : (box27923_1_gram15_run64.bind (run row27923Orientation.signs 32 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8)) = box27923_1_gram15_run96 := by decide +kernel

private def box27923_1_gram15_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram15_run96.bind (run row27923Orientation.signs 3 0x973232b192a1))).map Grid.toRows)
private def box27923_1_gram15_run128 : Option (Grid 12) := box27923_1_gram15_run128Rows.map Grid.ofRows
private theorem box27923_1_gram15_run128_eq : (box27923_1_gram15_run96.bind (run row27923Orientation.signs 3 0x973232b192a1)) = box27923_1_gram15_run128 := by decide +kernel

private theorem box27923_1_gram15_run : box27923_1_gram14_left.bind (run row27923Orientation.signs 131 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273a7918091b981b4719271b0312180321091b8b398b198b475b17580b4a1748193b783a791b981b031218091b8b398b198b17580b4a1948193b7838273b9819471b031321094b891b8b398b475b175b0848193b783b9732180b39891b7b475b175b783b973b398b783b973b398b198b7839783b973917381738073b75353717031) = box27923_1_gram15_run128 :=
  run_from_eq row27923Orientation.signs 32 99 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273a7918091b981b4719271b0312180321091b8b398b198b475b17580b4a1748193b783a791b981b031218091b8b398b198b17580b4a1948193b7838273b9819471b031321094b891b8b398b475b175b0848193b783b9732180b39891b7b475b175b783b973b398b783b973b398b198b7839783b973917381738073b75353717031 box27923_1_gram15_run0_eq (run_from_eq row27923Orientation.signs 32 67 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273a7918091b981b4719271b0312180321091b8b398b198b475b17580b4a1748193b783a791b981b031218091b8b398b198b17580b4a1948193b7838273b9819471 box27923_1_gram15_run32_eq (run_from_eq row27923Orientation.signs 32 35 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273 box27923_1_gram15_run64_eq (run_from_eq row27923Orientation.signs 32 3 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8 box27923_1_gram15_run96_eq (box27923_1_gram15_run128_eq))))

def box27923_1_gram15 : Tree 12 := .close 131 0x973232b192a1a281827121b0b210321021a991b8b198a2b692b6b2a6a295b175b084a574a274a1748193b783b2739273ba53a891a791a3918091b98142812180321096b891b8b39895b7a89792b6b17580b4a574a1748193b783b2738273a7918091b98140819571b471b0312180321096b891b8b398b19895b7b17580b4a1748193b7838273a7918091b981b4719271b0312180321091b8b398b198b475b17580b4a1748193b783a791b981b031218091b8b398b198b17580b4a1948193b7838273b9819471b031321094b891b8b398b475b175b0848193b783b9732180b39891b7b475b175b783b973b398b783b973b398b198b7839783b973917381738073b75353717031
private theorem box27923_1_gram15_checked : box27923_1_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27923_1_gram15_run (by decide +kernel)

private def box27923_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram14_right.bind (run row27923Orientation.signs 10 0x4281213032108273213032109783817321733271))).map Grid.toRows)
private def box27923_1_gram16_run0 : Option (Grid 12) := box27923_1_gram16_run0Rows.map Grid.ofRows
private theorem box27923_1_gram16_run0_eq : (box27923_1_gram14_right.bind (run row27923Orientation.signs 10 0x4281213032108273213032109783817321733271)) = box27923_1_gram16_run0 := by decide +kernel

private theorem box27923_1_gram16_run : box27923_1_gram14_right.bind (run row27923Orientation.signs 10 0x4281213032108273213032109783817321733271) = box27923_1_gram16_run0 :=
  box27923_1_gram16_run0_eq

private def box27923_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram16_run0 0 0 1 7 (-74007615705497) false).map Grid.toRows)
private def box27923_1_gram16_left : Option (Grid 12) := box27923_1_gram16_leftRows.map Grid.ofRows
private theorem box27923_1_gram16_left_eq : splitChild? row27923Orientation.signs box27923_1_gram16_run0 0 0 1 7 (-74007615705497) false = box27923_1_gram16_left := by decide +kernel

private def box27923_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram16_run0 0 0 1 7 (-74007615705497) true).map Grid.toRows)
private def box27923_1_gram16_right : Option (Grid 12) := box27923_1_gram16_rightRows.map Grid.ofRows
private theorem box27923_1_gram16_right_eq : splitChild? row27923Orientation.signs box27923_1_gram16_run0 0 0 1 7 (-74007615705497) true = box27923_1_gram16_right := by decide +kernel

private def box27923_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram16_left.bind (run row27923Orientation.signs 32 0xb398b475b783b973b398b973321021303210b398b783b9735271435021303210502121303210b39840819471847121303210a5748193b97391738073b7535471537132717031))).map Grid.toRows)
private def box27923_1_gram17_run0 : Option (Grid 12) := box27923_1_gram17_run0Rows.map Grid.ofRows
private theorem box27923_1_gram17_run0_eq : (box27923_1_gram16_left.bind (run row27923Orientation.signs 32 0xb398b475b783b973b398b973321021303210b398b783b9735271435021303210502121303210b39840819471847121303210a5748193b97391738073b7535471537132717031)) = box27923_1_gram17_run0 := by decide +kernel

private def box27923_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram17_run0.bind (run row27923Orientation.signs 3 0xb398b475b783))).map Grid.toRows)
private def box27923_1_gram17_run32 : Option (Grid 12) := box27923_1_gram17_run32Rows.map Grid.ofRows
private theorem box27923_1_gram17_run32_eq : (box27923_1_gram17_run0.bind (run row27923Orientation.signs 3 0xb398b475b783)) = box27923_1_gram17_run32 := by decide +kernel

private theorem box27923_1_gram17_run : box27923_1_gram16_left.bind (run row27923Orientation.signs 35 0xb398b475b783b973b398b973321021303210b398b783b9735271435021303210502121303210b39840819471847121303210a5748193b97391738073b7535471537132717031) = box27923_1_gram17_run32 :=
  run_from_eq row27923Orientation.signs 32 3 0xb398b475b783b973b398b973321021303210b398b783b9735271435021303210502121303210b39840819471847121303210a5748193b97391738073b7535471537132717031 box27923_1_gram17_run0_eq (box27923_1_gram17_run32_eq)

private def box27923_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram17_run32 0 0 3 7 (103023475111641) false).map Grid.toRows)
private def box27923_1_gram17_left : Option (Grid 12) := box27923_1_gram17_leftRows.map Grid.ofRows
private theorem box27923_1_gram17_left_eq : splitChild? row27923Orientation.signs box27923_1_gram17_run32 0 0 3 7 (103023475111641) false = box27923_1_gram17_left := by decide +kernel

private def box27923_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram17_run32 0 0 3 7 (103023475111641) true).map Grid.toRows)
private def box27923_1_gram17_right : Option (Grid 12) := box27923_1_gram17_rightRows.map Grid.ofRows
private theorem box27923_1_gram17_right_eq : splitChild? row27923Orientation.signs box27923_1_gram17_run32 0 0 3 7 (103023475111641) true = box27923_1_gram17_right := by decide +kernel

private def box27923_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram17_left.bind (run row27923Orientation.signs 21 0x90a4a072a791a2819471a0414031a8b9a2b6a194b973b2738273917381739073b753ba43537143717031))).map Grid.toRows)
private def box27923_1_gram18_run0 : Option (Grid 12) := box27923_1_gram18_run0Rows.map Grid.ofRows
private theorem box27923_1_gram18_run0_eq : (box27923_1_gram17_left.bind (run row27923Orientation.signs 21 0x90a4a072a791a2819471a0414031a8b9a2b6a194b973b2738273917381739073b753ba43537143717031)) = box27923_1_gram18_run0 := by decide +kernel

private theorem box27923_1_gram18_run : box27923_1_gram17_left.bind (run row27923Orientation.signs 21 0x90a4a072a791a2819471a0414031a8b9a2b6a194b973b2738273917381739073b753ba43537143717031) = box27923_1_gram18_run0 :=
  box27923_1_gram18_run0_eq

def box27923_1_gram18 : Tree 12 := .close 21 0x90a4a072a791a2819471a0414031a8b9a2b6a194b973b2738273917381739073b753ba43537143717031
private theorem box27923_1_gram18_checked : box27923_1_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box27923_1_gram18_run (by decide +kernel)

private def box27923_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram17_right.bind (run row27923Orientation.signs 32 0x21a9a2b6a29592a4a194a184a574a274957392739173b253ba43a352a791947184715271427194802130b398a2b681939783b973917390738073b753b453b253ba43a5435371437132717031))).map Grid.toRows)
private def box27923_1_gram19_run0 : Option (Grid 12) := box27923_1_gram19_run0Rows.map Grid.ofRows
private theorem box27923_1_gram19_run0_eq : (box27923_1_gram17_right.bind (run row27923Orientation.signs 32 0x21a9a2b6a29592a4a194a184a574a274957392739173b253ba43a352a791947184715271427194802130b398a2b681939783b973917390738073b753b453b253ba43a5435371437132717031)) = box27923_1_gram19_run0 := by decide +kernel

private def box27923_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram19_run0.bind (run row27923Orientation.signs 6 0x21a9a2b6a29592a4a194a184))).map Grid.toRows)
private def box27923_1_gram19_run32 : Option (Grid 12) := box27923_1_gram19_run32Rows.map Grid.ofRows
private theorem box27923_1_gram19_run32_eq : (box27923_1_gram19_run0.bind (run row27923Orientation.signs 6 0x21a9a2b6a29592a4a194a184)) = box27923_1_gram19_run32 := by decide +kernel

private theorem box27923_1_gram19_run : box27923_1_gram17_right.bind (run row27923Orientation.signs 38 0x21a9a2b6a29592a4a194a184a574a274957392739173b253ba43a352a791947184715271427194802130b398a2b681939783b973917390738073b753b453b253ba43a5435371437132717031) = box27923_1_gram19_run32 :=
  run_from_eq row27923Orientation.signs 32 6 0x21a9a2b6a29592a4a194a184a574a274957392739173b253ba43a352a791947184715271427194802130b398a2b681939783b973917390738073b753b453b253ba43a5435371437132717031 box27923_1_gram19_run0_eq (box27923_1_gram19_run32_eq)

def box27923_1_gram19 : Tree 12 := .close 38 0x21a9a2b6a29592a4a194a184a574a274957392739173b253ba43a352a791947184715271427194802130b398a2b681939783b973917390738073b753b453b253ba43a5435371437132717031
private theorem box27923_1_gram19_checked : box27923_1_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box27923_1_gram19_run (by decide +kernel)

def box27923_1_gram17 : Tree 12 := .split 35 0xb398b475b783b973b398b973321021303210b398b783b9735271435021303210502121303210b39840819471847121303210a5748193b97391738073b7535471537132717031 3 7 (103023475111641) box27923_1_gram18 box27923_1_gram19
private theorem box27923_1_gram17_checked : box27923_1_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box27923_1_gram17_run box27923_1_gram17_left_eq box27923_1_gram17_right_eq box27923_1_gram18_checked box27923_1_gram19_checked

private def box27923_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram16_right.bind (run row27923Orientation.signs 26 0x52a9a2b6a574a2749273ba53b253a791a39142712180a574a174a79182713210a194947195739173817380735471537192717031))).map Grid.toRows)
private def box27923_1_gram20_run0 : Option (Grid 12) := box27923_1_gram20_run0Rows.map Grid.ofRows
private theorem box27923_1_gram20_run0_eq : (box27923_1_gram16_right.bind (run row27923Orientation.signs 26 0x52a9a2b6a574a2749273ba53b253a791a39142712180a574a174a79182713210a194947195739173817380735471537192717031)) = box27923_1_gram20_run0 := by decide +kernel

private theorem box27923_1_gram20_run : box27923_1_gram16_right.bind (run row27923Orientation.signs 26 0x52a9a2b6a574a2749273ba53b253a791a39142712180a574a174a79182713210a194947195739173817380735471537192717031) = box27923_1_gram20_run0 :=
  box27923_1_gram20_run0_eq

def box27923_1_gram20 : Tree 12 := .close 26 0x52a9a2b6a574a2749273ba53b253a791a39142712180a574a174a79182713210a194947195739173817380735471537192717031
private theorem box27923_1_gram20_checked : box27923_1_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27923_1_gram20_run (by decide +kernel)

def box27923_1_gram16 : Tree 12 := .split 10 0x4281213032108273213032109783817321733271 1 7 (-74007615705497) box27923_1_gram17 box27923_1_gram20
private theorem box27923_1_gram16_checked : box27923_1_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box27923_1_gram16_run box27923_1_gram16_left_eq box27923_1_gram16_right_eq box27923_1_gram17_checked box27923_1_gram20_checked

def box27923_1_gram14 : Tree 12 := .split 3 0x95b885415471 3 7 (94041787373065) box27923_1_gram15 box27923_1_gram16
private theorem box27923_1_gram14_checked : box27923_1_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27923_1_gram14_run box27923_1_gram14_left_eq box27923_1_gram14_right_eq box27923_1_gram15_checked box27923_1_gram16_checked

def box27923_1_gram8 : Tree 12 := .split 3 0xb78392838273 1 7 (-85872992000668) box27923_1_gram9 box27923_1_gram14
private theorem box27923_1_gram8_checked : box27923_1_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27923_1_gram8_run box27923_1_gram8_left_eq box27923_1_gram8_right_eq box27923_1_gram9_checked box27923_1_gram14_checked

def box27923_1_gram6 : Tree 12 := .split 1 0x8271 3 7 (76078411895914) box27923_1_gram7 box27923_1_gram8
private theorem box27923_1_gram6_checked : box27923_1_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27923_1_gram6_run box27923_1_gram6_left_eq box27923_1_gram6_right_eq box27923_1_gram7_checked box27923_1_gram8_checked

private def box27923_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram5_right.bind (run row27923Orientation.signs 9 0x95b885717154547171545471854171545471))).map Grid.toRows)
private def box27923_1_gram21_run0 : Option (Grid 12) := box27923_1_gram21_run0Rows.map Grid.ofRows
private theorem box27923_1_gram21_run0_eq : (box27923_1_gram5_right.bind (run row27923Orientation.signs 9 0x95b885717154547171545471854171545471)) = box27923_1_gram21_run0 := by decide +kernel

private theorem box27923_1_gram21_run : box27923_1_gram5_right.bind (run row27923Orientation.signs 9 0x95b885717154547171545471854171545471) = box27923_1_gram21_run0 :=
  box27923_1_gram21_run0_eq

private def box27923_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram21_run0 0 0 3 7 (76078411895914) false).map Grid.toRows)
private def box27923_1_gram21_left : Option (Grid 12) := box27923_1_gram21_leftRows.map Grid.ofRows
private theorem box27923_1_gram21_left_eq : splitChild? row27923Orientation.signs box27923_1_gram21_run0 0 0 3 7 (76078411895914) false = box27923_1_gram21_left := by decide +kernel

private def box27923_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_1_gram21_run0 0 0 3 7 (76078411895914) true).map Grid.toRows)
private def box27923_1_gram21_right : Option (Grid 12) := box27923_1_gram21_rightRows.map Grid.ofRows
private theorem box27923_1_gram21_right_eq : splitChild? row27923Orientation.signs box27923_1_gram21_run0 0 0 3 7 (76078411895914) true = box27923_1_gram21_right := by decide +kernel

private def box27923_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram21_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27923_1_gram22_run0 : Option (Grid 12) := box27923_1_gram22_run0Rows.map Grid.ofRows
private theorem box27923_1_gram22_run0_eq : (box27923_1_gram21_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371)) = box27923_1_gram22_run0 := by decide +kernel

private theorem box27923_1_gram22_run : box27923_1_gram21_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371) = box27923_1_gram22_run0 :=
  box27923_1_gram22_run0_eq

def box27923_1_gram22 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27923_1_gram22_checked : box27923_1_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27923_1_gram22_run (by decide +kernel)

private def box27923_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram21_right.bind (run row27923Orientation.signs 32 0x52a9a2b6a295a574a274b25392534253ba43a791437192715341327095b89175a394a194715495718571947154714371703194b8b475437591757154b78397839283b9739573827391738173b75354715371))).map Grid.toRows)
private def box27923_1_gram23_run0 : Option (Grid 12) := box27923_1_gram23_run0Rows.map Grid.ofRows
private theorem box27923_1_gram23_run0_eq : (box27923_1_gram21_right.bind (run row27923Orientation.signs 32 0x52a9a2b6a295a574a274b25392534253ba43a791437192715341327095b89175a394a194715495718571947154714371703194b8b475437591757154b78397839283b9739573827391738173b75354715371)) = box27923_1_gram23_run0 := by decide +kernel

private def box27923_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_1_gram23_run0.bind (run row27923Orientation.signs 9 0x52a9a2b6a295a574a274b25392534253ba43))).map Grid.toRows)
private def box27923_1_gram23_run32 : Option (Grid 12) := box27923_1_gram23_run32Rows.map Grid.ofRows
private theorem box27923_1_gram23_run32_eq : (box27923_1_gram23_run0.bind (run row27923Orientation.signs 9 0x52a9a2b6a295a574a274b25392534253ba43)) = box27923_1_gram23_run32 := by decide +kernel

private theorem box27923_1_gram23_run : box27923_1_gram21_right.bind (run row27923Orientation.signs 41 0x52a9a2b6a295a574a274b25392534253ba43a791437192715341327095b89175a394a194715495718571947154714371703194b8b475437591757154b78397839283b9739573827391738173b75354715371) = box27923_1_gram23_run32 :=
  run_from_eq row27923Orientation.signs 32 9 0x52a9a2b6a295a574a274b25392534253ba43a791437192715341327095b89175a394a194715495718571947154714371703194b8b475437591757154b78397839283b9739573827391738173b75354715371 box27923_1_gram23_run0_eq (box27923_1_gram23_run32_eq)

def box27923_1_gram23 : Tree 12 := .close 41 0x52a9a2b6a295a574a274b25392534253ba43a791437192715341327095b89175a394a194715495718571947154714371703194b8b475437591757154b78397839283b9739573827391738173b75354715371
private theorem box27923_1_gram23_checked : box27923_1_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27923_1_gram23_run (by decide +kernel)

def box27923_1_gram21 : Tree 12 := .split 9 0x95b885717154547171545471854171545471 3 7 (76078411895914) box27923_1_gram22 box27923_1_gram23
private theorem box27923_1_gram21_checked : box27923_1_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27923_1_gram21_run box27923_1_gram21_left_eq box27923_1_gram21_right_eq box27923_1_gram22_checked box27923_1_gram23_checked

def box27923_1_gram5 : Tree 12 := .split 3 0x73b8b973b753 1 7 (-62142239410325) box27923_1_gram6 box27923_1_gram21
theorem box27923_1_gram5_checked : box27923_1_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27923_1_gram5_run box27923_1_gram5_left_eq box27923_1_gram5_right_eq box27923_1_gram6_checked box27923_1_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
