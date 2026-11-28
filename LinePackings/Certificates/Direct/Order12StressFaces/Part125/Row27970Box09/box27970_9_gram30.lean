module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

/-! # Gram checks for row 27970 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram12_right.bind (run row27970Orientation.signs 2 0xb781b451))).map Grid.toRows)
private def box27970_9_gram30_run0 : Option (Grid 12) := box27970_9_gram30_run0Rows.map Grid.ofRows
private theorem box27970_9_gram30_run0_eq : (box27970_9_gram12_right.bind (run row27970Orientation.signs 2 0xb781b451)) = box27970_9_gram30_run0 := by decide +kernel

private theorem box27970_9_gram30_run : box27970_9_gram12_right.bind (run row27970Orientation.signs 2 0xb781b451) = box27970_9_gram30_run0 :=
  box27970_9_gram30_run0_eq

private def box27970_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram30_run0 0 0 3 11 (-138420428953119) false).map Grid.toRows)
private def box27970_9_gram30_left : Option (Grid 12) := box27970_9_gram30_leftRows.map Grid.ofRows
private theorem box27970_9_gram30_left_eq : splitChild? row27970Orientation.signs box27970_9_gram30_run0 0 0 3 11 (-138420428953119) false = box27970_9_gram30_left := by decide +kernel

private def box27970_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram30_run0 0 0 3 11 (-138420428953119) true).map Grid.toRows)
private def box27970_9_gram30_right : Option (Grid 12) := box27970_9_gram30_rightRows.map Grid.ofRows
private theorem box27970_9_gram30_right_eq : splitChild? row27970Orientation.signs box27970_9_gram30_run0 0 0 3 11 (-138420428953119) true = box27970_9_gram30_right := by decide +kernel

private def box27970_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram30_left.bind (run row27970Orientation.signs 18 0x63b973b8a39598b39683b0838091b781b341534143b863b48193918397b898b391b343b1))).map Grid.toRows)
private def box27970_9_gram31_run0 : Option (Grid 12) := box27970_9_gram31_run0Rows.map Grid.ofRows
private theorem box27970_9_gram31_run0_eq : (box27970_9_gram30_left.bind (run row27970Orientation.signs 18 0x63b973b8a39598b39683b0838091b781b341534143b863b48193918397b898b391b343b1)) = box27970_9_gram31_run0 := by decide +kernel

private theorem box27970_9_gram31_run : box27970_9_gram30_left.bind (run row27970Orientation.signs 18 0x63b973b8a39598b39683b0838091b781b341534143b863b48193918397b898b391b343b1) = box27970_9_gram31_run0 :=
  box27970_9_gram31_run0_eq

private def box27970_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram31_run0 0 0 1 11 (66716443571542) false).map Grid.toRows)
private def box27970_9_gram31_left : Option (Grid 12) := box27970_9_gram31_leftRows.map Grid.ofRows
private theorem box27970_9_gram31_left_eq : splitChild? row27970Orientation.signs box27970_9_gram31_run0 0 0 1 11 (66716443571542) false = box27970_9_gram31_left := by decide +kernel

private def box27970_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram31_run0 0 0 1 11 (66716443571542) true).map Grid.toRows)
private def box27970_9_gram31_right : Option (Grid 12) := box27970_9_gram31_rightRows.map Grid.ofRows
private theorem box27970_9_gram31_right_eq : splitChild? row27970Orientation.signs box27970_9_gram31_run0 0 0 1 11 (66716443571542) true = box27970_9_gram31_right := by decide +kernel

private def box27970_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram31_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b23194a0ba90ba40213060a932a6a194a253a05360b2a062b26194b032502130a3b952b6ba7465b361b3908360835273a25360b2a7919781b26180313250a3b963b952b663b461b497a4a194ba7465b361b380b381939683918364b143b150b140b1a791978194b063b997a4a19498b391b361b39683b0835273a753b341534194b043b875b463b484b143b140b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram32_run0 : Option (Grid 12) := box27970_9_gram32_run0Rows.map Grid.ofRows
private theorem box27970_9_gram32_run0_eq : (box27970_9_gram31_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b23194a0ba90ba40213060a932a6a194a253a05360b2a062b26194b032502130a3b952b6ba7465b361b3908360835273a25360b2a7919781b26180313250a3b963b952b663b461b497a4a194ba7465b361b380b381939683918364b143b150b140b1a791978194b063b997a4a19498b391b361b39683b0835273a753b341534194b043b875b463b484b143b140b1b781b451b031)) = box27970_9_gram32_run0 := by decide +kernel

private def box27970_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram32_run0.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b23194a0ba90ba40213060a932a6a194a253a05360b2a062b26194b032502130a3b952b6ba7465b361b3908360835273a25360b2a7919781b26180313250a3b963b952b663b461b497a4a194ba7465b361b380b3))).map Grid.toRows)
private def box27970_9_gram32_run32 : Option (Grid 12) := box27970_9_gram32_run32Rows.map Grid.ofRows
private theorem box27970_9_gram32_run32_eq : (box27970_9_gram32_run0.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b23194a0ba90ba40213060a932a6a194a253a05360b2a062b26194b032502130a3b952b6ba7465b361b3908360835273a25360b2a7919781b26180313250a3b963b952b663b461b497a4a194ba7465b361b380b3)) = box27970_9_gram32_run32 := by decide +kernel

private def box27970_9_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram32_run32.bind (run row27970Orientation.signs 13 0x90a4a062a2b1b23194a0ba90ba40213060a932a6a194a253a053))).map Grid.toRows)
private def box27970_9_gram32_run64 : Option (Grid 12) := box27970_9_gram32_run64Rows.map Grid.ofRows
private theorem box27970_9_gram32_run64_eq : (box27970_9_gram32_run32.bind (run row27970Orientation.signs 13 0x90a4a062a2b1b23194a0ba90ba40213060a932a6a194a253a053)) = box27970_9_gram32_run64 := by decide +kernel

private theorem box27970_9_gram32_run : box27970_9_gram31_left.bind (run row27970Orientation.signs 77 0x90a4a062a2b1b23194a0ba90ba40213060a932a6a194a253a05360b2a062b26194b032502130a3b952b6ba7465b361b3908360835273a25360b2a7919781b26180313250a3b963b952b663b461b497a4a194ba7465b361b380b381939683918364b143b150b140b1a791978194b063b997a4a19498b391b361b39683b0835273a753b341534194b043b875b463b484b143b140b1b781b451b031) = box27970_9_gram32_run64 :=
  run_from_eq row27970Orientation.signs 32 45 0x90a4a062a2b1b23194a0ba90ba40213060a932a6a194a253a05360b2a062b26194b032502130a3b952b6ba7465b361b3908360835273a25360b2a7919781b26180313250a3b963b952b663b461b497a4a194ba7465b361b380b381939683918364b143b150b140b1a791978194b063b997a4a19498b391b361b39683b0835273a753b341534194b043b875b463b484b143b140b1b781b451b031 box27970_9_gram32_run0_eq (run_from_eq row27970Orientation.signs 32 13 0x90a4a062a2b1b23194a0ba90ba40213060a932a6a194a253a05360b2a062b26194b032502130a3b952b6ba7465b361b3908360835273a25360b2a7919781b26180313250a3b963b952b663b461b497a4a194ba7465b361b380b3 box27970_9_gram32_run32_eq (box27970_9_gram32_run64_eq))

def box27970_9_gram32 : Tree 12 := .close 77 0x90a4a062a2b1b23194a0ba90ba40213060a932a6a194a253a05360b2a062b26194b032502130a3b952b6ba7465b361b3908360835273a25360b2a7919781b26180313250a3b963b952b663b461b497a4a194ba7465b361b380b381939683918364b143b150b140b1a791978194b063b997a4a19498b391b361b39683b0835273a753b341534194b043b875b463b484b143b140b1b781b451b031
private theorem box27970_9_gram32_checked : box27970_9_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram32_run (by decide +kernel)

private def box27970_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram31_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_9_gram33_run0 : Option (Grid 12) := box27970_9_gram33_run0Rows.map Grid.ofRows
private theorem box27970_9_gram33_run0_eq : (box27970_9_gram31_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_9_gram33_run0 := by decide +kernel

private theorem box27970_9_gram33_run : box27970_9_gram31_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_9_gram33_run0 :=
  box27970_9_gram33_run0_eq

def box27970_9_gram33 : Tree 12 := .close 1 0xb031
private theorem box27970_9_gram33_checked : box27970_9_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram33_run (by decide +kernel)

def box27970_9_gram31 : Tree 12 := .split 18 0x63b973b8a39598b39683b0838091b781b341534143b863b48193918397b898b391b343b1 1 11 (66716443571542) box27970_9_gram32 box27970_9_gram33
private theorem box27970_9_gram31_checked : box27970_9_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram31_run box27970_9_gram31_left_eq box27970_9_gram31_right_eq box27970_9_gram32_checked box27970_9_gram33_checked

private def box27970_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram30_right.bind (run row27970Orientation.signs 2 0xa89398b3))).map Grid.toRows)
private def box27970_9_gram34_run0 : Option (Grid 12) := box27970_9_gram34_run0Rows.map Grid.ofRows
private theorem box27970_9_gram34_run0_eq : (box27970_9_gram30_right.bind (run row27970Orientation.signs 2 0xa89398b3)) = box27970_9_gram34_run0 := by decide +kernel

private theorem box27970_9_gram34_run : box27970_9_gram30_right.bind (run row27970Orientation.signs 2 0xa89398b3) = box27970_9_gram34_run0 :=
  box27970_9_gram34_run0_eq

private def box27970_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram34_run0 0 0 1 11 (66716443571542) false).map Grid.toRows)
private def box27970_9_gram34_left : Option (Grid 12) := box27970_9_gram34_leftRows.map Grid.ofRows
private theorem box27970_9_gram34_left_eq : splitChild? row27970Orientation.signs box27970_9_gram34_run0 0 0 1 11 (66716443571542) false = box27970_9_gram34_left := by decide +kernel

private def box27970_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram34_run0 0 0 1 11 (66716443571542) true).map Grid.toRows)
private def box27970_9_gram34_right : Option (Grid 12) := box27970_9_gram34_rightRows.map Grid.ofRows
private theorem box27970_9_gram34_right_eq : splitChild? row27970Orientation.signs box27970_9_gram34_run0 0 0 1 11 (66716443571542) true = box27970_9_gram34_right := by decide +kernel

private def box27970_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram34_left.bind (run row27970Orientation.signs 3 0x43b8b451b031))).map Grid.toRows)
private def box27970_9_gram35_run0 : Option (Grid 12) := box27970_9_gram35_run0Rows.map Grid.ofRows
private theorem box27970_9_gram35_run0_eq : (box27970_9_gram34_left.bind (run row27970Orientation.signs 3 0x43b8b451b031)) = box27970_9_gram35_run0 := by decide +kernel

private theorem box27970_9_gram35_run : box27970_9_gram34_left.bind (run row27970Orientation.signs 3 0x43b8b451b031) = box27970_9_gram35_run0 :=
  box27970_9_gram35_run0_eq

private def box27970_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram35_run0 0 0 3 11 (-126910126743999) false).map Grid.toRows)
private def box27970_9_gram35_left : Option (Grid 12) := box27970_9_gram35_leftRows.map Grid.ofRows
private theorem box27970_9_gram35_left_eq : splitChild? row27970Orientation.signs box27970_9_gram35_run0 0 0 3 11 (-126910126743999) false = box27970_9_gram35_left := by decide +kernel

private def box27970_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram35_run0 0 0 3 11 (-126910126743999) true).map Grid.toRows)
private def box27970_9_gram35_right : Option (Grid 12) := box27970_9_gram35_rightRows.map Grid.ofRows
private theorem box27970_9_gram35_right_eq : splitChild? row27970Orientation.signs box27970_9_gram35_run0 0 0 3 11 (-126910126743999) true = box27970_9_gram35_right := by decide +kernel

private def box27970_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram35_left.bind (run row27970Orientation.signs 10 0x61b363b996839183b083809163b498b391b343b1))).map Grid.toRows)
private def box27970_9_gram36_run0 : Option (Grid 12) := box27970_9_gram36_run0Rows.map Grid.ofRows
private theorem box27970_9_gram36_run0_eq : (box27970_9_gram35_left.bind (run row27970Orientation.signs 10 0x61b363b996839183b083809163b498b391b343b1)) = box27970_9_gram36_run0 := by decide +kernel

private theorem box27970_9_gram36_run : box27970_9_gram35_left.bind (run row27970Orientation.signs 10 0x61b363b996839183b083809163b498b391b343b1) = box27970_9_gram36_run0 :=
  box27970_9_gram36_run0_eq

private def box27970_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram36_run0 0 0 1 11 (59483270786604) false).map Grid.toRows)
private def box27970_9_gram36_left : Option (Grid 12) := box27970_9_gram36_leftRows.map Grid.ofRows
private theorem box27970_9_gram36_left_eq : splitChild? row27970Orientation.signs box27970_9_gram36_run0 0 0 1 11 (59483270786604) false = box27970_9_gram36_left := by decide +kernel

private def box27970_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram36_run0 0 0 1 11 (59483270786604) true).map Grid.toRows)
private def box27970_9_gram36_right : Option (Grid 12) := box27970_9_gram36_rightRows.map Grid.ofRows
private theorem box27970_9_gram36_right_eq : splitChild? row27970Orientation.signs box27970_9_gram36_run0 0 0 1 11 (59483270786604) true = box27970_9_gram36_right := by decide +kernel

private def box27970_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram36_left.bind (run row27970Orientation.signs 32 0xa053a062a281a871827121b0a3b960b9b2a6a89596b471b4a194ba74a87495b381939083a25360b252b1a791b7819781b261534194b021b03270a3b971b480b470b497a4a194ba7491b39083527385b184b143b1b781b261534194b091b03270a74073b843b8a09585b475b471b461b480b470b481b3908384b164b143b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram37_run0 : Option (Grid 12) := box27970_9_gram37_run0Rows.map Grid.ofRows
private theorem box27970_9_gram37_run0_eq : (box27970_9_gram36_left.bind (run row27970Orientation.signs 32 0xa053a062a281a871827121b0a3b960b9b2a6a89596b471b4a194ba74a87495b381939083a25360b252b1a791b7819781b261534194b021b03270a3b971b480b470b497a4a194ba7491b39083527385b184b143b1b781b261534194b091b03270a74073b843b8a09585b475b471b461b480b470b481b3908384b164b143b180b150b140b1b781b451b031)) = box27970_9_gram37_run0 := by decide +kernel

private def box27970_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram37_run0.bind (run row27970Orientation.signs 32 0xa053a062a281a871827121b0a3b960b9b2a6a89596b471b4a194ba74a87495b381939083a25360b252b1a791b7819781b261534194b021b03270a3b971b480b470b497a4a194ba7491b3))).map Grid.toRows)
private def box27970_9_gram37_run32 : Option (Grid 12) := box27970_9_gram37_run32Rows.map Grid.ofRows
private theorem box27970_9_gram37_run32_eq : (box27970_9_gram37_run0.bind (run row27970Orientation.signs 32 0xa053a062a281a871827121b0a3b960b9b2a6a89596b471b4a194ba74a87495b381939083a25360b252b1a791b7819781b261534194b021b03270a3b971b480b470b497a4a194ba7491b3)) = box27970_9_gram37_run32 := by decide +kernel

private def box27970_9_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram37_run32.bind (run row27970Orientation.signs 5 0xa053a062a281a8718271))).map Grid.toRows)
private def box27970_9_gram37_run64 : Option (Grid 12) := box27970_9_gram37_run64Rows.map Grid.ofRows
private theorem box27970_9_gram37_run64_eq : (box27970_9_gram37_run32.bind (run row27970Orientation.signs 5 0xa053a062a281a8718271)) = box27970_9_gram37_run64 := by decide +kernel

private theorem box27970_9_gram37_run : box27970_9_gram36_left.bind (run row27970Orientation.signs 69 0xa053a062a281a871827121b0a3b960b9b2a6a89596b471b4a194ba74a87495b381939083a25360b252b1a791b7819781b261534194b021b03270a3b971b480b470b497a4a194ba7491b39083527385b184b143b1b781b261534194b091b03270a74073b843b8a09585b475b471b461b480b470b481b3908384b164b143b180b150b140b1b781b451b031) = box27970_9_gram37_run64 :=
  run_from_eq row27970Orientation.signs 32 37 0xa053a062a281a871827121b0a3b960b9b2a6a89596b471b4a194ba74a87495b381939083a25360b252b1a791b7819781b261534194b021b03270a3b971b480b470b497a4a194ba7491b39083527385b184b143b1b781b261534194b091b03270a74073b843b8a09585b475b471b461b480b470b481b3908384b164b143b180b150b140b1b781b451b031 box27970_9_gram37_run0_eq (run_from_eq row27970Orientation.signs 32 5 0xa053a062a281a871827121b0a3b960b9b2a6a89596b471b4a194ba74a87495b381939083a25360b252b1a791b7819781b261534194b021b03270a3b971b480b470b497a4a194ba7491b3 box27970_9_gram37_run32_eq (box27970_9_gram37_run64_eq))

def box27970_9_gram37 : Tree 12 := .close 69 0xa053a062a281a871827121b0a3b960b9b2a6a89596b471b4a194ba74a87495b381939083a25360b252b1a791b7819781b261534194b021b03270a3b971b480b470b497a4a194ba7491b39083527385b184b143b1b781b261534194b091b03270a74073b843b8a09585b475b471b461b480b470b481b3908384b164b143b180b150b140b1b781b451b031
private theorem box27970_9_gram37_checked : box27970_9_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram37_run (by decide +kernel)

private def box27970_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram36_right.bind (run row27970Orientation.signs 32 0x90a4a06294a0a25360b2a062b26132502130a3b960b952b6ba7496b365b35273a25360b2a7919781b26194b0325063b952b6a39561b497a4a19465b3819396839083527350b140b1534194b0a74073b843b8a09575b463b491b361b380b3b083908343b180b170b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram38_run0 : Option (Grid 12) := box27970_9_gram38_run0Rows.map Grid.ofRows
private theorem box27970_9_gram38_run0_eq : (box27970_9_gram36_right.bind (run row27970Orientation.signs 32 0x90a4a06294a0a25360b2a062b26132502130a3b960b952b6ba7496b365b35273a25360b2a7919781b26194b0325063b952b6a39561b497a4a19465b3819396839083527350b140b1534194b0a74073b843b8a09575b463b491b361b380b3b083908343b180b170b150b140b1b781b451b031)) = box27970_9_gram38_run0 := by decide +kernel

private def box27970_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram38_run0.bind (run row27970Orientation.signs 25 0x90a4a06294a0a25360b2a062b26132502130a3b960b952b6ba7496b365b35273a25360b2a7919781b26194b0325063b952b6))).map Grid.toRows)
private def box27970_9_gram38_run32 : Option (Grid 12) := box27970_9_gram38_run32Rows.map Grid.ofRows
private theorem box27970_9_gram38_run32_eq : (box27970_9_gram38_run0.bind (run row27970Orientation.signs 25 0x90a4a06294a0a25360b2a062b26132502130a3b960b952b6ba7496b365b35273a25360b2a7919781b26194b0325063b952b6)) = box27970_9_gram38_run32 := by decide +kernel

private theorem box27970_9_gram38_run : box27970_9_gram36_right.bind (run row27970Orientation.signs 57 0x90a4a06294a0a25360b2a062b26132502130a3b960b952b6ba7496b365b35273a25360b2a7919781b26194b0325063b952b6a39561b497a4a19465b3819396839083527350b140b1534194b0a74073b843b8a09575b463b491b361b380b3b083908343b180b170b150b140b1b781b451b031) = box27970_9_gram38_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0x90a4a06294a0a25360b2a062b26132502130a3b960b952b6ba7496b365b35273a25360b2a7919781b26194b0325063b952b6a39561b497a4a19465b3819396839083527350b140b1534194b0a74073b843b8a09575b463b491b361b380b3b083908343b180b170b150b140b1b781b451b031 box27970_9_gram38_run0_eq (box27970_9_gram38_run32_eq)

def box27970_9_gram38 : Tree 12 := .close 57 0x90a4a06294a0a25360b2a062b26132502130a3b960b952b6ba7496b365b35273a25360b2a7919781b26194b0325063b952b6a39561b497a4a19465b3819396839083527350b140b1534194b0a74073b843b8a09575b463b491b361b380b3b083908343b180b170b150b140b1b781b451b031
private theorem box27970_9_gram38_checked : box27970_9_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram38_run (by decide +kernel)

def box27970_9_gram36 : Tree 12 := .split 10 0x61b363b996839183b083809163b498b391b343b1 1 11 (59483270786604) box27970_9_gram37 box27970_9_gram38
private theorem box27970_9_gram36_checked : box27970_9_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram36_run box27970_9_gram36_left_eq box27970_9_gram36_right_eq box27970_9_gram37_checked box27970_9_gram38_checked

private def box27970_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram35_right.bind (run row27970Orientation.signs 32 0x40636372607276b160b1b78161b0327073b871b470b4607276b170b1b78171b461b464b1b78171b461b38193b78163b971b491b3968340b1b781b03191b863b498b381b3b04343b1))).map Grid.toRows)
private def box27970_9_gram39_run0 : Option (Grid 12) := box27970_9_gram39_run0Rows.map Grid.ofRows
private theorem box27970_9_gram39_run0_eq : (box27970_9_gram35_right.bind (run row27970Orientation.signs 32 0x40636372607276b160b1b78161b0327073b871b470b4607276b170b1b78171b461b464b1b78171b461b38193b78163b971b491b3968340b1b781b03191b863b498b381b3b04343b1)) = box27970_9_gram39_run0 := by decide +kernel

private def box27970_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram39_run0.bind (run row27970Orientation.signs 4 0x40636372607276b1))).map Grid.toRows)
private def box27970_9_gram39_run32 : Option (Grid 12) := box27970_9_gram39_run32Rows.map Grid.ofRows
private theorem box27970_9_gram39_run32_eq : (box27970_9_gram39_run0.bind (run row27970Orientation.signs 4 0x40636372607276b1)) = box27970_9_gram39_run32 := by decide +kernel

private theorem box27970_9_gram39_run : box27970_9_gram35_right.bind (run row27970Orientation.signs 36 0x40636372607276b160b1b78161b0327073b871b470b4607276b170b1b78171b461b464b1b78171b461b38193b78163b971b491b3968340b1b781b03191b863b498b381b3b04343b1) = box27970_9_gram39_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0x40636372607276b160b1b78161b0327073b871b470b4607276b170b1b78171b461b464b1b78171b461b38193b78163b971b491b3968340b1b781b03191b863b498b381b3b04343b1 box27970_9_gram39_run0_eq (box27970_9_gram39_run32_eq)

def box27970_9_gram39 : Tree 12 := .close 36 0x40636372607276b160b1b78161b0327073b871b470b4607276b170b1b78171b461b464b1b78171b461b38193b78163b971b491b3968340b1b781b03191b863b498b381b3b04343b1
private theorem box27970_9_gram39_checked : box27970_9_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram39_run (by decide +kernel)

def box27970_9_gram35 : Tree 12 := .split 3 0x43b8b451b031 3 11 (-126910126743999) box27970_9_gram36 box27970_9_gram39
private theorem box27970_9_gram35_checked : box27970_9_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram35_run box27970_9_gram35_left_eq box27970_9_gram35_right_eq box27970_9_gram36_checked box27970_9_gram39_checked

private def box27970_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram34_right.bind (run row27970Orientation.signs 27 0x61b4b274527364b173b875b461b3b083b781827142b063b9a39571b480b49683b083b781534143b863b471b480b484b143b1b451b031))).map Grid.toRows)
private def box27970_9_gram40_run0 : Option (Grid 12) := box27970_9_gram40_run0Rows.map Grid.ofRows
private theorem box27970_9_gram40_run0_eq : (box27970_9_gram34_right.bind (run row27970Orientation.signs 27 0x61b4b274527364b173b875b461b3b083b781827142b063b9a39571b480b49683b083b781534143b863b471b480b484b143b1b451b031)) = box27970_9_gram40_run0 := by decide +kernel

private theorem box27970_9_gram40_run : box27970_9_gram34_right.bind (run row27970Orientation.signs 27 0x61b4b274527364b173b875b461b3b083b781827142b063b9a39571b480b49683b083b781534143b863b471b480b484b143b1b451b031) = box27970_9_gram40_run0 :=
  box27970_9_gram40_run0_eq

private def box27970_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram40_run0 0 0 3 11 (-126910126743999) false).map Grid.toRows)
private def box27970_9_gram40_left : Option (Grid 12) := box27970_9_gram40_leftRows.map Grid.ofRows
private theorem box27970_9_gram40_left_eq : splitChild? row27970Orientation.signs box27970_9_gram40_run0 0 0 3 11 (-126910126743999) false = box27970_9_gram40_left := by decide +kernel

private def box27970_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram40_run0 0 0 3 11 (-126910126743999) true).map Grid.toRows)
private def box27970_9_gram40_right : Option (Grid 12) := box27970_9_gram40_rightRows.map Grid.ofRows
private theorem box27970_9_gram40_right_eq : splitChild? row27970Orientation.signs box27970_9_gram40_run0 0 0 3 11 (-126910126743999) true = box27970_9_gram40_right := by decide +kernel

private def box27970_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram40_left.bind (run row27970Orientation.signs 32 0x94b094a040a990a4a062a2b1b261ba90219060b992a6a09592b461b4a19496b364b361b3ba93a25360b2a06294b0325063b960b952b6a395b27465b396839183b08390835273a25350b15341403142b063b973b843b863b498b352b391b380b39683b08360b263b143b180b1b031))).map Grid.toRows)
private def box27970_9_gram41_run0 : Option (Grid 12) := box27970_9_gram41_run0Rows.map Grid.ofRows
private theorem box27970_9_gram41_run0_eq : (box27970_9_gram40_left.bind (run row27970Orientation.signs 32 0x94b094a040a990a4a062a2b1b261ba90219060b992a6a09592b461b4a19496b364b361b3ba93a25360b2a06294b0325063b960b952b6a395b27465b396839183b08390835273a25350b15341403142b063b973b843b863b498b352b391b380b39683b08360b263b143b180b1b031)) = box27970_9_gram41_run0 := by decide +kernel

private def box27970_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram41_run0.bind (run row27970Orientation.signs 23 0x94b094a040a990a4a062a2b1b261ba90219060b992a6a09592b461b4a19496b364b361b3ba93a25360b2a06294b0))).map Grid.toRows)
private def box27970_9_gram41_run32 : Option (Grid 12) := box27970_9_gram41_run32Rows.map Grid.ofRows
private theorem box27970_9_gram41_run32_eq : (box27970_9_gram41_run0.bind (run row27970Orientation.signs 23 0x94b094a040a990a4a062a2b1b261ba90219060b992a6a09592b461b4a19496b364b361b3ba93a25360b2a06294b0)) = box27970_9_gram41_run32 := by decide +kernel

private theorem box27970_9_gram41_run : box27970_9_gram40_left.bind (run row27970Orientation.signs 55 0x94b094a040a990a4a062a2b1b261ba90219060b992a6a09592b461b4a19496b364b361b3ba93a25360b2a06294b0325063b960b952b6a395b27465b396839183b08390835273a25350b15341403142b063b973b843b863b498b352b391b380b39683b08360b263b143b180b1b031) = box27970_9_gram41_run32 :=
  run_from_eq row27970Orientation.signs 32 23 0x94b094a040a990a4a062a2b1b261ba90219060b992a6a09592b461b4a19496b364b361b3ba93a25360b2a06294b0325063b960b952b6a395b27465b396839183b08390835273a25350b15341403142b063b973b843b863b498b352b391b380b39683b08360b263b143b180b1b031 box27970_9_gram41_run0_eq (box27970_9_gram41_run32_eq)

def box27970_9_gram41 : Tree 12 := .close 55 0x94b094a040a990a4a062a2b1b261ba90219060b992a6a09592b461b4a19496b364b361b3ba93a25360b2a06294b0325063b960b952b6a395b27465b396839183b08390835273a25350b15341403142b063b973b843b863b498b352b391b380b39683b08360b263b143b180b1b031
private theorem box27970_9_gram41_checked : box27970_9_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram41_run (by decide +kernel)

private def box27970_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram40_right.bind (run row27970Orientation.signs 11 0x52b665b3b083809163b985939683918343b898b391b3))).map Grid.toRows)
private def box27970_9_gram42_run0 : Option (Grid 12) := box27970_9_gram42_run0Rows.map Grid.ofRows
private theorem box27970_9_gram42_run0_eq : (box27970_9_gram40_right.bind (run row27970Orientation.signs 11 0x52b665b3b083809163b985939683918343b898b391b3)) = box27970_9_gram42_run0 := by decide +kernel

private theorem box27970_9_gram42_run : box27970_9_gram40_right.bind (run row27970Orientation.signs 11 0x52b665b3b083809163b985939683918343b898b391b3) = box27970_9_gram42_run0 :=
  box27970_9_gram42_run0_eq

private def box27970_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram42_run0 0 0 1 11 (73949616356480) false).map Grid.toRows)
private def box27970_9_gram42_left : Option (Grid 12) := box27970_9_gram42_leftRows.map Grid.ofRows
private theorem box27970_9_gram42_left_eq : splitChild? row27970Orientation.signs box27970_9_gram42_run0 0 0 1 11 (73949616356480) false = box27970_9_gram42_left := by decide +kernel

private def box27970_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram42_run0 0 0 1 11 (73949616356480) true).map Grid.toRows)
private def box27970_9_gram42_right : Option (Grid 12) := box27970_9_gram42_rightRows.map Grid.ofRows
private theorem box27970_9_gram42_right_eq : splitChild? row27970Orientation.signs box27970_9_gram42_run0 0 0 1 11 (73949616356480) true = box27970_9_gram42_right := by decide +kernel

private def box27970_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b094a0ba90b2a6ba74a253a0625273a25360b294b03270a74060b973b8a395a09575b470b4b27495b39083527370b1b781534142b071b480b481b384b143b150b140b1b451b031))).map Grid.toRows)
private def box27970_9_gram43_run0 : Option (Grid 12) := box27970_9_gram43_run0Rows.map Grid.ofRows
private theorem box27970_9_gram43_run0_eq : (box27970_9_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b094a0ba90b2a6ba74a253a0625273a25360b294b03270a74060b973b8a395a09575b470b4b27495b39083527370b1b781534142b071b480b481b384b143b150b140b1b451b031)) = box27970_9_gram43_run0 := by decide +kernel

private def box27970_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram43_run0.bind (run row27970Orientation.signs 6 0x90a4a062a2b094a0ba90b2a6))).map Grid.toRows)
private def box27970_9_gram43_run32 : Option (Grid 12) := box27970_9_gram43_run32Rows.map Grid.ofRows
private theorem box27970_9_gram43_run32_eq : (box27970_9_gram43_run0.bind (run row27970Orientation.signs 6 0x90a4a062a2b094a0ba90b2a6)) = box27970_9_gram43_run32 := by decide +kernel

private theorem box27970_9_gram43_run : box27970_9_gram42_left.bind (run row27970Orientation.signs 38 0x90a4a062a2b094a0ba90b2a6ba74a253a0625273a25360b294b03270a74060b973b8a395a09575b470b4b27495b39083527370b1b781534142b071b480b481b384b143b150b140b1b451b031) = box27970_9_gram43_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0x90a4a062a2b094a0ba90b2a6ba74a253a0625273a25360b294b03270a74060b973b8a395a09575b470b4b27495b39083527370b1b781534142b071b480b481b384b143b150b140b1b451b031 box27970_9_gram43_run0_eq (box27970_9_gram43_run32_eq)

def box27970_9_gram43 : Tree 12 := .close 38 0x90a4a062a2b094a0ba90b2a6ba74a253a0625273a25360b294b03270a74060b973b8a395a09575b470b4b27495b39083527370b1b781534142b071b480b481b384b143b150b140b1b451b031
private theorem box27970_9_gram43_checked : box27970_9_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram43_run (by decide +kernel)

private def box27970_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram42_right.bind (run row27970Orientation.signs 32 0xa094a062a2b1b26194b094a0ba902190925060a952b692a6a095a18465b361b3a863a253925360b2a06250b192818271b2612190325063b960b952b692a6a89592b471b496b395b365b3a1b385939683b0839083a25360b2b261534140313250a3b994b843b8528775b463b461b4ba5464b391b361b380b384b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram44_run0 : Option (Grid 12) := box27970_9_gram44_run0Rows.map Grid.ofRows
private theorem box27970_9_gram44_run0_eq : (box27970_9_gram42_right.bind (run row27970Orientation.signs 32 0xa094a062a2b1b26194b094a0ba902190925060a952b692a6a095a18465b361b3a863a253925360b2a06250b192818271b2612190325063b960b952b692a6a89592b471b496b395b365b3a1b385939683b0839083a25360b2b261534140313250a3b994b843b8528775b463b461b4ba5464b391b361b380b384b143b150b1b781b451b031)) = box27970_9_gram44_run0 := by decide +kernel

private def box27970_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram44_run0.bind (run row27970Orientation.signs 32 0xa094a062a2b1b26194b094a0ba902190925060a952b692a6a095a18465b361b3a863a253925360b2a06250b192818271b2612190325063b960b952b692a6a89592b471b4))).map Grid.toRows)
private def box27970_9_gram44_run32 : Option (Grid 12) := box27970_9_gram44_run32Rows.map Grid.ofRows
private theorem box27970_9_gram44_run32_eq : (box27970_9_gram44_run0.bind (run row27970Orientation.signs 32 0xa094a062a2b1b26194b094a0ba902190925060a952b692a6a095a18465b361b3a863a253925360b2a06250b192818271b2612190325063b960b952b692a6a89592b471b4)) = box27970_9_gram44_run32 := by decide +kernel

private def box27970_9_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram44_run32.bind (run row27970Orientation.signs 2 0xa094a062))).map Grid.toRows)
private def box27970_9_gram44_run64 : Option (Grid 12) := box27970_9_gram44_run64Rows.map Grid.ofRows
private theorem box27970_9_gram44_run64_eq : (box27970_9_gram44_run32.bind (run row27970Orientation.signs 2 0xa094a062)) = box27970_9_gram44_run64 := by decide +kernel

private theorem box27970_9_gram44_run : box27970_9_gram42_right.bind (run row27970Orientation.signs 66 0xa094a062a2b1b26194b094a0ba902190925060a952b692a6a095a18465b361b3a863a253925360b2a06250b192818271b2612190325063b960b952b692a6a89592b471b496b395b365b3a1b385939683b0839083a25360b2b261534140313250a3b994b843b8528775b463b461b4ba5464b391b361b380b384b143b150b1b781b451b031) = box27970_9_gram44_run64 :=
  run_from_eq row27970Orientation.signs 32 34 0xa094a062a2b1b26194b094a0ba902190925060a952b692a6a095a18465b361b3a863a253925360b2a06250b192818271b2612190325063b960b952b692a6a89592b471b496b395b365b3a1b385939683b0839083a25360b2b261534140313250a3b994b843b8528775b463b461b4ba5464b391b361b380b384b143b150b1b781b451b031 box27970_9_gram44_run0_eq (run_from_eq row27970Orientation.signs 32 2 0xa094a062a2b1b26194b094a0ba902190925060a952b692a6a095a18465b361b3a863a253925360b2a06250b192818271b2612190325063b960b952b692a6a89592b471b4 box27970_9_gram44_run32_eq (box27970_9_gram44_run64_eq))

def box27970_9_gram44 : Tree 12 := .close 66 0xa094a062a2b1b26194b094a0ba902190925060a952b692a6a095a18465b361b3a863a253925360b2a06250b192818271b2612190325063b960b952b692a6a89592b471b496b395b365b3a1b385939683b0839083a25360b2b261534140313250a3b994b843b8528775b463b461b4ba5464b391b361b380b384b143b150b1b781b451b031
private theorem box27970_9_gram44_checked : box27970_9_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram44_run (by decide +kernel)

def box27970_9_gram42 : Tree 12 := .split 11 0x52b665b3b083809163b985939683918343b898b391b3 1 11 (73949616356480) box27970_9_gram43 box27970_9_gram44
private theorem box27970_9_gram42_checked : box27970_9_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram42_run box27970_9_gram42_left_eq box27970_9_gram42_right_eq box27970_9_gram43_checked box27970_9_gram44_checked

def box27970_9_gram40 : Tree 12 := .split 27 0x61b4b274527364b173b875b461b3b083b781827142b063b9a39571b480b49683b083b781534143b863b471b480b484b143b1b451b031 3 11 (-126910126743999) box27970_9_gram41 box27970_9_gram42
private theorem box27970_9_gram40_checked : box27970_9_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram40_run box27970_9_gram40_left_eq box27970_9_gram40_right_eq box27970_9_gram41_checked box27970_9_gram42_checked

def box27970_9_gram34 : Tree 12 := .split 2 0xa89398b3 1 11 (66716443571542) box27970_9_gram35 box27970_9_gram40
private theorem box27970_9_gram34_checked : box27970_9_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram34_run box27970_9_gram34_left_eq box27970_9_gram34_right_eq box27970_9_gram35_checked box27970_9_gram40_checked

def box27970_9_gram30 : Tree 12 := .split 2 0xb781b451 3 11 (-138420428953119) box27970_9_gram31 box27970_9_gram34
theorem box27970_9_gram30_checked : box27970_9_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram30_run box27970_9_gram30_left_eq box27970_9_gram30_right_eq box27970_9_gram31_checked box27970_9_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
