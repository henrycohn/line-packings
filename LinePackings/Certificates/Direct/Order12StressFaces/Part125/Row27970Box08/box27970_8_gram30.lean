module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds

/-! # Gram checks for row 27970 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram12_right.bind (run row27970Orientation.signs 1 0xb781))).map Grid.toRows)
private def box27970_8_gram30_run0 : Option (Grid 12) := box27970_8_gram30_run0Rows.map Grid.ofRows
private theorem box27970_8_gram30_run0_eq : (box27970_8_gram12_right.bind (run row27970Orientation.signs 1 0xb781)) = box27970_8_gram30_run0 := by decide +kernel

private theorem box27970_8_gram30_run : box27970_8_gram12_right.bind (run row27970Orientation.signs 1 0xb781) = box27970_8_gram30_run0 :=
  box27970_8_gram30_run0_eq

private def box27970_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram30_run0 0 0 3 11 (-137782141837352) false).map Grid.toRows)
private def box27970_8_gram30_left : Option (Grid 12) := box27970_8_gram30_leftRows.map Grid.ofRows
private theorem box27970_8_gram30_left_eq : splitChild? row27970Orientation.signs box27970_8_gram30_run0 0 0 3 11 (-137782141837352) false = box27970_8_gram30_left := by decide +kernel

private def box27970_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram30_run0 0 0 3 11 (-137782141837352) true).map Grid.toRows)
private def box27970_8_gram30_right : Option (Grid 12) := box27970_8_gram30_rightRows.map Grid.ofRows
private theorem box27970_8_gram30_right_eq : splitChild? row27970Orientation.signs box27970_8_gram30_run0 0 0 3 11 (-137782141837352) true = box27970_8_gram30_right := by decide +kernel

private def box27970_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram30_left.bind (run row27970Orientation.signs 7 0x9183b083809197b873b898b391b3))).map Grid.toRows)
private def box27970_8_gram31_run0 : Option (Grid 12) := box27970_8_gram31_run0Rows.map Grid.ofRows
private theorem box27970_8_gram31_run0_eq : (box27970_8_gram30_left.bind (run row27970Orientation.signs 7 0x9183b083809197b873b898b391b3)) = box27970_8_gram31_run0 := by decide +kernel

private theorem box27970_8_gram31_run : box27970_8_gram30_left.bind (run row27970Orientation.signs 7 0x9183b083809197b873b898b391b3) = box27970_8_gram31_run0 :=
  box27970_8_gram31_run0_eq

private def box27970_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram31_run0 0 0 1 11 (66538557062295) false).map Grid.toRows)
private def box27970_8_gram31_left : Option (Grid 12) := box27970_8_gram31_leftRows.map Grid.ofRows
private theorem box27970_8_gram31_left_eq : splitChild? row27970Orientation.signs box27970_8_gram31_run0 0 0 1 11 (66538557062295) false = box27970_8_gram31_left := by decide +kernel

private def box27970_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram31_run0 0 0 1 11 (66538557062295) true).map Grid.toRows)
private def box27970_8_gram31_right : Option (Grid 12) := box27970_8_gram31_rightRows.map Grid.ofRows
private theorem box27970_8_gram31_right_eq : splitChild? row27970Orientation.signs box27970_8_gram31_run0 0 0 1 11 (66538557062295) true = box27970_8_gram31_right := by decide +kernel

private def box27970_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram31_left.bind (run row27970Orientation.signs 32 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b38193968391839083527384b164b150b140b1a791b7819781534194b0325063b952b680b497a4a19498b365b391b361b3819396839183b0839083527343b150b140b1a7919781b341534194b063b943b896b463b480b497a4a19498b391b3b08343b140b1b34194b0a74043b875b470b4b083a05384b143b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram32_run0 : Option (Grid 12) := box27970_8_gram32_run0Rows.map Grid.ofRows
private theorem box27970_8_gram32_run0_eq : (box27970_8_gram31_left.bind (run row27970Orientation.signs 32 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b38193968391839083527384b164b150b140b1a791b7819781534194b0325063b952b680b497a4a19498b365b391b361b3819396839183b0839083527343b150b140b1a7919781b341534194b063b943b896b463b480b497a4a19498b391b3b08343b140b1b34194b0a74043b875b470b4b083a05384b143b180b150b140b1b781b451b031)) = box27970_8_gram32_run0 := by decide +kernel

private def box27970_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram32_run0.bind (run row27970Orientation.signs 32 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b38193968391839083527384b164b150b140b1a791b7819781534194b0325063b952b680b497a4a19498b365b391b361b3819396839183b0839083527343b150b140b1a791))).map Grid.toRows)
private def box27970_8_gram32_run32 : Option (Grid 12) := box27970_8_gram32_run32Rows.map Grid.ofRows
private theorem box27970_8_gram32_run32_eq : (box27970_8_gram32_run0.bind (run row27970Orientation.signs 32 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b38193968391839083527384b164b150b140b1a791b7819781534194b0325063b952b680b497a4a19498b365b391b361b3819396839183b0839083527343b150b140b1a791)) = box27970_8_gram32_run32 := by decide +kernel

private def box27970_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram32_run32.bind (run row27970Orientation.signs 32 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b381939683))).map Grid.toRows)
private def box27970_8_gram32_run64 : Option (Grid 12) := box27970_8_gram32_run64Rows.map Grid.ofRows
private theorem box27970_8_gram32_run64_eq : (box27970_8_gram32_run32.bind (run row27970Orientation.signs 32 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b381939683)) = box27970_8_gram32_run64 := by decide +kernel

private def box27970_8_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram32_run64.bind (run row27970Orientation.signs 30 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b4))).map Grid.toRows)
private def box27970_8_gram32_run96 : Option (Grid 12) := box27970_8_gram32_run96Rows.map Grid.ofRows
private theorem box27970_8_gram32_run96_eq : (box27970_8_gram32_run64.bind (run row27970Orientation.signs 30 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b4)) = box27970_8_gram32_run96 := by decide +kernel

private theorem box27970_8_gram32_run : box27970_8_gram31_left.bind (run row27970Orientation.signs 126 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b38193968391839083527384b164b150b140b1a791b7819781534194b0325063b952b680b497a4a19498b365b391b361b3819396839183b0839083527343b150b140b1a7919781b341534194b063b943b896b463b480b497a4a19498b391b3b08343b140b1b34194b0a74043b875b470b4b083a05384b143b180b150b140b1b781b451b031) = box27970_8_gram32_run96 :=
  run_from_eq row27970Orientation.signs 32 94 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b38193968391839083527384b164b150b140b1a791b7819781534194b0325063b952b680b497a4a19498b365b391b361b3819396839183b0839083527343b150b140b1a7919781b341534194b063b943b896b463b480b497a4a19498b391b3b08343b140b1b34194b0a74043b875b470b4b083a05384b143b180b150b140b1b781b451b031 box27970_8_gram32_run0_eq (run_from_eq row27970Orientation.signs 32 62 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b38193968391839083527384b164b150b140b1a791b7819781534194b0325063b952b680b497a4a19498b365b391b361b3819396839183b0839083527343b150b140b1a791 box27970_8_gram32_run32_eq (run_from_eq row27970Orientation.signs 32 30 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b381939683 box27970_8_gram32_run64_eq (box27970_8_gram32_run96_eq)))

def box27970_8_gram32 : Tree 12 := .close 126 0xa310a3b9a1b4a053a062a2b1b261a1b0ba90a350ba402130a3b960a932a661b4ba7450a3a253a05360b2a06264b1a791b26132502130a3b952b661b497a4a194ba7465b361b3908360835273a25360b264b1a7919781b261803194b032502130a3b963b973b852b675b461b480b497a4a194ba7465b361b38193968391839083527384b164b150b140b1a791b7819781534194b0325063b952b680b497a4a19498b365b391b361b3819396839183b0839083527343b150b140b1a7919781b341534194b063b943b896b463b480b497a4a19498b391b3b08343b140b1b34194b0a74043b875b470b4b083a05384b143b180b150b140b1b781b451b031
private theorem box27970_8_gram32_checked : box27970_8_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram32_run (by decide +kernel)

private def box27970_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram31_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_8_gram33_run0 : Option (Grid 12) := box27970_8_gram33_run0Rows.map Grid.ofRows
private theorem box27970_8_gram33_run0_eq : (box27970_8_gram31_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_8_gram33_run0 := by decide +kernel

private theorem box27970_8_gram33_run : box27970_8_gram31_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_8_gram33_run0 :=
  box27970_8_gram33_run0_eq

def box27970_8_gram33 : Tree 12 := .close 1 0xb031
private theorem box27970_8_gram33_checked : box27970_8_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram33_run (by decide +kernel)

def box27970_8_gram31 : Tree 12 := .split 7 0x9183b083809197b873b898b391b3 1 11 (66538557062295) box27970_8_gram32 box27970_8_gram33
private theorem box27970_8_gram31_checked : box27970_8_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram31_run box27970_8_gram31_left_eq box27970_8_gram31_right_eq box27970_8_gram32_checked box27970_8_gram33_checked

private def box27970_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram30_right.bind (run row27970Orientation.signs 2 0xa89398b3))).map Grid.toRows)
private def box27970_8_gram34_run0 : Option (Grid 12) := box27970_8_gram34_run0Rows.map Grid.ofRows
private theorem box27970_8_gram34_run0_eq : (box27970_8_gram30_right.bind (run row27970Orientation.signs 2 0xa89398b3)) = box27970_8_gram34_run0 := by decide +kernel

private theorem box27970_8_gram34_run : box27970_8_gram30_right.bind (run row27970Orientation.signs 2 0xa89398b3) = box27970_8_gram34_run0 :=
  box27970_8_gram34_run0_eq

private def box27970_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram34_run0 0 0 1 11 (66538557062295) false).map Grid.toRows)
private def box27970_8_gram34_left : Option (Grid 12) := box27970_8_gram34_leftRows.map Grid.ofRows
private theorem box27970_8_gram34_left_eq : splitChild? row27970Orientation.signs box27970_8_gram34_run0 0 0 1 11 (66538557062295) false = box27970_8_gram34_left := by decide +kernel

private def box27970_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram34_run0 0 0 1 11 (66538557062295) true).map Grid.toRows)
private def box27970_8_gram34_right : Option (Grid 12) := box27970_8_gram34_rightRows.map Grid.ofRows
private theorem box27970_8_gram34_right_eq : splitChild? row27970Orientation.signs box27970_8_gram34_run0 0 0 1 11 (66538557062295) true = box27970_8_gram34_right := by decide +kernel

private def box27970_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram34_left.bind (run row27970Orientation.signs 4 0x43b875b4b451b031))).map Grid.toRows)
private def box27970_8_gram35_run0 : Option (Grid 12) := box27970_8_gram35_run0Rows.map Grid.ofRows
private theorem box27970_8_gram35_run0_eq : (box27970_8_gram34_left.bind (run row27970Orientation.signs 4 0x43b875b4b451b031)) = box27970_8_gram35_run0 := by decide +kernel

private theorem box27970_8_gram35_run : box27970_8_gram34_left.bind (run row27970Orientation.signs 4 0x43b875b4b451b031) = box27970_8_gram35_run0 :=
  box27970_8_gram35_run0_eq

private def box27970_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram35_run0 0 0 3 11 (-126227031093426) false).map Grid.toRows)
private def box27970_8_gram35_left : Option (Grid 12) := box27970_8_gram35_leftRows.map Grid.ofRows
private theorem box27970_8_gram35_left_eq : splitChild? row27970Orientation.signs box27970_8_gram35_run0 0 0 3 11 (-126227031093426) false = box27970_8_gram35_left := by decide +kernel

private def box27970_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram35_run0 0 0 3 11 (-126227031093426) true).map Grid.toRows)
private def box27970_8_gram35_right : Option (Grid 12) := box27970_8_gram35_rightRows.map Grid.ofRows
private theorem box27970_8_gram35_right_eq : splitChild? row27970Orientation.signs box27970_8_gram35_run0 0 0 3 11 (-126227031093426) true = box27970_8_gram35_right := by decide +kernel

private def box27970_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram35_left.bind (run row27970Orientation.signs 11 0x61b3b083809163b981939683918363b498b391b343b1))).map Grid.toRows)
private def box27970_8_gram36_run0 : Option (Grid 12) := box27970_8_gram36_run0Rows.map Grid.ofRows
private theorem box27970_8_gram36_run0_eq : (box27970_8_gram35_left.bind (run row27970Orientation.signs 11 0x61b3b083809163b981939683918363b498b391b343b1)) = box27970_8_gram36_run0 := by decide +kernel

private theorem box27970_8_gram36_run : box27970_8_gram35_left.bind (run row27970Orientation.signs 11 0x61b3b083809163b981939683918363b498b391b343b1) = box27970_8_gram36_run0 :=
  box27970_8_gram36_run0_eq

private def box27970_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram36_run0 0 0 1 11 (59153969951594) false).map Grid.toRows)
private def box27970_8_gram36_left : Option (Grid 12) := box27970_8_gram36_leftRows.map Grid.ofRows
private theorem box27970_8_gram36_left_eq : splitChild? row27970Orientation.signs box27970_8_gram36_run0 0 0 1 11 (59153969951594) false = box27970_8_gram36_left := by decide +kernel

private def box27970_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram36_run0 0 0 1 11 (59153969951594) true).map Grid.toRows)
private def box27970_8_gram36_right : Option (Grid 12) := box27970_8_gram36_rightRows.map Grid.ofRows
private theorem box27970_8_gram36_right_eq : splitChild? row27970Orientation.signs box27970_8_gram36_run0 0 0 1 11 (59153969951594) true = box27970_8_gram36_right := by decide +kernel

private def box27970_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram36_left.bind (run row27970Orientation.signs 32 0x20a660b4b074b06464a3a253a053a0726072706276b1a791b78197815341a23121b03270a3b963b960b971b470b497a4a194ba7491b396839083527343b1b781b261534194b091b03270a740431073b8a09575b463b471b461b480b470b481b3908364b143b152b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram37_run0 : Option (Grid 12) := box27970_8_gram37_run0Rows.map Grid.ofRows
private theorem box27970_8_gram37_run0_eq : (box27970_8_gram36_left.bind (run row27970Orientation.signs 32 0x20a660b4b074b06464a3a253a053a0726072706276b1a791b78197815341a23121b03270a3b963b960b971b470b497a4a194ba7491b396839083527343b1b781b261534194b091b03270a740431073b8a09575b463b471b461b480b470b481b3908364b143b152b180b150b140b1b781b451b031)) = box27970_8_gram37_run0 := by decide +kernel

private def box27970_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram37_run0.bind (run row27970Orientation.signs 26 0x20a660b4b074b06464a3a253a053a0726072706276b1a791b78197815341a23121b03270a3b963b960b971b470b497a4a194ba74))).map Grid.toRows)
private def box27970_8_gram37_run32 : Option (Grid 12) := box27970_8_gram37_run32Rows.map Grid.ofRows
private theorem box27970_8_gram37_run32_eq : (box27970_8_gram37_run0.bind (run row27970Orientation.signs 26 0x20a660b4b074b06464a3a253a053a0726072706276b1a791b78197815341a23121b03270a3b963b960b971b470b497a4a194ba74)) = box27970_8_gram37_run32 := by decide +kernel

private theorem box27970_8_gram37_run : box27970_8_gram36_left.bind (run row27970Orientation.signs 58 0x20a660b4b074b06464a3a253a053a0726072706276b1a791b78197815341a23121b03270a3b963b960b971b470b497a4a194ba7491b396839083527343b1b781b261534194b091b03270a740431073b8a09575b463b471b461b480b470b481b3908364b143b152b180b150b140b1b781b451b031) = box27970_8_gram37_run32 :=
  run_from_eq row27970Orientation.signs 32 26 0x20a660b4b074b06464a3a253a053a0726072706276b1a791b78197815341a23121b03270a3b963b960b971b470b497a4a194ba7491b396839083527343b1b781b261534194b091b03270a740431073b8a09575b463b471b461b480b470b481b3908364b143b152b180b150b140b1b781b451b031 box27970_8_gram37_run0_eq (box27970_8_gram37_run32_eq)

def box27970_8_gram37 : Tree 12 := .close 58 0x20a660b4b074b06464a3a253a053a0726072706276b1a791b78197815341a23121b03270a3b963b960b971b470b497a4a194ba7491b396839083527343b1b781b261534194b091b03270a740431073b8a09575b463b471b461b480b470b481b3908364b143b152b180b150b140b1b781b451b031
private theorem box27970_8_gram37_checked : box27970_8_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram37_run (by decide +kernel)

private def box27970_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram36_right.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b094a0ba9060b9b2a6ba74ba939083a253a05360b2a062a7919781b26132502130a3b952b671b480b497a4a194ba7465b361b35273a25360b284b1a791b7819781b26194b0325063b960b952b671b461b497a4a19465b3819396839083527364b150b140b1534194b0a740a3b973b843b8a09575b463b4ba5491b361b380b3b083908384b143b180b170b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram38_run0 : Option (Grid 12) := box27970_8_gram38_run0Rows.map Grid.ofRows
private theorem box27970_8_gram38_run0_eq : (box27970_8_gram36_right.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b094a0ba9060b9b2a6ba74ba939083a253a05360b2a062a7919781b26132502130a3b952b671b480b497a4a194ba7465b361b35273a25360b284b1a791b7819781b26194b0325063b960b952b671b461b497a4a19465b3819396839083527364b150b140b1534194b0a740a3b973b843b8a09575b463b4ba5491b361b380b3b083908384b143b180b170b150b140b1b781b451b031)) = box27970_8_gram38_run0 := by decide +kernel

private def box27970_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram38_run0.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b094a0ba9060b9b2a6ba74ba939083a253a05360b2a062a7919781b26132502130a3b952b671b480b497a4a194ba7465b361b35273a25360b284b1a791b7819781b26194b0325063b960b952b671b461b497a4a194))).map Grid.toRows)
private def box27970_8_gram38_run32 : Option (Grid 12) := box27970_8_gram38_run32Rows.map Grid.ofRows
private theorem box27970_8_gram38_run32_eq : (box27970_8_gram38_run0.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b094a0ba9060b9b2a6ba74ba939083a253a05360b2a062a7919781b26132502130a3b952b671b480b497a4a194ba7465b361b35273a25360b284b1a791b7819781b26194b0325063b960b952b671b461b497a4a194)) = box27970_8_gram38_run32 := by decide +kernel

private def box27970_8_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram38_run32.bind (run row27970Orientation.signs 14 0x90a4a06294b0a2b094a0ba9060b9b2a6ba74ba939083a253a05360b2))).map Grid.toRows)
private def box27970_8_gram38_run64 : Option (Grid 12) := box27970_8_gram38_run64Rows.map Grid.ofRows
private theorem box27970_8_gram38_run64_eq : (box27970_8_gram38_run32.bind (run row27970Orientation.signs 14 0x90a4a06294b0a2b094a0ba9060b9b2a6ba74ba939083a253a05360b2)) = box27970_8_gram38_run64 := by decide +kernel

private theorem box27970_8_gram38_run : box27970_8_gram36_right.bind (run row27970Orientation.signs 78 0x90a4a06294b0a2b094a0ba9060b9b2a6ba74ba939083a253a05360b2a062a7919781b26132502130a3b952b671b480b497a4a194ba7465b361b35273a25360b284b1a791b7819781b26194b0325063b960b952b671b461b497a4a19465b3819396839083527364b150b140b1534194b0a740a3b973b843b8a09575b463b4ba5491b361b380b3b083908384b143b180b170b150b140b1b781b451b031) = box27970_8_gram38_run64 :=
  run_from_eq row27970Orientation.signs 32 46 0x90a4a06294b0a2b094a0ba9060b9b2a6ba74ba939083a253a05360b2a062a7919781b26132502130a3b952b671b480b497a4a194ba7465b361b35273a25360b284b1a791b7819781b26194b0325063b960b952b671b461b497a4a19465b3819396839083527364b150b140b1534194b0a740a3b973b843b8a09575b463b4ba5491b361b380b3b083908384b143b180b170b150b140b1b781b451b031 box27970_8_gram38_run0_eq (run_from_eq row27970Orientation.signs 32 14 0x90a4a06294b0a2b094a0ba9060b9b2a6ba74ba939083a253a05360b2a062a7919781b26132502130a3b952b671b480b497a4a194ba7465b361b35273a25360b284b1a791b7819781b26194b0325063b960b952b671b461b497a4a194 box27970_8_gram38_run32_eq (box27970_8_gram38_run64_eq))

def box27970_8_gram38 : Tree 12 := .close 78 0x90a4a06294b0a2b094a0ba9060b9b2a6ba74ba939083a253a05360b2a062a7919781b26132502130a3b952b671b480b497a4a194ba7465b361b35273a25360b284b1a791b7819781b26194b0325063b960b952b671b461b497a4a19465b3819396839083527364b150b140b1534194b0a740a3b973b843b8a09575b463b4ba5491b361b380b3b083908384b143b180b170b150b140b1b781b451b031
private theorem box27970_8_gram38_checked : box27970_8_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram38_run (by decide +kernel)

def box27970_8_gram36 : Tree 12 := .split 11 0x61b3b083809163b981939683918363b498b391b343b1 1 11 (59153969951594) box27970_8_gram37 box27970_8_gram38
private theorem box27970_8_gram36_checked : box27970_8_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram36_run box27970_8_gram36_left_eq box27970_8_gram36_right_eq box27970_8_gram37_checked box27970_8_gram38_checked

private def box27970_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram35_right.bind (run row27970Orientation.signs 32 0x106363726172607276b1b781762161b021b03270762060b9b2a671b470b4ba749083a253607276b180b170b1b781a781327073b8a89571b461b470b4a87461b381935273a14385b175b164b152b160b1b7813270a74063b973b8a395a09571b461b470b495b391b361b385939683908384b153b180b150b140b1b7815341b03163b991b896b463b498b394b381b3b04343b1))).map Grid.toRows)
private def box27970_8_gram39_run0 : Option (Grid 12) := box27970_8_gram39_run0Rows.map Grid.ofRows
private theorem box27970_8_gram39_run0_eq : (box27970_8_gram35_right.bind (run row27970Orientation.signs 32 0x106363726172607276b1b781762161b021b03270762060b9b2a671b470b4ba749083a253607276b180b170b1b781a781327073b8a89571b461b470b4a87461b381935273a14385b175b164b152b160b1b7813270a74063b973b8a395a09571b461b470b495b391b361b385939683908384b153b180b150b140b1b7815341b03163b991b896b463b498b394b381b3b04343b1)) = box27970_8_gram39_run0 := by decide +kernel

private def box27970_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram39_run0.bind (run row27970Orientation.signs 32 0x106363726172607276b1b781762161b021b03270762060b9b2a671b470b4ba749083a253607276b180b170b1b781a781327073b8a89571b461b470b4a87461b381935273a14385b175b164b152b160b1b781))).map Grid.toRows)
private def box27970_8_gram39_run32 : Option (Grid 12) := box27970_8_gram39_run32Rows.map Grid.ofRows
private theorem box27970_8_gram39_run32_eq : (box27970_8_gram39_run0.bind (run row27970Orientation.signs 32 0x106363726172607276b1b781762161b021b03270762060b9b2a671b470b4ba749083a253607276b180b170b1b781a781327073b8a89571b461b470b4a87461b381935273a14385b175b164b152b160b1b781)) = box27970_8_gram39_run32 := by decide +kernel

private def box27970_8_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram39_run32.bind (run row27970Orientation.signs 9 0x106363726172607276b1b781762161b021b0))).map Grid.toRows)
private def box27970_8_gram39_run64 : Option (Grid 12) := box27970_8_gram39_run64Rows.map Grid.ofRows
private theorem box27970_8_gram39_run64_eq : (box27970_8_gram39_run32.bind (run row27970Orientation.signs 9 0x106363726172607276b1b781762161b021b0)) = box27970_8_gram39_run64 := by decide +kernel

private theorem box27970_8_gram39_run : box27970_8_gram35_right.bind (run row27970Orientation.signs 73 0x106363726172607276b1b781762161b021b03270762060b9b2a671b470b4ba749083a253607276b180b170b1b781a781327073b8a89571b461b470b4a87461b381935273a14385b175b164b152b160b1b7813270a74063b973b8a395a09571b461b470b495b391b361b385939683908384b153b180b150b140b1b7815341b03163b991b896b463b498b394b381b3b04343b1) = box27970_8_gram39_run64 :=
  run_from_eq row27970Orientation.signs 32 41 0x106363726172607276b1b781762161b021b03270762060b9b2a671b470b4ba749083a253607276b180b170b1b781a781327073b8a89571b461b470b4a87461b381935273a14385b175b164b152b160b1b7813270a74063b973b8a395a09571b461b470b495b391b361b385939683908384b153b180b150b140b1b7815341b03163b991b896b463b498b394b381b3b04343b1 box27970_8_gram39_run0_eq (run_from_eq row27970Orientation.signs 32 9 0x106363726172607276b1b781762161b021b03270762060b9b2a671b470b4ba749083a253607276b180b170b1b781a781327073b8a89571b461b470b4a87461b381935273a14385b175b164b152b160b1b781 box27970_8_gram39_run32_eq (box27970_8_gram39_run64_eq))

def box27970_8_gram39 : Tree 12 := .close 73 0x106363726172607276b1b781762161b021b03270762060b9b2a671b470b4ba749083a253607276b180b170b1b781a781327073b8a89571b461b470b4a87461b381935273a14385b175b164b152b160b1b7813270a74063b973b8a395a09571b461b470b495b391b361b385939683908384b153b180b150b140b1b7815341b03163b991b896b463b498b394b381b3b04343b1
private theorem box27970_8_gram39_checked : box27970_8_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram39_run (by decide +kernel)

def box27970_8_gram35 : Tree 12 := .split 4 0x43b875b4b451b031 3 11 (-126227031093426) box27970_8_gram36 box27970_8_gram39
private theorem box27970_8_gram35_checked : box27970_8_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram35_run box27970_8_gram35_left_eq box27970_8_gram35_right_eq box27970_8_gram36_checked box27970_8_gram39_checked

private def box27970_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram34_right.bind (run row27970Orientation.signs 15 0xb08375b480b4b7818271403143b863b471b484b143b1b781b451b051b031))).map Grid.toRows)
private def box27970_8_gram40_run0 : Option (Grid 12) := box27970_8_gram40_run0Rows.map Grid.ofRows
private theorem box27970_8_gram40_run0_eq : (box27970_8_gram34_right.bind (run row27970Orientation.signs 15 0xb08375b480b4b7818271403143b863b471b484b143b1b781b451b051b031)) = box27970_8_gram40_run0 := by decide +kernel

private theorem box27970_8_gram40_run : box27970_8_gram34_right.bind (run row27970Orientation.signs 15 0xb08375b480b4b7818271403143b863b471b484b143b1b781b451b051b031) = box27970_8_gram40_run0 :=
  box27970_8_gram40_run0_eq

private def box27970_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram40_run0 0 0 3 11 (-126227031093426) false).map Grid.toRows)
private def box27970_8_gram40_left : Option (Grid 12) := box27970_8_gram40_leftRows.map Grid.ofRows
private theorem box27970_8_gram40_left_eq : splitChild? row27970Orientation.signs box27970_8_gram40_run0 0 0 3 11 (-126227031093426) false = box27970_8_gram40_left := by decide +kernel

private def box27970_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram40_run0 0 0 3 11 (-126227031093426) true).map Grid.toRows)
private def box27970_8_gram40_right : Option (Grid 12) := box27970_8_gram40_rightRows.map Grid.ofRows
private theorem box27970_8_gram40_right_eq : splitChild? row27970Orientation.signs box27970_8_gram40_run0 0 0 3 11 (-126227031093426) true = box27970_8_gram40_right := by decide +kernel

private def box27970_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram40_left.bind (run row27970Orientation.signs 32 0x109391838192907270918271972121909250923092a65273a2533250a3b952b697a4ba7496b365b350b1a791978163b997a4a194819396839183b08390835273a753534194b073b843b863b498b391b380b3b083908343b180b1b031))).map Grid.toRows)
private def box27970_8_gram41_run0 : Option (Grid 12) := box27970_8_gram41_run0Rows.map Grid.ofRows
private theorem box27970_8_gram41_run0_eq : (box27970_8_gram40_left.bind (run row27970Orientation.signs 32 0x109391838192907270918271972121909250923092a65273a2533250a3b952b697a4ba7496b365b350b1a791978163b997a4a194819396839183b08390835273a753534194b073b843b863b498b391b380b3b083908343b180b1b031)) = box27970_8_gram41_run0 := by decide +kernel

private def box27970_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram41_run0.bind (run row27970Orientation.signs 14 0x109391838192907270918271972121909250923092a65273a2533250))).map Grid.toRows)
private def box27970_8_gram41_run32 : Option (Grid 12) := box27970_8_gram41_run32Rows.map Grid.ofRows
private theorem box27970_8_gram41_run32_eq : (box27970_8_gram41_run0.bind (run row27970Orientation.signs 14 0x109391838192907270918271972121909250923092a65273a2533250)) = box27970_8_gram41_run32 := by decide +kernel

private theorem box27970_8_gram41_run : box27970_8_gram40_left.bind (run row27970Orientation.signs 46 0x109391838192907270918271972121909250923092a65273a2533250a3b952b697a4ba7496b365b350b1a791978163b997a4a194819396839183b08390835273a753534194b073b843b863b498b391b380b3b083908343b180b1b031) = box27970_8_gram41_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0x109391838192907270918271972121909250923092a65273a2533250a3b952b697a4ba7496b365b350b1a791978163b997a4a194819396839183b08390835273a753534194b073b843b863b498b391b380b3b083908343b180b1b031 box27970_8_gram41_run0_eq (box27970_8_gram41_run32_eq)

def box27970_8_gram41 : Tree 12 := .close 46 0x109391838192907270918271972121909250923092a65273a2533250a3b952b697a4ba7496b365b350b1a791978163b997a4a194819396839183b08390835273a753534194b073b843b863b498b391b380b3b083908343b180b1b031
private theorem box27970_8_gram41_checked : box27970_8_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram41_run (by decide +kernel)

private def box27970_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram40_right.bind (run row27970Orientation.signs 12 0x52b665b3b083a86363b9a895a39585939683534198b391b3))).map Grid.toRows)
private def box27970_8_gram42_run0 : Option (Grid 12) := box27970_8_gram42_run0Rows.map Grid.ofRows
private theorem box27970_8_gram42_run0_eq : (box27970_8_gram40_right.bind (run row27970Orientation.signs 12 0x52b665b3b083a86363b9a895a39585939683534198b391b3)) = box27970_8_gram42_run0 := by decide +kernel

private theorem box27970_8_gram42_run : box27970_8_gram40_right.bind (run row27970Orientation.signs 12 0x52b665b3b083a86363b9a895a39585939683534198b391b3) = box27970_8_gram42_run0 :=
  box27970_8_gram42_run0_eq

private def box27970_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram42_run0 0 0 1 11 (73923144172995) false).map Grid.toRows)
private def box27970_8_gram42_left : Option (Grid 12) := box27970_8_gram42_leftRows.map Grid.ofRows
private theorem box27970_8_gram42_left_eq : splitChild? row27970Orientation.signs box27970_8_gram42_run0 0 0 1 11 (73923144172995) false = box27970_8_gram42_left := by decide +kernel

private def box27970_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram42_run0 0 0 1 11 (73923144172995) true).map Grid.toRows)
private def box27970_8_gram42_right : Option (Grid 12) := box27970_8_gram42_rightRows.map Grid.ofRows
private theorem box27970_8_gram42_right_eq : splitChild? row27970Orientation.signs box27970_8_gram42_run0 0 0 1 11 (73923144172995) true = box27970_8_gram42_right := by decide +kernel

private def box27970_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b0ba90b2a6ba74ba93a25360b2a0623270a74060b9b2a6a395a095ba7495b390835273a25370b1a791b7819781534191b03270a3b997b873b8528775b471b480b470b4a184ba5481b39083a14384b143b180b170b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram43_run0 : Option (Grid 12) := box27970_8_gram43_run0Rows.map Grid.ofRows
private theorem box27970_8_gram43_run0_eq : (box27970_8_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b0ba90b2a6ba74ba93a25360b2a0623270a74060b9b2a6a395a095ba7495b390835273a25370b1a791b7819781534191b03270a3b997b873b8528775b471b480b470b4a184ba5481b39083a14384b143b180b170b150b140b1b781b451b031)) = box27970_8_gram43_run0 := by decide +kernel

private def box27970_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram43_run0.bind (run row27970Orientation.signs 19 0x90a4a06294b0a2b0ba90b2a6ba74ba93a25360b2a0623270a74060b9b2a6a395a095ba7495b3))).map Grid.toRows)
private def box27970_8_gram43_run32 : Option (Grid 12) := box27970_8_gram43_run32Rows.map Grid.ofRows
private theorem box27970_8_gram43_run32_eq : (box27970_8_gram43_run0.bind (run row27970Orientation.signs 19 0x90a4a06294b0a2b0ba90b2a6ba74ba93a25360b2a0623270a74060b9b2a6a395a095ba7495b3)) = box27970_8_gram43_run32 := by decide +kernel

private theorem box27970_8_gram43_run : box27970_8_gram42_left.bind (run row27970Orientation.signs 51 0x90a4a06294b0a2b0ba90b2a6ba74ba93a25360b2a0623270a74060b9b2a6a395a095ba7495b390835273a25370b1a791b7819781534191b03270a3b997b873b8528775b471b480b470b4a184ba5481b39083a14384b143b180b170b150b140b1b781b451b031) = box27970_8_gram43_run32 :=
  run_from_eq row27970Orientation.signs 32 19 0x90a4a06294b0a2b0ba90b2a6ba74ba93a25360b2a0623270a74060b9b2a6a395a095ba7495b390835273a25370b1a791b7819781534191b03270a3b997b873b8528775b471b480b470b4a184ba5481b39083a14384b143b180b170b150b140b1b781b451b031 box27970_8_gram43_run0_eq (box27970_8_gram43_run32_eq)

def box27970_8_gram43 : Tree 12 := .close 51 0x90a4a06294b0a2b0ba90b2a6ba74ba93a25360b2a0623270a74060b9b2a6a395a095ba7495b390835273a25370b1a791b7819781534191b03270a3b997b873b8528775b471b480b470b4a184ba5481b39083a14384b143b180b170b150b140b1b781b451b031
private theorem box27970_8_gram43_checked : box27970_8_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram43_run (by decide +kernel)

private def box27970_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram42_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b26194b094a0ba9021909253a05360b2a06250b19281b261219060b952b692a692b4a18495b365b3a1b39683b08390835273a863a25360b2b2615341403194b0a3b973b843b85287a89575b463b461b4ba5464b391b361b380b3b083908385b184b143b180b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram44_run0 : Option (Grid 12) := box27970_8_gram44_run0Rows.map Grid.ofRows
private theorem box27970_8_gram44_run0_eq : (box27970_8_gram42_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b26194b094a0ba9021909253a05360b2a06250b19281b261219060b952b692a692b4a18495b365b3a1b39683b08390835273a863a25360b2b2615341403194b0a3b973b843b85287a89575b463b461b4ba5464b391b361b380b3b083908385b184b143b180b1b781b451b031)) = box27970_8_gram44_run0 := by decide +kernel

private def box27970_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram44_run0.bind (run row27970Orientation.signs 25 0x90a4a062a2b1b26194b094a0ba9021909253a05360b2a06250b19281b261219060b952b692a692b4a18495b365b3a1b39683))).map Grid.toRows)
private def box27970_8_gram44_run32 : Option (Grid 12) := box27970_8_gram44_run32Rows.map Grid.ofRows
private theorem box27970_8_gram44_run32_eq : (box27970_8_gram44_run0.bind (run row27970Orientation.signs 25 0x90a4a062a2b1b26194b094a0ba9021909253a05360b2a06250b19281b261219060b952b692a692b4a18495b365b3a1b39683)) = box27970_8_gram44_run32 := by decide +kernel

private theorem box27970_8_gram44_run : box27970_8_gram42_right.bind (run row27970Orientation.signs 57 0x90a4a062a2b1b26194b094a0ba9021909253a05360b2a06250b19281b261219060b952b692a692b4a18495b365b3a1b39683b08390835273a863a25360b2b2615341403194b0a3b973b843b85287a89575b463b461b4ba5464b391b361b380b3b083908385b184b143b180b1b781b451b031) = box27970_8_gram44_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0x90a4a062a2b1b26194b094a0ba9021909253a05360b2a06250b19281b261219060b952b692a692b4a18495b365b3a1b39683b08390835273a863a25360b2b2615341403194b0a3b973b843b85287a89575b463b461b4ba5464b391b361b380b3b083908385b184b143b180b1b781b451b031 box27970_8_gram44_run0_eq (box27970_8_gram44_run32_eq)

def box27970_8_gram44 : Tree 12 := .close 57 0x90a4a062a2b1b26194b094a0ba9021909253a05360b2a06250b19281b261219060b952b692a692b4a18495b365b3a1b39683b08390835273a863a25360b2b2615341403194b0a3b973b843b85287a89575b463b461b4ba5464b391b361b380b3b083908385b184b143b180b1b781b451b031
private theorem box27970_8_gram44_checked : box27970_8_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram44_run (by decide +kernel)

def box27970_8_gram42 : Tree 12 := .split 12 0x52b665b3b083a86363b9a895a39585939683534198b391b3 1 11 (73923144172995) box27970_8_gram43 box27970_8_gram44
private theorem box27970_8_gram42_checked : box27970_8_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram42_run box27970_8_gram42_left_eq box27970_8_gram42_right_eq box27970_8_gram43_checked box27970_8_gram44_checked

def box27970_8_gram40 : Tree 12 := .split 15 0xb08375b480b4b7818271403143b863b471b484b143b1b781b451b051b031 3 11 (-126227031093426) box27970_8_gram41 box27970_8_gram42
private theorem box27970_8_gram40_checked : box27970_8_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram40_run box27970_8_gram40_left_eq box27970_8_gram40_right_eq box27970_8_gram41_checked box27970_8_gram42_checked

def box27970_8_gram34 : Tree 12 := .split 2 0xa89398b3 1 11 (66538557062295) box27970_8_gram35 box27970_8_gram40
private theorem box27970_8_gram34_checked : box27970_8_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram34_run box27970_8_gram34_left_eq box27970_8_gram34_right_eq box27970_8_gram35_checked box27970_8_gram40_checked

def box27970_8_gram30 : Tree 12 := .split 1 0xb781 3 11 (-137782141837352) box27970_8_gram31 box27970_8_gram34
theorem box27970_8_gram30_checked : box27970_8_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram30_run box27970_8_gram30_left_eq box27970_8_gram30_right_eq box27970_8_gram31_checked box27970_8_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
