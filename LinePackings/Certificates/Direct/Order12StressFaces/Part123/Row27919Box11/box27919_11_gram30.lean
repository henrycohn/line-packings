module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

/-! # Gram checks for row 27919 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram22_right.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_11_gram30_run0 : Option (Grid 12) := box27919_11_gram30_run0Rows.map Grid.ofRows
private theorem box27919_11_gram30_run0_eq : (box27919_11_gram22_right.bind (run row27919Orientation.signs 1 0x5471)) = box27919_11_gram30_run0 := by decide +kernel

private theorem box27919_11_gram30_run : box27919_11_gram22_right.bind (run row27919Orientation.signs 1 0x5471) = box27919_11_gram30_run0 :=
  box27919_11_gram30_run0_eq

private def box27919_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram30_run0 0 0 3 7 (36897709758287) false).map Grid.toRows)
private def box27919_11_gram30_left : Option (Grid 12) := box27919_11_gram30_leftRows.map Grid.ofRows
private theorem box27919_11_gram30_left_eq : splitChild? row27919Orientation.signs box27919_11_gram30_run0 0 0 3 7 (36897709758287) false = box27919_11_gram30_left := by decide +kernel

private def box27919_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram30_run0 0 0 3 7 (36897709758287) true).map Grid.toRows)
private def box27919_11_gram30_right : Option (Grid 12) := box27919_11_gram30_rightRows.map Grid.ofRows
private theorem box27919_11_gram30_right_eq : splitChild? row27919Orientation.signs box27919_11_gram30_run0 0 0 3 7 (36897709758287) true = box27919_11_gram30_right := by decide +kernel

private def box27919_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram30_left.bind (run row27919Orientation.signs 1 0x8541))).map Grid.toRows)
private def box27919_11_gram31_run0 : Option (Grid 12) := box27919_11_gram31_run0Rows.map Grid.ofRows
private theorem box27919_11_gram31_run0_eq : (box27919_11_gram30_left.bind (run row27919Orientation.signs 1 0x8541)) = box27919_11_gram31_run0 := by decide +kernel

private theorem box27919_11_gram31_run : box27919_11_gram30_left.bind (run row27919Orientation.signs 1 0x8541) = box27919_11_gram31_run0 :=
  box27919_11_gram31_run0_eq

private def box27919_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram31_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27919_11_gram31_left : Option (Grid 12) := box27919_11_gram31_leftRows.map Grid.ofRows
private theorem box27919_11_gram31_left_eq : splitChild? row27919Orientation.signs box27919_11_gram31_run0 0 0 1 7 (-81468816110441) false = box27919_11_gram31_left := by decide +kernel

private def box27919_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram31_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27919_11_gram31_right : Option (Grid 12) := box27919_11_gram31_rightRows.map Grid.ofRows
private theorem box27919_11_gram31_right_eq : splitChild? row27919Orientation.signs box27919_11_gram31_run0 0 0 1 7 (-81468816110441) true = box27919_11_gram31_right := by decide +kernel

private def box27919_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram31_left.bind (run row27919Orientation.signs 24 0x63b99673763263b9b3529681b37561849873527391739853975376536152b78185715341327063878173547143717031))).map Grid.toRows)
private def box27919_11_gram32_run0 : Option (Grid 12) := box27919_11_gram32_run0Rows.map Grid.ofRows
private theorem box27919_11_gram32_run0_eq : (box27919_11_gram31_left.bind (run row27919Orientation.signs 24 0x63b99673763263b9b3529681b37561849873527391739853975376536152b78185715341327063878173547143717031)) = box27919_11_gram32_run0 := by decide +kernel

private theorem box27919_11_gram32_run : box27919_11_gram31_left.bind (run row27919Orientation.signs 24 0x63b99673763263b9b3529681b37561849873527391739853975376536152b78185715341327063878173547143717031) = box27919_11_gram32_run0 :=
  box27919_11_gram32_run0_eq

private def box27919_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram32_run0 0 0 3 7 (31196840081692) false).map Grid.toRows)
private def box27919_11_gram32_left : Option (Grid 12) := box27919_11_gram32_leftRows.map Grid.ofRows
private theorem box27919_11_gram32_left_eq : splitChild? row27919Orientation.signs box27919_11_gram32_run0 0 0 3 7 (31196840081692) false = box27919_11_gram32_left := by decide +kernel

private def box27919_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram32_run0 0 0 3 7 (31196840081692) true).map Grid.toRows)
private def box27919_11_gram32_right : Option (Grid 12) := box27919_11_gram32_rightRows.map Grid.ofRows
private theorem box27919_11_gram32_right_eq : splitChild? row27919Orientation.signs box27919_11_gram32_run0 0 0 3 7 (31196840081692) true = box27919_11_gram32_right := by decide +kernel

private def box27919_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram32_left.bind (run row27919Orientation.signs 32 0x732032b992a6a295a574a76492537632648163b9b28792a6a796a276b375967382735273617397537632b7815341327063b96387b375b78396738173763243717031))).map Grid.toRows)
private def box27919_11_gram33_run0 : Option (Grid 12) := box27919_11_gram33_run0Rows.map Grid.ofRows
private theorem box27919_11_gram33_run0_eq : (box27919_11_gram32_left.bind (run row27919Orientation.signs 32 0x732032b992a6a295a574a76492537632648163b9b28792a6a796a276b375967382735273617397537632b7815341327063b96387b375b78396738173763243717031)) = box27919_11_gram33_run0 := by decide +kernel

private def box27919_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram33_run0.bind (run row27919Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27919_11_gram33_run32 : Option (Grid 12) := box27919_11_gram33_run32Rows.map Grid.ofRows
private theorem box27919_11_gram33_run32_eq : (box27919_11_gram33_run0.bind (run row27919Orientation.signs 1 0x7320)) = box27919_11_gram33_run32 := by decide +kernel

private theorem box27919_11_gram33_run : box27919_11_gram32_left.bind (run row27919Orientation.signs 33 0x732032b992a6a295a574a76492537632648163b9b28792a6a796a276b375967382735273617397537632b7815341327063b96387b375b78396738173763243717031) = box27919_11_gram33_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x732032b992a6a295a574a76492537632648163b9b28792a6a796a276b375967382735273617397537632b7815341327063b96387b375b78396738173763243717031 box27919_11_gram33_run0_eq (box27919_11_gram33_run32_eq)

def box27919_11_gram33 : Tree 12 := .close 33 0x732032b992a6a295a574a76492537632648163b9b28792a6a796a276b375967382735273617397537632b7815341327063b96387b375b78396738173763243717031
private theorem box27919_11_gram33_checked : box27919_11_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram33_run (by decide +kernel)

private def box27919_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram32_right.bind (run row27919Orientation.signs 26 0x60b26397638792b6a194b084763294316397b287b47582735273917397537632534140313270b785857384738073537143717031))).map Grid.toRows)
private def box27919_11_gram34_run0 : Option (Grid 12) := box27919_11_gram34_run0Rows.map Grid.ofRows
private theorem box27919_11_gram34_run0_eq : (box27919_11_gram32_right.bind (run row27919Orientation.signs 26 0x60b26397638792b6a194b084763294316397b287b47582735273917397537632534140313270b785857384738073537143717031)) = box27919_11_gram34_run0 := by decide +kernel

private theorem box27919_11_gram34_run : box27919_11_gram32_right.bind (run row27919Orientation.signs 26 0x60b26397638792b6a194b084763294316397b287b47582735273917397537632534140313270b785857384738073537143717031) = box27919_11_gram34_run0 :=
  box27919_11_gram34_run0_eq

private def box27919_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram34_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27919_11_gram34_left : Option (Grid 12) := box27919_11_gram34_leftRows.map Grid.ofRows
private theorem box27919_11_gram34_left_eq : splitChild? row27919Orientation.signs box27919_11_gram34_run0 0 0 1 7 (-87066100680975) false = box27919_11_gram34_left := by decide +kernel

private def box27919_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram34_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27919_11_gram34_right : Option (Grid 12) := box27919_11_gram34_rightRows.map Grid.ofRows
private theorem box27919_11_gram34_right_eq : splitChild? row27919Orientation.signs box27919_11_gram34_run0 0 0 1 7 (-87066100680975) true = box27919_11_gram34_right := by decide +kernel

private def box27919_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram34_left.bind (run row27919Orientation.signs 22 0x90a494539053a062a291534150414031a276a194917321736073507397539453925376325471537143717031))).map Grid.toRows)
private def box27919_11_gram35_run0 : Option (Grid 12) := box27919_11_gram35_run0Rows.map Grid.ofRows
private theorem box27919_11_gram35_run0_eq : (box27919_11_gram34_left.bind (run row27919Orientation.signs 22 0x90a494539053a062a291534150414031a276a194917321736073507397539453925376325471537143717031)) = box27919_11_gram35_run0 := by decide +kernel

private theorem box27919_11_gram35_run : box27919_11_gram34_left.bind (run row27919Orientation.signs 22 0x90a494539053a062a291534150414031a276a194917321736073507397539453925376325471537143717031) = box27919_11_gram35_run0 :=
  box27919_11_gram35_run0_eq

def box27919_11_gram35 : Tree 12 := .close 22 0x90a494539053a062a291534150414031a276a194917321736073507397539453925376325471537143717031
private theorem box27919_11_gram35_checked : box27919_11_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram35_run (by decide +kernel)

private def box27919_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram34_right.bind (run row27919Orientation.signs 16 0x32a5a395a295a574a793a59352739253a35253413270a574a791547143717031))).map Grid.toRows)
private def box27919_11_gram36_run0 : Option (Grid 12) := box27919_11_gram36_run0Rows.map Grid.ofRows
private theorem box27919_11_gram36_run0_eq : (box27919_11_gram34_right.bind (run row27919Orientation.signs 16 0x32a5a395a295a574a793a59352739253a35253413270a574a791547143717031)) = box27919_11_gram36_run0 := by decide +kernel

private theorem box27919_11_gram36_run : box27919_11_gram34_right.bind (run row27919Orientation.signs 16 0x32a5a395a295a574a793a59352739253a35253413270a574a791547143717031) = box27919_11_gram36_run0 :=
  box27919_11_gram36_run0_eq

def box27919_11_gram36 : Tree 12 := .close 16 0x32a5a395a295a574a793a59352739253a35253413270a574a791547143717031
private theorem box27919_11_gram36_checked : box27919_11_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram36_run (by decide +kernel)

def box27919_11_gram34 : Tree 12 := .split 26 0x60b26397638792b6a194b084763294316397b287b47582735273917397537632534140313270b785857384738073537143717031 1 7 (-87066100680975) box27919_11_gram35 box27919_11_gram36
private theorem box27919_11_gram34_checked : box27919_11_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram34_run box27919_11_gram34_left_eq box27919_11_gram34_right_eq box27919_11_gram35_checked box27919_11_gram36_checked

def box27919_11_gram32 : Tree 12 := .split 24 0x63b99673763263b9b3529681b37561849873527391739853975376536152b78185715341327063878173547143717031 3 7 (31196840081692) box27919_11_gram33 box27919_11_gram34
private theorem box27919_11_gram32_checked : box27919_11_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram32_run box27919_11_gram32_left_eq box27919_11_gram32_right_eq box27919_11_gram33_checked box27919_11_gram34_checked

private def box27919_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram31_right.bind (run row27919Orientation.signs 24 0x63b96387b352968176819450b3756184987352739173975390536152b781534150414031327081735073547143717031))).map Grid.toRows)
private def box27919_11_gram37_run0 : Option (Grid 12) := box27919_11_gram37_run0Rows.map Grid.ofRows
private theorem box27919_11_gram37_run0_eq : (box27919_11_gram31_right.bind (run row27919Orientation.signs 24 0x63b96387b352968176819450b3756184987352739173975390536152b781534150414031327081735073547143717031)) = box27919_11_gram37_run0 := by decide +kernel

private theorem box27919_11_gram37_run : box27919_11_gram31_right.bind (run row27919Orientation.signs 24 0x63b96387b352968176819450b3756184987352739173975390536152b781534150414031327081735073547143717031) = box27919_11_gram37_run0 :=
  box27919_11_gram37_run0_eq

private def box27919_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram37_run0 0 0 3 7 (31196840081692) false).map Grid.toRows)
private def box27919_11_gram37_left : Option (Grid 12) := box27919_11_gram37_leftRows.map Grid.ofRows
private theorem box27919_11_gram37_left_eq : splitChild? row27919Orientation.signs box27919_11_gram37_run0 0 0 3 7 (31196840081692) false = box27919_11_gram37_left := by decide +kernel

private def box27919_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram37_run0 0 0 3 7 (31196840081692) true).map Grid.toRows)
private def box27919_11_gram37_right : Option (Grid 12) := box27919_11_gram37_rightRows.map Grid.ofRows
private theorem box27919_11_gram37_right_eq : splitChild? row27919Orientation.signs box27919_11_gram37_run0 0 0 3 7 (31196840081692) true = box27919_11_gram37_right := by decide +kernel

private def box27919_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram37_left.bind (run row27919Orientation.signs 32 0xb873b753b3923271213032b9b28792a6a276b375b7839673827397539253b3527632a791b7815341327063b96387b375b175a194b78396735273917397537632437170313270))).map Grid.toRows)
private def box27919_11_gram38_run0 : Option (Grid 12) := box27919_11_gram38_run0Rows.map Grid.ofRows
private theorem box27919_11_gram38_run0_eq : (box27919_11_gram37_left.bind (run row27919Orientation.signs 32 0xb873b753b3923271213032b9b28792a6a276b375b7839673827397539253b3527632a791b7815341327063b96387b375b175a194b78396735273917397537632437170313270)) = box27919_11_gram38_run0 := by decide +kernel

private def box27919_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram38_run0.bind (run row27919Orientation.signs 3 0xb873b753b392))).map Grid.toRows)
private def box27919_11_gram38_run32 : Option (Grid 12) := box27919_11_gram38_run32Rows.map Grid.ofRows
private theorem box27919_11_gram38_run32_eq : (box27919_11_gram38_run0.bind (run row27919Orientation.signs 3 0xb873b753b392)) = box27919_11_gram38_run32 := by decide +kernel

private theorem box27919_11_gram38_run : box27919_11_gram37_left.bind (run row27919Orientation.signs 35 0xb873b753b3923271213032b9b28792a6a276b375b7839673827397539253b3527632a791b7815341327063b96387b375b175a194b78396735273917397537632437170313270) = box27919_11_gram38_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0xb873b753b3923271213032b9b28792a6a276b375b7839673827397539253b3527632a791b7815341327063b96387b375b175a194b78396735273917397537632437170313270 box27919_11_gram38_run0_eq (box27919_11_gram38_run32_eq)

def box27919_11_gram38 : Tree 12 := .close 35 0xb873b753b3923271213032b9b28792a6a276b375b7839673827397539253b3527632a791b7815341327063b96387b375b175a194b78396735273917397537632437170313270
private theorem box27919_11_gram38_checked : box27919_11_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram38_run (by decide +kernel)

private def box27919_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram37_right.bind (run row27919Orientation.signs 32 0xb783b753b392b28792a6a295a574a274a79396739253a3526397638792a6a276a57496737632a7915341423132706397a1949673827352739173217397537632437170313270))).map Grid.toRows)
private def box27919_11_gram39_run0 : Option (Grid 12) := box27919_11_gram39_run0Rows.map Grid.ofRows
private theorem box27919_11_gram39_run0_eq : (box27919_11_gram37_right.bind (run row27919Orientation.signs 32 0xb783b753b392b28792a6a295a574a274a79396739253a3526397638792a6a276a57496737632a7915341423132706397a1949673827352739173217397537632437170313270)) = box27919_11_gram39_run0 := by decide +kernel

private def box27919_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram39_run0.bind (run row27919Orientation.signs 3 0xb783b753b392))).map Grid.toRows)
private def box27919_11_gram39_run32 : Option (Grid 12) := box27919_11_gram39_run32Rows.map Grid.ofRows
private theorem box27919_11_gram39_run32_eq : (box27919_11_gram39_run0.bind (run row27919Orientation.signs 3 0xb783b753b392)) = box27919_11_gram39_run32 := by decide +kernel

private theorem box27919_11_gram39_run : box27919_11_gram37_right.bind (run row27919Orientation.signs 35 0xb783b753b392b28792a6a295a574a274a79396739253a3526397638792a6a276a57496737632a7915341423132706397a1949673827352739173217397537632437170313270) = box27919_11_gram39_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0xb783b753b392b28792a6a295a574a274a79396739253a3526397638792a6a276a57496737632a7915341423132706397a1949673827352739173217397537632437170313270 box27919_11_gram39_run0_eq (box27919_11_gram39_run32_eq)

def box27919_11_gram39 : Tree 12 := .close 35 0xb783b753b392b28792a6a295a574a274a79396739253a3526397638792a6a276a57496737632a7915341423132706397a1949673827352739173217397537632437170313270
private theorem box27919_11_gram39_checked : box27919_11_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram39_run (by decide +kernel)

def box27919_11_gram37 : Tree 12 := .split 24 0x63b96387b352968176819450b3756184987352739173975390536152b781534150414031327081735073547143717031 3 7 (31196840081692) box27919_11_gram38 box27919_11_gram39
private theorem box27919_11_gram37_checked : box27919_11_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram37_run box27919_11_gram37_left_eq box27919_11_gram37_right_eq box27919_11_gram38_checked box27919_11_gram39_checked

def box27919_11_gram31 : Tree 12 := .split 1 0x8541 1 7 (-81468816110441) box27919_11_gram32 box27919_11_gram37
private theorem box27919_11_gram31_checked : box27919_11_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram31_run box27919_11_gram31_left_eq box27919_11_gram31_right_eq box27919_11_gram32_checked box27919_11_gram37_checked

private def box27919_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram30_right.bind (run row27919Orientation.signs 2 0x85418173))).map Grid.toRows)
private def box27919_11_gram40_run0 : Option (Grid 12) := box27919_11_gram40_run0Rows.map Grid.ofRows
private theorem box27919_11_gram40_run0_eq : (box27919_11_gram30_right.bind (run row27919Orientation.signs 2 0x85418173)) = box27919_11_gram40_run0 := by decide +kernel

private theorem box27919_11_gram40_run : box27919_11_gram30_right.bind (run row27919Orientation.signs 2 0x85418173) = box27919_11_gram40_run0 :=
  box27919_11_gram40_run0_eq

private def box27919_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram40_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27919_11_gram40_left : Option (Grid 12) := box27919_11_gram40_leftRows.map Grid.ofRows
private theorem box27919_11_gram40_left_eq : splitChild? row27919Orientation.signs box27919_11_gram40_run0 0 0 1 7 (-81468816110441) false = box27919_11_gram40_left := by decide +kernel

private def box27919_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram40_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27919_11_gram40_right : Option (Grid 12) := box27919_11_gram40_rightRows.map Grid.ofRows
private theorem box27919_11_gram40_right_eq : splitChild? row27919Orientation.signs box27919_11_gram40_run0 0 0 1 7 (-81468816110441) true = box27919_11_gram40_right := by decide +kernel

private def box27919_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram40_left.bind (run row27919Orientation.signs 4 0x5341857154714371))).map Grid.toRows)
private def box27919_11_gram41_run0 : Option (Grid 12) := box27919_11_gram41_run0Rows.map Grid.ofRows
private theorem box27919_11_gram41_run0_eq : (box27919_11_gram40_left.bind (run row27919Orientation.signs 4 0x5341857154714371)) = box27919_11_gram41_run0 := by decide +kernel

private theorem box27919_11_gram41_run : box27919_11_gram40_left.bind (run row27919Orientation.signs 4 0x5341857154714371) = box27919_11_gram41_run0 :=
  box27919_11_gram41_run0_eq

private def box27919_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram41_run0 0 0 3 7 (42598579434882) false).map Grid.toRows)
private def box27919_11_gram41_left : Option (Grid 12) := box27919_11_gram41_leftRows.map Grid.ofRows
private theorem box27919_11_gram41_left_eq : splitChild? row27919Orientation.signs box27919_11_gram41_run0 0 0 3 7 (42598579434882) false = box27919_11_gram41_left := by decide +kernel

private def box27919_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram41_run0 0 0 3 7 (42598579434882) true).map Grid.toRows)
private def box27919_11_gram41_right : Option (Grid 12) := box27919_11_gram41_rightRows.map Grid.ofRows
private theorem box27919_11_gram41_right_eq : splitChild? row27919Orientation.signs box27919_11_gram41_run0 0 0 3 7 (42598579434882) true = box27919_11_gram41_right := by decide +kernel

private def box27919_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram41_left.bind (run row27919Orientation.signs 32 0x6397763263977632639776326397967360b2763263b96387b084b35296817681b38792b6b285b475a19461848273527398536152b7818471943140313270b78598738573917381738073975343717031))).map Grid.toRows)
private def box27919_11_gram42_run0 : Option (Grid 12) := box27919_11_gram42_run0Rows.map Grid.ofRows
private theorem box27919_11_gram42_run0_eq : (box27919_11_gram41_left.bind (run row27919Orientation.signs 32 0x6397763263977632639776326397967360b2763263b96387b084b35296817681b38792b6b285b475a19461848273527398536152b7818471943140313270b78598738573917381738073975343717031)) = box27919_11_gram42_run0 := by decide +kernel

private def box27919_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram42_run0.bind (run row27919Orientation.signs 8 0x63977632639776326397763263979673))).map Grid.toRows)
private def box27919_11_gram42_run32 : Option (Grid 12) := box27919_11_gram42_run32Rows.map Grid.ofRows
private theorem box27919_11_gram42_run32_eq : (box27919_11_gram42_run0.bind (run row27919Orientation.signs 8 0x63977632639776326397763263979673)) = box27919_11_gram42_run32 := by decide +kernel

private theorem box27919_11_gram42_run : box27919_11_gram41_left.bind (run row27919Orientation.signs 40 0x6397763263977632639776326397967360b2763263b96387b084b35296817681b38792b6b285b475a19461848273527398536152b7818471943140313270b78598738573917381738073975343717031) = box27919_11_gram42_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0x6397763263977632639776326397967360b2763263b96387b084b35296817681b38792b6b285b475a19461848273527398536152b7818471943140313270b78598738573917381738073975343717031 box27919_11_gram42_run0_eq (box27919_11_gram42_run32_eq)

private def box27919_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram42_run32 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27919_11_gram42_left : Option (Grid 12) := box27919_11_gram42_leftRows.map Grid.ofRows
private theorem box27919_11_gram42_left_eq : splitChild? row27919Orientation.signs box27919_11_gram42_run32 0 0 1 7 (-87066100680975) false = box27919_11_gram42_left := by decide +kernel

private def box27919_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram42_run32 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27919_11_gram42_right : Option (Grid 12) := box27919_11_gram42_rightRows.map Grid.ofRows
private theorem box27919_11_gram42_right_eq : splitChild? row27919Orientation.signs box27919_11_gram42_run32 0 0 1 7 (-87066100680975) true = box27919_11_gram42_right := by decide +kernel

private def box27919_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram42_left.bind (run row27919Orientation.signs 31 0x32a5a395a574a764a5935273a543a3627632a791a29164815341637032706397a276a1949173817361732173607397539453925376325471537143717031))).map Grid.toRows)
private def box27919_11_gram43_run0 : Option (Grid 12) := box27919_11_gram43_run0Rows.map Grid.ofRows
private theorem box27919_11_gram43_run0_eq : (box27919_11_gram42_left.bind (run row27919Orientation.signs 31 0x32a5a395a574a764a5935273a543a3627632a791a29164815341637032706397a276a1949173817361732173607397539453925376325471537143717031)) = box27919_11_gram43_run0 := by decide +kernel

private theorem box27919_11_gram43_run : box27919_11_gram42_left.bind (run row27919Orientation.signs 31 0x32a5a395a574a764a5935273a543a3627632a791a29164815341637032706397a276a1949173817361732173607397539453925376325471537143717031) = box27919_11_gram43_run0 :=
  box27919_11_gram43_run0_eq

def box27919_11_gram43 : Tree 12 := .close 31 0x32a5a395a574a764a5935273a543a3627632a791a29164815341637032706397a276a1949173817361732173607397539453925376325471537143717031
private theorem box27919_11_gram43_checked : box27919_11_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram43_run (by decide +kernel)

private def box27919_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram42_right.bind (run row27919Orientation.signs 25 0x32a5a395a574a764a793a59352739753a35276326481534132706397a276a5745273817361737632a7915471537143717031))).map Grid.toRows)
private def box27919_11_gram44_run0 : Option (Grid 12) := box27919_11_gram44_run0Rows.map Grid.ofRows
private theorem box27919_11_gram44_run0_eq : (box27919_11_gram42_right.bind (run row27919Orientation.signs 25 0x32a5a395a574a764a793a59352739753a35276326481534132706397a276a5745273817361737632a7915471537143717031)) = box27919_11_gram44_run0 := by decide +kernel

private theorem box27919_11_gram44_run : box27919_11_gram42_right.bind (run row27919Orientation.signs 25 0x32a5a395a574a764a793a59352739753a35276326481534132706397a276a5745273817361737632a7915471537143717031) = box27919_11_gram44_run0 :=
  box27919_11_gram44_run0_eq

def box27919_11_gram44 : Tree 12 := .close 25 0x32a5a395a574a764a793a59352739753a35276326481534132706397a276a5745273817361737632a7915471537143717031
private theorem box27919_11_gram44_checked : box27919_11_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram44_run (by decide +kernel)

def box27919_11_gram42 : Tree 12 := .split 40 0x6397763263977632639776326397967360b2763263b96387b084b35296817681b38792b6b285b475a19461848273527398536152b7818471943140313270b78598738573917381738073975343717031 1 7 (-87066100680975) box27919_11_gram43 box27919_11_gram44
private theorem box27919_11_gram42_checked : box27919_11_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram42_run box27919_11_gram42_left_eq box27919_11_gram42_right_eq box27919_11_gram43_checked box27919_11_gram44_checked

private def box27919_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram41_right.bind (run row27919Orientation.signs 29 0x639776326397763263b99673763263b9b37596817681b387b7856384618498738573917321739853975361528471534132708573817343717031))).map Grid.toRows)
private def box27919_11_gram45_run0 : Option (Grid 12) := box27919_11_gram45_run0Rows.map Grid.ofRows
private theorem box27919_11_gram45_run0_eq : (box27919_11_gram41_right.bind (run row27919Orientation.signs 29 0x639776326397763263b99673763263b9b37596817681b387b7856384618498738573917321739853975361528471534132708573817343717031)) = box27919_11_gram45_run0 := by decide +kernel

private theorem box27919_11_gram45_run : box27919_11_gram41_right.bind (run row27919Orientation.signs 29 0x639776326397763263b99673763263b9b37596817681b387b7856384618498738573917321739853975361528471534132708573817343717031) = box27919_11_gram45_run0 :=
  box27919_11_gram45_run0_eq

private def box27919_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram45_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27919_11_gram45_left : Option (Grid 12) := box27919_11_gram45_leftRows.map Grid.ofRows
private theorem box27919_11_gram45_left_eq : splitChild? row27919Orientation.signs box27919_11_gram45_run0 0 0 1 7 (-87066100680975) false = box27919_11_gram45_left := by decide +kernel

private def box27919_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram45_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27919_11_gram45_right : Option (Grid 12) := box27919_11_gram45_rightRows.map Grid.ofRows
private theorem box27919_11_gram45_right_eq : splitChild? row27919Orientation.signs box27919_11_gram45_run0 0 0 1 7 (-87066100680975) true = box27919_11_gram45_right := by decide +kernel

private def box27919_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram45_left.bind (run row27919Orientation.signs 32 0x412042a992a5a295a574a274a7645273945392537632a791648153414231403163703270639792b6b285a19485735273917381736173217397539453763254715371437182717031))).map Grid.toRows)
private def box27919_11_gram46_run0 : Option (Grid 12) := box27919_11_gram46_run0Rows.map Grid.ofRows
private theorem box27919_11_gram46_run0_eq : (box27919_11_gram45_left.bind (run row27919Orientation.signs 32 0x412042a992a5a295a574a274a7645273945392537632a791648153414231403163703270639792b6b285a19485735273917381736173217397539453763254715371437182717031)) = box27919_11_gram46_run0 := by decide +kernel

private def box27919_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram46_run0.bind (run row27919Orientation.signs 4 0x412042a992a5a295))).map Grid.toRows)
private def box27919_11_gram46_run32 : Option (Grid 12) := box27919_11_gram46_run32Rows.map Grid.ofRows
private theorem box27919_11_gram46_run32_eq : (box27919_11_gram46_run0.bind (run row27919Orientation.signs 4 0x412042a992a5a295)) = box27919_11_gram46_run32 := by decide +kernel

private theorem box27919_11_gram46_run : box27919_11_gram45_left.bind (run row27919Orientation.signs 36 0x412042a992a5a295a574a274a7645273945392537632a791648153414231403163703270639792b6b285a19485735273917381736173217397539453763254715371437182717031) = box27919_11_gram46_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x412042a992a5a295a574a274a7645273945392537632a791648153414231403163703270639792b6b285a19485735273917381736173217397539453763254715371437182717031 box27919_11_gram46_run0_eq (box27919_11_gram46_run32_eq)

def box27919_11_gram46 : Tree 12 := .close 36 0x412042a992a5a295a574a274a7645273945392537632a791648153414231403163703270639792b6b285a19485735273917381736173217397539453763254715371437182717031
private theorem box27919_11_gram46_checked : box27919_11_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram46_run (by decide +kernel)

private def box27919_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram45_right.bind (run row27919Orientation.signs 31 0x53a2a592a35292a6a395a295a574a274a7649673527392537632a791648153414231637032706397a1945273917361739753945376325471537143717031))).map Grid.toRows)
private def box27919_11_gram47_run0 : Option (Grid 12) := box27919_11_gram47_run0Rows.map Grid.ofRows
private theorem box27919_11_gram47_run0_eq : (box27919_11_gram45_right.bind (run row27919Orientation.signs 31 0x53a2a592a35292a6a395a295a574a274a7649673527392537632a791648153414231637032706397a1945273917361739753945376325471537143717031)) = box27919_11_gram47_run0 := by decide +kernel

private theorem box27919_11_gram47_run : box27919_11_gram45_right.bind (run row27919Orientation.signs 31 0x53a2a592a35292a6a395a295a574a274a7649673527392537632a791648153414231637032706397a1945273917361739753945376325471537143717031) = box27919_11_gram47_run0 :=
  box27919_11_gram47_run0_eq

def box27919_11_gram47 : Tree 12 := .close 31 0x53a2a592a35292a6a395a295a574a274a7649673527392537632a791648153414231637032706397a1945273917361739753945376325471537143717031
private theorem box27919_11_gram47_checked : box27919_11_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram47_run (by decide +kernel)

def box27919_11_gram45 : Tree 12 := .split 29 0x639776326397763263b99673763263b9b37596817681b387b7856384618498738573917321739853975361528471534132708573817343717031 1 7 (-87066100680975) box27919_11_gram46 box27919_11_gram47
private theorem box27919_11_gram45_checked : box27919_11_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram45_run box27919_11_gram45_left_eq box27919_11_gram45_right_eq box27919_11_gram46_checked box27919_11_gram47_checked

def box27919_11_gram41 : Tree 12 := .split 4 0x5341857154714371 3 7 (42598579434882) box27919_11_gram42 box27919_11_gram45
private theorem box27919_11_gram41_checked : box27919_11_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram41_run box27919_11_gram41_left_eq box27919_11_gram41_right_eq box27919_11_gram42_checked box27919_11_gram45_checked

private def box27919_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram40_right.bind (run row27919Orientation.signs 8 0x50316152857185415341547143717031))).map Grid.toRows)
private def box27919_11_gram48_run0 : Option (Grid 12) := box27919_11_gram48_run0Rows.map Grid.ofRows
private theorem box27919_11_gram48_run0_eq : (box27919_11_gram40_right.bind (run row27919Orientation.signs 8 0x50316152857185415341547143717031)) = box27919_11_gram48_run0 := by decide +kernel

private theorem box27919_11_gram48_run : box27919_11_gram40_right.bind (run row27919Orientation.signs 8 0x50316152857185415341547143717031) = box27919_11_gram48_run0 :=
  box27919_11_gram48_run0_eq

private def box27919_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram48_run0 0 0 3 7 (42598579434882) false).map Grid.toRows)
private def box27919_11_gram48_left : Option (Grid 12) := box27919_11_gram48_leftRows.map Grid.ofRows
private theorem box27919_11_gram48_left_eq : splitChild? row27919Orientation.signs box27919_11_gram48_run0 0 0 3 7 (42598579434882) false = box27919_11_gram48_left := by decide +kernel

private def box27919_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram48_run0 0 0 3 7 (42598579434882) true).map Grid.toRows)
private def box27919_11_gram48_right : Option (Grid 12) := box27919_11_gram48_rightRows.map Grid.ofRows
private theorem box27919_11_gram48_right_eq : splitChild? row27919Orientation.signs box27919_11_gram48_run0 0 0 3 7 (42598579434882) true = box27919_11_gram48_right := by decide +kernel

private def box27919_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram48_left.bind (run row27919Orientation.signs 32 0x3210219792a532a5a395a295a574a764a793957392739173a592a3529732763264812190639792a6a295a574a274a764a79396736173a352763264816397638792a6a276a574967361737632a79163976387a194967392539053763242315031945063b9b3876387b78585735273917321735073975390537652b352b781968153414031327061849873847352739173817350739753437170313270))).map Grid.toRows)
private def box27919_11_gram49_run0 : Option (Grid 12) := box27919_11_gram49_run0Rows.map Grid.ofRows
private theorem box27919_11_gram49_run0_eq : (box27919_11_gram48_left.bind (run row27919Orientation.signs 32 0x3210219792a532a5a395a295a574a764a793957392739173a592a3529732763264812190639792a6a295a574a274a764a79396736173a352763264816397638792a6a276a574967361737632a79163976387a194967392539053763242315031945063b9b3876387b78585735273917321735073975390537652b352b781968153414031327061849873847352739173817350739753437170313270)) = box27919_11_gram49_run0 := by decide +kernel

private def box27919_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram49_run0.bind (run row27919Orientation.signs 32 0x3210219792a532a5a395a295a574a764a793957392739173a592a3529732763264812190639792a6a295a574a274a764a79396736173a352763264816397638792a6a276a574967361737632a79163976387a1949673925390537632))).map Grid.toRows)
private def box27919_11_gram49_run32 : Option (Grid 12) := box27919_11_gram49_run32Rows.map Grid.ofRows
private theorem box27919_11_gram49_run32_eq : (box27919_11_gram49_run0.bind (run row27919Orientation.signs 32 0x3210219792a532a5a395a295a574a764a793957392739173a592a3529732763264812190639792a6a295a574a274a764a79396736173a352763264816397638792a6a276a574967361737632a79163976387a1949673925390537632)) = box27919_11_gram49_run32 := by decide +kernel

private def box27919_11_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram49_run32.bind (run row27919Orientation.signs 14 0x3210219792a532a5a395a295a574a764a793957392739173a592a352))).map Grid.toRows)
private def box27919_11_gram49_run64 : Option (Grid 12) := box27919_11_gram49_run64Rows.map Grid.ofRows
private theorem box27919_11_gram49_run64_eq : (box27919_11_gram49_run32.bind (run row27919Orientation.signs 14 0x3210219792a532a5a395a295a574a764a793957392739173a592a352)) = box27919_11_gram49_run64 := by decide +kernel

private theorem box27919_11_gram49_run : box27919_11_gram48_left.bind (run row27919Orientation.signs 78 0x3210219792a532a5a395a295a574a764a793957392739173a592a3529732763264812190639792a6a295a574a274a764a79396736173a352763264816397638792a6a276a574967361737632a79163976387a194967392539053763242315031945063b9b3876387b78585735273917321735073975390537652b352b781968153414031327061849873847352739173817350739753437170313270) = box27919_11_gram49_run64 :=
  run_from_eq row27919Orientation.signs 32 46 0x3210219792a532a5a395a295a574a764a793957392739173a592a3529732763264812190639792a6a295a574a274a764a79396736173a352763264816397638792a6a276a574967361737632a79163976387a194967392539053763242315031945063b9b3876387b78585735273917321735073975390537652b352b781968153414031327061849873847352739173817350739753437170313270 box27919_11_gram49_run0_eq (run_from_eq row27919Orientation.signs 32 14 0x3210219792a532a5a395a295a574a764a793957392739173a592a3529732763264812190639792a6a295a574a274a764a79396736173a352763264816397638792a6a276a574967361737632a79163976387a1949673925390537632 box27919_11_gram49_run32_eq (box27919_11_gram49_run64_eq))

def box27919_11_gram49 : Tree 12 := .close 78 0x3210219792a532a5a395a295a574a764a793957392739173a592a3529732763264812190639792a6a295a574a274a764a79396736173a352763264816397638792a6a276a574967361737632a79163976387a194967392539053763242315031945063b9b3876387b78585735273917321735073975390537652b352b781968153414031327061849873847352739173817350739753437170313270
private theorem box27919_11_gram49_checked : box27919_11_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram49_run (by decide +kernel)

private def box27919_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram48_right.bind (run row27919Orientation.signs 32 0x639776326397763263976387b475a1947632b781945063b9b175908396739853b3527632503163b9b387b78598738573527391735073975363727652b352968198715341403132706184987352739173817380739753437170313270))).map Grid.toRows)
private def box27919_11_gram50_run0 : Option (Grid 12) := box27919_11_gram50_run0Rows.map Grid.ofRows
private theorem box27919_11_gram50_run0_eq : (box27919_11_gram48_right.bind (run row27919Orientation.signs 32 0x639776326397763263976387b475a1947632b781945063b9b175908396739853b3527632503163b9b387b78598738573527391735073975363727652b352968198715341403132706184987352739173817380739753437170313270)) = box27919_11_gram50_run0 := by decide +kernel

private def box27919_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram50_run0.bind (run row27919Orientation.signs 14 0x639776326397763263976387b475a1947632b781945063b9b1759083))).map Grid.toRows)
private def box27919_11_gram50_run32 : Option (Grid 12) := box27919_11_gram50_run32Rows.map Grid.ofRows
private theorem box27919_11_gram50_run32_eq : (box27919_11_gram50_run0.bind (run row27919Orientation.signs 14 0x639776326397763263976387b475a1947632b781945063b9b1759083)) = box27919_11_gram50_run32 := by decide +kernel

private theorem box27919_11_gram50_run : box27919_11_gram48_right.bind (run row27919Orientation.signs 46 0x639776326397763263976387b475a1947632b781945063b9b175908396739853b3527632503163b9b387b78598738573527391735073975363727652b352968198715341403132706184987352739173817380739753437170313270) = box27919_11_gram50_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x639776326397763263976387b475a1947632b781945063b9b175908396739853b3527632503163b9b387b78598738573527391735073975363727652b352968198715341403132706184987352739173817380739753437170313270 box27919_11_gram50_run0_eq (box27919_11_gram50_run32_eq)

private def box27919_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram50_run32 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27919_11_gram50_left : Option (Grid 12) := box27919_11_gram50_leftRows.map Grid.ofRows
private theorem box27919_11_gram50_left_eq : splitChild? row27919Orientation.signs box27919_11_gram50_run32 0 0 1 7 (-75871531539907) false = box27919_11_gram50_left := by decide +kernel

private def box27919_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram50_run32 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27919_11_gram50_right : Option (Grid 12) := box27919_11_gram50_rightRows.map Grid.ofRows
private theorem box27919_11_gram50_right_eq : splitChild? row27919Orientation.signs box27919_11_gram50_run32 0 0 1 7 (-75871531539907) true = box27919_11_gram50_right := by decide +kernel

private def box27919_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram50_left.bind (run row27919Orientation.signs 28 0x32a5a395a574a764a793a592a35297327632639792a6a276a57496735273a7916481534132709173617397539253a1435471537143717031))).map Grid.toRows)
private def box27919_11_gram51_run0 : Option (Grid 12) := box27919_11_gram51_run0Rows.map Grid.ofRows
private theorem box27919_11_gram51_run0_eq : (box27919_11_gram50_left.bind (run row27919Orientation.signs 28 0x32a5a395a574a764a793a592a35297327632639792a6a276a57496735273a7916481534132709173617397539253a1435471537143717031)) = box27919_11_gram51_run0 := by decide +kernel

private theorem box27919_11_gram51_run : box27919_11_gram50_left.bind (run row27919Orientation.signs 28 0x32a5a395a574a764a793a592a35297327632639792a6a276a57496735273a7916481534132709173617397539253a1435471537143717031) = box27919_11_gram51_run0 :=
  box27919_11_gram51_run0_eq

def box27919_11_gram51 : Tree 12 := .close 28 0x32a5a395a574a764a793a592a35297327632639792a6a276a57496735273a7916481534132709173617397539253a1435471537143717031
private theorem box27919_11_gram51_checked : box27919_11_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram51_run (by decide +kernel)

private def box27919_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram50_right.bind (run row27919Orientation.signs 32 0xa054a5935093a543a3929072a062a3525031329792a6a395a295a574a7649673527360739753925360b27632a79164715341403163703270b250639792a6a276a1946184b08496735273917381736173807350739753945360727632a79184715471537143717031))).map Grid.toRows)
private def box27919_11_gram52_run0 : Option (Grid 12) := box27919_11_gram52_run0Rows.map Grid.ofRows
private theorem box27919_11_gram52_run0_eq : (box27919_11_gram50_right.bind (run row27919Orientation.signs 32 0xa054a5935093a543a3929072a062a3525031329792a6a395a295a574a7649673527360739753925360b27632a79164715341403163703270b250639792a6a276a1946184b08496735273917381736173807350739753945360727632a79184715471537143717031)) = box27919_11_gram52_run0 := by decide +kernel

private def box27919_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram52_run0.bind (run row27919Orientation.signs 20 0xa054a5935093a543a3929072a062a3525031329792a6a395a295a574a76496735273607397539253))).map Grid.toRows)
private def box27919_11_gram52_run32 : Option (Grid 12) := box27919_11_gram52_run32Rows.map Grid.ofRows
private theorem box27919_11_gram52_run32_eq : (box27919_11_gram52_run0.bind (run row27919Orientation.signs 20 0xa054a5935093a543a3929072a062a3525031329792a6a395a295a574a76496735273607397539253)) = box27919_11_gram52_run32 := by decide +kernel

private theorem box27919_11_gram52_run : box27919_11_gram50_right.bind (run row27919Orientation.signs 52 0xa054a5935093a543a3929072a062a3525031329792a6a395a295a574a7649673527360739753925360b27632a79164715341403163703270b250639792a6a276a1946184b08496735273917381736173807350739753945360727632a79184715471537143717031) = box27919_11_gram52_run32 :=
  run_from_eq row27919Orientation.signs 32 20 0xa054a5935093a543a3929072a062a3525031329792a6a395a295a574a7649673527360739753925360b27632a79164715341403163703270b250639792a6a276a1946184b08496735273917381736173807350739753945360727632a79184715471537143717031 box27919_11_gram52_run0_eq (box27919_11_gram52_run32_eq)

def box27919_11_gram52 : Tree 12 := .close 52 0xa054a5935093a543a3929072a062a3525031329792a6a395a295a574a7649673527360739753925360b27632a79164715341403163703270b250639792a6a276a1946184b08496735273917381736173807350739753945360727632a79184715471537143717031
private theorem box27919_11_gram52_checked : box27919_11_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram52_run (by decide +kernel)

def box27919_11_gram50 : Tree 12 := .split 46 0x639776326397763263976387b475a1947632b781945063b9b175908396739853b3527632503163b9b387b78598738573527391735073975363727652b352968198715341403132706184987352739173817380739753437170313270 1 7 (-75871531539907) box27919_11_gram51 box27919_11_gram52
private theorem box27919_11_gram50_checked : box27919_11_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram50_run box27919_11_gram50_left_eq box27919_11_gram50_right_eq box27919_11_gram51_checked box27919_11_gram52_checked

def box27919_11_gram48 : Tree 12 := .split 8 0x50316152857185415341547143717031 3 7 (42598579434882) box27919_11_gram49 box27919_11_gram50
private theorem box27919_11_gram48_checked : box27919_11_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram48_run box27919_11_gram48_left_eq box27919_11_gram48_right_eq box27919_11_gram49_checked box27919_11_gram50_checked

def box27919_11_gram40 : Tree 12 := .split 2 0x85418173 1 7 (-81468816110441) box27919_11_gram41 box27919_11_gram48
private theorem box27919_11_gram40_checked : box27919_11_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram40_run box27919_11_gram40_left_eq box27919_11_gram40_right_eq box27919_11_gram41_checked box27919_11_gram48_checked

def box27919_11_gram30 : Tree 12 := .split 1 0x5471 3 7 (36897709758287) box27919_11_gram31 box27919_11_gram40
theorem box27919_11_gram30_checked : box27919_11_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram30_run box27919_11_gram30_left_eq box27919_11_gram30_right_eq box27919_11_gram31_checked box27919_11_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
