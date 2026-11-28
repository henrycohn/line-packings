module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.Bounds

/-! # Gram checks for row 23860 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram5_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_15_gram31_run0 : Option (Grid 12) := box23860_15_gram31_run0Rows.map Grid.ofRows
private theorem box23860_15_gram31_run0_eq : (box23860_15_gram5_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_15_gram31_run0 := by decide +kernel

private theorem box23860_15_gram31_run : box23860_15_gram5_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_15_gram31_run0 :=
  box23860_15_gram31_run0_eq

private def box23860_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram31_run0 0 0 0 5 (186202810820252) false).map Grid.toRows)
private def box23860_15_gram31_left : Option (Grid 12) := box23860_15_gram31_leftRows.map Grid.ofRows
private theorem box23860_15_gram31_left_eq : splitChild? row23860Orientation.signs box23860_15_gram31_run0 0 0 0 5 (186202810820252) false = box23860_15_gram31_left := by decide +kernel

private def box23860_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram31_run0 0 0 0 5 (186202810820252) true).map Grid.toRows)
private def box23860_15_gram31_right : Option (Grid 12) := box23860_15_gram31_rightRows.map Grid.ofRows
private theorem box23860_15_gram31_right_eq : splitChild? row23860Orientation.signs box23860_15_gram31_run0 0 0 0 5 (186202810820252) true = box23860_15_gram31_right := by decide +kernel

private def box23860_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram31_left.bind (run row23860Orientation.signs 6 0x213032106052215065405310))).map Grid.toRows)
private def box23860_15_gram32_run0 : Option (Grid 12) := box23860_15_gram32_run0Rows.map Grid.ofRows
private theorem box23860_15_gram32_run0_eq : (box23860_15_gram31_left.bind (run row23860Orientation.signs 6 0x213032106052215065405310)) = box23860_15_gram32_run0 := by decide +kernel

private theorem box23860_15_gram32_run : box23860_15_gram31_left.bind (run row23860Orientation.signs 6 0x213032106052215065405310) = box23860_15_gram32_run0 :=
  box23860_15_gram32_run0_eq

private def box23860_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram32_run0 0 0 1 11 (102650048262244) false).map Grid.toRows)
private def box23860_15_gram32_left : Option (Grid 12) := box23860_15_gram32_leftRows.map Grid.ofRows
private theorem box23860_15_gram32_left_eq : splitChild? row23860Orientation.signs box23860_15_gram32_run0 0 0 1 11 (102650048262244) false = box23860_15_gram32_left := by decide +kernel

private def box23860_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram32_run0 0 0 1 11 (102650048262244) true).map Grid.toRows)
private def box23860_15_gram32_right : Option (Grid 12) := box23860_15_gram32_rightRows.map Grid.ofRows
private theorem box23860_15_gram32_right_eq : splitChild? row23860Orientation.signs box23860_15_gram32_run0 0 0 1 11 (102650048262244) true = box23860_15_gram32_right := by decide +kernel

private def box23860_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram32_left.bind (run row23860Orientation.signs 5 0x95b67385b96054b1b051))).map Grid.toRows)
private def box23860_15_gram33_run0 : Option (Grid 12) := box23860_15_gram33_run0Rows.map Grid.ofRows
private theorem box23860_15_gram33_run0_eq : (box23860_15_gram32_left.bind (run row23860Orientation.signs 5 0x95b67385b96054b1b051)) = box23860_15_gram33_run0 := by decide +kernel

private theorem box23860_15_gram33_run : box23860_15_gram32_left.bind (run row23860Orientation.signs 5 0x95b67385b96054b1b051) = box23860_15_gram33_run0 :=
  box23860_15_gram33_run0_eq

private def box23860_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram33_run0 0 0 0 5 (175932531033390) false).map Grid.toRows)
private def box23860_15_gram33_left : Option (Grid 12) := box23860_15_gram33_leftRows.map Grid.ofRows
private theorem box23860_15_gram33_left_eq : splitChild? row23860Orientation.signs box23860_15_gram33_run0 0 0 0 5 (175932531033390) false = box23860_15_gram33_left := by decide +kernel

private def box23860_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram33_run0 0 0 0 5 (175932531033390) true).map Grid.toRows)
private def box23860_15_gram33_right : Option (Grid 12) := box23860_15_gram33_rightRows.map Grid.ofRows
private theorem box23860_15_gram33_right_eq : splitChild? row23860Orientation.signs box23860_15_gram33_run0 0 0 0 5 (175932531033390) true = box23860_15_gram33_right := by decide +kernel

private def box23860_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram33_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753753294609540742074a994a795b6738597a49753753285b1425194b064b0b960956065402130742032107385425381537053605275324351b05140513250215095305310))).map Grid.toRows)
private def box23860_15_gram34_run0 : Option (Grid 12) := box23860_15_gram34_run0Rows.map Grid.ofRows
private theorem box23860_15_gram34_run0_eq : (box23860_15_gram33_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753753294609540742074a994a795b6738597a49753753285b1425194b064b0b960956065402130742032107385425381537053605275324351b05140513250215095305310)) = box23860_15_gram34_run0 := by decide +kernel

private def box23860_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram34_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975375329460))).map Grid.toRows)
private def box23860_15_gram34_run32 : Option (Grid 12) := box23860_15_gram34_run32Rows.map Grid.ofRows
private theorem box23860_15_gram34_run32_eq : (box23860_15_gram34_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975375329460)) = box23860_15_gram34_run32 := by decide +kernel

private theorem box23860_15_gram34_run : box23860_15_gram33_left.bind (run row23860Orientation.signs 38 0x74a994a797a49753753294609540742074a994a795b6738597a49753753285b1425194b064b0b960956065402130742032107385425381537053605275324351b05140513250215095305310) = box23860_15_gram34_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x74a994a797a49753753294609540742074a994a795b6738597a49753753285b1425194b064b0b960956065402130742032107385425381537053605275324351b05140513250215095305310 box23860_15_gram34_run0_eq (box23860_15_gram34_run32_eq)

def box23860_15_gram34 : Tree 12 := .close 38 0x74a994a797a49753753294609540742074a994a795b6738597a49753753285b1425194b064b0b960956065402130742032107385425381537053605275324351b05140513250215095305310
private theorem box23860_15_gram34_checked : box23860_15_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram34_run (by decide +kernel)

private def box23860_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram33_right.bind (run row23860Orientation.signs 28 0x738575327385a07275327385a1b47532ba4073857053a07275327053a2437385a5b4a3944253753294b0b96032104351b051405121505310))).map Grid.toRows)
private def box23860_15_gram35_run0 : Option (Grid 12) := box23860_15_gram35_run0Rows.map Grid.ofRows
private theorem box23860_15_gram35_run0_eq : (box23860_15_gram33_right.bind (run row23860Orientation.signs 28 0x738575327385a07275327385a1b47532ba4073857053a07275327053a2437385a5b4a3944253753294b0b96032104351b051405121505310)) = box23860_15_gram35_run0 := by decide +kernel

private theorem box23860_15_gram35_run : box23860_15_gram33_right.bind (run row23860Orientation.signs 28 0x738575327385a07275327385a1b47532ba4073857053a07275327053a2437385a5b4a3944253753294b0b96032104351b051405121505310) = box23860_15_gram35_run0 :=
  box23860_15_gram35_run0_eq

private def box23860_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram35_run0 0 0 1 11 (96867085921592) false).map Grid.toRows)
private def box23860_15_gram35_left : Option (Grid 12) := box23860_15_gram35_leftRows.map Grid.ofRows
private theorem box23860_15_gram35_left_eq : splitChild? row23860Orientation.signs box23860_15_gram35_run0 0 0 1 11 (96867085921592) false = box23860_15_gram35_left := by decide +kernel

private def box23860_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram35_run0 0 0 1 11 (96867085921592) true).map Grid.toRows)
private def box23860_15_gram35_right : Option (Grid 12) := box23860_15_gram35_rightRows.map Grid.ofRows
private theorem box23860_15_gram35_right_eq : splitChild? row23860Orientation.signs box23860_15_gram35_run0 0 0 1 11 (96867085921592) true = box23860_15_gram35_right := by decide +kernel

private def box23860_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram35_left.bind (run row23860Orientation.signs 20 0x543143a9a375a543a3727532435194b0a3b0b960ba40a240b310a0b97385753285b154b1a0b1b051))).map Grid.toRows)
private def box23860_15_gram36_run0 : Option (Grid 12) := box23860_15_gram36_run0Rows.map Grid.ofRows
private theorem box23860_15_gram36_run0_eq : (box23860_15_gram35_left.bind (run row23860Orientation.signs 20 0x543143a9a375a543a3727532435194b0a3b0b960ba40a240b310a0b97385753285b154b1a0b1b051)) = box23860_15_gram36_run0 := by decide +kernel

private theorem box23860_15_gram36_run : box23860_15_gram35_left.bind (run row23860Orientation.signs 20 0x543143a9a375a543a3727532435194b0a3b0b960ba40a240b310a0b97385753285b154b1a0b1b051) = box23860_15_gram36_run0 :=
  box23860_15_gram36_run0_eq

def box23860_15_gram36 : Tree 12 := .close 20 0x543143a9a375a543a3727532435194b0a3b0b960ba40a240b310a0b97385753285b154b1a0b1b051
private theorem box23860_15_gram36_checked : box23860_15_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram36_run (by decide +kernel)

private def box23860_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram35_right.bind (run row23860Orientation.signs 22 0x403143a9a375a543a37275324351405194b0a3b0b960ba40a240b310a0b973854253753285b154b1a0b1b051))).map Grid.toRows)
private def box23860_15_gram37_run0 : Option (Grid 12) := box23860_15_gram37_run0Rows.map Grid.ofRows
private theorem box23860_15_gram37_run0_eq : (box23860_15_gram35_right.bind (run row23860Orientation.signs 22 0x403143a9a375a543a37275324351405194b0a3b0b960ba40a240b310a0b973854253753285b154b1a0b1b051)) = box23860_15_gram37_run0 := by decide +kernel

private theorem box23860_15_gram37_run : box23860_15_gram35_right.bind (run row23860Orientation.signs 22 0x403143a9a375a543a37275324351405194b0a3b0b960ba40a240b310a0b973854253753285b154b1a0b1b051) = box23860_15_gram37_run0 :=
  box23860_15_gram37_run0_eq

def box23860_15_gram37 : Tree 12 := .close 22 0x403143a9a375a543a37275324351405194b0a3b0b960ba40a240b310a0b973854253753285b154b1a0b1b051
private theorem box23860_15_gram37_checked : box23860_15_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram37_run (by decide +kernel)

def box23860_15_gram35 : Tree 12 := .split 28 0x738575327385a07275327385a1b47532ba4073857053a07275327053a2437385a5b4a3944253753294b0b96032104351b051405121505310 1 11 (96867085921592) box23860_15_gram36 box23860_15_gram37
private theorem box23860_15_gram35_checked : box23860_15_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram35_run box23860_15_gram35_left_eq box23860_15_gram35_right_eq box23860_15_gram36_checked box23860_15_gram37_checked

def box23860_15_gram33 : Tree 12 := .split 5 0x95b67385b96054b1b051 0 5 (175932531033390) box23860_15_gram34 box23860_15_gram35
private theorem box23860_15_gram33_checked : box23860_15_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram33_run box23860_15_gram33_left_eq box23860_15_gram33_right_eq box23860_15_gram34_checked box23860_15_gram35_checked

private def box23860_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram32_right.bind (run row23860Orientation.signs 26 0x73857532946095b673856052753264b061b0b960654073856052753265407385753264b073857532405161b5738554b1b0513210))).map Grid.toRows)
private def box23860_15_gram38_run0 : Option (Grid 12) := box23860_15_gram38_run0Rows.map Grid.ofRows
private theorem box23860_15_gram38_run0_eq : (box23860_15_gram32_right.bind (run row23860Orientation.signs 26 0x73857532946095b673856052753264b061b0b960654073856052753265407385753264b073857532405161b5738554b1b0513210)) = box23860_15_gram38_run0 := by decide +kernel

private theorem box23860_15_gram38_run : box23860_15_gram32_right.bind (run row23860Orientation.signs 26 0x73857532946095b673856052753264b061b0b960654073856052753265407385753264b073857532405161b5738554b1b0513210) = box23860_15_gram38_run0 :=
  box23860_15_gram38_run0_eq

private def box23860_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram38_run0 0 0 0 5 (175932531033390) false).map Grid.toRows)
private def box23860_15_gram38_left : Option (Grid 12) := box23860_15_gram38_leftRows.map Grid.ofRows
private theorem box23860_15_gram38_left_eq : splitChild? row23860Orientation.signs box23860_15_gram38_run0 0 0 0 5 (175932531033390) false = box23860_15_gram38_left := by decide +kernel

private def box23860_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram38_run0 0 0 0 5 (175932531033390) true).map Grid.toRows)
private def box23860_15_gram38_right : Option (Grid 12) := box23860_15_gram38_rightRows.map Grid.ofRows
private theorem box23860_15_gram38_right_eq : splitChild? row23860Orientation.signs box23860_15_gram38_run0 0 0 0 5 (175932531033390) true = box23860_15_gram38_right := by decide +kernel

private def box23860_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram38_left.bind (run row23860Orientation.signs 28 0x742074a994a797a497537532425194b0b96095604260213074203210738595b37053605275324261b3514251b05140512150954065405310))).map Grid.toRows)
private def box23860_15_gram39_run0 : Option (Grid 12) := box23860_15_gram39_run0Rows.map Grid.ofRows
private theorem box23860_15_gram39_run0_eq : (box23860_15_gram38_left.bind (run row23860Orientation.signs 28 0x742074a994a797a497537532425194b0b96095604260213074203210738595b37053605275324261b3514251b05140512150954065405310)) = box23860_15_gram39_run0 := by decide +kernel

private theorem box23860_15_gram39_run : box23860_15_gram38_left.bind (run row23860Orientation.signs 28 0x742074a994a797a497537532425194b0b96095604260213074203210738595b37053605275324261b3514251b05140512150954065405310) = box23860_15_gram39_run0 :=
  box23860_15_gram39_run0_eq

def box23860_15_gram39 : Tree 12 := .close 28 0x742074a994a797a497537532425194b0b96095604260213074203210738595b37053605275324261b3514251b05140512150954065405310
private theorem box23860_15_gram39_checked : box23860_15_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram39_run (by decide +kernel)

private def box23860_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram38_right.bind (run row23860Orientation.signs 32 0xa67576a4a693a573a54376a2a532a640a2407420a3b9a0b974a963a943a994a797a5a37595b39753a543a0727532b96094604260ba40a640742074a995b6a3957385a37597a495b39753a543a243a07260527532654194b064b061b0b96094604260742095b67385a39495b342537053a243635260527532654194b064b061b0b960426032107385a5b4a394425360527532b3514351b051405132502150954065405310))).map Grid.toRows)
private def box23860_15_gram40_run0 : Option (Grid 12) := box23860_15_gram40_run0Rows.map Grid.ofRows
private theorem box23860_15_gram40_run0_eq : (box23860_15_gram38_right.bind (run row23860Orientation.signs 32 0xa67576a4a693a573a54376a2a532a640a2407420a3b9a0b974a963a943a994a797a5a37595b39753a543a0727532b96094604260ba40a640742074a995b6a3957385a37597a495b39753a543a243a07260527532654194b064b061b0b96094604260742095b67385a39495b342537053a243635260527532654194b064b061b0b960426032107385a5b4a394425360527532b3514351b051405132502150954065405310)) = box23860_15_gram40_run0 := by decide +kernel

private def box23860_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram40_run0.bind (run row23860Orientation.signs 32 0xa67576a4a693a573a54376a2a532a640a2407420a3b9a0b974a963a943a994a797a5a37595b39753a543a0727532b96094604260ba40a640742074a995b6a3957385a37597a495b39753a543a243a07260527532654194b064b061b0b960946042607420))).map Grid.toRows)
private def box23860_15_gram40_run32 : Option (Grid 12) := box23860_15_gram40_run32Rows.map Grid.ofRows
private theorem box23860_15_gram40_run32_eq : (box23860_15_gram40_run0.bind (run row23860Orientation.signs 32 0xa67576a4a693a573a54376a2a532a640a2407420a3b9a0b974a963a943a994a797a5a37595b39753a543a0727532b96094604260ba40a640742074a995b6a3957385a37597a495b39753a543a243a07260527532654194b064b061b0b960946042607420)) = box23860_15_gram40_run32 := by decide +kernel

private def box23860_15_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram40_run32.bind (run row23860Orientation.signs 18 0xa67576a4a693a573a54376a2a532a640a2407420a3b9a0b974a963a943a994a797a5a375))).map Grid.toRows)
private def box23860_15_gram40_run64 : Option (Grid 12) := box23860_15_gram40_run64Rows.map Grid.ofRows
private theorem box23860_15_gram40_run64_eq : (box23860_15_gram40_run32.bind (run row23860Orientation.signs 18 0xa67576a4a693a573a54376a2a532a640a2407420a3b9a0b974a963a943a994a797a5a375)) = box23860_15_gram40_run64 := by decide +kernel

private theorem box23860_15_gram40_run : box23860_15_gram38_right.bind (run row23860Orientation.signs 82 0xa67576a4a693a573a54376a2a532a640a2407420a3b9a0b974a963a943a994a797a5a37595b39753a543a0727532b96094604260ba40a640742074a995b6a3957385a37597a495b39753a543a243a07260527532654194b064b061b0b96094604260742095b67385a39495b342537053a243635260527532654194b064b061b0b960426032107385a5b4a394425360527532b3514351b051405132502150954065405310) = box23860_15_gram40_run64 :=
  run_from_eq row23860Orientation.signs 32 50 0xa67576a4a693a573a54376a2a532a640a2407420a3b9a0b974a963a943a994a797a5a37595b39753a543a0727532b96094604260ba40a640742074a995b6a3957385a37597a495b39753a543a243a07260527532654194b064b061b0b96094604260742095b67385a39495b342537053a243635260527532654194b064b061b0b960426032107385a5b4a394425360527532b3514351b051405132502150954065405310 box23860_15_gram40_run0_eq (run_from_eq row23860Orientation.signs 32 18 0xa67576a4a693a573a54376a2a532a640a2407420a3b9a0b974a963a943a994a797a5a37595b39753a543a0727532b96094604260ba40a640742074a995b6a3957385a37597a495b39753a543a243a07260527532654194b064b061b0b960946042607420 box23860_15_gram40_run32_eq (box23860_15_gram40_run64_eq))

def box23860_15_gram40 : Tree 12 := .close 82 0xa67576a4a693a573a54376a2a532a640a2407420a3b9a0b974a963a943a994a797a5a37595b39753a543a0727532b96094604260ba40a640742074a995b6a3957385a37597a495b39753a543a243a07260527532654194b064b061b0b96094604260742095b67385a39495b342537053a243635260527532654194b064b061b0b960426032107385a5b4a394425360527532b3514351b051405132502150954065405310
private theorem box23860_15_gram40_checked : box23860_15_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram40_run (by decide +kernel)

def box23860_15_gram38 : Tree 12 := .split 26 0x73857532946095b673856052753264b061b0b960654073856052753265407385753264b073857532405161b5738554b1b0513210 0 5 (175932531033390) box23860_15_gram39 box23860_15_gram40
private theorem box23860_15_gram38_checked : box23860_15_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram38_run box23860_15_gram38_left_eq box23860_15_gram38_right_eq box23860_15_gram39_checked box23860_15_gram40_checked

def box23860_15_gram32 : Tree 12 := .split 6 0x213032106052215065405310 1 11 (102650048262244) box23860_15_gram33 box23860_15_gram38
private theorem box23860_15_gram32_checked : box23860_15_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram32_run box23860_15_gram32_left_eq box23860_15_gram32_right_eq box23860_15_gram33_checked box23860_15_gram38_checked

private theorem box23860_15_gram41_run : box23860_15_gram31_right.bind (run row23860Orientation.signs 0 0x0) = box23860_15_gram31_right :=
  run_from_zero row23860Orientation.signs 0 box23860_15_gram31_right

private def box23860_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram31_right 0 0 1 11 (102650048262244) false).map Grid.toRows)
private def box23860_15_gram41_left : Option (Grid 12) := box23860_15_gram41_leftRows.map Grid.ofRows
private theorem box23860_15_gram41_left_eq : splitChild? row23860Orientation.signs box23860_15_gram31_right 0 0 1 11 (102650048262244) false = box23860_15_gram41_left := by decide +kernel

private def box23860_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram31_right 0 0 1 11 (102650048262244) true).map Grid.toRows)
private def box23860_15_gram41_right : Option (Grid 12) := box23860_15_gram41_rightRows.map Grid.ofRows
private theorem box23860_15_gram41_right_eq : splitChild? row23860Orientation.signs box23860_15_gram31_right 0 0 1 11 (102650048262244) true = box23860_15_gram41_right := by decide +kernel

private def box23860_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram41_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_15_gram42_run0 : Option (Grid 12) := box23860_15_gram42_run0Rows.map Grid.ofRows
private theorem box23860_15_gram42_run0_eq : (box23860_15_gram41_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_15_gram42_run0 := by decide +kernel

private theorem box23860_15_gram42_run : box23860_15_gram41_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_15_gram42_run0 :=
  box23860_15_gram42_run0_eq

private def box23860_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram42_run0 0 0 0 5 (196473090607114) false).map Grid.toRows)
private def box23860_15_gram42_left : Option (Grid 12) := box23860_15_gram42_leftRows.map Grid.ofRows
private theorem box23860_15_gram42_left_eq : splitChild? row23860Orientation.signs box23860_15_gram42_run0 0 0 0 5 (196473090607114) false = box23860_15_gram42_left := by decide +kernel

private def box23860_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram42_run0 0 0 0 5 (196473090607114) true).map Grid.toRows)
private def box23860_15_gram42_right : Option (Grid 12) := box23860_15_gram42_rightRows.map Grid.ofRows
private theorem box23860_15_gram42_right_eq : splitChild? row23860Orientation.signs box23860_15_gram42_run0 0 0 0 5 (196473090607114) true = box23860_15_gram42_right := by decide +kernel

private def box23860_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram42_left.bind (run row23860Orientation.signs 22 0xa072a243a394ba6442537053a54194b064b0b96032107385a143605270324351b05140512150654095305310))).map Grid.toRows)
private def box23860_15_gram43_run0 : Option (Grid 12) := box23860_15_gram43_run0Rows.map Grid.ofRows
private theorem box23860_15_gram43_run0_eq : (box23860_15_gram42_left.bind (run row23860Orientation.signs 22 0xa072a243a394ba6442537053a54194b064b0b96032107385a143605270324351b05140512150654095305310)) = box23860_15_gram43_run0 := by decide +kernel

private theorem box23860_15_gram43_run : box23860_15_gram42_left.bind (run row23860Orientation.signs 22 0xa072a243a394ba6442537053a54194b064b0b96032107385a143605270324351b05140512150654095305310) = box23860_15_gram43_run0 :=
  box23860_15_gram43_run0_eq

private def box23860_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram43_run0 0 0 1 11 (96867085921592) false).map Grid.toRows)
private def box23860_15_gram43_left : Option (Grid 12) := box23860_15_gram43_leftRows.map Grid.ofRows
private theorem box23860_15_gram43_left_eq : splitChild? row23860Orientation.signs box23860_15_gram43_run0 0 0 1 11 (96867085921592) false = box23860_15_gram43_left := by decide +kernel

private def box23860_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram43_run0 0 0 1 11 (96867085921592) true).map Grid.toRows)
private def box23860_15_gram43_right : Option (Grid 12) := box23860_15_gram43_rightRows.map Grid.ofRows
private theorem box23860_15_gram43_right_eq : splitChild? row23860Orientation.signs box23860_15_gram43_run0 0 0 1 11 (96867085921592) true = box23860_15_gram43_right := by decide +kernel

private def box23860_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram43_left.bind (run row23860Orientation.signs 32 0x5397958797a573a498b39753a5439543b340a3b974a943a9a3b894a797a5a8957385a8759753a5437532b960ba40742074a9a3957385a37597534253a5439543a07260427532703294b03240738597a4a39498b34253a243753243514051953194b091b0b96032407420b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_15_gram44_run0 : Option (Grid 12) := box23860_15_gram44_run0Rows.map Grid.ofRows
private theorem box23860_15_gram44_run0_eq : (box23860_15_gram43_left.bind (run row23860Orientation.signs 32 0x5397958797a573a498b39753a5439543b340a3b974a943a9a3b894a797a5a8957385a8759753a5437532b960ba40742074a9a3957385a37597534253a5439543a07260427532703294b03240738597a4a39498b34253a243753243514051953194b091b0b96032407420b3107385425385b154b1b051)) = box23860_15_gram44_run0 := by decide +kernel

private def box23860_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram44_run0.bind (run row23860Orientation.signs 27 0x5397958797a573a498b39753a5439543b340a3b974a943a9a3b894a797a5a8957385a8759753a5437532b960ba40742074a9a3957385))).map Grid.toRows)
private def box23860_15_gram44_run32 : Option (Grid 12) := box23860_15_gram44_run32Rows.map Grid.ofRows
private theorem box23860_15_gram44_run32_eq : (box23860_15_gram44_run0.bind (run row23860Orientation.signs 27 0x5397958797a573a498b39753a5439543b340a3b974a943a9a3b894a797a5a8957385a8759753a5437532b960ba40742074a9a3957385)) = box23860_15_gram44_run32 := by decide +kernel

private theorem box23860_15_gram44_run : box23860_15_gram43_left.bind (run row23860Orientation.signs 59 0x5397958797a573a498b39753a5439543b340a3b974a943a9a3b894a797a5a8957385a8759753a5437532b960ba40742074a9a3957385a37597534253a5439543a07260427532703294b03240738597a4a39498b34253a243753243514051953194b091b0b96032407420b3107385425385b154b1b051) = box23860_15_gram44_run32 :=
  run_from_eq row23860Orientation.signs 32 27 0x5397958797a573a498b39753a5439543b340a3b974a943a9a3b894a797a5a8957385a8759753a5437532b960ba40742074a9a3957385a37597534253a5439543a07260427532703294b03240738597a4a39498b34253a243753243514051953194b091b0b96032407420b3107385425385b154b1b051 box23860_15_gram44_run0_eq (box23860_15_gram44_run32_eq)

def box23860_15_gram44 : Tree 12 := .close 59 0x5397958797a573a498b39753a5439543b340a3b974a943a9a3b894a797a5a8957385a8759753a5437532b960ba40742074a9a3957385a37597534253a5439543a07260427532703294b03240738597a4a39498b34253a243753243514051953194b091b0b96032407420b3107385425385b154b1b051
private theorem box23860_15_gram44_checked : box23860_15_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram44_run (by decide +kernel)

private def box23860_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram43_right.bind (run row23860Orientation.signs 19 0x43a9a3b8a875a543a3b9a395a543ba40a39443514051954194b091b0b96085b154b1b351b051))).map Grid.toRows)
private def box23860_15_gram45_run0 : Option (Grid 12) := box23860_15_gram45_run0Rows.map Grid.ofRows
private theorem box23860_15_gram45_run0_eq : (box23860_15_gram43_right.bind (run row23860Orientation.signs 19 0x43a9a3b8a875a543a3b9a395a543ba40a39443514051954194b091b0b96085b154b1b351b051)) = box23860_15_gram45_run0 := by decide +kernel

private theorem box23860_15_gram45_run : box23860_15_gram43_right.bind (run row23860Orientation.signs 19 0x43a9a3b8a875a543a3b9a395a543ba40a39443514051954194b091b0b96085b154b1b351b051) = box23860_15_gram45_run0 :=
  box23860_15_gram45_run0_eq

def box23860_15_gram45 : Tree 12 := .close 19 0x43a9a3b8a875a543a3b9a395a543ba40a39443514051954194b091b0b96085b154b1b351b051
private theorem box23860_15_gram45_checked : box23860_15_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram45_run (by decide +kernel)

def box23860_15_gram43 : Tree 12 := .split 22 0xa072a243a394ba6442537053a54194b064b0b96032107385a143605270324351b05140512150654095305310 1 11 (96867085921592) box23860_15_gram44 box23860_15_gram45
private theorem box23860_15_gram43_checked : box23860_15_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram43_run box23860_15_gram43_left_eq box23860_15_gram43_right_eq box23860_15_gram44_checked box23860_15_gram45_checked

private def box23860_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram42_right.bind (run row23860Orientation.signs 15 0x3210a3942153a541954194b091b0b9603210a1434351b051405121505310))).map Grid.toRows)
private def box23860_15_gram46_run0 : Option (Grid 12) := box23860_15_gram46_run0Rows.map Grid.ofRows
private theorem box23860_15_gram46_run0_eq : (box23860_15_gram42_right.bind (run row23860Orientation.signs 15 0x3210a3942153a541954194b091b0b9603210a1434351b051405121505310)) = box23860_15_gram46_run0 := by decide +kernel

private theorem box23860_15_gram46_run : box23860_15_gram42_right.bind (run row23860Orientation.signs 15 0x3210a3942153a541954194b091b0b9603210a1434351b051405121505310) = box23860_15_gram46_run0 :=
  box23860_15_gram46_run0_eq

private def box23860_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram46_run0 0 0 1 11 (96867085921592) false).map Grid.toRows)
private def box23860_15_gram46_left : Option (Grid 12) := box23860_15_gram46_leftRows.map Grid.ofRows
private theorem box23860_15_gram46_left_eq : splitChild? row23860Orientation.signs box23860_15_gram46_run0 0 0 1 11 (96867085921592) false = box23860_15_gram46_left := by decide +kernel

private def box23860_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram46_run0 0 0 1 11 (96867085921592) true).map Grid.toRows)
private def box23860_15_gram46_right : Option (Grid 12) := box23860_15_gram46_rightRows.map Grid.ofRows
private theorem box23860_15_gram46_right_eq : splitChild? row23860Orientation.signs box23860_15_gram46_run0 0 0 1 11 (96867085921592) true = box23860_15_gram46_right := by decide +kernel

private def box23860_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram46_left.bind (run row23860Orientation.signs 27 0x43a9a3b8a895a87598b3a543ba40a395a543a072a395a5439543a243a394ba64425370324351953194b064b0b96085b154b1b351b051))).map Grid.toRows)
private def box23860_15_gram47_run0 : Option (Grid 12) := box23860_15_gram47_run0Rows.map Grid.ofRows
private theorem box23860_15_gram47_run0_eq : (box23860_15_gram46_left.bind (run row23860Orientation.signs 27 0x43a9a3b8a895a87598b3a543ba40a395a543a072a395a5439543a243a394ba64425370324351953194b064b0b96085b154b1b351b051)) = box23860_15_gram47_run0 := by decide +kernel

private theorem box23860_15_gram47_run : box23860_15_gram46_left.bind (run row23860Orientation.signs 27 0x43a9a3b8a895a87598b3a543ba40a395a543a072a395a5439543a243a394ba64425370324351953194b064b0b96085b154b1b351b051) = box23860_15_gram47_run0 :=
  box23860_15_gram47_run0_eq

def box23860_15_gram47 : Tree 12 := .close 27 0x43a9a3b8a895a87598b3a543ba40a395a543a072a395a5439543a243a394ba64425370324351953194b064b0b96085b154b1b351b051
private theorem box23860_15_gram47_checked : box23860_15_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram47_run (by decide +kernel)

private def box23860_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram46_right.bind (run row23860Orientation.signs 32 0xa59895a7a587958798a597a5a8959785a875a543954394a0a3b943a9a3b8a895a875a543a043a072ba40a395a05498b3a5439543a243a072703294b03240a395a394ba644253a5439543a24343514051953194b064b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_15_gram48_run0 : Option (Grid 12) := box23860_15_gram48_run0Rows.map Grid.ofRows
private theorem box23860_15_gram48_run0_eq : (box23860_15_gram46_right.bind (run row23860Orientation.signs 32 0xa59895a7a587958798a597a5a8959785a875a543954394a0a3b943a9a3b8a895a875a543a043a072ba40a395a05498b3a5439543a243a072703294b03240a395a394ba644253a5439543a24343514051953194b064b0b9603240425385b154b1b351b051)) = box23860_15_gram48_run0 := by decide +kernel

private def box23860_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram48_run0.bind (run row23860Orientation.signs 18 0xa59895a7a587958798a597a5a8959785a875a543954394a0a3b943a9a3b8a895a875a543))).map Grid.toRows)
private def box23860_15_gram48_run32 : Option (Grid 12) := box23860_15_gram48_run32Rows.map Grid.ofRows
private theorem box23860_15_gram48_run32_eq : (box23860_15_gram48_run0.bind (run row23860Orientation.signs 18 0xa59895a7a587958798a597a5a8959785a875a543954394a0a3b943a9a3b8a895a875a543)) = box23860_15_gram48_run32 := by decide +kernel

private theorem box23860_15_gram48_run : box23860_15_gram46_right.bind (run row23860Orientation.signs 50 0xa59895a7a587958798a597a5a8959785a875a543954394a0a3b943a9a3b8a895a875a543a043a072ba40a395a05498b3a5439543a243a072703294b03240a395a394ba644253a5439543a24343514051953194b064b0b9603240425385b154b1b351b051) = box23860_15_gram48_run32 :=
  run_from_eq row23860Orientation.signs 32 18 0xa59895a7a587958798a597a5a8959785a875a543954394a0a3b943a9a3b8a895a875a543a043a072ba40a395a05498b3a5439543a243a072703294b03240a395a394ba644253a5439543a24343514051953194b064b0b9603240425385b154b1b351b051 box23860_15_gram48_run0_eq (box23860_15_gram48_run32_eq)

def box23860_15_gram48 : Tree 12 := .close 50 0xa59895a7a587958798a597a5a8959785a875a543954394a0a3b943a9a3b8a895a875a543a043a072ba40a395a05498b3a5439543a243a072703294b03240a395a394ba644253a5439543a24343514051953194b064b0b9603240425385b154b1b351b051
private theorem box23860_15_gram48_checked : box23860_15_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram48_run (by decide +kernel)

def box23860_15_gram46 : Tree 12 := .split 15 0x3210a3942153a541954194b091b0b9603210a1434351b051405121505310 1 11 (96867085921592) box23860_15_gram47 box23860_15_gram48
private theorem box23860_15_gram46_checked : box23860_15_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram46_run box23860_15_gram46_left_eq box23860_15_gram46_right_eq box23860_15_gram47_checked box23860_15_gram48_checked

def box23860_15_gram42 : Tree 12 := .split 1 0x54b1 0 5 (196473090607114) box23860_15_gram43 box23860_15_gram46
private theorem box23860_15_gram42_checked : box23860_15_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram42_run box23860_15_gram42_left_eq box23860_15_gram42_right_eq box23860_15_gram43_checked box23860_15_gram46_checked

private def box23860_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram41_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_15_gram49_run0 : Option (Grid 12) := box23860_15_gram49_run0Rows.map Grid.ofRows
private theorem box23860_15_gram49_run0_eq : (box23860_15_gram41_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_15_gram49_run0 := by decide +kernel

private theorem box23860_15_gram49_run : box23860_15_gram41_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_15_gram49_run0 :=
  box23860_15_gram49_run0_eq

private def box23860_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram49_run0 0 0 0 5 (196473090607114) false).map Grid.toRows)
private def box23860_15_gram49_left : Option (Grid 12) := box23860_15_gram49_leftRows.map Grid.ofRows
private theorem box23860_15_gram49_left_eq : splitChild? row23860Orientation.signs box23860_15_gram49_run0 0 0 0 5 (196473090607114) false = box23860_15_gram49_left := by decide +kernel

private def box23860_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram49_run0 0 0 0 5 (196473090607114) true).map Grid.toRows)
private def box23860_15_gram49_right : Option (Grid 12) := box23860_15_gram49_rightRows.map Grid.ofRows
private theorem box23860_15_gram49_right_eq : splitChild? row23860Orientation.signs box23860_15_gram49_run0 0 0 0 5 (196473090607114) true = box23860_15_gram49_right := by decide +kernel

private def box23860_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram49_left.bind (run row23860Orientation.signs 31 0x63a9a3b8a875a543a532a541ba40a640a3b9a0b9ba406340a072a243a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310))).map Grid.toRows)
private def box23860_15_gram50_run0 : Option (Grid 12) := box23860_15_gram50_run0Rows.map Grid.ofRows
private theorem box23860_15_gram50_run0_eq : (box23860_15_gram49_left.bind (run row23860Orientation.signs 31 0x63a9a3b8a875a543a532a541ba40a640a3b9a0b9ba406340a072a243a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310)) = box23860_15_gram50_run0 := by decide +kernel

private theorem box23860_15_gram50_run : box23860_15_gram49_left.bind (run row23860Orientation.signs 31 0x63a9a3b8a875a543a532a541ba40a640a3b9a0b9ba406340a072a243a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310) = box23860_15_gram50_run0 :=
  box23860_15_gram50_run0_eq

def box23860_15_gram50 : Tree 12 := .close 31 0x63a9a3b8a875a543a532a541ba40a640a3b9a0b9ba406340a072a243a3944253705394b064b0b9603210738560527032b3514351b0514051215065405310
private theorem box23860_15_gram50_checked : box23860_15_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram50_run (by decide +kernel)

private def box23860_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram49_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a853a543a532a3b9a39494a0ba40a0b9a0b1a1b0ba40a1b4a0727032a2433210a39442532153a54394b0b96032107385b3514351b051405121505310))).map Grid.toRows)
private def box23860_15_gram51_run0 : Option (Grid 12) := box23860_15_gram51_run0Rows.map Grid.ofRows
private theorem box23860_15_gram51_run0_eq : (box23860_15_gram49_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a853a543a532a3b9a39494a0ba40a0b9a0b1a1b0ba40a1b4a0727032a2433210a39442532153a54394b0b96032107385b3514351b051405121505310)) = box23860_15_gram51_run0 := by decide +kernel

private def box23860_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram51_run0.bind (run row23860Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box23860_15_gram51_run32 : Option (Grid 12) := box23860_15_gram51_run32Rows.map Grid.ofRows
private theorem box23860_15_gram51_run32_eq : (box23860_15_gram51_run0.bind (run row23860Orientation.signs 1 0x43a9)) = box23860_15_gram51_run32 := by decide +kernel

private theorem box23860_15_gram51_run : box23860_15_gram49_right.bind (run row23860Orientation.signs 33 0x43a9a3b8a875a853a543a532a3b9a39494a0ba40a0b9a0b1a1b0ba40a1b4a0727032a2433210a39442532153a54394b0b96032107385b3514351b051405121505310) = box23860_15_gram51_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x43a9a3b8a875a853a543a532a3b9a39494a0ba40a0b9a0b1a1b0ba40a1b4a0727032a2433210a39442532153a54394b0b96032107385b3514351b051405121505310 box23860_15_gram51_run0_eq (box23860_15_gram51_run32_eq)

def box23860_15_gram51 : Tree 12 := .close 33 0x43a9a3b8a875a853a543a532a3b9a39494a0ba40a0b9a0b1a1b0ba40a1b4a0727032a2433210a39442532153a54394b0b96032107385b3514351b051405121505310
private theorem box23860_15_gram51_checked : box23860_15_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram51_run (by decide +kernel)

def box23860_15_gram49 : Tree 12 := .split 1 0x54b1 0 5 (196473090607114) box23860_15_gram50 box23860_15_gram51
private theorem box23860_15_gram49_checked : box23860_15_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram49_run box23860_15_gram49_left_eq box23860_15_gram49_right_eq box23860_15_gram50_checked box23860_15_gram51_checked

def box23860_15_gram41 : Tree 12 := .split 0 0x0 1 11 (102650048262244) box23860_15_gram42 box23860_15_gram49
private theorem box23860_15_gram41_checked : box23860_15_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram41_run box23860_15_gram41_left_eq box23860_15_gram41_right_eq box23860_15_gram42_checked box23860_15_gram49_checked

def box23860_15_gram31 : Tree 12 := .split 1 0x54b1 0 5 (186202810820252) box23860_15_gram32 box23860_15_gram41
theorem box23860_15_gram31_checked : box23860_15_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram31_run box23860_15_gram31_left_eq box23860_15_gram31_right_eq box23860_15_gram32_checked box23860_15_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
