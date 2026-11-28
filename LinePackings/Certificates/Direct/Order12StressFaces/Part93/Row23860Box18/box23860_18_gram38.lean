module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds

/-! # Gram checks for row 23860 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_18_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram37_left.bind (run row23860Orientation.signs 5 0x73856052703265405310))).map Grid.toRows)
private def box23860_18_gram38_run0 : Option (Grid 12) := box23860_18_gram38_run0Rows.map Grid.ofRows
private theorem box23860_18_gram38_run0_eq : (box23860_18_gram37_left.bind (run row23860Orientation.signs 5 0x73856052703265405310)) = box23860_18_gram38_run0 := by decide +kernel

private theorem box23860_18_gram38_run : box23860_18_gram37_left.bind (run row23860Orientation.signs 5 0x73856052703265405310) = box23860_18_gram38_run0 :=
  box23860_18_gram38_run0_eq

private def box23860_18_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram38_run0 0 0 1 11 (103080666220273) false).map Grid.toRows)
private def box23860_18_gram38_left : Option (Grid 12) := box23860_18_gram38_leftRows.map Grid.ofRows
private theorem box23860_18_gram38_left_eq : splitChild? row23860Orientation.signs box23860_18_gram38_run0 0 0 1 11 (103080666220273) false = box23860_18_gram38_left := by decide +kernel

private def box23860_18_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram38_run0 0 0 1 11 (103080666220273) true).map Grid.toRows)
private def box23860_18_gram38_right : Option (Grid 12) := box23860_18_gram38_rightRows.map Grid.ofRows
private theorem box23860_18_gram38_right_eq : splitChild? row23860Orientation.signs box23860_18_gram38_run0 0 0 1 11 (103080666220273) true = box23860_18_gram38_right := by decide +kernel

private def box23860_18_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram38_left.bind (run row23860Orientation.signs 7 0x64b043108451405161b554b1b051))).map Grid.toRows)
private def box23860_18_gram39_run0 : Option (Grid 12) := box23860_18_gram39_run0Rows.map Grid.ofRows
private theorem box23860_18_gram39_run0_eq : (box23860_18_gram38_left.bind (run row23860Orientation.signs 7 0x64b043108451405161b554b1b051)) = box23860_18_gram39_run0 := by decide +kernel

private theorem box23860_18_gram39_run : box23860_18_gram38_left.bind (run row23860Orientation.signs 7 0x64b043108451405161b554b1b051) = box23860_18_gram39_run0 :=
  box23860_18_gram39_run0_eq

private def box23860_18_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram39_run0 0 0 0 5 (176531518032806) false).map Grid.toRows)
private def box23860_18_gram39_left : Option (Grid 12) := box23860_18_gram39_leftRows.map Grid.ofRows
private theorem box23860_18_gram39_left_eq : splitChild? row23860Orientation.signs box23860_18_gram39_run0 0 0 0 5 (176531518032806) false = box23860_18_gram39_left := by decide +kernel

private def box23860_18_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram39_run0 0 0 0 5 (176531518032806) true).map Grid.toRows)
private def box23860_18_gram39_right : Option (Grid 12) := box23860_18_gram39_rightRows.map Grid.ofRows
private theorem box23860_18_gram39_right_eq : splitChild? row23860Orientation.signs box23860_18_gram39_run0 0 0 0 5 (176531518032806) true = box23860_18_gram39_right := by decide +kernel

private def box23860_18_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram39_left.bind (run row23860Orientation.signs 32 0x63a963977395a37597a49753a5439543635276427532a64074a994a7a37597a4a0949753a543a072954074a994a7a395738597a497537053a543a24375324251762194609540213074207120321074a995b6738597a4a3949753425375327132425164b0b9609460954021307420321095b67385a5b4ba6442537053605275324251654194b064b061b0b9602130431032107385605275324351b05140513250215065405310))).map Grid.toRows)
private def box23860_18_gram40_run0 : Option (Grid 12) := box23860_18_gram40_run0Rows.map Grid.ofRows
private theorem box23860_18_gram40_run0_eq : (box23860_18_gram39_left.bind (run row23860Orientation.signs 32 0x63a963977395a37597a49753a5439543635276427532a64074a994a7a37597a4a0949753a543a072954074a994a7a395738597a497537053a543a24375324251762194609540213074207120321074a995b6738597a4a3949753425375327132425164b0b9609460954021307420321095b67385a5b4ba6442537053605275324251654194b064b061b0b9602130431032107385605275324351b05140513250215065405310)) = box23860_18_gram40_run0 := by decide +kernel

private def box23860_18_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram40_run0.bind (run row23860Orientation.signs 32 0x63a963977395a37597a49753a5439543635276427532a64074a994a7a37597a4a0949753a543a072954074a994a7a395738597a497537053a543a24375324251762194609540213074207120321074a995b6738597a4a3949753425375327132425164b0b960))).map Grid.toRows)
private def box23860_18_gram40_run32 : Option (Grid 12) := box23860_18_gram40_run32Rows.map Grid.ofRows
private theorem box23860_18_gram40_run32_eq : (box23860_18_gram40_run0.bind (run row23860Orientation.signs 32 0x63a963977395a37597a49753a5439543635276427532a64074a994a7a37597a4a0949753a543a072954074a994a7a395738597a497537053a543a24375324251762194609540213074207120321074a995b6738597a4a3949753425375327132425164b0b960)) = box23860_18_gram40_run32 := by decide +kernel

private def box23860_18_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram40_run32.bind (run row23860Orientation.signs 19 0x63a963977395a37597a49753a5439543635276427532a64074a994a7a37597a4a0949753a543))).map Grid.toRows)
private def box23860_18_gram40_run64 : Option (Grid 12) := box23860_18_gram40_run64Rows.map Grid.ofRows
private theorem box23860_18_gram40_run64_eq : (box23860_18_gram40_run32.bind (run row23860Orientation.signs 19 0x63a963977395a37597a49753a5439543635276427532a64074a994a7a37597a4a0949753a543)) = box23860_18_gram40_run64 := by decide +kernel

private theorem box23860_18_gram40_run : box23860_18_gram39_left.bind (run row23860Orientation.signs 83 0x63a963977395a37597a49753a5439543635276427532a64074a994a7a37597a4a0949753a543a072954074a994a7a395738597a497537053a543a24375324251762194609540213074207120321074a995b6738597a4a3949753425375327132425164b0b9609460954021307420321095b67385a5b4ba6442537053605275324251654194b064b061b0b9602130431032107385605275324351b05140513250215065405310) = box23860_18_gram40_run64 :=
  run_from_eq row23860Orientation.signs 32 51 0x63a963977395a37597a49753a5439543635276427532a64074a994a7a37597a4a0949753a543a072954074a994a7a395738597a497537053a543a24375324251762194609540213074207120321074a995b6738597a4a3949753425375327132425164b0b9609460954021307420321095b67385a5b4ba6442537053605275324251654194b064b061b0b9602130431032107385605275324351b05140513250215065405310 box23860_18_gram40_run0_eq (run_from_eq row23860Orientation.signs 32 19 0x63a963977395a37597a49753a5439543635276427532a64074a994a7a37597a4a0949753a543a072954074a994a7a395738597a497537053a543a24375324251762194609540213074207120321074a995b6738597a4a3949753425375327132425164b0b960 box23860_18_gram40_run32_eq (box23860_18_gram40_run64_eq))

def box23860_18_gram40 : Tree 12 := .close 83 0x63a963977395a37597a49753a5439543635276427532a64074a994a7a37597a4a0949753a543a072954074a994a7a395738597a497537053a543a24375324251762194609540213074207120321074a995b6738597a4a3949753425375327132425164b0b9609460954021307420321095b67385a5b4ba6442537053605275324251654194b064b061b0b9602130431032107385605275324351b05140513250215065405310
private theorem box23860_18_gram40_checked : box23860_18_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram39_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram40_run (by decide +kernel)

private def box23860_18_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram39_right.bind (run row23860Orientation.signs 15 0x7385a5b4a394753294b0b96084303210738580b44351b051405121505310))).map Grid.toRows)
private def box23860_18_gram41_run0 : Option (Grid 12) := box23860_18_gram41_run0Rows.map Grid.ofRows
private theorem box23860_18_gram41_run0_eq : (box23860_18_gram39_right.bind (run row23860Orientation.signs 15 0x7385a5b4a394753294b0b96084303210738580b44351b051405121505310)) = box23860_18_gram41_run0 := by decide +kernel

private theorem box23860_18_gram41_run : box23860_18_gram39_right.bind (run row23860Orientation.signs 15 0x7385a5b4a394753294b0b96084303210738580b44351b051405121505310) = box23860_18_gram41_run0 :=
  box23860_18_gram41_run0_eq

private def box23860_18_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram41_run0 0 0 1 11 (97383290551819) false).map Grid.toRows)
private def box23860_18_gram41_left : Option (Grid 12) := box23860_18_gram41_leftRows.map Grid.ofRows
private theorem box23860_18_gram41_left_eq : splitChild? row23860Orientation.signs box23860_18_gram41_run0 0 0 1 11 (97383290551819) false = box23860_18_gram41_left := by decide +kernel

private def box23860_18_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram41_run0 0 0 1 11 (97383290551819) true).map Grid.toRows)
private def box23860_18_gram41_right : Option (Grid 12) := box23860_18_gram41_rightRows.map Grid.ofRows
private theorem box23860_18_gram41_right_eq : splitChild? row23860Orientation.signs box23860_18_gram41_run0 0 0 1 11 (97383290551819) true = box23860_18_gram41_right := by decide +kernel

private def box23860_18_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram41_left.bind (run row23860Orientation.signs 32 0x63a9a375a5437532a6406340324043a9a3957385a375a094a543a0726042753285b194b064b0b96032408130a3957385a37580b442537053a543a243753285b184b19541324084308130738580b4a3944253604275324351405194b091b0b9608430738580b44253753285b184b154b1b051))).map Grid.toRows)
private def box23860_18_gram42_run0 : Option (Grid 12) := box23860_18_gram42_run0Rows.map Grid.ofRows
private theorem box23860_18_gram42_run0_eq : (box23860_18_gram41_left.bind (run row23860Orientation.signs 32 0x63a9a375a5437532a6406340324043a9a3957385a375a094a543a0726042753285b194b064b0b96032408130a3957385a37580b442537053a543a243753285b184b19541324084308130738580b4a3944253604275324351405194b091b0b9608430738580b44253753285b184b154b1b051)) = box23860_18_gram42_run0 := by decide +kernel

private def box23860_18_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram42_run0.bind (run row23860Orientation.signs 25 0x63a9a375a5437532a6406340324043a9a3957385a375a094a543a0726042753285b194b064b0b96032408130a3957385a375))).map Grid.toRows)
private def box23860_18_gram42_run32 : Option (Grid 12) := box23860_18_gram42_run32Rows.map Grid.ofRows
private theorem box23860_18_gram42_run32_eq : (box23860_18_gram42_run0.bind (run row23860Orientation.signs 25 0x63a9a375a5437532a6406340324043a9a3957385a375a094a543a0726042753285b194b064b0b96032408130a3957385a375)) = box23860_18_gram42_run32 := by decide +kernel

private theorem box23860_18_gram42_run : box23860_18_gram41_left.bind (run row23860Orientation.signs 57 0x63a9a375a5437532a6406340324043a9a3957385a375a094a543a0726042753285b194b064b0b96032408130a3957385a37580b442537053a543a243753285b184b19541324084308130738580b4a3944253604275324351405194b091b0b9608430738580b44253753285b184b154b1b051) = box23860_18_gram42_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0x63a9a375a5437532a6406340324043a9a3957385a375a094a543a0726042753285b194b064b0b96032408130a3957385a37580b442537053a543a243753285b184b19541324084308130738580b4a3944253604275324351405194b091b0b9608430738580b44253753285b184b154b1b051 box23860_18_gram42_run0_eq (box23860_18_gram42_run32_eq)

def box23860_18_gram42 : Tree 12 := .close 57 0x63a9a375a5437532a6406340324043a9a3957385a375a094a543a0726042753285b194b064b0b96032408130a3957385a37580b442537053a543a243753285b184b19541324084308130738580b4a3944253604275324351405194b091b0b9608430738580b44253753285b184b154b1b051
private theorem box23860_18_gram42_checked : box23860_18_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram41_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram42_run (by decide +kernel)

private def box23860_18_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram41_right.bind (run row23860Orientation.signs 32 0x60a4609494a3a6939043a072635263424351534154314231403164b094a03240a3b943a9a375a543a243a072753294b0b960ba40a3957385a375a543a243a0726042753285b13240813095b6738580b4a394425370539543a243753243514051954194b064b0b9608430b310738580b442536052753285b165b184b154b1b05161b0))).map Grid.toRows)
private def box23860_18_gram43_run0 : Option (Grid 12) := box23860_18_gram43_run0Rows.map Grid.ofRows
private theorem box23860_18_gram43_run0_eq : (box23860_18_gram41_right.bind (run row23860Orientation.signs 32 0x60a4609494a3a6939043a072635263424351534154314231403164b094a03240a3b943a9a375a543a243a072753294b0b960ba40a3957385a375a543a243a0726042753285b13240813095b6738580b4a394425370539543a243753243514051954194b064b0b9608430b310738580b442536052753285b165b184b154b1b05161b0)) = box23860_18_gram43_run0 := by decide +kernel

private def box23860_18_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram43_run0.bind (run row23860Orientation.signs 32 0x60a4609494a3a6939043a072635263424351534154314231403164b094a03240a3b943a9a375a543a243a072753294b0b960ba40a3957385a375a543a243a0726042))).map Grid.toRows)
private def box23860_18_gram43_run32 : Option (Grid 12) := box23860_18_gram43_run32Rows.map Grid.ofRows
private theorem box23860_18_gram43_run32_eq : (box23860_18_gram43_run0.bind (run row23860Orientation.signs 32 0x60a4609494a3a6939043a072635263424351534154314231403164b094a03240a3b943a9a375a543a243a072753294b0b960ba40a3957385a375a543a243a0726042)) = box23860_18_gram43_run32 := by decide +kernel

private def box23860_18_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram43_run32.bind (run row23860Orientation.signs 1 0x60a4))).map Grid.toRows)
private def box23860_18_gram43_run64 : Option (Grid 12) := box23860_18_gram43_run64Rows.map Grid.ofRows
private theorem box23860_18_gram43_run64_eq : (box23860_18_gram43_run32.bind (run row23860Orientation.signs 1 0x60a4)) = box23860_18_gram43_run64 := by decide +kernel

private theorem box23860_18_gram43_run : box23860_18_gram41_right.bind (run row23860Orientation.signs 65 0x60a4609494a3a6939043a072635263424351534154314231403164b094a03240a3b943a9a375a543a243a072753294b0b960ba40a3957385a375a543a243a0726042753285b13240813095b6738580b4a394425370539543a243753243514051954194b064b0b9608430b310738580b442536052753285b165b184b154b1b05161b0) = box23860_18_gram43_run64 :=
  run_from_eq row23860Orientation.signs 32 33 0x60a4609494a3a6939043a072635263424351534154314231403164b094a03240a3b943a9a375a543a243a072753294b0b960ba40a3957385a375a543a243a0726042753285b13240813095b6738580b4a394425370539543a243753243514051954194b064b0b9608430b310738580b442536052753285b165b184b154b1b05161b0 box23860_18_gram43_run0_eq (run_from_eq row23860Orientation.signs 32 1 0x60a4609494a3a6939043a072635263424351534154314231403164b094a03240a3b943a9a375a543a243a072753294b0b960ba40a3957385a375a543a243a0726042 box23860_18_gram43_run32_eq (box23860_18_gram43_run64_eq))

def box23860_18_gram43 : Tree 12 := .close 65 0x60a4609494a3a6939043a072635263424351534154314231403164b094a03240a3b943a9a375a543a243a072753294b0b960ba40a3957385a375a543a243a0726042753285b13240813095b6738580b4a394425370539543a243753243514051954194b064b0b9608430b310738580b442536052753285b165b184b154b1b05161b0
private theorem box23860_18_gram43_checked : box23860_18_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram41_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram43_run (by decide +kernel)

def box23860_18_gram41 : Tree 12 := .split 15 0x7385a5b4a394753294b0b96084303210738580b44351b051405121505310 1 11 (97383290551819) box23860_18_gram42 box23860_18_gram43
private theorem box23860_18_gram41_checked : box23860_18_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram39_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram41_run box23860_18_gram41_left_eq box23860_18_gram41_right_eq box23860_18_gram42_checked box23860_18_gram43_checked

def box23860_18_gram39 : Tree 12 := .split 7 0x64b043108451405161b554b1b051 0 5 (176531518032806) box23860_18_gram40 box23860_18_gram41
private theorem box23860_18_gram39_checked : box23860_18_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram38_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram39_run box23860_18_gram39_left_eq box23860_18_gram39_right_eq box23860_18_gram40_checked box23860_18_gram41_checked

private def box23860_18_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram38_right.bind (run row23860Orientation.signs 13 0x95b6a5b4ba64605264b0b9609460426065404310405154b1b051))).map Grid.toRows)
private def box23860_18_gram44_run0 : Option (Grid 12) := box23860_18_gram44_run0Rows.map Grid.ofRows
private theorem box23860_18_gram44_run0_eq : (box23860_18_gram38_right.bind (run row23860Orientation.signs 13 0x95b6a5b4ba64605264b0b9609460426065404310405154b1b051)) = box23860_18_gram44_run0 := by decide +kernel

private theorem box23860_18_gram44_run : box23860_18_gram38_right.bind (run row23860Orientation.signs 13 0x95b6a5b4ba64605264b0b9609460426065404310405154b1b051) = box23860_18_gram44_run0 :=
  box23860_18_gram44_run0_eq

private def box23860_18_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram44_run0 0 0 0 5 (176531518032806) false).map Grid.toRows)
private def box23860_18_gram44_left : Option (Grid 12) := box23860_18_gram44_leftRows.map Grid.ofRows
private theorem box23860_18_gram44_left_eq : splitChild? row23860Orientation.signs box23860_18_gram44_run0 0 0 0 5 (176531518032806) false = box23860_18_gram44_left := by decide +kernel

private def box23860_18_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram44_run0 0 0 0 5 (176531518032806) true).map Grid.toRows)
private def box23860_18_gram44_right : Option (Grid 12) := box23860_18_gram44_rightRows.map Grid.ofRows
private theorem box23860_18_gram44_right_eq : splitChild? row23860Orientation.signs box23860_18_gram44_run0 0 0 0 5 (176531518032806) true = box23860_18_gram44_right := by decide +kernel

private def box23860_18_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram44_left.bind (run row23860Orientation.signs 32 0x90a4a074a0727042425121307420321074a994a797a59753a543a2437532425143219460426021307420321074a995b6a395738597a4a39495b39753a543a372605275324251654194b064b061b0b960956042606140213074203210738595b37053a243a37260527532b35143514251b051405132502150954065405310))).map Grid.toRows)
private def box23860_18_gram45_run0 : Option (Grid 12) := box23860_18_gram45_run0Rows.map Grid.ofRows
private theorem box23860_18_gram45_run0_eq : (box23860_18_gram44_left.bind (run row23860Orientation.signs 32 0x90a4a074a0727042425121307420321074a994a797a59753a543a2437532425143219460426021307420321074a995b6a395738597a4a39495b39753a543a372605275324251654194b064b061b0b960956042606140213074203210738595b37053a243a37260527532b35143514251b051405132502150954065405310)) = box23860_18_gram45_run0 := by decide +kernel

private def box23860_18_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram45_run0.bind (run row23860Orientation.signs 31 0x90a4a074a0727042425121307420321074a994a797a59753a543a2437532425143219460426021307420321074a995b6a395738597a4a39495b39753a543))).map Grid.toRows)
private def box23860_18_gram45_run32 : Option (Grid 12) := box23860_18_gram45_run32Rows.map Grid.ofRows
private theorem box23860_18_gram45_run32_eq : (box23860_18_gram45_run0.bind (run row23860Orientation.signs 31 0x90a4a074a0727042425121307420321074a994a797a59753a543a2437532425143219460426021307420321074a995b6a395738597a4a39495b39753a543)) = box23860_18_gram45_run32 := by decide +kernel

private theorem box23860_18_gram45_run : box23860_18_gram44_left.bind (run row23860Orientation.signs 63 0x90a4a074a0727042425121307420321074a994a797a59753a543a2437532425143219460426021307420321074a995b6a395738597a4a39495b39753a543a372605275324251654194b064b061b0b960956042606140213074203210738595b37053a243a37260527532b35143514251b051405132502150954065405310) = box23860_18_gram45_run32 :=
  run_from_eq row23860Orientation.signs 32 31 0x90a4a074a0727042425121307420321074a994a797a59753a543a2437532425143219460426021307420321074a995b6a395738597a4a39495b39753a543a372605275324251654194b064b061b0b960956042606140213074203210738595b37053a243a37260527532b35143514251b051405132502150954065405310 box23860_18_gram45_run0_eq (box23860_18_gram45_run32_eq)

def box23860_18_gram45 : Tree 12 := .close 63 0x90a4a074a0727042425121307420321074a994a797a59753a543a2437532425143219460426021307420321074a995b6a395738597a4a39495b39753a543a372605275324251654194b064b061b0b960956042606140213074203210738595b37053a243a37260527532b35143514251b051405132502150954065405310
private theorem box23860_18_gram45_checked : box23860_18_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram44_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram45_run (by decide +kernel)

private def box23860_18_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram44_right.bind (run row23860Orientation.signs 32 0x63a9a375a543a532a640a340a3b9a0b9a3967385a0727532ba40a640a240a0b97385a0724260ba40a243a07275327385a39442537053a243a3726352753294b064b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310))).map Grid.toRows)
private def box23860_18_gram46_run0 : Option (Grid 12) := box23860_18_gram46_run0Rows.map Grid.ofRows
private theorem box23860_18_gram46_run0_eq : (box23860_18_gram44_right.bind (run row23860Orientation.signs 32 0x63a9a375a543a532a640a340a3b9a0b9a3967385a0727532ba40a640a240a0b97385a0724260ba40a243a07275327385a39442537053a243a3726352753294b064b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310)) = box23860_18_gram46_run0 := by decide +kernel

private def box23860_18_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram46_run0.bind (run row23860Orientation.signs 18 0x63a9a375a543a532a640a340a3b9a0b9a3967385a0727532ba40a640a240a0b97385a072))).map Grid.toRows)
private def box23860_18_gram46_run32 : Option (Grid 12) := box23860_18_gram46_run32Rows.map Grid.ofRows
private theorem box23860_18_gram46_run32_eq : (box23860_18_gram46_run0.bind (run row23860Orientation.signs 18 0x63a9a375a543a532a640a340a3b9a0b9a3967385a0727532ba40a640a240a0b97385a072)) = box23860_18_gram46_run32 := by decide +kernel

private theorem box23860_18_gram46_run : box23860_18_gram44_right.bind (run row23860Orientation.signs 50 0x63a9a375a543a532a640a340a3b9a0b9a3967385a0727532ba40a640a240a0b97385a0724260ba40a243a07275327385a39442537053a243a3726352753294b064b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310) = box23860_18_gram46_run32 :=
  run_from_eq row23860Orientation.signs 32 18 0x63a9a375a543a532a640a340a3b9a0b9a3967385a0727532ba40a640a240a0b97385a0724260ba40a243a07275327385a39442537053a243a3726352753294b064b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310 box23860_18_gram46_run0_eq (box23860_18_gram46_run32_eq)

def box23860_18_gram46 : Tree 12 := .close 50 0x63a9a375a543a532a640a340a3b9a0b9a3967385a0727532ba40a640a240a0b97385a0724260ba40a243a07275327385a39442537053a243a3726352753294b064b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310
private theorem box23860_18_gram46_checked : box23860_18_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram44_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram46_run (by decide +kernel)

def box23860_18_gram44 : Tree 12 := .split 13 0x95b6a5b4ba64605264b0b9609460426065404310405154b1b051 0 5 (176531518032806) box23860_18_gram45 box23860_18_gram46
private theorem box23860_18_gram44_checked : box23860_18_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram38_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram44_run box23860_18_gram44_left_eq box23860_18_gram44_right_eq box23860_18_gram45_checked box23860_18_gram46_checked

def box23860_18_gram38 : Tree 12 := .split 5 0x73856052703265405310 1 11 (103080666220273) box23860_18_gram39 box23860_18_gram44
theorem box23860_18_gram38_checked : box23860_18_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram37_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram38_run box23860_18_gram38_left_eq box23860_18_gram38_right_eq box23860_18_gram39_checked box23860_18_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
