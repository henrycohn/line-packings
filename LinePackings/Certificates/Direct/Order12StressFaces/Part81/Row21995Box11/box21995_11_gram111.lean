module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram103_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_11_gram111_run0 : Option (Grid 12) := box21995_11_gram111_run0Rows.map Grid.ofRows
private theorem box21995_11_gram111_run0_eq : (box21995_11_gram103_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_11_gram111_run0 := by decide +kernel

private theorem box21995_11_gram111_run : box21995_11_gram103_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_11_gram111_run0 :=
  box21995_11_gram111_run0_eq

private def box21995_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram111_run0 0 0 1 11 (98260669822041) false).map Grid.toRows)
private def box21995_11_gram111_left : Option (Grid 12) := box21995_11_gram111_leftRows.map Grid.ofRows
private theorem box21995_11_gram111_left_eq : splitChild? row21995Orientation.signs box21995_11_gram111_run0 0 0 1 11 (98260669822041) false = box21995_11_gram111_left := by decide +kernel

private def box21995_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram111_run0 0 0 1 11 (98260669822041) true).map Grid.toRows)
private def box21995_11_gram111_right : Option (Grid 12) := box21995_11_gram111_rightRows.map Grid.ofRows
private theorem box21995_11_gram111_right_eq : splitChild? row21995Orientation.signs box21995_11_gram111_run0 0 0 1 11 (98260669822041) true = box21995_11_gram111_right := by decide +kernel

private def box21995_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram111_left.bind (run row21995Orientation.signs 2 0x738585b1))).map Grid.toRows)
private def box21995_11_gram112_run0 : Option (Grid 12) := box21995_11_gram112_run0Rows.map Grid.ofRows
private theorem box21995_11_gram112_run0_eq : (box21995_11_gram111_left.bind (run row21995Orientation.signs 2 0x738585b1)) = box21995_11_gram112_run0 := by decide +kernel

private theorem box21995_11_gram112_run : box21995_11_gram111_left.bind (run row21995Orientation.signs 2 0x738585b1) = box21995_11_gram112_run0 :=
  box21995_11_gram112_run0_eq

private def box21995_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram112_run0 0 0 0 5 (181366732883508) false).map Grid.toRows)
private def box21995_11_gram112_left : Option (Grid 12) := box21995_11_gram112_leftRows.map Grid.ofRows
private theorem box21995_11_gram112_left_eq : splitChild? row21995Orientation.signs box21995_11_gram112_run0 0 0 0 5 (181366732883508) false = box21995_11_gram112_left := by decide +kernel

private def box21995_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram112_run0 0 0 0 5 (181366732883508) true).map Grid.toRows)
private def box21995_11_gram112_right : Option (Grid 12) := box21995_11_gram112_rightRows.map Grid.ofRows
private theorem box21995_11_gram112_right_eq : splitChild? row21995Orientation.signs box21995_11_gram112_run0 0 0 0 5 (181366732883508) true = box21995_11_gram112_right := by decide +kernel

private def box21995_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram112_left.bind (run row21995Orientation.signs 32 0xa8b77385b732753285b1b781738581537052b7327532713285b173858153753285b1738590838153753285b1b69071203210738598b3815380537053b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram113_run0 : Option (Grid 12) := box21995_11_gram113_run0Rows.map Grid.ofRows
private theorem box21995_11_gram113_run0_eq : (box21995_11_gram112_left.bind (run row21995Orientation.signs 32 0xa8b77385b732753285b1b781738581537052b7327532713285b173858153753285b1738590838153753285b1b69071203210738598b3815380537053b351b251b05121505310)) = box21995_11_gram113_run0 := by decide +kernel

private def box21995_11_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram113_run0.bind (run row21995Orientation.signs 3 0xa8b77385b732))).map Grid.toRows)
private def box21995_11_gram113_run32 : Option (Grid 12) := box21995_11_gram113_run32Rows.map Grid.ofRows
private theorem box21995_11_gram113_run32_eq : (box21995_11_gram113_run0.bind (run row21995Orientation.signs 3 0xa8b77385b732)) = box21995_11_gram113_run32 := by decide +kernel

private theorem box21995_11_gram113_run : box21995_11_gram112_left.bind (run row21995Orientation.signs 35 0xa8b77385b732753285b1b781738581537052b7327532713285b173858153753285b1738590838153753285b1b69071203210738598b3815380537053b351b251b05121505310) = box21995_11_gram113_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xa8b77385b732753285b1b781738581537052b7327532713285b173858153753285b1738590838153753285b1b69071203210738598b3815380537053b351b251b05121505310 box21995_11_gram113_run0_eq (box21995_11_gram113_run32_eq)

private def box21995_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram113_run32 0 0 1 11 (95462027536774) false).map Grid.toRows)
private def box21995_11_gram113_left : Option (Grid 12) := box21995_11_gram113_leftRows.map Grid.ofRows
private theorem box21995_11_gram113_left_eq : splitChild? row21995Orientation.signs box21995_11_gram113_run32 0 0 1 11 (95462027536774) false = box21995_11_gram113_left := by decide +kernel

private def box21995_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram113_run32 0 0 1 11 (95462027536774) true).map Grid.toRows)
private def box21995_11_gram113_right : Option (Grid 12) := box21995_11_gram113_rightRows.map Grid.ofRows
private theorem box21995_11_gram113_right_eq : splitChild? row21995Orientation.signs box21995_11_gram113_run32 0 0 1 11 (95462027536774) true = box21995_11_gram113_right := by decide +kernel

private def box21995_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram113_left.bind (run row21995Orientation.signs 32 0xb781b75171baa164815361b2b7327532a6b0b690a0877385908370537532a0b17385a16498b380b361b2753285b1a6b0a1b0b690b310a8b7a187a087738580b38153a0b2b732753285b1b781b351b251b051))).map Grid.toRows)
private def box21995_11_gram114_run0 : Option (Grid 12) := box21995_11_gram114_run0Rows.map Grid.ofRows
private theorem box21995_11_gram114_run0_eq : (box21995_11_gram113_left.bind (run row21995Orientation.signs 32 0xb781b75171baa164815361b2b7327532a6b0b690a0877385908370537532a0b17385a16498b380b361b2753285b1a6b0a1b0b690b310a8b7a187a087738580b38153a0b2b732753285b1b781b351b251b051)) = box21995_11_gram114_run0 := by decide +kernel

private def box21995_11_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram114_run0.bind (run row21995Orientation.signs 9 0xb781b75171baa164815361b2b7327532a6b0))).map Grid.toRows)
private def box21995_11_gram114_run32 : Option (Grid 12) := box21995_11_gram114_run32Rows.map Grid.ofRows
private theorem box21995_11_gram114_run32_eq : (box21995_11_gram114_run0.bind (run row21995Orientation.signs 9 0xb781b75171baa164815361b2b7327532a6b0)) = box21995_11_gram114_run32 := by decide +kernel

private theorem box21995_11_gram114_run : box21995_11_gram113_left.bind (run row21995Orientation.signs 41 0xb781b75171baa164815361b2b7327532a6b0b690a0877385908370537532a0b17385a16498b380b361b2753285b1a6b0a1b0b690b310a8b7a187a087738580b38153a0b2b732753285b1b781b351b251b051) = box21995_11_gram114_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb781b75171baa164815361b2b7327532a6b0b690a0877385908370537532a0b17385a16498b380b361b2753285b1a6b0a1b0b690b310a8b7a187a087738580b38153a0b2b732753285b1b781b351b251b051 box21995_11_gram114_run0_eq (box21995_11_gram114_run32_eq)

def box21995_11_gram114 : Tree 12 := .close 41 0xb781b75171baa164815361b2b7327532a6b0b690a0877385908370537532a0b17385a16498b380b361b2753285b1a6b0a1b0b690b310a8b7a187a087738580b38153a0b2b732753285b1b781b351b251b051
private theorem box21995_11_gram114_checked : box21995_11_gram114.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram113_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram114_run (by decide +kernel)

private def box21995_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram113_right.bind (run row21995Orientation.signs 32 0xb753b38253727352753275b1b781b281827171ba7385a164825361b2b7327532713285b1a6b0b690a0877385908381537053753285b1a0b1a091a1b091b08130a8b77385a16498b380b361b2b732753285b1a6b0b690b310a187a087738580b38153a0b260b2753285b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram115_run0 : Option (Grid 12) := box21995_11_gram115_run0Rows.map Grid.ofRows
private theorem box21995_11_gram115_run0_eq : (box21995_11_gram113_right.bind (run row21995Orientation.signs 32 0xb753b38253727352753275b1b781b281827171ba7385a164825361b2b7327532713285b1a6b0b690a0877385908381537053753285b1a0b1a091a1b091b08130a8b77385a16498b380b361b2b732753285b1a6b0b690b310a187a087738580b38153a0b260b2753285b1b351b251b051)) = box21995_11_gram115_run0 := by decide +kernel

private def box21995_11_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram115_run0.bind (run row21995Orientation.signs 24 0xb753b38253727352753275b1b781b281827171ba7385a164825361b2b7327532713285b1a6b0b690a087738590838153))).map Grid.toRows)
private def box21995_11_gram115_run32 : Option (Grid 12) := box21995_11_gram115_run32Rows.map Grid.ofRows
private theorem box21995_11_gram115_run32_eq : (box21995_11_gram115_run0.bind (run row21995Orientation.signs 24 0xb753b38253727352753275b1b781b281827171ba7385a164825361b2b7327532713285b1a6b0b690a087738590838153)) = box21995_11_gram115_run32 := by decide +kernel

private theorem box21995_11_gram115_run : box21995_11_gram113_right.bind (run row21995Orientation.signs 56 0xb753b38253727352753275b1b781b281827171ba7385a164825361b2b7327532713285b1a6b0b690a0877385908381537053753285b1a0b1a091a1b091b08130a8b77385a16498b380b361b2b732753285b1a6b0b690b310a187a087738580b38153a0b260b2753285b1b351b251b051) = box21995_11_gram115_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xb753b38253727352753275b1b781b281827171ba7385a164825361b2b7327532713285b1a6b0b690a0877385908381537053753285b1a0b1a091a1b091b08130a8b77385a16498b380b361b2b732753285b1a6b0b690b310a187a087738580b38153a0b260b2753285b1b351b251b051 box21995_11_gram115_run0_eq (box21995_11_gram115_run32_eq)

def box21995_11_gram115 : Tree 12 := .close 56 0xb753b38253727352753275b1b781b281827171ba7385a164825361b2b7327532713285b1a6b0b690a0877385908381537053753285b1a0b1a091a1b091b08130a8b77385a16498b380b361b2b732753285b1a6b0b690b310a187a087738580b38153a0b260b2753285b1b351b251b051
private theorem box21995_11_gram115_checked : box21995_11_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram113_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram115_run (by decide +kernel)

def box21995_11_gram113 : Tree 12 := .split 35 0xa8b77385b732753285b1b781738581537052b7327532713285b173858153753285b1738590838153753285b1b69071203210738598b3815380537053b351b251b05121505310 1 11 (95462027536774) box21995_11_gram114 box21995_11_gram115
private theorem box21995_11_gram113_checked : box21995_11_gram113.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram112_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram113_run box21995_11_gram113_left_eq box21995_11_gram113_right_eq box21995_11_gram114_checked box21995_11_gram115_checked

private def box21995_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram112_right.bind (run row21995Orientation.signs 17 0x9083705275327132738598b375327120b3103210738580537053b351b05121505310))).map Grid.toRows)
private def box21995_11_gram116_run0 : Option (Grid 12) := box21995_11_gram116_run0Rows.map Grid.ofRows
private theorem box21995_11_gram116_run0_eq : (box21995_11_gram112_right.bind (run row21995Orientation.signs 17 0x9083705275327132738598b375327120b3103210738580537053b351b05121505310)) = box21995_11_gram116_run0 := by decide +kernel

private theorem box21995_11_gram116_run : box21995_11_gram112_right.bind (run row21995Orientation.signs 17 0x9083705275327132738598b375327120b3103210738580537053b351b05121505310) = box21995_11_gram116_run0 :=
  box21995_11_gram116_run0_eq

private def box21995_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram116_run0 0 0 1 11 (95462027536774) false).map Grid.toRows)
private def box21995_11_gram116_left : Option (Grid 12) := box21995_11_gram116_leftRows.map Grid.ofRows
private theorem box21995_11_gram116_left_eq : splitChild? row21995Orientation.signs box21995_11_gram116_run0 0 0 1 11 (95462027536774) false = box21995_11_gram116_left := by decide +kernel

private def box21995_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram116_run0 0 0 1 11 (95462027536774) true).map Grid.toRows)
private def box21995_11_gram116_right : Option (Grid 12) := box21995_11_gram116_rightRows.map Grid.ofRows
private theorem box21995_11_gram116_right_eq : splitChild? row21995Orientation.signs box21995_11_gram116_run0 0 0 1 11 (95462027536774) true = box21995_11_gram116_right := by decide +kernel

private def box21995_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram116_left.bind (run row21995Orientation.signs 32 0xa18771a5a875a175a164a5327532a1328132a8b1a5b1a27182717321a6b0a3b071baa3b8a1b8a187a0877385a16461b2b7327532a0b1a891a6b0a1b091b0b690a0877385a164a2b39083a8b261b2753285b1a0b1a6b0a1b0b6908130a3b8a0877385a16498b382b380b39083a8b261b27532a6b0b690b310a187a087738598b380b38253a8b2a0b285b182b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram117_run0 : Option (Grid 12) := box21995_11_gram117_run0Rows.map Grid.ofRows
private theorem box21995_11_gram117_run0_eq : (box21995_11_gram116_left.bind (run row21995Orientation.signs 32 0xa18771a5a875a175a164a5327532a1328132a8b1a5b1a27182717321a6b0a3b071baa3b8a1b8a187a0877385a16461b2b7327532a0b1a891a6b0a1b091b0b690a0877385a164a2b39083a8b261b2753285b1a0b1a6b0a1b0b6908130a3b8a0877385a16498b382b380b39083a8b261b27532a6b0b690b310a187a087738598b380b38253a8b2a0b285b182b1b351b251b051)) = box21995_11_gram117_run0 := by decide +kernel

private def box21995_11_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram117_run0.bind (run row21995Orientation.signs 32 0xa18771a5a875a175a164a5327532a1328132a8b1a5b1a27182717321a6b0a3b071baa3b8a1b8a187a0877385a16461b2b7327532a0b1a891a6b0a1b091b0b690a0877385a164a2b39083a8b261b2753285b1))).map Grid.toRows)
private def box21995_11_gram117_run32 : Option (Grid 12) := box21995_11_gram117_run32Rows.map Grid.ofRows
private theorem box21995_11_gram117_run32_eq : (box21995_11_gram117_run0.bind (run row21995Orientation.signs 32 0xa18771a5a875a175a164a5327532a1328132a8b1a5b1a27182717321a6b0a3b071baa3b8a1b8a187a0877385a16461b2b7327532a0b1a891a6b0a1b091b0b690a0877385a164a2b39083a8b261b2753285b1)) = box21995_11_gram117_run32 := by decide +kernel

private def box21995_11_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram117_run32.bind (run row21995Orientation.signs 9 0xa18771a5a875a175a164a5327532a1328132))).map Grid.toRows)
private def box21995_11_gram117_run64 : Option (Grid 12) := box21995_11_gram117_run64Rows.map Grid.ofRows
private theorem box21995_11_gram117_run64_eq : (box21995_11_gram117_run32.bind (run row21995Orientation.signs 9 0xa18771a5a875a175a164a5327532a1328132)) = box21995_11_gram117_run64 := by decide +kernel

private theorem box21995_11_gram117_run : box21995_11_gram116_left.bind (run row21995Orientation.signs 73 0xa18771a5a875a175a164a5327532a1328132a8b1a5b1a27182717321a6b0a3b071baa3b8a1b8a187a0877385a16461b2b7327532a0b1a891a6b0a1b091b0b690a0877385a164a2b39083a8b261b2753285b1a0b1a6b0a1b0b6908130a3b8a0877385a16498b382b380b39083a8b261b27532a6b0b690b310a187a087738598b380b38253a8b2a0b285b182b1b351b251b051) = box21995_11_gram117_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0xa18771a5a875a175a164a5327532a1328132a8b1a5b1a27182717321a6b0a3b071baa3b8a1b8a187a0877385a16461b2b7327532a0b1a891a6b0a1b091b0b690a0877385a164a2b39083a8b261b2753285b1a0b1a6b0a1b0b6908130a3b8a0877385a16498b382b380b39083a8b261b27532a6b0b690b310a187a087738598b380b38253a8b2a0b285b182b1b351b251b051 box21995_11_gram117_run0_eq (run_from_eq row21995Orientation.signs 32 9 0xa18771a5a875a175a164a5327532a1328132a8b1a5b1a27182717321a6b0a3b071baa3b8a1b8a187a0877385a16461b2b7327532a0b1a891a6b0a1b091b0b690a0877385a164a2b39083a8b261b2753285b1 box21995_11_gram117_run32_eq (box21995_11_gram117_run64_eq))

def box21995_11_gram117 : Tree 12 := .close 73 0xa18771a5a875a175a164a5327532a1328132a8b1a5b1a27182717321a6b0a3b071baa3b8a1b8a187a0877385a16461b2b7327532a0b1a891a6b0a1b091b0b690a0877385a164a2b39083a8b261b2753285b1a0b1a6b0a1b0b6908130a3b8a0877385a16498b382b380b39083a8b261b27532a6b0b690b310a187a087738598b380b38253a8b2a0b285b182b1b351b251b051
private theorem box21995_11_gram117_checked : box21995_11_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram116_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram117_run (by decide +kernel)

private def box21995_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram116_right.bind (run row21995Orientation.signs 32 0x81b585b3b38285328132827171baa164b732b781a6b0a087738561b2b7327532a0b1a891a09191b0b690a1877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b2b31098b382b3a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram118_run0 : Option (Grid 12) := box21995_11_gram118_run0Rows.map Grid.ofRows
private theorem box21995_11_gram118_run0_eq : (box21995_11_gram116_right.bind (run row21995Orientation.signs 32 0x81b585b3b38285328132827171baa164b732b781a6b0a087738561b2b7327532a0b1a891a09191b0b690a1877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b2b31098b382b3a0b285b1b351b251b051)) = box21995_11_gram118_run0 := by decide +kernel

private def box21995_11_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram118_run0.bind (run row21995Orientation.signs 15 0x81b585b3b38285328132827171baa164b732b781a6b0a087738561b2b732))).map Grid.toRows)
private def box21995_11_gram118_run32 : Option (Grid 12) := box21995_11_gram118_run32Rows.map Grid.ofRows
private theorem box21995_11_gram118_run32_eq : (box21995_11_gram118_run0.bind (run row21995Orientation.signs 15 0x81b585b3b38285328132827171baa164b732b781a6b0a087738561b2b732)) = box21995_11_gram118_run32 := by decide +kernel

private theorem box21995_11_gram118_run : box21995_11_gram116_right.bind (run row21995Orientation.signs 47 0x81b585b3b38285328132827171baa164b732b781a6b0a087738561b2b7327532a0b1a891a09191b0b690a1877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b2b31098b382b3a0b285b1b351b251b051) = box21995_11_gram118_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x81b585b3b38285328132827171baa164b732b781a6b0a087738561b2b7327532a0b1a891a09191b0b690a1877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b2b31098b382b3a0b285b1b351b251b051 box21995_11_gram118_run0_eq (box21995_11_gram118_run32_eq)

def box21995_11_gram118 : Tree 12 := .close 47 0x81b585b3b38285328132827171baa164b732b781a6b0a087738561b2b7327532a0b1a891a09191b0b690a1877385a1649083a8b261b2753285b1a6b0b6908130a087738598b382b380b39083a8b2b31098b382b3a0b285b1b351b251b051
private theorem box21995_11_gram118_checked : box21995_11_gram118.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram116_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram118_run (by decide +kernel)

def box21995_11_gram116 : Tree 12 := .split 17 0x9083705275327132738598b375327120b3103210738580537053b351b05121505310 1 11 (95462027536774) box21995_11_gram117 box21995_11_gram118
private theorem box21995_11_gram116_checked : box21995_11_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram112_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram116_run box21995_11_gram116_left_eq box21995_11_gram116_right_eq box21995_11_gram117_checked box21995_11_gram118_checked

def box21995_11_gram112 : Tree 12 := .split 2 0x738585b1 0 5 (181366732883508) box21995_11_gram113 box21995_11_gram116
private theorem box21995_11_gram112_checked : box21995_11_gram112.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram111_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram112_run box21995_11_gram112_left_eq box21995_11_gram112_right_eq box21995_11_gram113_checked box21995_11_gram116_checked

private def box21995_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram111_right.bind (run row21995Orientation.signs 4 0x738598b385b1b351))).map Grid.toRows)
private def box21995_11_gram119_run0 : Option (Grid 12) := box21995_11_gram119_run0Rows.map Grid.ofRows
private theorem box21995_11_gram119_run0_eq : (box21995_11_gram111_right.bind (run row21995Orientation.signs 4 0x738598b385b1b351)) = box21995_11_gram119_run0 := by decide +kernel

private theorem box21995_11_gram119_run : box21995_11_gram111_right.bind (run row21995Orientation.signs 4 0x738598b385b1b351) = box21995_11_gram119_run0 :=
  box21995_11_gram119_run0_eq

private def box21995_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram119_run0 0 0 0 5 (181366732883508) false).map Grid.toRows)
private def box21995_11_gram119_left : Option (Grid 12) := box21995_11_gram119_leftRows.map Grid.ofRows
private theorem box21995_11_gram119_left_eq : splitChild? row21995Orientation.signs box21995_11_gram119_run0 0 0 0 5 (181366732883508) false = box21995_11_gram119_left := by decide +kernel

private def box21995_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram119_run0 0 0 0 5 (181366732883508) true).map Grid.toRows)
private def box21995_11_gram119_right : Option (Grid 12) := box21995_11_gram119_rightRows.map Grid.ofRows
private theorem box21995_11_gram119_right_eq : splitChild? row21995Orientation.signs box21995_11_gram119_run0 0 0 0 5 (181366732883508) true = box21995_11_gram119_right := by decide +kernel

private def box21995_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram119_left.bind (run row21995Orientation.signs 14 0x7385705275327132b69073857532b720712032107053b05121505310))).map Grid.toRows)
private def box21995_11_gram120_run0 : Option (Grid 12) := box21995_11_gram120_run0Rows.map Grid.ofRows
private theorem box21995_11_gram120_run0_eq : (box21995_11_gram119_left.bind (run row21995Orientation.signs 14 0x7385705275327132b69073857532b720712032107053b05121505310)) = box21995_11_gram120_run0 := by decide +kernel

private theorem box21995_11_gram120_run : box21995_11_gram119_left.bind (run row21995Orientation.signs 14 0x7385705275327132b69073857532b720712032107053b05121505310) = box21995_11_gram120_run0 :=
  box21995_11_gram120_run0_eq

private def box21995_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram120_run0 0 0 1 11 (101059312107308) false).map Grid.toRows)
private def box21995_11_gram120_left : Option (Grid 12) := box21995_11_gram120_leftRows.map Grid.ofRows
private theorem box21995_11_gram120_left_eq : splitChild? row21995Orientation.signs box21995_11_gram120_run0 0 0 1 11 (101059312107308) false = box21995_11_gram120_left := by decide +kernel

private def box21995_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram120_run0 0 0 1 11 (101059312107308) true).map Grid.toRows)
private def box21995_11_gram120_right : Option (Grid 12) := box21995_11_gram120_rightRows.map Grid.ofRows
private theorem box21995_11_gram120_right_eq : splitChild? row21995Orientation.signs box21995_11_gram120_run0 0 0 1 11 (101059312107308) true = box21995_11_gram120_right := by decide +kernel

private def box21995_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram120_left.bind (run row21995Orientation.signs 32 0xb781b75171baa164b73275327132a6b0a0877385705361b27532a0b1a891a09191b0b6907385a164908361b2753285b1a6b0b6908130a187a087738598b380b3908360b2753285b1b690b310a8b7738598b380b38153a0b260b2b73285b1b781b351b251b051))).map Grid.toRows)
private def box21995_11_gram121_run0 : Option (Grid 12) := box21995_11_gram121_run0Rows.map Grid.ofRows
private theorem box21995_11_gram121_run0_eq : (box21995_11_gram120_left.bind (run row21995Orientation.signs 32 0xb781b75171baa164b73275327132a6b0a0877385705361b27532a0b1a891a09191b0b6907385a164908361b2753285b1a6b0b6908130a187a087738598b380b3908360b2753285b1b690b310a8b7738598b380b38153a0b260b2b73285b1b781b351b251b051)) = box21995_11_gram121_run0 := by decide +kernel

private def box21995_11_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram121_run0.bind (run row21995Orientation.signs 19 0xb781b75171baa164b73275327132a6b0a0877385705361b27532a0b1a891a09191b0b6907385))).map Grid.toRows)
private def box21995_11_gram121_run32 : Option (Grid 12) := box21995_11_gram121_run32Rows.map Grid.ofRows
private theorem box21995_11_gram121_run32_eq : (box21995_11_gram121_run0.bind (run row21995Orientation.signs 19 0xb781b75171baa164b73275327132a6b0a0877385705361b27532a0b1a891a09191b0b6907385)) = box21995_11_gram121_run32 := by decide +kernel

private theorem box21995_11_gram121_run : box21995_11_gram120_left.bind (run row21995Orientation.signs 51 0xb781b75171baa164b73275327132a6b0a0877385705361b27532a0b1a891a09191b0b6907385a164908361b2753285b1a6b0b6908130a187a087738598b380b3908360b2753285b1b690b310a8b7738598b380b38153a0b260b2b73285b1b781b351b251b051) = box21995_11_gram121_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xb781b75171baa164b73275327132a6b0a0877385705361b27532a0b1a891a09191b0b6907385a164908361b2753285b1a6b0b6908130a187a087738598b380b3908360b2753285b1b690b310a8b7738598b380b38153a0b260b2b73285b1b781b351b251b051 box21995_11_gram121_run0_eq (box21995_11_gram121_run32_eq)

def box21995_11_gram121 : Tree 12 := .close 51 0xb781b75171baa164b73275327132a6b0a0877385705361b27532a0b1a891a09191b0b6907385a164908361b2753285b1a6b0b6908130a187a087738598b380b3908360b2753285b1b690b310a8b7738598b380b38153a0b260b2b73285b1b781b351b251b051
private theorem box21995_11_gram121_checked : box21995_11_gram121.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram120_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram121_run (by decide +kernel)

private def box21995_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram120_right.bind (run row21995Orientation.signs 32 0x307170517531732171baa164b751a6b071baa087a16461b2b7327532a0b1a891a091b7817051a6b0b69071baa0877385a164705361b260b2b7327532a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1a091a6b0b6908130a0877385a16498b382b380b3a8b261b260b2753285b1a6b091b0b690b310a087738582b380b38153a8b2a0b260b285b182b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram122_run0 : Option (Grid 12) := box21995_11_gram122_run0Rows.map Grid.ofRows
private theorem box21995_11_gram122_run0_eq : (box21995_11_gram120_right.bind (run row21995Orientation.signs 32 0x307170517531732171baa164b751a6b071baa087a16461b2b7327532a0b1a891a091b7817051a6b0b69071baa0877385a164705361b260b2b7327532a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1a091a6b0b6908130a0877385a16498b382b380b3a8b261b260b2753285b1a6b091b0b690b310a087738582b380b38153a8b2a0b260b285b182b1b351b251b051)) = box21995_11_gram122_run0 := by decide +kernel

private def box21995_11_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram122_run0.bind (run row21995Orientation.signs 32 0x307170517531732171baa164b751a6b071baa087a16461b2b7327532a0b1a891a091b7817051a6b0b69071baa0877385a164705361b260b2b7327532a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1))).map Grid.toRows)
private def box21995_11_gram122_run32 : Option (Grid 12) := box21995_11_gram122_run32Rows.map Grid.ofRows
private theorem box21995_11_gram122_run32_eq : (box21995_11_gram122_run0.bind (run row21995Orientation.signs 32 0x307170517531732171baa164b751a6b071baa087a16461b2b7327532a0b1a891a091b7817051a6b0b69071baa0877385a164705361b260b2b7327532a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1)) = box21995_11_gram122_run32 := by decide +kernel

private def box21995_11_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram122_run32.bind (run row21995Orientation.signs 12 0x307170517531732171baa164b751a6b071baa087a16461b2))).map Grid.toRows)
private def box21995_11_gram122_run64 : Option (Grid 12) := box21995_11_gram122_run64Rows.map Grid.ofRows
private theorem box21995_11_gram122_run64_eq : (box21995_11_gram122_run32.bind (run row21995Orientation.signs 12 0x307170517531732171baa164b751a6b071baa087a16461b2)) = box21995_11_gram122_run64 := by decide +kernel

private theorem box21995_11_gram122_run : box21995_11_gram120_right.bind (run row21995Orientation.signs 76 0x307170517531732171baa164b751a6b071baa087a16461b2b7327532a0b1a891a091b7817051a6b0b69071baa0877385a164705361b260b2b7327532a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1a091a6b0b6908130a0877385a16498b382b380b3a8b261b260b2753285b1a6b091b0b690b310a087738582b380b38153a8b2a0b260b285b182b1b351b251b051) = box21995_11_gram122_run64 :=
  run_from_eq row21995Orientation.signs 32 44 0x307170517531732171baa164b751a6b071baa087a16461b2b7327532a0b1a891a091b7817051a6b0b69071baa0877385a164705361b260b2b7327532a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1a091a6b0b6908130a0877385a16498b382b380b3a8b261b260b2753285b1a6b091b0b690b310a087738582b380b38153a8b2a0b260b285b182b1b351b251b051 box21995_11_gram122_run0_eq (run_from_eq row21995Orientation.signs 32 12 0x307170517531732171baa164b751a6b071baa087a16461b2b7327532a0b1a891a091b7817051a6b0b69071baa0877385a164705361b260b2b7327532a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1 box21995_11_gram122_run32_eq (box21995_11_gram122_run64_eq))

def box21995_11_gram122 : Tree 12 := .close 76 0x307170517531732171baa164b751a6b071baa087a16461b2b7327532a0b1a891a091b7817051a6b0b69071baa0877385a164705361b260b2b7327532a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1a091a6b0b6908130a0877385a16498b382b380b3a8b261b260b2753285b1a6b091b0b690b310a087738582b380b38153a8b2a0b260b285b182b1b351b251b051
private theorem box21995_11_gram122_checked : box21995_11_gram122.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram120_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram122_run (by decide +kernel)

def box21995_11_gram120 : Tree 12 := .split 14 0x7385705275327132b69073857532b720712032107053b05121505310 1 11 (101059312107308) box21995_11_gram121 box21995_11_gram122
private theorem box21995_11_gram120_checked : box21995_11_gram120.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram119_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram120_run box21995_11_gram120_left_eq box21995_11_gram120_right_eq box21995_11_gram121_checked box21995_11_gram122_checked

private def box21995_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram119_right.bind (run row21995Orientation.signs 17 0x73857052753271327385753273857532b69071203210908380537053b05121505310))).map Grid.toRows)
private def box21995_11_gram123_run0 : Option (Grid 12) := box21995_11_gram123_run0Rows.map Grid.ofRows
private theorem box21995_11_gram123_run0_eq : (box21995_11_gram119_right.bind (run row21995Orientation.signs 17 0x73857052753271327385753273857532b69071203210908380537053b05121505310)) = box21995_11_gram123_run0 := by decide +kernel

private theorem box21995_11_gram123_run : box21995_11_gram119_right.bind (run row21995Orientation.signs 17 0x73857052753271327385753273857532b69071203210908380537053b05121505310) = box21995_11_gram123_run0 :=
  box21995_11_gram123_run0_eq

private def box21995_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram123_run0 0 0 1 11 (101059312107308) false).map Grid.toRows)
private def box21995_11_gram123_left : Option (Grid 12) := box21995_11_gram123_leftRows.map Grid.ofRows
private theorem box21995_11_gram123_left_eq : splitChild? row21995Orientation.signs box21995_11_gram123_run0 0 0 1 11 (101059312107308) false = box21995_11_gram123_left := by decide +kernel

private def box21995_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram123_run0 0 0 1 11 (101059312107308) true).map Grid.toRows)
private def box21995_11_gram123_right : Option (Grid 12) := box21995_11_gram123_rightRows.map Grid.ofRows
private theorem box21995_11_gram123_right_eq : splitChild? row21995Orientation.signs box21995_11_gram123_run0 0 0 1 11 (101059312107308) true = box21995_11_gram123_right := by decide +kernel

private def box21995_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram123_left.bind (run row21995Orientation.signs 32 0x20a7a287a087a87585b382b3b382a532853275328032a8b1a5b175b1a2b1a0b1a891b781a2718271705171baa1877385a164a27361b2b7327532a891b781a6b0a3b0a1b0b69071baa3b8a0877385a16461b260b2b7327532a0b1a891a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1a6b0b6908130a087738598b385b3a2b382b380b39083a8b260b27532b690b310a3b8738598b382b3a0b260b2753285b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram124_run0 : Option (Grid 12) := box21995_11_gram124_run0Rows.map Grid.ofRows
private theorem box21995_11_gram124_run0_eq : (box21995_11_gram123_left.bind (run row21995Orientation.signs 32 0x20a7a287a087a87585b382b3b382a532853275328032a8b1a5b175b1a2b1a0b1a891b781a2718271705171baa1877385a164a27361b2b7327532a891b781a6b0a3b0a1b0b69071baa3b8a0877385a16461b260b2b7327532a0b1a891a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1a6b0b6908130a087738598b385b3a2b382b380b39083a8b260b27532b690b310a3b8738598b382b3a0b260b2753285b1b351b251b051)) = box21995_11_gram124_run0 := by decide +kernel

private def box21995_11_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram124_run0.bind (run row21995Orientation.signs 32 0x20a7a287a087a87585b382b3b382a532853275328032a8b1a5b175b1a2b1a0b1a891b781a2718271705171baa1877385a164a27361b2b7327532a891b781a6b0a3b0a1b0b69071baa3b8a0877385a16461b260b2b7327532a0b1a891a091a6b091b0b690a187a0877385a1649083))).map Grid.toRows)
private def box21995_11_gram124_run32 : Option (Grid 12) := box21995_11_gram124_run32Rows.map Grid.ofRows
private theorem box21995_11_gram124_run32_eq : (box21995_11_gram124_run0.bind (run row21995Orientation.signs 32 0x20a7a287a087a87585b382b3b382a532853275328032a8b1a5b175b1a2b1a0b1a891b781a2718271705171baa1877385a164a27361b2b7327532a891b781a6b0a3b0a1b0b69071baa3b8a0877385a16461b260b2b7327532a0b1a891a091a6b091b0b690a187a0877385a1649083)) = box21995_11_gram124_run32 := by decide +kernel

private def box21995_11_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram124_run32.bind (run row21995Orientation.signs 23 0x20a7a287a087a87585b382b3b382a532853275328032a8b1a5b175b1a2b1a0b1a891b781a2718271705171baa187))).map Grid.toRows)
private def box21995_11_gram124_run64 : Option (Grid 12) := box21995_11_gram124_run64Rows.map Grid.ofRows
private theorem box21995_11_gram124_run64_eq : (box21995_11_gram124_run32.bind (run row21995Orientation.signs 23 0x20a7a287a087a87585b382b3b382a532853275328032a8b1a5b175b1a2b1a0b1a891b781a2718271705171baa187)) = box21995_11_gram124_run64 := by decide +kernel

private theorem box21995_11_gram124_run : box21995_11_gram123_left.bind (run row21995Orientation.signs 87 0x20a7a287a087a87585b382b3b382a532853275328032a8b1a5b175b1a2b1a0b1a891b781a2718271705171baa1877385a164a27361b2b7327532a891b781a6b0a3b0a1b0b69071baa3b8a0877385a16461b260b2b7327532a0b1a891a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1a6b0b6908130a087738598b385b3a2b382b380b39083a8b260b27532b690b310a3b8738598b382b3a0b260b2753285b1b351b251b051) = box21995_11_gram124_run64 :=
  run_from_eq row21995Orientation.signs 32 55 0x20a7a287a087a87585b382b3b382a532853275328032a8b1a5b175b1a2b1a0b1a891b781a2718271705171baa1877385a164a27361b2b7327532a891b781a6b0a3b0a1b0b69071baa3b8a0877385a16461b260b2b7327532a0b1a891a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1a6b0b6908130a087738598b385b3a2b382b380b39083a8b260b27532b690b310a3b8738598b382b3a0b260b2753285b1b351b251b051 box21995_11_gram124_run0_eq (run_from_eq row21995Orientation.signs 32 23 0x20a7a287a087a87585b382b3b382a532853275328032a8b1a5b175b1a2b1a0b1a891b781a2718271705171baa1877385a164a27361b2b7327532a891b781a6b0a3b0a1b0b69071baa3b8a0877385a16461b260b2b7327532a0b1a891a091a6b091b0b690a187a0877385a1649083 box21995_11_gram124_run32_eq (box21995_11_gram124_run64_eq))

def box21995_11_gram124 : Tree 12 := .close 87 0x20a7a287a087a87585b382b3b382a532853275328032a8b1a5b175b1a2b1a0b1a891b781a2718271705171baa1877385a164a27361b2b7327532a891b781a6b0a3b0a1b0b69071baa3b8a0877385a16461b260b2b7327532a0b1a891a091a6b091b0b690a187a0877385a1649083a8b261b260b2753285b1a6b0b6908130a087738598b385b3a2b382b380b39083a8b260b27532b690b310a3b8738598b382b3a0b260b2753285b1b351b251b051
private theorem box21995_11_gram124_checked : box21995_11_gram124.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram123_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram124_run (by decide +kernel)

private def box21995_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram123_right.bind (run row21995Orientation.signs 32 0xb185817585b3b38285328132827171baa16461b2b732b781a6b0b69071baa08773857532a0b1a891a0917385a16461b260b2b7327532a6b091b0b690a08773859083a8b298b385b382b380b3b310a0b260b2b251b051))).map Grid.toRows)
private def box21995_11_gram125_run0 : Option (Grid 12) := box21995_11_gram125_run0Rows.map Grid.ofRows
private theorem box21995_11_gram125_run0_eq : (box21995_11_gram123_right.bind (run row21995Orientation.signs 32 0xb185817585b3b38285328132827171baa16461b2b732b781a6b0b69071baa08773857532a0b1a891a0917385a16461b260b2b7327532a6b091b0b690a08773859083a8b298b385b382b380b3b310a0b260b2b251b051)) = box21995_11_gram125_run0 := by decide +kernel

private def box21995_11_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram125_run0.bind (run row21995Orientation.signs 11 0xb185817585b3b38285328132827171baa16461b2b732))).map Grid.toRows)
private def box21995_11_gram125_run32 : Option (Grid 12) := box21995_11_gram125_run32Rows.map Grid.ofRows
private theorem box21995_11_gram125_run32_eq : (box21995_11_gram125_run0.bind (run row21995Orientation.signs 11 0xb185817585b3b38285328132827171baa16461b2b732)) = box21995_11_gram125_run32 := by decide +kernel

private theorem box21995_11_gram125_run : box21995_11_gram123_right.bind (run row21995Orientation.signs 43 0xb185817585b3b38285328132827171baa16461b2b732b781a6b0b69071baa08773857532a0b1a891a0917385a16461b260b2b7327532a6b091b0b690a08773859083a8b298b385b382b380b3b310a0b260b2b251b051) = box21995_11_gram125_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xb185817585b3b38285328132827171baa16461b2b732b781a6b0b69071baa08773857532a0b1a891a0917385a16461b260b2b7327532a6b091b0b690a08773859083a8b298b385b382b380b3b310a0b260b2b251b051 box21995_11_gram125_run0_eq (box21995_11_gram125_run32_eq)

def box21995_11_gram125 : Tree 12 := .close 43 0xb185817585b3b38285328132827171baa16461b2b732b781a6b0b69071baa08773857532a0b1a891a0917385a16461b260b2b7327532a6b091b0b690a08773859083a8b298b385b382b380b3b310a0b260b2b251b051
private theorem box21995_11_gram125_checked : box21995_11_gram125.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram123_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram125_run (by decide +kernel)

def box21995_11_gram123 : Tree 12 := .split 17 0x73857052753271327385753273857532b69071203210908380537053b05121505310 1 11 (101059312107308) box21995_11_gram124 box21995_11_gram125
private theorem box21995_11_gram123_checked : box21995_11_gram123.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram119_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram123_run box21995_11_gram123_left_eq box21995_11_gram123_right_eq box21995_11_gram124_checked box21995_11_gram125_checked

def box21995_11_gram119 : Tree 12 := .split 4 0x738598b385b1b351 0 5 (181366732883508) box21995_11_gram120 box21995_11_gram123
private theorem box21995_11_gram119_checked : box21995_11_gram119.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram119_run box21995_11_gram119_left_eq box21995_11_gram119_right_eq box21995_11_gram120_checked box21995_11_gram123_checked

def box21995_11_gram111 : Tree 12 := .split 1 0x5310 1 11 (98260669822041) box21995_11_gram112 box21995_11_gram119
theorem box21995_11_gram111_checked : box21995_11_gram111.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram103_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram111_run box21995_11_gram111_left_eq box21995_11_gram111_right_eq box21995_11_gram112_checked box21995_11_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
