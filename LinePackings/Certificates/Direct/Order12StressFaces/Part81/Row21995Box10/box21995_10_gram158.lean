module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_10_gram158_run : box21995_10_gram157_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram157_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram157_left

private def box21995_10_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram157_left 0 0 1 11 (109305216437151) false).map Grid.toRows)
private def box21995_10_gram158_left : Option (Grid 12) := box21995_10_gram158_leftRows.map Grid.ofRows
private theorem box21995_10_gram158_left_eq : splitChild? row21995Orientation.signs box21995_10_gram157_left 0 0 1 11 (109305216437151) false = box21995_10_gram158_left := by decide +kernel

private def box21995_10_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram157_left 0 0 1 11 (109305216437151) true).map Grid.toRows)
private def box21995_10_gram158_right : Option (Grid 12) := box21995_10_gram158_rightRows.map Grid.ofRows
private theorem box21995_10_gram158_right_eq : splitChild? row21995Orientation.signs box21995_10_gram157_left 0 0 1 11 (109305216437151) true = box21995_10_gram158_right := by decide +kernel

private def box21995_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram158_left.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_10_gram159_run0 : Option (Grid 12) := box21995_10_gram159_run0Rows.map Grid.ofRows
private theorem box21995_10_gram159_run0_eq : (box21995_10_gram158_left.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_10_gram159_run0 := by decide +kernel

private theorem box21995_10_gram159_run : box21995_10_gram158_left.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_10_gram159_run0 :=
  box21995_10_gram159_run0_eq

private def box21995_10_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram159_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram159_left : Option (Grid 12) := box21995_10_gram159_leftRows.map Grid.ofRows
private theorem box21995_10_gram159_left_eq : splitChild? row21995Orientation.signs box21995_10_gram159_run0 0 0 0 5 (191736188476295) false = box21995_10_gram159_left := by decide +kernel

private def box21995_10_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram159_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram159_right : Option (Grid 12) := box21995_10_gram159_rightRows.map Grid.ofRows
private theorem box21995_10_gram159_right_eq : splitChild? row21995Orientation.signs box21995_10_gram159_run0 0 0 0 5 (191736188476295) true = box21995_10_gram159_right := by decide +kernel

private def box21995_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram159_left.bind (run row21995Orientation.signs 24 0xb690b46060b270527532b690738560b275327032b69071203210738582b3908380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram160_run0 : Option (Grid 12) := box21995_10_gram160_run0Rows.map Grid.ofRows
private theorem box21995_10_gram160_run0_eq : (box21995_10_gram159_left.bind (run row21995Orientation.signs 24 0xb690b46060b270527532b690738560b275327032b69071203210738582b3908380537032b351b251b051325021505310)) = box21995_10_gram160_run0 := by decide +kernel

private theorem box21995_10_gram160_run : box21995_10_gram159_left.bind (run row21995Orientation.signs 24 0xb690b46060b270527532b690738560b275327032b69071203210738582b3908380537032b351b251b051325021505310) = box21995_10_gram160_run0 :=
  box21995_10_gram160_run0_eq

private def box21995_10_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram160_run0 0 0 1 11 (106475233184721) false).map Grid.toRows)
private def box21995_10_gram160_left : Option (Grid 12) := box21995_10_gram160_leftRows.map Grid.ofRows
private theorem box21995_10_gram160_left_eq : splitChild? row21995Orientation.signs box21995_10_gram160_run0 0 0 1 11 (106475233184721) false = box21995_10_gram160_left := by decide +kernel

private def box21995_10_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram160_run0 0 0 1 11 (106475233184721) true).map Grid.toRows)
private def box21995_10_gram160_right : Option (Grid 12) := box21995_10_gram160_rightRows.map Grid.ofRows
private theorem box21995_10_gram160_right_eq : splitChild? row21995Orientation.signs box21995_10_gram160_run0 0 0 1 11 (106475233184721) true = box21995_10_gram160_right := by decide +kernel

private def box21995_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram160_left.bind (run row21995Orientation.signs 32 0xb1a7a187a164b721a6b071baa087a194a16461b2a0b1a891a091b781a6b091b0b690946071baa087a1b5a164a5b39083a8b261b2b73240b1a091a6b091b0b690b460a3b8a0877385a16498b385b382b380b39083a8b261b260b240b1a6b0b690b460b310a08798b382b380b3a8b2a0b260b2b351b251b051))).map Grid.toRows)
private def box21995_10_gram161_run0 : Option (Grid 12) := box21995_10_gram161_run0Rows.map Grid.ofRows
private theorem box21995_10_gram161_run0_eq : (box21995_10_gram160_left.bind (run row21995Orientation.signs 32 0xb1a7a187a164b721a6b071baa087a194a16461b2a0b1a891a091b781a6b091b0b690946071baa087a1b5a164a5b39083a8b261b2b73240b1a091a6b091b0b690b460a3b8a0877385a16498b385b382b380b39083a8b261b260b240b1a6b0b690b460b310a08798b382b380b3a8b2a0b260b2b351b251b051)) = box21995_10_gram161_run0 := by decide +kernel

private def box21995_10_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram161_run0.bind (run row21995Orientation.signs 28 0xb1a7a187a164b721a6b071baa087a194a16461b2a0b1a891a091b781a6b091b0b690946071baa087a1b5a164a5b39083a8b261b2b73240b1))).map Grid.toRows)
private def box21995_10_gram161_run32 : Option (Grid 12) := box21995_10_gram161_run32Rows.map Grid.ofRows
private theorem box21995_10_gram161_run32_eq : (box21995_10_gram161_run0.bind (run row21995Orientation.signs 28 0xb1a7a187a164b721a6b071baa087a194a16461b2a0b1a891a091b781a6b091b0b690946071baa087a1b5a164a5b39083a8b261b2b73240b1)) = box21995_10_gram161_run32 := by decide +kernel

private theorem box21995_10_gram161_run : box21995_10_gram160_left.bind (run row21995Orientation.signs 60 0xb1a7a187a164b721a6b071baa087a194a16461b2a0b1a891a091b781a6b091b0b690946071baa087a1b5a164a5b39083a8b261b2b73240b1a091a6b091b0b690b460a3b8a0877385a16498b385b382b380b39083a8b261b260b240b1a6b0b690b460b310a08798b382b380b3a8b2a0b260b2b351b251b051) = box21995_10_gram161_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xb1a7a187a164b721a6b071baa087a194a16461b2a0b1a891a091b781a6b091b0b690946071baa087a1b5a164a5b39083a8b261b2b73240b1a091a6b091b0b690b460a3b8a0877385a16498b385b382b380b39083a8b261b260b240b1a6b0b690b460b310a08798b382b380b3a8b2a0b260b2b351b251b051 box21995_10_gram161_run0_eq (box21995_10_gram161_run32_eq)

def box21995_10_gram161 : Tree 12 := .close 60 0xb1a7a187a164b721a6b071baa087a194a16461b2a0b1a891a091b781a6b091b0b690946071baa087a1b5a164a5b39083a8b261b2b73240b1a091a6b091b0b690b460a3b8a0877385a16498b385b382b380b39083a8b261b260b240b1a6b0b690b460b310a08798b382b380b3a8b2a0b260b2b351b251b051
private theorem box21995_10_gram161_checked : box21995_10_gram161.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram160_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram161_run (by decide +kernel)

private def box21995_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram160_right.bind (run row21995Orientation.signs 32 0xb16461b2b64242b1b481b471847174ba71baa1878475a1947194a164845361b2a8917491b781978154714351b741a6b091b0b690b460946074ba71ba97b8a087a1b5a164a5b39083a8b261b260b2b73240b1a091a6b0b690b4608130a3b8a0877385a16498b385b382b380b3a8b284b261b260b2753254b140b1a6b091b0b690b460b310a087738585b382b380b3a8b2a0b260b240b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram162_run0 : Option (Grid 12) := box21995_10_gram162_run0Rows.map Grid.ofRows
private theorem box21995_10_gram162_run0_eq : (box21995_10_gram160_right.bind (run row21995Orientation.signs 32 0xb16461b2b64242b1b481b471847174ba71baa1878475a1947194a164845361b2a8917491b781978154714351b741a6b091b0b690b460946074ba71ba97b8a087a1b5a164a5b39083a8b261b260b2b73240b1a091a6b0b690b4608130a3b8a0877385a16498b385b382b380b3a8b284b261b260b2753254b140b1a6b091b0b690b460b310a087738585b382b380b3a8b2a0b260b240b1b351b251b051)) = box21995_10_gram162_run0 := by decide +kernel

private def box21995_10_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram162_run0.bind (run row21995Orientation.signs 32 0xb16461b2b64242b1b481b471847174ba71baa1878475a1947194a164845361b2a8917491b781978154714351b741a6b091b0b690b460946074ba71ba97b8a087a1b5a164a5b39083a8b261b260b2b73240b1a091a6b0b690b4608130))).map Grid.toRows)
private def box21995_10_gram162_run32 : Option (Grid 12) := box21995_10_gram162_run32Rows.map Grid.ofRows
private theorem box21995_10_gram162_run32_eq : (box21995_10_gram162_run0.bind (run row21995Orientation.signs 32 0xb16461b2b64242b1b481b471847174ba71baa1878475a1947194a164845361b2a8917491b781978154714351b741a6b091b0b690b460946074ba71ba97b8a087a1b5a164a5b39083a8b261b260b2b73240b1a091a6b0b690b4608130)) = box21995_10_gram162_run32 := by decide +kernel

private def box21995_10_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram162_run32.bind (run row21995Orientation.signs 14 0xb16461b2b64242b1b481b471847174ba71baa1878475a1947194a164))).map Grid.toRows)
private def box21995_10_gram162_run64 : Option (Grid 12) := box21995_10_gram162_run64Rows.map Grid.ofRows
private theorem box21995_10_gram162_run64_eq : (box21995_10_gram162_run32.bind (run row21995Orientation.signs 14 0xb16461b2b64242b1b481b471847174ba71baa1878475a1947194a164)) = box21995_10_gram162_run64 := by decide +kernel

private theorem box21995_10_gram162_run : box21995_10_gram160_right.bind (run row21995Orientation.signs 78 0xb16461b2b64242b1b481b471847174ba71baa1878475a1947194a164845361b2a8917491b781978154714351b741a6b091b0b690b460946074ba71ba97b8a087a1b5a164a5b39083a8b261b260b2b73240b1a091a6b0b690b4608130a3b8a0877385a16498b385b382b380b3a8b284b261b260b2753254b140b1a6b091b0b690b460b310a087738585b382b380b3a8b2a0b260b240b1b351b251b051) = box21995_10_gram162_run64 :=
  run_from_eq row21995Orientation.signs 32 46 0xb16461b2b64242b1b481b471847174ba71baa1878475a1947194a164845361b2a8917491b781978154714351b741a6b091b0b690b460946074ba71ba97b8a087a1b5a164a5b39083a8b261b260b2b73240b1a091a6b0b690b4608130a3b8a0877385a16498b385b382b380b3a8b284b261b260b2753254b140b1a6b091b0b690b460b310a087738585b382b380b3a8b2a0b260b240b1b351b251b051 box21995_10_gram162_run0_eq (run_from_eq row21995Orientation.signs 32 14 0xb16461b2b64242b1b481b471847174ba71baa1878475a1947194a164845361b2a8917491b781978154714351b741a6b091b0b690b460946074ba71ba97b8a087a1b5a164a5b39083a8b261b260b2b73240b1a091a6b0b690b4608130 box21995_10_gram162_run32_eq (box21995_10_gram162_run64_eq))

def box21995_10_gram162 : Tree 12 := .close 78 0xb16461b2b64242b1b481b471847174ba71baa1878475a1947194a164845361b2a8917491b781978154714351b741a6b091b0b690b460946074ba71ba97b8a087a1b5a164a5b39083a8b261b260b2b73240b1a091a6b0b690b4608130a3b8a0877385a16498b385b382b380b3a8b284b261b260b2753254b140b1a6b091b0b690b460b310a087738585b382b380b3a8b2a0b260b240b1b351b251b051
private theorem box21995_10_gram162_checked : box21995_10_gram162.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram160_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram162_run (by decide +kernel)

def box21995_10_gram160 : Tree 12 := .split 24 0xb690b46060b270527532b690738560b275327032b69071203210738582b3908380537032b351b251b051325021505310 1 11 (106475233184721) box21995_10_gram161 box21995_10_gram162
private theorem box21995_10_gram160_checked : box21995_10_gram160.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram159_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram160_run box21995_10_gram160_left_eq box21995_10_gram160_right_eq box21995_10_gram161_checked box21995_10_gram162_checked

private def box21995_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram159_right.bind (run row21995Orientation.signs 21 0xb69060b270527532738582b375327032b690712032107385908380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram163_run0 : Option (Grid 12) := box21995_10_gram163_run0Rows.map Grid.ofRows
private theorem box21995_10_gram163_run0_eq : (box21995_10_gram159_right.bind (run row21995Orientation.signs 21 0xb69060b270527532738582b375327032b690712032107385908380537032b351b251b051325021505310)) = box21995_10_gram163_run0 := by decide +kernel

private theorem box21995_10_gram163_run : box21995_10_gram159_right.bind (run row21995Orientation.signs 21 0xb69060b270527532738582b375327032b690712032107385908380537032b351b251b051325021505310) = box21995_10_gram163_run0 :=
  box21995_10_gram163_run0_eq

private def box21995_10_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram163_run0 0 0 1 11 (106475233184721) false).map Grid.toRows)
private def box21995_10_gram163_left : Option (Grid 12) := box21995_10_gram163_leftRows.map Grid.ofRows
private theorem box21995_10_gram163_left_eq : splitChild? row21995Orientation.signs box21995_10_gram163_run0 0 0 1 11 (106475233184721) false = box21995_10_gram163_left := by decide +kernel

private def box21995_10_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram163_run0 0 0 1 11 (106475233184721) true).map Grid.toRows)
private def box21995_10_gram163_right : Option (Grid 12) := box21995_10_gram163_rightRows.map Grid.ofRows
private theorem box21995_10_gram163_right_eq : splitChild? row21995Orientation.signs box21995_10_gram163_run0 0 0 1 11 (106475233184721) true = box21995_10_gram163_right := by decide +kernel

private def box21995_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram163_left.bind (run row21995Orientation.signs 32 0x21a7219661a4a1649283a132a2b1a2718271a3b0a1b0a69071baa3b8a187a087a1947194a094a16440b1a891a091a6b091b0b690b460946074ba97b8a164a2b3a0b3908361b2b73240b1a091a6b091b0b690b460a3b8a1b57385a16498b3a5b385b3a0b380b39083a8b261b260b240b1a6b0b690b460b720b310a3b8a08798b382b380b3a8b2a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_10_gram164_run0 : Option (Grid 12) := box21995_10_gram164_run0Rows.map Grid.ofRows
private theorem box21995_10_gram164_run0_eq : (box21995_10_gram163_left.bind (run row21995Orientation.signs 32 0x21a7219661a4a1649283a132a2b1a2718271a3b0a1b0a69071baa3b8a187a087a1947194a094a16440b1a891a091a6b091b0b690b460946074ba97b8a164a2b3a0b3908361b2b73240b1a091a6b091b0b690b460a3b8a1b57385a16498b3a5b385b3a0b380b39083a8b261b260b240b1a6b0b690b460b720b310a3b8a08798b382b380b3a8b2a0b260b240b1b351b251b051b460)) = box21995_10_gram164_run0 := by decide +kernel

private def box21995_10_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram164_run0.bind (run row21995Orientation.signs 32 0x21a7219661a4a1649283a132a2b1a2718271a3b0a1b0a69071baa3b8a187a087a1947194a094a16440b1a891a091a6b091b0b690b460946074ba97b8a164a2b3a0b3908361b2b73240b1a091a6b091b0b690b460))).map Grid.toRows)
private def box21995_10_gram164_run32 : Option (Grid 12) := box21995_10_gram164_run32Rows.map Grid.ofRows
private theorem box21995_10_gram164_run32_eq : (box21995_10_gram164_run0.bind (run row21995Orientation.signs 32 0x21a7219661a4a1649283a132a2b1a2718271a3b0a1b0a69071baa3b8a187a087a1947194a094a16440b1a891a091a6b091b0b690b460946074ba97b8a164a2b3a0b3908361b2b73240b1a091a6b091b0b690b460)) = box21995_10_gram164_run32 := by decide +kernel

private def box21995_10_gram164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram164_run32.bind (run row21995Orientation.signs 10 0x21a7219661a4a1649283a132a2b1a2718271a3b0))).map Grid.toRows)
private def box21995_10_gram164_run64 : Option (Grid 12) := box21995_10_gram164_run64Rows.map Grid.ofRows
private theorem box21995_10_gram164_run64_eq : (box21995_10_gram164_run32.bind (run row21995Orientation.signs 10 0x21a7219661a4a1649283a132a2b1a2718271a3b0)) = box21995_10_gram164_run64 := by decide +kernel

private theorem box21995_10_gram164_run : box21995_10_gram163_left.bind (run row21995Orientation.signs 74 0x21a7219661a4a1649283a132a2b1a2718271a3b0a1b0a69071baa3b8a187a087a1947194a094a16440b1a891a091a6b091b0b690b460946074ba97b8a164a2b3a0b3908361b2b73240b1a091a6b091b0b690b460a3b8a1b57385a16498b3a5b385b3a0b380b39083a8b261b260b240b1a6b0b690b460b720b310a3b8a08798b382b380b3a8b2a0b260b240b1b351b251b051b460) = box21995_10_gram164_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0x21a7219661a4a1649283a132a2b1a2718271a3b0a1b0a69071baa3b8a187a087a1947194a094a16440b1a891a091a6b091b0b690b460946074ba97b8a164a2b3a0b3908361b2b73240b1a091a6b091b0b690b460a3b8a1b57385a16498b3a5b385b3a0b380b39083a8b261b260b240b1a6b0b690b460b720b310a3b8a08798b382b380b3a8b2a0b260b240b1b351b251b051b460 box21995_10_gram164_run0_eq (run_from_eq row21995Orientation.signs 32 10 0x21a7219661a4a1649283a132a2b1a2718271a3b0a1b0a69071baa3b8a187a087a1947194a094a16440b1a891a091a6b091b0b690b460946074ba97b8a164a2b3a0b3908361b2b73240b1a091a6b091b0b690b460 box21995_10_gram164_run32_eq (box21995_10_gram164_run64_eq))

def box21995_10_gram164 : Tree 12 := .close 74 0x21a7219661a4a1649283a132a2b1a2718271a3b0a1b0a69071baa3b8a187a087a1947194a094a16440b1a891a091a6b091b0b690b460946074ba97b8a164a2b3a0b3908361b2b73240b1a091a6b091b0b690b460a3b8a1b57385a16498b3a5b385b3a0b380b39083a8b261b260b240b1a6b0b690b460b720b310a3b8a08798b382b380b3a8b2a0b260b240b1b351b251b051b460
private theorem box21995_10_gram164_checked : box21995_10_gram164.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram163_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram164_run (by decide +kernel)

private def box21995_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram163_right.bind (run row21995Orientation.signs 32 0xa187a87571a4a174a16485b3b382a832a53285327532a1328132a5b175b1a2b17491b7819781a2718271a3b0a69074ba71baa3b8a187a1947194a094a16461b2b732a891a091a6b091b0b690b460946074baa164a2b3a0b3908340b1a091a6b0b690b46097b8a3b8a087a1b57385a16498b3a5b385b380b3a8b261b260b2b73240b1a6b091b0b690b460b720b310a3b8a087738585b382b380b3a8b2a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_10_gram165_run0 : Option (Grid 12) := box21995_10_gram165_run0Rows.map Grid.ofRows
private theorem box21995_10_gram165_run0_eq : (box21995_10_gram163_right.bind (run row21995Orientation.signs 32 0xa187a87571a4a174a16485b3b382a832a53285327532a1328132a5b175b1a2b17491b7819781a2718271a3b0a69074ba71baa3b8a187a1947194a094a16461b2b732a891a091a6b091b0b690b460946074baa164a2b3a0b3908340b1a091a6b0b690b46097b8a3b8a087a1b57385a16498b3a5b385b380b3a8b261b260b2b73240b1a6b091b0b690b460b720b310a3b8a087738585b382b380b3a8b2a0b260b240b1b351b251b051b460)) = box21995_10_gram165_run0 := by decide +kernel

private def box21995_10_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram165_run0.bind (run row21995Orientation.signs 32 0xa187a87571a4a174a16485b3b382a832a53285327532a1328132a5b175b1a2b17491b7819781a2718271a3b0a69074ba71baa3b8a187a1947194a094a16461b2b732a891a091a6b091b0b690b460946074baa164a2b3a0b3908340b1a091a6b0b690b46097b8a3b8a087))).map Grid.toRows)
private def box21995_10_gram165_run32 : Option (Grid 12) := box21995_10_gram165_run32Rows.map Grid.ofRows
private theorem box21995_10_gram165_run32_eq : (box21995_10_gram165_run0.bind (run row21995Orientation.signs 32 0xa187a87571a4a174a16485b3b382a832a53285327532a1328132a5b175b1a2b17491b7819781a2718271a3b0a69074ba71baa3b8a187a1947194a094a16461b2b732a891a091a6b091b0b690b460946074baa164a2b3a0b3908340b1a091a6b0b690b46097b8a3b8a087)) = box21995_10_gram165_run32 := by decide +kernel

private def box21995_10_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram165_run32.bind (run row21995Orientation.signs 21 0xa187a87571a4a174a16485b3b382a832a53285327532a1328132a5b175b1a2b17491b7819781a2718271))).map Grid.toRows)
private def box21995_10_gram165_run64 : Option (Grid 12) := box21995_10_gram165_run64Rows.map Grid.ofRows
private theorem box21995_10_gram165_run64_eq : (box21995_10_gram165_run32.bind (run row21995Orientation.signs 21 0xa187a87571a4a174a16485b3b382a832a53285327532a1328132a5b175b1a2b17491b7819781a2718271)) = box21995_10_gram165_run64 := by decide +kernel

private theorem box21995_10_gram165_run : box21995_10_gram163_right.bind (run row21995Orientation.signs 85 0xa187a87571a4a174a16485b3b382a832a53285327532a1328132a5b175b1a2b17491b7819781a2718271a3b0a69074ba71baa3b8a187a1947194a094a16461b2b732a891a091a6b091b0b690b460946074baa164a2b3a0b3908340b1a091a6b0b690b46097b8a3b8a087a1b57385a16498b3a5b385b380b3a8b261b260b2b73240b1a6b091b0b690b460b720b310a3b8a087738585b382b380b3a8b2a0b260b240b1b351b251b051b460) = box21995_10_gram165_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0xa187a87571a4a174a16485b3b382a832a53285327532a1328132a5b175b1a2b17491b7819781a2718271a3b0a69074ba71baa3b8a187a1947194a094a16461b2b732a891a091a6b091b0b690b460946074baa164a2b3a0b3908340b1a091a6b0b690b46097b8a3b8a087a1b57385a16498b3a5b385b380b3a8b261b260b2b73240b1a6b091b0b690b460b720b310a3b8a087738585b382b380b3a8b2a0b260b240b1b351b251b051b460 box21995_10_gram165_run0_eq (run_from_eq row21995Orientation.signs 32 21 0xa187a87571a4a174a16485b3b382a832a53285327532a1328132a5b175b1a2b17491b7819781a2718271a3b0a69074ba71baa3b8a187a1947194a094a16461b2b732a891a091a6b091b0b690b460946074baa164a2b3a0b3908340b1a091a6b0b690b46097b8a3b8a087 box21995_10_gram165_run32_eq (box21995_10_gram165_run64_eq))

def box21995_10_gram165 : Tree 12 := .close 85 0xa187a87571a4a174a16485b3b382a832a53285327532a1328132a5b175b1a2b17491b7819781a2718271a3b0a69074ba71baa3b8a187a1947194a094a16461b2b732a891a091a6b091b0b690b460946074baa164a2b3a0b3908340b1a091a6b0b690b46097b8a3b8a087a1b57385a16498b3a5b385b380b3a8b261b260b2b73240b1a6b091b0b690b460b720b310a3b8a087738585b382b380b3a8b2a0b260b240b1b351b251b051b460
private theorem box21995_10_gram165_checked : box21995_10_gram165.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram163_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram165_run (by decide +kernel)

def box21995_10_gram163 : Tree 12 := .split 21 0xb69060b270527532738582b375327032b690712032107385908380537032b351b251b051325021505310 1 11 (106475233184721) box21995_10_gram164 box21995_10_gram165
private theorem box21995_10_gram163_checked : box21995_10_gram163.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram159_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram163_run box21995_10_gram163_left_eq box21995_10_gram163_right_eq box21995_10_gram164_checked box21995_10_gram165_checked

def box21995_10_gram159 : Tree 12 := .split 3 0x98b3b310b051 0 5 (191736188476295) box21995_10_gram160 box21995_10_gram163
private theorem box21995_10_gram159_checked : box21995_10_gram159.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram158_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram159_run box21995_10_gram159_left_eq box21995_10_gram159_right_eq box21995_10_gram160_checked box21995_10_gram163_checked

private def box21995_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram158_right.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_10_gram166_run0 : Option (Grid 12) := box21995_10_gram166_run0Rows.map Grid.ofRows
private theorem box21995_10_gram166_run0_eq : (box21995_10_gram158_right.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_10_gram166_run0 := by decide +kernel

private theorem box21995_10_gram166_run : box21995_10_gram158_right.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_10_gram166_run0 :=
  box21995_10_gram166_run0_eq

private def box21995_10_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram166_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram166_left : Option (Grid 12) := box21995_10_gram166_leftRows.map Grid.ofRows
private theorem box21995_10_gram166_left_eq : splitChild? row21995Orientation.signs box21995_10_gram166_run0 0 0 0 5 (191736188476295) false = box21995_10_gram166_left := by decide +kernel

private def box21995_10_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram166_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram166_right : Option (Grid 12) := box21995_10_gram166_rightRows.map Grid.ofRows
private theorem box21995_10_gram166_right_eq : splitChild? row21995Orientation.signs box21995_10_gram166_run0 0 0 0 5 (191736188476295) true = box21995_10_gram166_right := by decide +kernel

private def box21995_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram166_left.bind (run row21995Orientation.signs 23 0xb460b69060b2b69060b27132b690738560b275327032b690712032107385908380537032b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram167_run0 : Option (Grid 12) := box21995_10_gram167_run0Rows.map Grid.ofRows
private theorem box21995_10_gram167_run0_eq : (box21995_10_gram166_left.bind (run row21995Orientation.signs 23 0xb460b69060b2b69060b27132b690738560b275327032b690712032107385908380537032b251b051325021505310)) = box21995_10_gram167_run0 := by decide +kernel

private theorem box21995_10_gram167_run : box21995_10_gram166_left.bind (run row21995Orientation.signs 23 0xb460b69060b2b69060b27132b690738560b275327032b690712032107385908380537032b251b051325021505310) = box21995_10_gram167_run0 :=
  box21995_10_gram167_run0_eq

private def box21995_10_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram167_run0 0 0 1 11 (112135199689581) false).map Grid.toRows)
private def box21995_10_gram167_left : Option (Grid 12) := box21995_10_gram167_leftRows.map Grid.ofRows
private theorem box21995_10_gram167_left_eq : splitChild? row21995Orientation.signs box21995_10_gram167_run0 0 0 1 11 (112135199689581) false = box21995_10_gram167_left := by decide +kernel

private def box21995_10_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram167_run0 0 0 1 11 (112135199689581) true).map Grid.toRows)
private def box21995_10_gram167_right : Option (Grid 12) := box21995_10_gram167_rightRows.map Grid.ofRows
private theorem box21995_10_gram167_right_eq : splitChild? row21995Orientation.signs box21995_10_gram167_run0 0 0 1 11 (112135199689581) true = box21995_10_gram167_right := by decide +kernel

private def box21995_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram167_left.bind (run row21995Orientation.signs 32 0x8074704284b174b142b140b1b781b4718471b4517451754174ba71ba8475a164845361b2753254b154714351b741a6b0b690b46074baa0877385847585b380b3a8b260b27052b732753274b154b140b1b690b460b720b310738585b382b3a0b260b240b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram168_run0 : Option (Grid 12) := box21995_10_gram168_run0Rows.map Grid.ofRows
private theorem box21995_10_gram168_run0_eq : (box21995_10_gram167_left.bind (run row21995Orientation.signs 32 0x8074704284b174b142b140b1b781b4718471b4517451754174ba71ba8475a164845361b2753254b154714351b741a6b0b690b46074baa0877385847585b380b3a8b260b27052b732753274b154b140b1b690b460b720b310738585b382b3a0b260b240b1b351b251b051)) = box21995_10_gram168_run0 := by decide +kernel

private def box21995_10_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram168_run0.bind (run row21995Orientation.signs 21 0x8074704284b174b142b140b1b781b4718471b4517451754174ba71ba8475a164845361b2753254b15471))).map Grid.toRows)
private def box21995_10_gram168_run32 : Option (Grid 12) := box21995_10_gram168_run32Rows.map Grid.ofRows
private theorem box21995_10_gram168_run32_eq : (box21995_10_gram168_run0.bind (run row21995Orientation.signs 21 0x8074704284b174b142b140b1b781b4718471b4517451754174ba71ba8475a164845361b2753254b15471)) = box21995_10_gram168_run32 := by decide +kernel

private theorem box21995_10_gram168_run : box21995_10_gram167_left.bind (run row21995Orientation.signs 53 0x8074704284b174b142b140b1b781b4718471b4517451754174ba71ba8475a164845361b2753254b154714351b741a6b0b690b46074baa0877385847585b380b3a8b260b27052b732753274b154b140b1b690b460b720b310738585b382b3a0b260b240b1b351b251b051) = box21995_10_gram168_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x8074704284b174b142b140b1b781b4718471b4517451754174ba71ba8475a164845361b2753254b154714351b741a6b0b690b46074baa0877385847585b380b3a8b260b27052b732753274b154b140b1b690b460b720b310738585b382b3a0b260b240b1b351b251b051 box21995_10_gram168_run0_eq (box21995_10_gram168_run32_eq)

def box21995_10_gram168 : Tree 12 := .close 53 0x8074704284b174b142b140b1b781b4718471b4517451754174ba71ba8475a164845361b2753254b154714351b741a6b0b690b46074baa0877385847585b380b3a8b260b27052b732753274b154b140b1b690b460b720b310738585b382b3a0b260b240b1b351b251b051
private theorem box21995_10_gram168_checked : box21995_10_gram168.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram167_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram168_run (by decide +kernel)

private def box21995_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram167_right.bind (run row21995Orientation.signs 29 0x974174ba97b87194b741b460946074ba97b860b2b73240b1749191b0b690b4609460b720b31097b8738598b385b360b2b73240b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram169_run0 : Option (Grid 12) := box21995_10_gram169_run0Rows.map Grid.ofRows
private theorem box21995_10_gram169_run0_eq : (box21995_10_gram167_right.bind (run row21995Orientation.signs 29 0x974174ba97b87194b741b460946074ba97b860b2b73240b1749191b0b690b4609460b720b31097b8738598b385b360b2b73240b1b351b251b051)) = box21995_10_gram169_run0 := by decide +kernel

private theorem box21995_10_gram169_run : box21995_10_gram167_right.bind (run row21995Orientation.signs 29 0x974174ba97b87194b741b460946074ba97b860b2b73240b1749191b0b690b4609460b720b31097b8738598b385b360b2b73240b1b351b251b051) = box21995_10_gram169_run0 :=
  box21995_10_gram169_run0_eq

def box21995_10_gram169 : Tree 12 := .close 29 0x974174ba97b87194b741b460946074ba97b860b2b73240b1749191b0b690b4609460b720b31097b8738598b385b360b2b73240b1b351b251b051
private theorem box21995_10_gram169_checked : box21995_10_gram169.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram167_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram169_run (by decide +kernel)

def box21995_10_gram167 : Tree 12 := .split 23 0xb460b69060b2b69060b27132b690738560b275327032b690712032107385908380537032b251b051325021505310 1 11 (112135199689581) box21995_10_gram168 box21995_10_gram169
private theorem box21995_10_gram167_checked : box21995_10_gram167.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram166_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram167_run box21995_10_gram167_left_eq box21995_10_gram167_right_eq box21995_10_gram168_checked box21995_10_gram169_checked

private def box21995_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram166_right.bind (run row21995Orientation.signs 26 0x40b1b46040b1b46040b1b46040b1b690b46060b2b69060b27532b690b720712032107385908380537032b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram170_run0 : Option (Grid 12) := box21995_10_gram170_run0Rows.map Grid.ofRows
private theorem box21995_10_gram170_run0_eq : (box21995_10_gram166_right.bind (run row21995Orientation.signs 26 0x40b1b46040b1b46040b1b46040b1b690b46060b2b69060b27532b690b720712032107385908380537032b251b051325021505310)) = box21995_10_gram170_run0 := by decide +kernel

private theorem box21995_10_gram170_run : box21995_10_gram166_right.bind (run row21995Orientation.signs 26 0x40b1b46040b1b46040b1b46040b1b690b46060b2b69060b27532b690b720712032107385908380537032b251b051325021505310) = box21995_10_gram170_run0 :=
  box21995_10_gram170_run0_eq

private def box21995_10_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram170_run0 0 0 1 11 (112135199689581) false).map Grid.toRows)
private def box21995_10_gram170_left : Option (Grid 12) := box21995_10_gram170_leftRows.map Grid.ofRows
private theorem box21995_10_gram170_left_eq : splitChild? row21995Orientation.signs box21995_10_gram170_run0 0 0 1 11 (112135199689581) false = box21995_10_gram170_left := by decide +kernel

private def box21995_10_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram170_run0 0 0 1 11 (112135199689581) true).map Grid.toRows)
private def box21995_10_gram170_right : Option (Grid 12) := box21995_10_gram170_rightRows.map Grid.ofRows
private theorem box21995_10_gram170_right_eq : splitChild? row21995Orientation.signs box21995_10_gram170_run0 0 0 1 11 (112135199689581) true = box21995_10_gram170_right := by decide +kernel

private def box21995_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram170_left.bind (run row21995Orientation.signs 32 0x80748472704284b174b142b140b18491b781b47194718271b74174ba97b87194b741b460946074ba97b88475719482b380b3b73274b140b191b0b690b4609460b720b31074ba97b8738585b360b2b73240b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram171_run0 : Option (Grid 12) := box21995_10_gram171_run0Rows.map Grid.ofRows
private theorem box21995_10_gram171_run0_eq : (box21995_10_gram170_left.bind (run row21995Orientation.signs 32 0x80748472704284b174b142b140b18491b781b47194718271b74174ba97b87194b741b460946074ba97b88475719482b380b3b73274b140b191b0b690b4609460b720b31074ba97b8738585b360b2b73240b1b351b251b051)) = box21995_10_gram171_run0 := by decide +kernel

private def box21995_10_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram171_run0.bind (run row21995Orientation.signs 12 0x80748472704284b174b142b140b18491b781b47194718271))).map Grid.toRows)
private def box21995_10_gram171_run32 : Option (Grid 12) := box21995_10_gram171_run32Rows.map Grid.ofRows
private theorem box21995_10_gram171_run32_eq : (box21995_10_gram171_run0.bind (run row21995Orientation.signs 12 0x80748472704284b174b142b140b18491b781b47194718271)) = box21995_10_gram171_run32 := by decide +kernel

private theorem box21995_10_gram171_run : box21995_10_gram170_left.bind (run row21995Orientation.signs 44 0x80748472704284b174b142b140b18491b781b47194718271b74174ba97b87194b741b460946074ba97b88475719482b380b3b73274b140b191b0b690b4609460b720b31074ba97b8738585b360b2b73240b1b351b251b051) = box21995_10_gram171_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x80748472704284b174b142b140b18491b781b47194718271b74174ba97b87194b741b460946074ba97b88475719482b380b3b73274b140b191b0b690b4609460b720b31074ba97b8738585b360b2b73240b1b351b251b051 box21995_10_gram171_run0_eq (box21995_10_gram171_run32_eq)

def box21995_10_gram171 : Tree 12 := .close 44 0x80748472704284b174b142b140b18491b781b47194718271b74174ba97b87194b741b460946074ba97b88475719482b380b3b73274b140b191b0b690b4609460b720b31074ba97b8738585b360b2b73240b1b351b251b051
private theorem box21995_10_gram171_checked : box21995_10_gram171.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram170_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram171_run (by decide +kernel)

private def box21995_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram170_right.bind (run row21995Orientation.signs 32 0xb41040baa097a08770949741b460946074ba97b8719498b360b2b73240b191b0b690b4609460b31074ba97b8738585b3a0b260b2b73240b1b351b251b051b460))).map Grid.toRows)
private def box21995_10_gram172_run0 : Option (Grid 12) := box21995_10_gram172_run0Rows.map Grid.ofRows
private theorem box21995_10_gram172_run0_eq : (box21995_10_gram170_right.bind (run row21995Orientation.signs 32 0xb41040baa097a08770949741b460946074ba97b8719498b360b2b73240b191b0b690b4609460b31074ba97b8738585b3a0b260b2b73240b1b351b251b051b460)) = box21995_10_gram172_run0 := by decide +kernel

private theorem box21995_10_gram172_run : box21995_10_gram170_right.bind (run row21995Orientation.signs 32 0xb41040baa097a08770949741b460946074ba97b8719498b360b2b73240b191b0b690b4609460b31074ba97b8738585b3a0b260b2b73240b1b351b251b051b460) = box21995_10_gram172_run0 :=
  box21995_10_gram172_run0_eq

def box21995_10_gram172 : Tree 12 := .close 32 0xb41040baa097a08770949741b460946074ba97b8719498b360b2b73240b191b0b690b4609460b31074ba97b8738585b3a0b260b2b73240b1b351b251b051b460
private theorem box21995_10_gram172_checked : box21995_10_gram172.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram170_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram172_run (by decide +kernel)

def box21995_10_gram170 : Tree 12 := .split 26 0x40b1b46040b1b46040b1b46040b1b690b46060b2b69060b27532b690b720712032107385908380537032b251b051325021505310 1 11 (112135199689581) box21995_10_gram171 box21995_10_gram172
private theorem box21995_10_gram170_checked : box21995_10_gram170.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram166_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram170_run box21995_10_gram170_left_eq box21995_10_gram170_right_eq box21995_10_gram171_checked box21995_10_gram172_checked

def box21995_10_gram166 : Tree 12 := .split 3 0x98b3b310b051 0 5 (191736188476295) box21995_10_gram167 box21995_10_gram170
private theorem box21995_10_gram166_checked : box21995_10_gram166.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram158_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram166_run box21995_10_gram166_left_eq box21995_10_gram166_right_eq box21995_10_gram167_checked box21995_10_gram170_checked

def box21995_10_gram158 : Tree 12 := .split 0 0x0 1 11 (109305216437151) box21995_10_gram159 box21995_10_gram166
theorem box21995_10_gram158_checked : box21995_10_gram158.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram157_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram158_run box21995_10_gram158_left_eq box21995_10_gram158_right_eq box21995_10_gram159_checked box21995_10_gram166_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
