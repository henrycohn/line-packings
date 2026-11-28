module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_8_gram90_run : box21995_8_gram78_right.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram78_right :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram78_right

private def box21995_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram78_right 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box21995_8_gram90_left : Option (Grid 12) := box21995_8_gram90_leftRows.map Grid.ofRows
private theorem box21995_8_gram90_left_eq : splitChild? row21995Orientation.signs box21995_8_gram78_right 0 0 0 5 (174862264382303) false = box21995_8_gram90_left := by decide +kernel

private def box21995_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram78_right 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box21995_8_gram90_right : Option (Grid 12) := box21995_8_gram90_rightRows.map Grid.ofRows
private theorem box21995_8_gram90_right_eq : splitChild? row21995Orientation.signs box21995_8_gram78_right 0 0 0 5 (174862264382303) true = box21995_8_gram90_right := by decide +kernel

private def box21995_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram90_left.bind (run row21995Orientation.signs 26 0x2130712073858253705375323210738575327132213032107385753221303210b690213084103210738581538053b05121505310))).map Grid.toRows)
private def box21995_8_gram91_run0 : Option (Grid 12) := box21995_8_gram91_run0Rows.map Grid.ofRows
private theorem box21995_8_gram91_run0_eq : (box21995_8_gram90_left.bind (run row21995Orientation.signs 26 0x2130712073858253705375323210738575327132213032107385753221303210b690213084103210738581538053b05121505310)) = box21995_8_gram91_run0 := by decide +kernel

private theorem box21995_8_gram91_run : box21995_8_gram90_left.bind (run row21995Orientation.signs 26 0x2130712073858253705375323210738575327132213032107385753221303210b690213084103210738581538053b05121505310) = box21995_8_gram91_run0 :=
  box21995_8_gram91_run0_eq

private def box21995_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram91_run0 0 0 1 11 (108894364977537) false).map Grid.toRows)
private def box21995_8_gram91_left : Option (Grid 12) := box21995_8_gram91_leftRows.map Grid.ofRows
private theorem box21995_8_gram91_left_eq : splitChild? row21995Orientation.signs box21995_8_gram91_run0 0 0 1 11 (108894364977537) false = box21995_8_gram91_left := by decide +kernel

private def box21995_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram91_run0 0 0 1 11 (108894364977537) true).map Grid.toRows)
private def box21995_8_gram91_right : Option (Grid 12) := box21995_8_gram91_rightRows.map Grid.ofRows
private theorem box21995_8_gram91_right_eq : splitChild? row21995Orientation.signs box21995_8_gram91_run0 0 0 1 11 (108894364977537) true = box21995_8_gram91_right := by decide +kernel

private def box21995_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram91_left.bind (run row21995Orientation.signs 32 0xb16461b2b481b471b69074ba8475607276527642b73275327132703242b18491b781b4715471b4517051b34174ba71ba73854375a1648453b73275327132b7815471a6b074ba71baa08773854375a164b7327532713285b154b1a8917491a091a6b0b46074ba97b8a0877385a16498b3815380537053a8b265b261b2b7327532713285b1b781b321a6b091b0b690b460b720b310a08773858253815380537053a8b2a0b2753285b1b251b051))).map Grid.toRows)
private def box21995_8_gram92_run0 : Option (Grid 12) := box21995_8_gram92_run0Rows.map Grid.ofRows
private theorem box21995_8_gram92_run0_eq : (box21995_8_gram91_left.bind (run row21995Orientation.signs 32 0xb16461b2b481b471b69074ba8475607276527642b73275327132703242b18491b781b4715471b4517051b34174ba71ba73854375a1648453b73275327132b7815471a6b074ba71baa08773854375a164b7327532713285b154b1a8917491a091a6b0b46074ba97b8a0877385a16498b3815380537053a8b265b261b2b7327532713285b1b781b321a6b091b0b690b460b720b310a08773858253815380537053a8b2a0b2753285b1b251b051)) = box21995_8_gram92_run0 := by decide +kernel

private def box21995_8_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram92_run0.bind (run row21995Orientation.signs 32 0xb16461b2b481b471b69074ba8475607276527642b73275327132703242b18491b781b4715471b4517051b34174ba71ba73854375a1648453b73275327132b7815471a6b074ba71baa08773854375a164b7327532713285b154b1a8917491a091a6b0b46074ba97b8a0877385))).map Grid.toRows)
private def box21995_8_gram92_run32 : Option (Grid 12) := box21995_8_gram92_run32Rows.map Grid.ofRows
private theorem box21995_8_gram92_run32_eq : (box21995_8_gram92_run0.bind (run row21995Orientation.signs 32 0xb16461b2b481b471b69074ba8475607276527642b73275327132703242b18491b781b4715471b4517051b34174ba71ba73854375a1648453b73275327132b7815471a6b074ba71baa08773854375a164b7327532713285b154b1a8917491a091a6b0b46074ba97b8a0877385)) = box21995_8_gram92_run32 := by decide +kernel

private def box21995_8_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram92_run32.bind (run row21995Orientation.signs 22 0xb16461b2b481b471b69074ba8475607276527642b73275327132703242b18491b781b4715471b4517051b341))).map Grid.toRows)
private def box21995_8_gram92_run64 : Option (Grid 12) := box21995_8_gram92_run64Rows.map Grid.ofRows
private theorem box21995_8_gram92_run64_eq : (box21995_8_gram92_run32.bind (run row21995Orientation.signs 22 0xb16461b2b481b471b69074ba8475607276527642b73275327132703242b18491b781b4715471b4517051b341)) = box21995_8_gram92_run64 := by decide +kernel

private theorem box21995_8_gram92_run : box21995_8_gram91_left.bind (run row21995Orientation.signs 86 0xb16461b2b481b471b69074ba8475607276527642b73275327132703242b18491b781b4715471b4517051b34174ba71ba73854375a1648453b73275327132b7815471a6b074ba71baa08773854375a164b7327532713285b154b1a8917491a091a6b0b46074ba97b8a0877385a16498b3815380537053a8b265b261b2b7327532713285b1b781b321a6b091b0b690b460b720b310a08773858253815380537053a8b2a0b2753285b1b251b051) = box21995_8_gram92_run64 :=
  run_from_eq row21995Orientation.signs 32 54 0xb16461b2b481b471b69074ba8475607276527642b73275327132703242b18491b781b4715471b4517051b34174ba71ba73854375a1648453b73275327132b7815471a6b074ba71baa08773854375a164b7327532713285b154b1a8917491a091a6b0b46074ba97b8a0877385a16498b3815380537053a8b265b261b2b7327532713285b1b781b321a6b091b0b690b460b720b310a08773858253815380537053a8b2a0b2753285b1b251b051 box21995_8_gram92_run0_eq (run_from_eq row21995Orientation.signs 32 22 0xb16461b2b481b471b69074ba8475607276527642b73275327132703242b18491b781b4715471b4517051b34174ba71ba73854375a1648453b73275327132b7815471a6b074ba71baa08773854375a164b7327532713285b154b1a8917491a091a6b0b46074ba97b8a0877385 box21995_8_gram92_run32_eq (box21995_8_gram92_run64_eq))

def box21995_8_gram92 : Tree 12 := .close 86 0xb16461b2b481b471b69074ba8475607276527642b73275327132703242b18491b781b4715471b4517051b34174ba71ba73854375a1648453b73275327132b7815471a6b074ba71baa08773854375a164b7327532713285b154b1a8917491a091a6b0b46074ba97b8a0877385a16498b3815380537053a8b265b261b2b7327532713285b1b781b321a6b091b0b690b460b720b310a08773858253815380537053a8b2a0b2753285b1b251b051
private theorem box21995_8_gram92_checked : box21995_8_gram92.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram91_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram92_run (by decide +kernel)

private def box21995_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram91_right.bind (run row21995Orientation.signs 32 0xa67176417431a6b0a64074ba71baa197a097b7a471a46184a164a06461b260b2764276918491749197819471b74197414231a6b0b4a0b690b460946074baa197a09784754375719461b260b2b732753286918491a0919781947154719741b690b460946074ba97b87385a16498b3869363b261b260b2b732753254b174919781b321a6b091b061b0b690b460b31097b8a087738598b37053a8b2a0b260b2b7327532b351b251b051))).map Grid.toRows)
private def box21995_8_gram93_run0 : Option (Grid 12) := box21995_8_gram93_run0Rows.map Grid.ofRows
private theorem box21995_8_gram93_run0_eq : (box21995_8_gram91_right.bind (run row21995Orientation.signs 32 0xa67176417431a6b0a64074ba71baa197a097b7a471a46184a164a06461b260b2764276918491749197819471b74197414231a6b0b4a0b690b460946074baa197a09784754375719461b260b2b732753286918491a0919781947154719741b690b460946074ba97b87385a16498b3869363b261b260b2b732753254b174919781b321a6b091b061b0b690b460b31097b8a087738598b37053a8b2a0b260b2b7327532b351b251b051)) = box21995_8_gram93_run0 := by decide +kernel

private def box21995_8_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram93_run0.bind (run row21995Orientation.signs 32 0xa67176417431a6b0a64074ba71baa197a097b7a471a46184a164a06461b260b2764276918491749197819471b74197414231a6b0b4a0b690b460946074baa197a09784754375719461b260b2b732753286918491a0919781947154719741b690b460946074ba97b8))).map Grid.toRows)
private def box21995_8_gram93_run32 : Option (Grid 12) := box21995_8_gram93_run32Rows.map Grid.ofRows
private theorem box21995_8_gram93_run32_eq : (box21995_8_gram93_run0.bind (run row21995Orientation.signs 32 0xa67176417431a6b0a64074ba71baa197a097b7a471a46184a164a06461b260b2764276918491749197819471b74197414231a6b0b4a0b690b460946074baa197a09784754375719461b260b2b732753286918491a0919781947154719741b690b460946074ba97b8)) = box21995_8_gram93_run32 := by decide +kernel

private def box21995_8_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram93_run32.bind (run row21995Orientation.signs 20 0xa67176417431a6b0a64074ba71baa197a097b7a471a46184a164a06461b260b27642769184917491))).map Grid.toRows)
private def box21995_8_gram93_run64 : Option (Grid 12) := box21995_8_gram93_run64Rows.map Grid.ofRows
private theorem box21995_8_gram93_run64_eq : (box21995_8_gram93_run32.bind (run row21995Orientation.signs 20 0xa67176417431a6b0a64074ba71baa197a097b7a471a46184a164a06461b260b27642769184917491)) = box21995_8_gram93_run64 := by decide +kernel

private theorem box21995_8_gram93_run : box21995_8_gram91_right.bind (run row21995Orientation.signs 84 0xa67176417431a6b0a64074ba71baa197a097b7a471a46184a164a06461b260b2764276918491749197819471b74197414231a6b0b4a0b690b460946074baa197a09784754375719461b260b2b732753286918491a0919781947154719741b690b460946074ba97b87385a16498b3869363b261b260b2b732753254b174919781b321a6b091b061b0b690b460b31097b8a087738598b37053a8b2a0b260b2b7327532b351b251b051) = box21995_8_gram93_run64 :=
  run_from_eq row21995Orientation.signs 32 52 0xa67176417431a6b0a64074ba71baa197a097b7a471a46184a164a06461b260b2764276918491749197819471b74197414231a6b0b4a0b690b460946074baa197a09784754375719461b260b2b732753286918491a0919781947154719741b690b460946074ba97b87385a16498b3869363b261b260b2b732753254b174919781b321a6b091b061b0b690b460b31097b8a087738598b37053a8b2a0b260b2b7327532b351b251b051 box21995_8_gram93_run0_eq (run_from_eq row21995Orientation.signs 32 20 0xa67176417431a6b0a64074ba71baa197a097b7a471a46184a164a06461b260b2764276918491749197819471b74197414231a6b0b4a0b690b460946074baa197a09784754375719461b260b2b732753286918491a0919781947154719741b690b460946074ba97b8 box21995_8_gram93_run32_eq (box21995_8_gram93_run64_eq))

def box21995_8_gram93 : Tree 12 := .close 84 0xa67176417431a6b0a64074ba71baa197a097b7a471a46184a164a06461b260b2764276918491749197819471b74197414231a6b0b4a0b690b460946074baa197a09784754375719461b260b2b732753286918491a0919781947154719741b690b460946074ba97b87385a16498b3869363b261b260b2b732753254b174919781b321a6b091b061b0b690b460b31097b8a087738598b37053a8b2a0b260b2b7327532b351b251b051
private theorem box21995_8_gram93_checked : box21995_8_gram93.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram91_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram93_run (by decide +kernel)

def box21995_8_gram91 : Tree 12 := .split 26 0x2130712073858253705375323210738575327132213032107385753221303210b690213084103210738581538053b05121505310 1 11 (108894364977537) box21995_8_gram92 box21995_8_gram93
private theorem box21995_8_gram91_checked : box21995_8_gram91.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram90_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram91_run box21995_8_gram91_left_eq box21995_8_gram91_right_eq box21995_8_gram92_checked box21995_8_gram93_checked

private def box21995_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram90_right.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_8_gram94_run0 : Option (Grid 12) := box21995_8_gram94_run0Rows.map Grid.ofRows
private theorem box21995_8_gram94_run0_eq : (box21995_8_gram90_right.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_8_gram94_run0 := by decide +kernel

private theorem box21995_8_gram94_run : box21995_8_gram90_right.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_8_gram94_run0 :=
  box21995_8_gram94_run0_eq

private def box21995_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram94_run0 0 0 1 11 (108894364977537) false).map Grid.toRows)
private def box21995_8_gram94_left : Option (Grid 12) := box21995_8_gram94_leftRows.map Grid.ofRows
private theorem box21995_8_gram94_left_eq : splitChild? row21995Orientation.signs box21995_8_gram94_run0 0 0 1 11 (108894364977537) false = box21995_8_gram94_left := by decide +kernel

private def box21995_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram94_run0 0 0 1 11 (108894364977537) true).map Grid.toRows)
private def box21995_8_gram94_right : Option (Grid 12) := box21995_8_gram94_rightRows.map Grid.ofRows
private theorem box21995_8_gram94_right_eq : splitChild? row21995Orientation.signs box21995_8_gram94_run0 0 0 1 11 (108894364977537) true = box21995_8_gram94_right := by decide +kernel

private def box21995_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram94_left.bind (run row21995Orientation.signs 13 0x738575327385753273857532738575327385b690825385b1b051))).map Grid.toRows)
private def box21995_8_gram95_run0 : Option (Grid 12) := box21995_8_gram95_run0Rows.map Grid.ofRows
private theorem box21995_8_gram95_run0_eq : (box21995_8_gram94_left.bind (run row21995Orientation.signs 13 0x738575327385753273857532738575327385b690825385b1b051)) = box21995_8_gram95_run0 := by decide +kernel

private theorem box21995_8_gram95_run : box21995_8_gram94_left.bind (run row21995Orientation.signs 13 0x738575327385753273857532738575327385b690825385b1b051) = box21995_8_gram95_run0 :=
  box21995_8_gram95_run0_eq

private def box21995_8_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram95_run0 0 0 0 5 (180237354702070) false).map Grid.toRows)
private def box21995_8_gram95_left : Option (Grid 12) := box21995_8_gram95_leftRows.map Grid.ofRows
private theorem box21995_8_gram95_left_eq : splitChild? row21995Orientation.signs box21995_8_gram95_run0 0 0 0 5 (180237354702070) false = box21995_8_gram95_left := by decide +kernel

private def box21995_8_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram95_run0 0 0 0 5 (180237354702070) true).map Grid.toRows)
private def box21995_8_gram95_right : Option (Grid 12) := box21995_8_gram95_rightRows.map Grid.ofRows
private theorem box21995_8_gram95_right_eq : splitChild? row21995Orientation.signs box21995_8_gram95_run0 0 0 0 5 (180237354702070) true = box21995_8_gram95_right := by decide +kernel

private def box21995_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram95_left.bind (run row21995Orientation.signs 32 0xb1a7a19771b5a1947194916461b27532b78197819471b7419741b690b460946074ba71ba97b87385a16461b260b2b732753285b1b781a6b091b0b690b460b72071203210a087738598b380b381537053a8b2a0b260b27532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram96_run0 : Option (Grid 12) := box21995_8_gram96_run0Rows.map Grid.ofRows
private theorem box21995_8_gram96_run0_eq : (box21995_8_gram95_left.bind (run row21995Orientation.signs 32 0xb1a7a19771b5a1947194916461b27532b78197819471b7419741b690b460946074ba71ba97b87385a16461b260b2b732753285b1b781a6b091b0b690b460b72071203210a087738598b380b381537053a8b2a0b260b27532713282b1b351b251b051325021505310)) = box21995_8_gram96_run0 := by decide +kernel

private def box21995_8_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram96_run0.bind (run row21995Orientation.signs 20 0xb1a7a19771b5a1947194916461b27532b78197819471b7419741b690b460946074ba71ba97b87385))).map Grid.toRows)
private def box21995_8_gram96_run32 : Option (Grid 12) := box21995_8_gram96_run32Rows.map Grid.ofRows
private theorem box21995_8_gram96_run32_eq : (box21995_8_gram96_run0.bind (run row21995Orientation.signs 20 0xb1a7a19771b5a1947194916461b27532b78197819471b7419741b690b460946074ba71ba97b87385)) = box21995_8_gram96_run32 := by decide +kernel

private theorem box21995_8_gram96_run : box21995_8_gram95_left.bind (run row21995Orientation.signs 52 0xb1a7a19771b5a1947194916461b27532b78197819471b7419741b690b460946074ba71ba97b87385a16461b260b2b732753285b1b781a6b091b0b690b460b72071203210a087738598b380b381537053a8b2a0b260b27532713282b1b351b251b051325021505310) = box21995_8_gram96_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xb1a7a19771b5a1947194916461b27532b78197819471b7419741b690b460946074ba71ba97b87385a16461b260b2b732753285b1b781a6b091b0b690b460b72071203210a087738598b380b381537053a8b2a0b260b27532713282b1b351b251b051325021505310 box21995_8_gram96_run0_eq (box21995_8_gram96_run32_eq)

def box21995_8_gram96 : Tree 12 := .close 52 0xb1a7a19771b5a1947194916461b27532b78197819471b7419741b690b460946074ba71ba97b87385a16461b260b2b732753285b1b781a6b091b0b690b460b72071203210a087738598b380b381537053a8b2a0b260b27532713282b1b351b251b051325021505310
private theorem box21995_8_gram96_checked : box21995_8_gram96.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram95_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram96_run (by decide +kernel)

private def box21995_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram95_right.bind (run row21995Orientation.signs 32 0xb0646072765276427042753242b140b1b47174ba73b8b4a7719474b1b781b741b46074ba71ba97b8a16465b261b2b732a6b091b0b690b4609460b72071203210a087738598b380b37053a8b2a0b260b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram97_run0 : Option (Grid 12) := box21995_8_gram97_run0Rows.map Grid.ofRows
private theorem box21995_8_gram97_run0_eq : (box21995_8_gram95_right.bind (run row21995Orientation.signs 32 0xb0646072765276427042753242b140b1b47174ba73b8b4a7719474b1b781b741b46074ba71ba97b8a16465b261b2b732a6b091b0b690b4609460b72071203210a087738598b380b37053a8b2a0b260b27532b351b251b051325021505310)) = box21995_8_gram97_run0 := by decide +kernel

private def box21995_8_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram97_run0.bind (run row21995Orientation.signs 15 0xb0646072765276427042753242b140b1b47174ba73b8b4a7719474b1b781))).map Grid.toRows)
private def box21995_8_gram97_run32 : Option (Grid 12) := box21995_8_gram97_run32Rows.map Grid.ofRows
private theorem box21995_8_gram97_run32_eq : (box21995_8_gram97_run0.bind (run row21995Orientation.signs 15 0xb0646072765276427042753242b140b1b47174ba73b8b4a7719474b1b781)) = box21995_8_gram97_run32 := by decide +kernel

private theorem box21995_8_gram97_run : box21995_8_gram95_right.bind (run row21995Orientation.signs 47 0xb0646072765276427042753242b140b1b47174ba73b8b4a7719474b1b781b741b46074ba71ba97b8a16465b261b2b732a6b091b0b690b4609460b72071203210a087738598b380b37053a8b2a0b260b27532b351b251b051325021505310) = box21995_8_gram97_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb0646072765276427042753242b140b1b47174ba73b8b4a7719474b1b781b741b46074ba71ba97b8a16465b261b2b732a6b091b0b690b4609460b72071203210a087738598b380b37053a8b2a0b260b27532b351b251b051325021505310 box21995_8_gram97_run0_eq (box21995_8_gram97_run32_eq)

def box21995_8_gram97 : Tree 12 := .close 47 0xb0646072765276427042753242b140b1b47174ba73b8b4a7719474b1b781b741b46074ba71ba97b8a16465b261b2b732a6b091b0b690b4609460b72071203210a087738598b380b37053a8b2a0b260b27532b351b251b051325021505310
private theorem box21995_8_gram97_checked : box21995_8_gram97.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram95_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram97_run (by decide +kernel)

def box21995_8_gram95 : Tree 12 := .split 13 0x738575327385753273857532738575327385b690825385b1b051 0 5 (180237354702070) box21995_8_gram96 box21995_8_gram97
private theorem box21995_8_gram95_checked : box21995_8_gram95.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram94_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram95_run box21995_8_gram95_left_eq box21995_8_gram95_right_eq box21995_8_gram96_checked box21995_8_gram97_checked

private def box21995_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram94_right.bind (run row21995Orientation.signs 12 0x7385753273857532738575327385b46054b1b690b460b051))).map Grid.toRows)
private def box21995_8_gram98_run0 : Option (Grid 12) := box21995_8_gram98_run0Rows.map Grid.ofRows
private theorem box21995_8_gram98_run0_eq : (box21995_8_gram94_right.bind (run row21995Orientation.signs 12 0x7385753273857532738575327385b46054b1b690b460b051)) = box21995_8_gram98_run0 := by decide +kernel

private theorem box21995_8_gram98_run : box21995_8_gram94_right.bind (run row21995Orientation.signs 12 0x7385753273857532738575327385b46054b1b690b460b051) = box21995_8_gram98_run0 :=
  box21995_8_gram98_run0_eq

private def box21995_8_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram98_run0 0 0 0 5 (180237354702070) false).map Grid.toRows)
private def box21995_8_gram98_left : Option (Grid 12) := box21995_8_gram98_leftRows.map Grid.ofRows
private theorem box21995_8_gram98_left_eq : splitChild? row21995Orientation.signs box21995_8_gram98_run0 0 0 0 5 (180237354702070) false = box21995_8_gram98_left := by decide +kernel

private def box21995_8_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram98_run0 0 0 0 5 (180237354702070) true).map Grid.toRows)
private def box21995_8_gram98_right : Option (Grid 12) := box21995_8_gram98_rightRows.map Grid.ofRows
private theorem box21995_8_gram98_right_eq : splitChild? row21995Orientation.signs box21995_8_gram98_run0 0 0 0 5 (180237354702070) true = box21995_8_gram98_right := by decide +kernel

private def box21995_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram98_left.bind (run row21995Orientation.signs 32 0x80747054407275627642753284b174b154b142b140b18491b781b471947184715471b451b46074ba71baa19784757194a1648453815365b261b260b24372b73242b17491b78197815471a6b091b0b690b4609460b7207120321074ba97b8a087738598b380b37053a8b2a0b260b2b7327532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram99_run0 : Option (Grid 12) := box21995_8_gram99_run0Rows.map Grid.ofRows
private theorem box21995_8_gram99_run0_eq : (box21995_8_gram98_left.bind (run row21995Orientation.signs 32 0x80747054407275627642753284b174b154b142b140b18491b781b471947184715471b451b46074ba71baa19784757194a1648453815365b261b260b24372b73242b17491b78197815471a6b091b0b690b4609460b7207120321074ba97b8a087738598b380b37053a8b2a0b260b2b7327532713282b1b351b251b051325021505310)) = box21995_8_gram99_run0 := by decide +kernel

private def box21995_8_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram99_run0.bind (run row21995Orientation.signs 32 0x80747054407275627642753284b174b154b142b140b18491b781b471947184715471b451b46074ba71baa19784757194a1648453815365b261b260b24372b73242b1))).map Grid.toRows)
private def box21995_8_gram99_run32 : Option (Grid 12) := box21995_8_gram99_run32Rows.map Grid.ofRows
private theorem box21995_8_gram99_run32_eq : (box21995_8_gram99_run0.bind (run row21995Orientation.signs 32 0x80747054407275627642753284b174b154b142b140b18491b781b471947184715471b451b46074ba71baa19784757194a1648453815365b261b260b24372b73242b1)) = box21995_8_gram99_run32 := by decide +kernel

private def box21995_8_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram99_run32.bind (run row21995Orientation.signs 1 0x8074))).map Grid.toRows)
private def box21995_8_gram99_run64 : Option (Grid 12) := box21995_8_gram99_run64Rows.map Grid.ofRows
private theorem box21995_8_gram99_run64_eq : (box21995_8_gram99_run32.bind (run row21995Orientation.signs 1 0x8074)) = box21995_8_gram99_run64 := by decide +kernel

private theorem box21995_8_gram99_run : box21995_8_gram98_left.bind (run row21995Orientation.signs 65 0x80747054407275627642753284b174b154b142b140b18491b781b471947184715471b451b46074ba71baa19784757194a1648453815365b261b260b24372b73242b17491b78197815471a6b091b0b690b4609460b7207120321074ba97b8a087738598b380b37053a8b2a0b260b2b7327532713282b1b351b251b051325021505310) = box21995_8_gram99_run64 :=
  run_from_eq row21995Orientation.signs 32 33 0x80747054407275627642753284b174b154b142b140b18491b781b471947184715471b451b46074ba71baa19784757194a1648453815365b261b260b24372b73242b17491b78197815471a6b091b0b690b4609460b7207120321074ba97b8a087738598b380b37053a8b2a0b260b2b7327532713282b1b351b251b051325021505310 box21995_8_gram99_run0_eq (run_from_eq row21995Orientation.signs 32 1 0x80747054407275627642753284b174b154b142b140b18491b781b471947184715471b451b46074ba71baa19784757194a1648453815365b261b260b24372b73242b1 box21995_8_gram99_run32_eq (box21995_8_gram99_run64_eq))

def box21995_8_gram99 : Tree 12 := .close 65 0x80747054407275627642753284b174b154b142b140b18491b781b471947184715471b451b46074ba71baa19784757194a1648453815365b261b260b24372b73242b17491b78197815471a6b091b0b690b4609460b7207120321074ba97b8a087738598b380b37053a8b2a0b260b2b7327532713282b1b351b251b051325021505310
private theorem box21995_8_gram99_checked : box21995_8_gram99.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram98_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram99_run (by decide +kernel)

private def box21995_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram98_right.bind (run row21995Orientation.signs 32 0xb1a7a197a19471949174a16461b274919471b7419741a6b0b690b460946074ba97b8a08771947053a8b260b2b7327532978191b0b690b4609460b7207120321074ba97b8738598b382b380b37053a0b260b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram100_run0 : Option (Grid 12) := box21995_8_gram100_run0Rows.map Grid.ofRows
private theorem box21995_8_gram100_run0_eq : (box21995_8_gram98_right.bind (run row21995Orientation.signs 32 0xb1a7a197a19471949174a16461b274919471b7419741a6b0b690b460946074ba97b8a08771947053a8b260b2b7327532978191b0b690b4609460b7207120321074ba97b8738598b382b380b37053a0b260b2b73275327132b351b251b051325021505310)) = box21995_8_gram100_run0 := by decide +kernel

private def box21995_8_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram100_run0.bind (run row21995Orientation.signs 18 0xb1a7a197a19471949174a16461b274919471b7419741a6b0b690b460946074ba97b8a087))).map Grid.toRows)
private def box21995_8_gram100_run32 : Option (Grid 12) := box21995_8_gram100_run32Rows.map Grid.ofRows
private theorem box21995_8_gram100_run32_eq : (box21995_8_gram100_run0.bind (run row21995Orientation.signs 18 0xb1a7a197a19471949174a16461b274919471b7419741a6b0b690b460946074ba97b8a087)) = box21995_8_gram100_run32 := by decide +kernel

private theorem box21995_8_gram100_run : box21995_8_gram98_right.bind (run row21995Orientation.signs 50 0xb1a7a197a19471949174a16461b274919471b7419741a6b0b690b460946074ba97b8a08771947053a8b260b2b7327532978191b0b690b4609460b7207120321074ba97b8738598b382b380b37053a0b260b2b73275327132b351b251b051325021505310) = box21995_8_gram100_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb1a7a197a19471949174a16461b274919471b7419741a6b0b690b460946074ba97b8a08771947053a8b260b2b7327532978191b0b690b4609460b7207120321074ba97b8738598b382b380b37053a0b260b2b73275327132b351b251b051325021505310 box21995_8_gram100_run0_eq (box21995_8_gram100_run32_eq)

def box21995_8_gram100 : Tree 12 := .close 50 0xb1a7a197a19471949174a16461b274919471b7419741a6b0b690b460946074ba97b8a08771947053a8b260b2b7327532978191b0b690b4609460b7207120321074ba97b8738598b382b380b37053a0b260b2b73275327132b351b251b051325021505310
private theorem box21995_8_gram100_checked : box21995_8_gram100.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram98_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram100_run (by decide +kernel)

def box21995_8_gram98 : Tree 12 := .split 12 0x7385753273857532738575327385b46054b1b690b460b051 0 5 (180237354702070) box21995_8_gram99 box21995_8_gram100
private theorem box21995_8_gram98_checked : box21995_8_gram98.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram94_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram98_run box21995_8_gram98_left_eq box21995_8_gram98_right_eq box21995_8_gram99_checked box21995_8_gram100_checked

def box21995_8_gram94 : Tree 12 := .split 3 0x321021505310 1 11 (108894364977537) box21995_8_gram95 box21995_8_gram98
private theorem box21995_8_gram94_checked : box21995_8_gram94.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram90_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram94_run box21995_8_gram94_left_eq box21995_8_gram94_right_eq box21995_8_gram95_checked box21995_8_gram98_checked

def box21995_8_gram90 : Tree 12 := .split 0 0x0 0 5 (174862264382303) box21995_8_gram91 box21995_8_gram94
theorem box21995_8_gram90_checked : box21995_8_gram90.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram78_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram90_run box21995_8_gram90_left_eq box21995_8_gram90_right_eq box21995_8_gram91_checked box21995_8_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
