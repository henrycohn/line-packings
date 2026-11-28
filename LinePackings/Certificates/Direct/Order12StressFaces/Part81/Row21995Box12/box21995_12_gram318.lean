module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_12_gram318_run : box21995_12_gram317_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram317_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram317_left

private def box21995_12_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram317_left 0 0 1 11 (120668369006939) false).map Grid.toRows)
private def box21995_12_gram318_left : Option (Grid 12) := box21995_12_gram318_leftRows.map Grid.ofRows
private theorem box21995_12_gram318_left_eq : splitChild? row21995Orientation.signs box21995_12_gram317_left 0 0 1 11 (120668369006939) false = box21995_12_gram318_left := by decide +kernel

private def box21995_12_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram317_left 0 0 1 11 (120668369006939) true).map Grid.toRows)
private def box21995_12_gram318_right : Option (Grid 12) := box21995_12_gram318_rightRows.map Grid.ofRows
private theorem box21995_12_gram318_right_eq : splitChild? row21995Orientation.signs box21995_12_gram317_left 0 0 1 11 (120668369006939) true = box21995_12_gram318_right := by decide +kernel

private def box21995_12_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram318_left.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_12_gram319_run0 : Option (Grid 12) := box21995_12_gram319_run0Rows.map Grid.ofRows
private theorem box21995_12_gram319_run0_eq : (box21995_12_gram318_left.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_12_gram319_run0 := by decide +kernel

private theorem box21995_12_gram319_run : box21995_12_gram318_left.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_12_gram319_run0 :=
  box21995_12_gram319_run0_eq

private def box21995_12_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram319_run0 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box21995_12_gram319_left : Option (Grid 12) := box21995_12_gram319_leftRows.map Grid.ofRows
private theorem box21995_12_gram319_left_eq : splitChild? row21995Orientation.signs box21995_12_gram319_run0 0 0 0 5 (192479374126124) false = box21995_12_gram319_left := by decide +kernel

private def box21995_12_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram319_run0 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box21995_12_gram319_right : Option (Grid 12) := box21995_12_gram319_rightRows.map Grid.ofRows
private theorem box21995_12_gram319_right_eq : splitChild? row21995Orientation.signs box21995_12_gram319_run0 0 0 0 5 (192479374126124) true = box21995_12_gram319_right := by decide +kernel

private def box21995_12_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram319_left.bind (run row21995Orientation.signs 19 0xb69060b27532b69060b2b69071203210738590838053a0b271327032b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram320_run0 : Option (Grid 12) := box21995_12_gram320_run0Rows.map Grid.ofRows
private theorem box21995_12_gram320_run0_eq : (box21995_12_gram319_left.bind (run row21995Orientation.signs 19 0xb69060b27532b69060b2b69071203210738590838053a0b271327032b251b051325021505310)) = box21995_12_gram320_run0 := by decide +kernel

private theorem box21995_12_gram320_run : box21995_12_gram319_left.bind (run row21995Orientation.signs 19 0xb69060b27532b69060b2b69071203210738590838053a0b271327032b251b051325021505310) = box21995_12_gram320_run0 :=
  box21995_12_gram320_run0_eq

private def box21995_12_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram320_run0 0 0 1 11 (117901304079807) false).map Grid.toRows)
private def box21995_12_gram320_left : Option (Grid 12) := box21995_12_gram320_leftRows.map Grid.ofRows
private theorem box21995_12_gram320_left_eq : splitChild? row21995Orientation.signs box21995_12_gram320_run0 0 0 1 11 (117901304079807) false = box21995_12_gram320_left := by decide +kernel

private def box21995_12_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram320_run0 0 0 1 11 (117901304079807) true).map Grid.toRows)
private def box21995_12_gram320_right : Option (Grid 12) := box21995_12_gram320_rightRows.map Grid.ofRows
private theorem box21995_12_gram320_right_eq : splitChild? row21995Orientation.signs box21995_12_gram320_run0 0 0 1 11 (117901304079807) true = box21995_12_gram320_right := by decide +kernel

private def box21995_12_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram320_left.bind (run row21995Orientation.signs 32 0x219691a461a4a17492837491978182719741a6b0946074ba71baa197a097b7a4a194a094a164a06440b1749197819471b7419741a6b0b4a0b460946074baa097719440b1a09197819741b690b460946074baa197719440b191b0b460946074ba97b8a087a8b261b260b2b73240b1b690b460738598b385b380b360b240b1b690b460b720b31060b2b251b051))).map Grid.toRows)
private def box21995_12_gram321_run0 : Option (Grid 12) := box21995_12_gram321_run0Rows.map Grid.ofRows
private theorem box21995_12_gram321_run0_eq : (box21995_12_gram320_left.bind (run row21995Orientation.signs 32 0x219691a461a4a17492837491978182719741a6b0946074ba71baa197a097b7a4a194a094a164a06440b1749197819471b7419741a6b0b4a0b460946074baa097719440b1a09197819741b690b460946074baa197719440b191b0b460946074ba97b8a087a8b261b260b2b73240b1b690b460738598b385b380b360b240b1b690b460b720b31060b2b251b051)) = box21995_12_gram321_run0 := by decide +kernel

private def box21995_12_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram321_run0.bind (run row21995Orientation.signs 32 0x219691a461a4a17492837491978182719741a6b0946074ba71baa197a097b7a4a194a094a164a06440b1749197819471b7419741a6b0b4a0b460946074baa097719440b1a09197819741b690))).map Grid.toRows)
private def box21995_12_gram321_run32 : Option (Grid 12) := box21995_12_gram321_run32Rows.map Grid.ofRows
private theorem box21995_12_gram321_run32_eq : (box21995_12_gram321_run0.bind (run row21995Orientation.signs 32 0x219691a461a4a17492837491978182719741a6b0946074ba71baa197a097b7a4a194a094a164a06440b1749197819471b7419741a6b0b4a0b460946074baa097719440b1a09197819741b690)) = box21995_12_gram321_run32 := by decide +kernel

private def box21995_12_gram321_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram321_run32.bind (run row21995Orientation.signs 6 0x219691a461a4a17492837491))).map Grid.toRows)
private def box21995_12_gram321_run64 : Option (Grid 12) := box21995_12_gram321_run64Rows.map Grid.ofRows
private theorem box21995_12_gram321_run64_eq : (box21995_12_gram321_run32.bind (run row21995Orientation.signs 6 0x219691a461a4a17492837491)) = box21995_12_gram321_run64 := by decide +kernel

private theorem box21995_12_gram321_run : box21995_12_gram320_left.bind (run row21995Orientation.signs 70 0x219691a461a4a17492837491978182719741a6b0946074ba71baa197a097b7a4a194a094a164a06440b1749197819471b7419741a6b0b4a0b460946074baa097719440b1a09197819741b690b460946074baa197719440b191b0b460946074ba97b8a087a8b261b260b2b73240b1b690b460738598b385b380b360b240b1b690b460b720b31060b2b251b051) = box21995_12_gram321_run64 :=
  run_from_eq row21995Orientation.signs 32 38 0x219691a461a4a17492837491978182719741a6b0946074ba71baa197a097b7a4a194a094a164a06440b1749197819471b7419741a6b0b4a0b460946074baa097719440b1a09197819741b690b460946074baa197719440b191b0b460946074ba97b8a087a8b261b260b2b73240b1b690b460738598b385b380b360b240b1b690b460b720b31060b2b251b051 box21995_12_gram321_run0_eq (run_from_eq row21995Orientation.signs 32 6 0x219691a461a4a17492837491978182719741a6b0946074ba71baa197a097b7a4a194a094a164a06440b1749197819471b7419741a6b0b4a0b460946074baa097719440b1a09197819741b690 box21995_12_gram321_run32_eq (box21995_12_gram321_run64_eq))

def box21995_12_gram321 : Tree 12 := .close 70 0x219691a461a4a17492837491978182719741a6b0946074ba71baa197a097b7a4a194a094a164a06440b1749197819471b7419741a6b0b4a0b460946074baa097719440b1a09197819741b690b460946074baa197719440b191b0b460946074ba97b8a087a8b261b260b2b73240b1b690b460738598b385b380b360b240b1b690b460b720b31060b2b251b051
private theorem box21995_12_gram321_checked : box21995_12_gram321.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram320_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram321_run (by decide +kernel)

private def box21995_12_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram320_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8b7a4a194a16440b174919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b1974191b0b690b460946074ba97b8a0877194a8b260b2b73240b1b690b460946074ba97b8738598b385b360b2b73240b1b690b460b720b310738585b380b360b2b251b05191b0b310))).map Grid.toRows)
private def box21995_12_gram322_run0 : Option (Grid 12) := box21995_12_gram322_run0Rows.map Grid.ofRows
private theorem box21995_12_gram322_run0_eq : (box21995_12_gram320_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8b7a4a194a16440b174919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b1974191b0b690b460946074ba97b8a0877194a8b260b2b73240b1b690b460946074ba97b8738598b385b360b2b73240b1b690b460b720b310738585b380b360b2b251b05191b0b310)) = box21995_12_gram322_run0 := by decide +kernel

private def box21995_12_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram322_run0.bind (run row21995Orientation.signs 28 0x9741946074ba71ba97b8b7a4a194a16440b174919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b1974191b0b690b460))).map Grid.toRows)
private def box21995_12_gram322_run32 : Option (Grid 12) := box21995_12_gram322_run32Rows.map Grid.ofRows
private theorem box21995_12_gram322_run32_eq : (box21995_12_gram322_run0.bind (run row21995Orientation.signs 28 0x9741946074ba71ba97b8b7a4a194a16440b174919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b1974191b0b690b460)) = box21995_12_gram322_run32 := by decide +kernel

private theorem box21995_12_gram322_run : box21995_12_gram320_right.bind (run row21995Orientation.signs 60 0x9741946074ba71ba97b8b7a4a194a16440b174919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b1974191b0b690b460946074ba97b8a0877194a8b260b2b73240b1b690b460946074ba97b8738598b385b360b2b73240b1b690b460b720b310738585b380b360b2b251b05191b0b310) = box21995_12_gram322_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x9741946074ba71ba97b8b7a4a194a16440b174919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b1974191b0b690b460946074ba97b8a0877194a8b260b2b73240b1b690b460946074ba97b8738598b385b360b2b73240b1b690b460b720b310738585b380b360b2b251b05191b0b310 box21995_12_gram322_run0_eq (box21995_12_gram322_run32_eq)

def box21995_12_gram322 : Tree 12 := .close 60 0x9741946074ba71ba97b8b7a4a194a16440b174919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b1974191b0b690b460946074ba97b8a0877194a8b260b2b73240b1b690b460946074ba97b8738598b385b360b2b73240b1b690b460b720b310738585b380b360b2b251b05191b0b310
private theorem box21995_12_gram322_checked : box21995_12_gram322.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram320_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram322_run (by decide +kernel)

def box21995_12_gram320 : Tree 12 := .split 19 0xb69060b27532b69060b2b69071203210738590838053a0b271327032b251b051325021505310 1 11 (117901304079807) box21995_12_gram321 box21995_12_gram322
private theorem box21995_12_gram320_checked : box21995_12_gram320.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram319_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram320_run box21995_12_gram320_left_eq box21995_12_gram320_right_eq box21995_12_gram321_checked box21995_12_gram322_checked

private def box21995_12_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram319_right.bind (run row21995Orientation.signs 24 0xb69060b270527532713240b1b4607385b69060b275327032b690712032107385908380537032b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram323_run0 : Option (Grid 12) := box21995_12_gram323_run0Rows.map Grid.ofRows
private theorem box21995_12_gram323_run0_eq : (box21995_12_gram319_right.bind (run row21995Orientation.signs 24 0xb69060b270527532713240b1b4607385b69060b275327032b690712032107385908380537032b251b051325021505310)) = box21995_12_gram323_run0 := by decide +kernel

private theorem box21995_12_gram323_run : box21995_12_gram319_right.bind (run row21995Orientation.signs 24 0xb69060b270527532713240b1b4607385b69060b275327032b690712032107385908380537032b251b051325021505310) = box21995_12_gram323_run0 :=
  box21995_12_gram323_run0_eq

private def box21995_12_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram323_run0 0 0 1 11 (117901304079807) false).map Grid.toRows)
private def box21995_12_gram323_left : Option (Grid 12) := box21995_12_gram323_leftRows.map Grid.ofRows
private theorem box21995_12_gram323_left_eq : splitChild? row21995Orientation.signs box21995_12_gram323_run0 0 0 1 11 (117901304079807) false = box21995_12_gram323_left := by decide +kernel

private def box21995_12_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram323_run0 0 0 1 11 (117901304079807) true).map Grid.toRows)
private def box21995_12_gram323_right : Option (Grid 12) := box21995_12_gram323_rightRows.map Grid.ofRows
private theorem box21995_12_gram323_right_eq : splitChild? row21995Orientation.signs box21995_12_gram323_run0 0 0 1 11 (117901304079807) true = box21995_12_gram323_right := by decide +kernel

private def box21995_12_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram323_left.bind (run row21995Orientation.signs 32 0xb175b7a475a471a4a574a174a164a5b174b154b1b7a1b781a6b0a1b0b4a0b46074ba71baa197a097b7a4a194a094a16440b1749197819471b4519741b72161b0a69074ba7194a0b1a09197815471b721b460946074baa197a1b4719454b140b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690b460946074ba97b8815360b2b73240b1b690b460738598b385b360b240b191b0b690b460b720b310a0b260b240b1b251b051b460))).map Grid.toRows)
private def box21995_12_gram324_run0 : Option (Grid 12) := box21995_12_gram324_run0Rows.map Grid.ofRows
private theorem box21995_12_gram324_run0_eq : (box21995_12_gram323_left.bind (run row21995Orientation.signs 32 0xb175b7a475a471a4a574a174a164a5b174b154b1b7a1b781a6b0a1b0b4a0b46074ba71baa197a097b7a4a194a094a16440b1749197819471b4519741b72161b0a69074ba7194a0b1a09197815471b721b460946074baa197a1b4719454b140b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690b460946074ba97b8815360b2b73240b1b690b460738598b385b360b240b191b0b690b460b720b310a0b260b240b1b251b051b460)) = box21995_12_gram324_run0 := by decide +kernel

private def box21995_12_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram324_run0.bind (run row21995Orientation.signs 32 0xb175b7a475a471a4a574a174a164a5b174b154b1b7a1b781a6b0a1b0b4a0b46074ba71baa197a097b7a4a194a094a16440b1749197819471b4519741b72161b0a69074ba7194a0b1a09197815471b721b460946074baa197a1b4719454b140b19781b460946074ba719440b19781b690b460))).map Grid.toRows)
private def box21995_12_gram324_run32 : Option (Grid 12) := box21995_12_gram324_run32Rows.map Grid.ofRows
private theorem box21995_12_gram324_run32_eq : (box21995_12_gram324_run0.bind (run row21995Orientation.signs 32 0xb175b7a475a471a4a574a174a164a5b174b154b1b7a1b781a6b0a1b0b4a0b46074ba71baa197a097b7a4a194a094a16440b1749197819471b4519741b72161b0a69074ba7194a0b1a09197815471b721b460946074baa197a1b4719454b140b19781b460946074ba719440b19781b690b460)) = box21995_12_gram324_run32 := by decide +kernel

private def box21995_12_gram324_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram324_run32.bind (run row21995Orientation.signs 25 0xb175b7a475a471a4a574a174a164a5b174b154b1b7a1b781a6b0a1b0b4a0b46074ba71baa197a097b7a4a194a094a16440b1))).map Grid.toRows)
private def box21995_12_gram324_run64 : Option (Grid 12) := box21995_12_gram324_run64Rows.map Grid.ofRows
private theorem box21995_12_gram324_run64_eq : (box21995_12_gram324_run32.bind (run row21995Orientation.signs 25 0xb175b7a475a471a4a574a174a164a5b174b154b1b7a1b781a6b0a1b0b4a0b46074ba71baa197a097b7a4a194a094a16440b1)) = box21995_12_gram324_run64 := by decide +kernel

private theorem box21995_12_gram324_run : box21995_12_gram323_left.bind (run row21995Orientation.signs 89 0xb175b7a475a471a4a574a174a164a5b174b154b1b7a1b781a6b0a1b0b4a0b46074ba71baa197a097b7a4a194a094a16440b1749197819471b4519741b72161b0a69074ba7194a0b1a09197815471b721b460946074baa197a1b4719454b140b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690b460946074ba97b8815360b2b73240b1b690b460738598b385b360b240b191b0b690b460b720b310a0b260b240b1b251b051b460) = box21995_12_gram324_run64 :=
  run_from_eq row21995Orientation.signs 32 57 0xb175b7a475a471a4a574a174a164a5b174b154b1b7a1b781a6b0a1b0b4a0b46074ba71baa197a097b7a4a194a094a16440b1749197819471b4519741b72161b0a69074ba7194a0b1a09197815471b721b460946074baa197a1b4719454b140b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690b460946074ba97b8815360b2b73240b1b690b460738598b385b360b240b191b0b690b460b720b310a0b260b240b1b251b051b460 box21995_12_gram324_run0_eq (run_from_eq row21995Orientation.signs 32 25 0xb175b7a475a471a4a574a174a164a5b174b154b1b7a1b781a6b0a1b0b4a0b46074ba71baa197a097b7a4a194a094a16440b1749197819471b4519741b72161b0a69074ba7194a0b1a09197815471b721b460946074baa197a1b4719454b140b19781b460946074ba719440b19781b690b460 box21995_12_gram324_run32_eq (box21995_12_gram324_run64_eq))

def box21995_12_gram324 : Tree 12 := .close 89 0xb175b7a475a471a4a574a174a164a5b174b154b1b7a1b781a6b0a1b0b4a0b46074ba71baa197a097b7a4a194a094a16440b1749197819471b4519741b72161b0a69074ba7194a0b1a09197815471b721b460946074baa197a1b4719454b140b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690b460946074ba97b8815360b2b73240b1b690b460738598b385b360b240b191b0b690b460b720b310a0b260b240b1b251b051b460
private theorem box21995_12_gram324_checked : box21995_12_gram324.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram323_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram324_run (by decide +kernel)

private def box21995_12_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram323_right.bind (run row21995Orientation.signs 32 0xb7a1b741a1b0b4a0b46074ba71baa097b7a4a194a094a164a06440b17491a0919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b19741b690b460946074ba97b8a0877194a8b260b2b73240b1b690b460946074ba97b8738598b385b360b2b73240b191b0b690b460b720b310738585b360b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_12_gram325_run0 : Option (Grid 12) := box21995_12_gram325_run0Rows.map Grid.ofRows
private theorem box21995_12_gram325_run0_eq : (box21995_12_gram323_right.bind (run row21995Orientation.signs 32 0xb7a1b741a1b0b4a0b46074ba71baa097b7a4a194a094a164a06440b17491a0919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b19741b690b460946074ba97b8a0877194a8b260b2b73240b1b690b460946074ba97b8738598b385b360b2b73240b191b0b690b460b720b310738585b360b240b1b351b251b051b460)) = box21995_12_gram325_run0 := by decide +kernel

private def box21995_12_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram325_run0.bind (run row21995Orientation.signs 32 0xb7a1b741a1b0b4a0b46074ba71baa097b7a4a194a094a164a06440b17491a0919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b19741b690b4609460))).map Grid.toRows)
private def box21995_12_gram325_run32 : Option (Grid 12) := box21995_12_gram325_run32Rows.map Grid.ofRows
private theorem box21995_12_gram325_run32_eq : (box21995_12_gram325_run0.bind (run row21995Orientation.signs 32 0xb7a1b741a1b0b4a0b46074ba71baa097b7a4a194a094a164a06440b17491a0919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b19741b690b4609460)) = box21995_12_gram325_run32 := by decide +kernel

private def box21995_12_gram325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram325_run32.bind (run row21995Orientation.signs 2 0xb7a1b741))).map Grid.toRows)
private def box21995_12_gram325_run64 : Option (Grid 12) := box21995_12_gram325_run64Rows.map Grid.ofRows
private theorem box21995_12_gram325_run64_eq : (box21995_12_gram325_run32.bind (run row21995Orientation.signs 2 0xb7a1b741)) = box21995_12_gram325_run64 := by decide +kernel

private theorem box21995_12_gram325_run : box21995_12_gram323_right.bind (run row21995Orientation.signs 66 0xb7a1b741a1b0b4a0b46074ba71baa097b7a4a194a094a164a06440b17491a0919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b19741b690b460946074ba97b8a0877194a8b260b2b73240b1b690b460946074ba97b8738598b385b360b2b73240b191b0b690b460b720b310738585b360b240b1b351b251b051b460) = box21995_12_gram325_run64 :=
  run_from_eq row21995Orientation.signs 32 34 0xb7a1b741a1b0b4a0b46074ba71baa097b7a4a194a094a164a06440b17491a0919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b19741b690b460946074ba97b8a0877194a8b260b2b73240b1b690b460946074ba97b8738598b385b360b2b73240b191b0b690b460b720b310738585b360b240b1b351b251b051b460 box21995_12_gram325_run0_eq (run_from_eq row21995Orientation.signs 32 2 0xb7a1b741a1b0b4a0b46074ba71baa097b7a4a194a094a164a06440b17491a0919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b19741b690b4609460 box21995_12_gram325_run32_eq (box21995_12_gram325_run64_eq))

def box21995_12_gram325 : Tree 12 := .close 66 0xb7a1b741a1b0b4a0b46074ba71baa097b7a4a194a094a164a06440b17491a0919781b7419741a6b061b0b4a0b460946074baa197a097719460b240b19741b690b460946074ba97b8a0877194a8b260b2b73240b1b690b460946074ba97b8738598b385b360b2b73240b191b0b690b460b720b310738585b360b240b1b351b251b051b460
private theorem box21995_12_gram325_checked : box21995_12_gram325.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram323_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram325_run (by decide +kernel)

def box21995_12_gram323 : Tree 12 := .split 24 0xb69060b270527532713240b1b4607385b69060b275327032b690712032107385908380537032b251b051325021505310 1 11 (117901304079807) box21995_12_gram324 box21995_12_gram325
private theorem box21995_12_gram323_checked : box21995_12_gram323.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram319_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram323_run box21995_12_gram323_left_eq box21995_12_gram323_right_eq box21995_12_gram324_checked box21995_12_gram325_checked

def box21995_12_gram319 : Tree 12 := .split 3 0x98b3b310b051 0 5 (192479374126124) box21995_12_gram320 box21995_12_gram323
private theorem box21995_12_gram319_checked : box21995_12_gram319.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram318_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram319_run box21995_12_gram319_left_eq box21995_12_gram319_right_eq box21995_12_gram320_checked box21995_12_gram323_checked

private def box21995_12_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram318_right.bind (run row21995Orientation.signs 4 0xb72098b3b351b051))).map Grid.toRows)
private def box21995_12_gram326_run0 : Option (Grid 12) := box21995_12_gram326_run0Rows.map Grid.ofRows
private theorem box21995_12_gram326_run0_eq : (box21995_12_gram318_right.bind (run row21995Orientation.signs 4 0xb72098b3b351b051)) = box21995_12_gram326_run0 := by decide +kernel

private theorem box21995_12_gram326_run : box21995_12_gram318_right.bind (run row21995Orientation.signs 4 0xb72098b3b351b051) = box21995_12_gram326_run0 :=
  box21995_12_gram326_run0_eq

private def box21995_12_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram326_run0 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box21995_12_gram326_left : Option (Grid 12) := box21995_12_gram326_leftRows.map Grid.ofRows
private theorem box21995_12_gram326_left_eq : splitChild? row21995Orientation.signs box21995_12_gram326_run0 0 0 0 5 (192479374126124) false = box21995_12_gram326_left := by decide +kernel

private def box21995_12_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram326_run0 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box21995_12_gram326_right : Option (Grid 12) := box21995_12_gram326_rightRows.map Grid.ofRows
private theorem box21995_12_gram326_right_eq : splitChild? row21995Orientation.signs box21995_12_gram326_run0 0 0 0 5 (192479374126124) true = box21995_12_gram326_right := by decide +kernel

private def box21995_12_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram326_left.bind (run row21995Orientation.signs 30 0x4091b690946060b2705275327132b690738560b27532b69060b2703291b0b6907120321097b8738598b3908380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram327_run0 : Option (Grid 12) := box21995_12_gram327_run0Rows.map Grid.ofRows
private theorem box21995_12_gram327_run0_eq : (box21995_12_gram326_left.bind (run row21995Orientation.signs 30 0x4091b690946060b2705275327132b690738560b27532b69060b2703291b0b6907120321097b8738598b3908380537032b351b251b051325021505310)) = box21995_12_gram327_run0 := by decide +kernel

private theorem box21995_12_gram327_run : box21995_12_gram326_left.bind (run row21995Orientation.signs 30 0x4091b690946060b2705275327132b690738560b27532b69060b2703291b0b6907120321097b8738598b3908380537032b351b251b051325021505310) = box21995_12_gram327_run0 :=
  box21995_12_gram327_run0_eq

private def box21995_12_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram327_run0 0 0 1 11 (123435433934071) false).map Grid.toRows)
private def box21995_12_gram327_left : Option (Grid 12) := box21995_12_gram327_leftRows.map Grid.ofRows
private theorem box21995_12_gram327_left_eq : splitChild? row21995Orientation.signs box21995_12_gram327_run0 0 0 1 11 (123435433934071) false = box21995_12_gram327_left := by decide +kernel

private def box21995_12_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram327_run0 0 0 1 11 (123435433934071) true).map Grid.toRows)
private def box21995_12_gram327_right : Option (Grid 12) := box21995_12_gram327_rightRows.map Grid.ofRows
private theorem box21995_12_gram327_right_eq : splitChild? row21995Orientation.signs box21995_12_gram327_run0 0 0 1 11 (123435433934071) true = box21995_12_gram327_right := by decide +kernel

private def box21995_12_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram327_left.bind (run row21995Orientation.signs 32 0x64b0b4a0b690a097a06440b19781b4719741a6b0b4a0b460946074baa097719460b2b73240b1a0919741b690b460946074ba97b8a197738585b3b25360b240b1978191b0b690b460b720b31060b240b1b251b051b460))).map Grid.toRows)
private def box21995_12_gram328_run0 : Option (Grid 12) := box21995_12_gram328_run0Rows.map Grid.ofRows
private theorem box21995_12_gram328_run0_eq : (box21995_12_gram327_left.bind (run row21995Orientation.signs 32 0x64b0b4a0b690a097a06440b19781b4719741a6b0b4a0b460946074baa097719460b2b73240b1a0919741b690b460946074ba97b8a197738585b3b25360b240b1978191b0b690b460b720b31060b240b1b251b051b460)) = box21995_12_gram328_run0 := by decide +kernel

private def box21995_12_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram328_run0.bind (run row21995Orientation.signs 11 0x64b0b4a0b690a097a06440b19781b4719741a6b0b4a0))).map Grid.toRows)
private def box21995_12_gram328_run32 : Option (Grid 12) := box21995_12_gram328_run32Rows.map Grid.ofRows
private theorem box21995_12_gram328_run32_eq : (box21995_12_gram328_run0.bind (run row21995Orientation.signs 11 0x64b0b4a0b690a097a06440b19781b4719741a6b0b4a0)) = box21995_12_gram328_run32 := by decide +kernel

private theorem box21995_12_gram328_run : box21995_12_gram327_left.bind (run row21995Orientation.signs 43 0x64b0b4a0b690a097a06440b19781b4719741a6b0b4a0b460946074baa097719460b2b73240b1a0919741b690b460946074ba97b8a197738585b3b25360b240b1978191b0b690b460b720b31060b240b1b251b051b460) = box21995_12_gram328_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x64b0b4a0b690a097a06440b19781b4719741a6b0b4a0b460946074baa097719460b2b73240b1a0919741b690b460946074ba97b8a197738585b3b25360b240b1978191b0b690b460b720b31060b240b1b251b051b460 box21995_12_gram328_run0_eq (box21995_12_gram328_run32_eq)

def box21995_12_gram328 : Tree 12 := .close 43 0x64b0b4a0b690a097a06440b19781b4719741a6b0b4a0b460946074baa097719460b2b73240b1a0919741b690b460946074ba97b8a197738585b3b25360b240b1978191b0b690b460b720b31060b240b1b251b051b460
private theorem box21995_12_gram328_checked : box21995_12_gram328.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram327_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram328_run (by decide +kernel)

private def box21995_12_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram327_right.bind (run row21995Orientation.signs 32 0x71a4a174a164749197819741a6b0a1b091b061b0b690946074baa0977194a094a064908360b2b732409194719741a6b0b690b460946074ba97b8a0977385719498b385b380b3b25360b2a0914091978191b0b690b4609460b720b31074baa1b9a09798b360b2b73240919781b351b251b05191b0b4609460))).map Grid.toRows)
private def box21995_12_gram329_run0 : Option (Grid 12) := box21995_12_gram329_run0Rows.map Grid.ofRows
private theorem box21995_12_gram329_run0_eq : (box21995_12_gram327_right.bind (run row21995Orientation.signs 32 0x71a4a174a164749197819741a6b0a1b091b061b0b690946074baa0977194a094a064908360b2b732409194719741a6b0b690b460946074ba97b8a0977385719498b385b380b3b25360b2a0914091978191b0b690b4609460b720b31074baa1b9a09798b360b2b73240919781b351b251b05191b0b4609460)) = box21995_12_gram329_run0 := by decide +kernel

private def box21995_12_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram329_run0.bind (run row21995Orientation.signs 28 0x71a4a174a164749197819741a6b0a1b091b061b0b690946074baa0977194a094a064908360b2b732409194719741a6b0b690b460946074ba))).map Grid.toRows)
private def box21995_12_gram329_run32 : Option (Grid 12) := box21995_12_gram329_run32Rows.map Grid.ofRows
private theorem box21995_12_gram329_run32_eq : (box21995_12_gram329_run0.bind (run row21995Orientation.signs 28 0x71a4a174a164749197819741a6b0a1b091b061b0b690946074baa0977194a094a064908360b2b732409194719741a6b0b690b460946074ba)) = box21995_12_gram329_run32 := by decide +kernel

private theorem box21995_12_gram329_run : box21995_12_gram327_right.bind (run row21995Orientation.signs 60 0x71a4a174a164749197819741a6b0a1b091b061b0b690946074baa0977194a094a064908360b2b732409194719741a6b0b690b460946074ba97b8a0977385719498b385b380b3b25360b2a0914091978191b0b690b4609460b720b31074baa1b9a09798b360b2b73240919781b351b251b05191b0b4609460) = box21995_12_gram329_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x71a4a174a164749197819741a6b0a1b091b061b0b690946074baa0977194a094a064908360b2b732409194719741a6b0b690b460946074ba97b8a0977385719498b385b380b3b25360b2a0914091978191b0b690b4609460b720b31074baa1b9a09798b360b2b73240919781b351b251b05191b0b4609460 box21995_12_gram329_run0_eq (box21995_12_gram329_run32_eq)

def box21995_12_gram329 : Tree 12 := .close 60 0x71a4a174a164749197819741a6b0a1b091b061b0b690946074baa0977194a094a064908360b2b732409194719741a6b0b690b460946074ba97b8a0977385719498b385b380b3b25360b2a0914091978191b0b690b4609460b720b31074baa1b9a09798b360b2b73240919781b351b251b05191b0b4609460
private theorem box21995_12_gram329_checked : box21995_12_gram329.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram327_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram329_run (by decide +kernel)

def box21995_12_gram327 : Tree 12 := .split 30 0x4091b690946060b2705275327132b690738560b27532b69060b2703291b0b6907120321097b8738598b3908380537032b351b251b051325021505310 1 11 (123435433934071) box21995_12_gram328 box21995_12_gram329
private theorem box21995_12_gram327_checked : box21995_12_gram327.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram326_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram327_run box21995_12_gram327_left_eq box21995_12_gram327_right_eq box21995_12_gram328_checked box21995_12_gram329_checked

private def box21995_12_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram326_right.bind (run row21995Orientation.signs 32 0x4091946040919460409194604091b690946060b271324091b6909460b720738560b2705275324091b6909460738560b275324091b6909460a1b960b2703291b0b6907120321097b8738590838053a0b27032b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram330_run0 : Option (Grid 12) := box21995_12_gram330_run0Rows.map Grid.ofRows
private theorem box21995_12_gram330_run0_eq : (box21995_12_gram326_right.bind (run row21995Orientation.signs 32 0x4091946040919460409194604091b690946060b271324091b6909460b720738560b2705275324091b6909460738560b275324091b6909460a1b960b2703291b0b6907120321097b8738590838053a0b27032b251b051325021505310)) = box21995_12_gram330_run0 := by decide +kernel

private def box21995_12_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram330_run0.bind (run row21995Orientation.signs 14 0x4091946040919460409194604091b690946060b271324091b6909460))).map Grid.toRows)
private def box21995_12_gram330_run32 : Option (Grid 12) := box21995_12_gram330_run32Rows.map Grid.ofRows
private theorem box21995_12_gram330_run32_eq : (box21995_12_gram330_run0.bind (run row21995Orientation.signs 14 0x4091946040919460409194604091b690946060b271324091b6909460)) = box21995_12_gram330_run32 := by decide +kernel

private theorem box21995_12_gram330_run : box21995_12_gram326_right.bind (run row21995Orientation.signs 46 0x4091946040919460409194604091b690946060b271324091b6909460b720738560b2705275324091b6909460738560b275324091b6909460a1b960b2703291b0b6907120321097b8738590838053a0b27032b251b051325021505310) = box21995_12_gram330_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x4091946040919460409194604091b690946060b271324091b6909460b720738560b2705275324091b6909460738560b275324091b6909460a1b960b2703291b0b6907120321097b8738590838053a0b27032b251b051325021505310 box21995_12_gram330_run0_eq (box21995_12_gram330_run32_eq)

private def box21995_12_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram330_run32 0 0 1 11 (123435433934071) false).map Grid.toRows)
private def box21995_12_gram330_left : Option (Grid 12) := box21995_12_gram330_leftRows.map Grid.ofRows
private theorem box21995_12_gram330_left_eq : splitChild? row21995Orientation.signs box21995_12_gram330_run32 0 0 1 11 (123435433934071) false = box21995_12_gram330_left := by decide +kernel

private def box21995_12_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram330_run32 0 0 1 11 (123435433934071) true).map Grid.toRows)
private def box21995_12_gram330_right : Option (Grid 12) := box21995_12_gram330_rightRows.map Grid.ofRows
private theorem box21995_12_gram330_right_eq : splitChild? row21995Orientation.signs box21995_12_gram330_run32 0 0 1 11 (123435433934071) true = box21995_12_gram330_right := by decide +kernel

private def box21995_12_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram330_left.bind (run row21995Orientation.signs 32 0xa471a1b074ba71baa097b7a4a194a094a1647491a09197819471b7419741a6b061b0b690b460946074ba97b8a097a1b4719460b2b73240b19741b690b460946074ba97b87385719498b385b3b25360b2b73240b1a091978191b0b690b4609460b720b31074baa0b9738598b385b360b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_12_gram331_run0 : Option (Grid 12) := box21995_12_gram331_run0Rows.map Grid.ofRows
private theorem box21995_12_gram331_run0_eq : (box21995_12_gram330_left.bind (run row21995Orientation.signs 32 0xa471a1b074ba71baa097b7a4a194a094a1647491a09197819471b7419741a6b061b0b690b460946074ba97b8a097a1b4719460b2b73240b19741b690b460946074ba97b87385719498b385b3b25360b2b73240b1a091978191b0b690b4609460b720b31074baa0b9738598b385b360b240b1b351b251b051b460)) = box21995_12_gram331_run0 := by decide +kernel

private def box21995_12_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram331_run0.bind (run row21995Orientation.signs 29 0xa471a1b074ba71baa097b7a4a194a094a1647491a09197819471b7419741a6b061b0b690b460946074ba97b8a097a1b4719460b2b73240b19741))).map Grid.toRows)
private def box21995_12_gram331_run32 : Option (Grid 12) := box21995_12_gram331_run32Rows.map Grid.ofRows
private theorem box21995_12_gram331_run32_eq : (box21995_12_gram331_run0.bind (run row21995Orientation.signs 29 0xa471a1b074ba71baa097b7a4a194a094a1647491a09197819471b7419741a6b061b0b690b460946074ba97b8a097a1b4719460b2b73240b19741)) = box21995_12_gram331_run32 := by decide +kernel

private theorem box21995_12_gram331_run : box21995_12_gram330_left.bind (run row21995Orientation.signs 61 0xa471a1b074ba71baa097b7a4a194a094a1647491a09197819471b7419741a6b061b0b690b460946074ba97b8a097a1b4719460b2b73240b19741b690b460946074ba97b87385719498b385b3b25360b2b73240b1a091978191b0b690b4609460b720b31074baa0b9738598b385b360b240b1b351b251b051b460) = box21995_12_gram331_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xa471a1b074ba71baa097b7a4a194a094a1647491a09197819471b7419741a6b061b0b690b460946074ba97b8a097a1b4719460b2b73240b19741b690b460946074ba97b87385719498b385b3b25360b2b73240b1a091978191b0b690b4609460b720b31074baa0b9738598b385b360b240b1b351b251b051b460 box21995_12_gram331_run0_eq (box21995_12_gram331_run32_eq)

def box21995_12_gram331 : Tree 12 := .close 61 0xa471a1b074ba71baa097b7a4a194a094a1647491a09197819471b7419741a6b061b0b690b460946074ba97b8a097a1b4719460b2b73240b19741b690b460946074ba97b87385719498b385b3b25360b2b73240b1a091978191b0b690b4609460b720b31074baa0b9738598b385b360b240b1b351b251b051b460
private theorem box21995_12_gram331_checked : box21995_12_gram331.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram330_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram331_run (by decide +kernel)

private def box21995_12_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram330_right.bind (run row21995Orientation.signs 32 0x91a791a4a194a174a1647164764242b176917491978194719741a1b061b0b4a0b690a690946074baa197a0977194815360b2b7329741b690b460946074ba97b87385719498b385b3b25360b2a0914091978191b0b690b4609460b720b31074ba98b360b2b73240b1b351b251b051b460))).map Grid.toRows)
private def box21995_12_gram332_run0 : Option (Grid 12) := box21995_12_gram332_run0Rows.map Grid.ofRows
private theorem box21995_12_gram332_run0_eq : (box21995_12_gram330_right.bind (run row21995Orientation.signs 32 0x91a791a4a194a174a1647164764242b176917491978194719741a1b061b0b4a0b690a690946074baa197a0977194815360b2b7329741b690b460946074ba97b87385719498b385b3b25360b2a0914091978191b0b690b4609460b720b31074ba98b360b2b73240b1b351b251b051b460)) = box21995_12_gram332_run0 := by decide +kernel

private def box21995_12_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram332_run0.bind (run row21995Orientation.signs 24 0x91a791a4a194a174a1647164764242b176917491978194719741a1b061b0b4a0b690a690946074baa197a09771948153))).map Grid.toRows)
private def box21995_12_gram332_run32 : Option (Grid 12) := box21995_12_gram332_run32Rows.map Grid.ofRows
private theorem box21995_12_gram332_run32_eq : (box21995_12_gram332_run0.bind (run row21995Orientation.signs 24 0x91a791a4a194a174a1647164764242b176917491978194719741a1b061b0b4a0b690a690946074baa197a09771948153)) = box21995_12_gram332_run32 := by decide +kernel

private theorem box21995_12_gram332_run : box21995_12_gram330_right.bind (run row21995Orientation.signs 56 0x91a791a4a194a174a1647164764242b176917491978194719741a1b061b0b4a0b690a690946074baa197a0977194815360b2b7329741b690b460946074ba97b87385719498b385b3b25360b2a0914091978191b0b690b4609460b720b31074ba98b360b2b73240b1b351b251b051b460) = box21995_12_gram332_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x91a791a4a194a174a1647164764242b176917491978194719741a1b061b0b4a0b690a690946074baa197a0977194815360b2b7329741b690b460946074ba97b87385719498b385b3b25360b2a0914091978191b0b690b4609460b720b31074ba98b360b2b73240b1b351b251b051b460 box21995_12_gram332_run0_eq (box21995_12_gram332_run32_eq)

def box21995_12_gram332 : Tree 12 := .close 56 0x91a791a4a194a174a1647164764242b176917491978194719741a1b061b0b4a0b690a690946074baa197a0977194815360b2b7329741b690b460946074ba97b87385719498b385b3b25360b2a0914091978191b0b690b4609460b720b31074ba98b360b2b73240b1b351b251b051b460
private theorem box21995_12_gram332_checked : box21995_12_gram332.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram330_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram332_run (by decide +kernel)

def box21995_12_gram330 : Tree 12 := .split 46 0x4091946040919460409194604091b690946060b271324091b6909460b720738560b2705275324091b6909460738560b275324091b6909460a1b960b2703291b0b6907120321097b8738590838053a0b27032b251b051325021505310 1 11 (123435433934071) box21995_12_gram331 box21995_12_gram332
private theorem box21995_12_gram330_checked : box21995_12_gram330.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram326_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram330_run box21995_12_gram330_left_eq box21995_12_gram330_right_eq box21995_12_gram331_checked box21995_12_gram332_checked

def box21995_12_gram326 : Tree 12 := .split 4 0xb72098b3b351b051 0 5 (192479374126124) box21995_12_gram327 box21995_12_gram330
private theorem box21995_12_gram326_checked : box21995_12_gram326.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram318_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram326_run box21995_12_gram326_left_eq box21995_12_gram326_right_eq box21995_12_gram327_checked box21995_12_gram330_checked

def box21995_12_gram318 : Tree 12 := .split 0 0x0 1 11 (120668369006939) box21995_12_gram319 box21995_12_gram326
theorem box21995_12_gram318_checked : box21995_12_gram318.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram317_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram318_run box21995_12_gram318_left_eq box21995_12_gram318_right_eq box21995_12_gram319_checked box21995_12_gram326_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
