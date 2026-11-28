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
private def box21995_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram39_left.bind (run row21995Orientation.signs 3 0xb720b251b051))).map Grid.toRows)
private def box21995_11_gram40_run0 : Option (Grid 12) := box21995_11_gram40_run0Rows.map Grid.ofRows
private theorem box21995_11_gram40_run0_eq : (box21995_11_gram39_left.bind (run row21995Orientation.signs 3 0xb720b251b051)) = box21995_11_gram40_run0 := by decide +kernel

private theorem box21995_11_gram40_run : box21995_11_gram39_left.bind (run row21995Orientation.signs 3 0xb720b251b051) = box21995_11_gram40_run0 :=
  box21995_11_gram40_run0_eq

private def box21995_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram40_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box21995_11_gram40_left : Option (Grid 12) := box21995_11_gram40_leftRows.map Grid.ofRows
private theorem box21995_11_gram40_left_eq : splitChild? row21995Orientation.signs box21995_11_gram40_run0 0 0 0 5 (175995856655868) false = box21995_11_gram40_left := by decide +kernel

private def box21995_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram40_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box21995_11_gram40_right : Option (Grid 12) := box21995_11_gram40_rightRows.map Grid.ofRows
private theorem box21995_11_gram40_right_eq : splitChild? row21995Orientation.signs box21995_11_gram40_run0 0 0 0 5 (175995856655868) true = box21995_11_gram40_right := by decide +kernel

private def box21995_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram40_left.bind (run row21995Orientation.signs 22 0x21303210a1b8a8b7b7812130712032107053713221303210b46021303210b690213032107385b05121505310))).map Grid.toRows)
private def box21995_11_gram41_run0 : Option (Grid 12) := box21995_11_gram41_run0Rows.map Grid.ofRows
private theorem box21995_11_gram41_run0_eq : (box21995_11_gram40_left.bind (run row21995Orientation.signs 22 0x21303210a1b8a8b7b7812130712032107053713221303210b46021303210b690213032107385b05121505310)) = box21995_11_gram41_run0 := by decide +kernel

private theorem box21995_11_gram41_run : box21995_11_gram40_left.bind (run row21995Orientation.signs 22 0x21303210a1b8a8b7b7812130712032107053713221303210b46021303210b690213032107385b05121505310) = box21995_11_gram41_run0 :=
  box21995_11_gram41_run0_eq

private def box21995_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram41_run0 0 0 1 11 (75871531539905) false).map Grid.toRows)
private def box21995_11_gram41_left : Option (Grid 12) := box21995_11_gram41_leftRows.map Grid.ofRows
private theorem box21995_11_gram41_left_eq : splitChild? row21995Orientation.signs box21995_11_gram41_run0 0 0 1 11 (75871531539905) false = box21995_11_gram41_left := by decide +kernel

private def box21995_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram41_run0 0 0 1 11 (75871531539905) true).map Grid.toRows)
private def box21995_11_gram41_right : Option (Grid 12) := box21995_11_gram41_rightRows.map Grid.ofRows
private theorem box21995_11_gram41_right_eq : splitChild? row21995Orientation.signs box21995_11_gram41_run0 0 0 1 11 (75871531539905) true = box21995_11_gram41_right := by decide +kernel

private def box21995_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram41_left.bind (run row21995Orientation.signs 32 0x84ba63b942b681b46584618461b284b154b142b1b481b460b640864084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084bab4814051b46084ba8675753286b176b184b154b140b1b4a1b460738561a4a164753284514051a6b054b1a0b1b4a1a051b46086a784a77385a1647532a8b176b1a5b14051a641a6b061a4a16454b1a0b1a6b0b4a0b460a16465b261b2a0b14051a6b0b690b310b210a1b8a8b7a0b285b154b1a0b1b781b251b051))).map Grid.toRows)
private def box21995_11_gram42_run0 : Option (Grid 12) := box21995_11_gram42_run0Rows.map Grid.ofRows
private theorem box21995_11_gram42_run0_eq : (box21995_11_gram41_left.bind (run row21995Orientation.signs 32 0x84ba63b942b681b46584618461b284b154b142b1b481b460b640864084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084bab4814051b46084ba8675753286b176b184b154b140b1b4a1b460738561a4a164753284514051a6b054b1a0b1b4a1a051b46086a784a77385a1647532a8b176b1a5b14051a641a6b061a4a16454b1a0b1a6b0b4a0b460a16465b261b2a0b14051a6b0b690b310b210a1b8a8b7a0b285b154b1a0b1b781b251b051)) = box21995_11_gram42_run0 := by decide +kernel

private def box21995_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram42_run0.bind (run row21995Orientation.signs 32 0x84ba63b942b681b46584618461b284b154b142b1b481b460b640864084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084bab4814051b46084ba8675753286b176b184b154b140b1b4a1b460738561a4a164753284514051a6b054b1a0b1b4a1a051b46086a784a77385a164))).map Grid.toRows)
private def box21995_11_gram42_run32 : Option (Grid 12) := box21995_11_gram42_run32Rows.map Grid.ofRows
private theorem box21995_11_gram42_run32_eq : (box21995_11_gram42_run0.bind (run row21995Orientation.signs 32 0x84ba63b942b681b46584618461b284b154b142b1b481b460b640864084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084bab4814051b46084ba8675753286b176b184b154b140b1b4a1b460738561a4a164753284514051a6b054b1a0b1b4a1a051b46086a784a77385a164)) = box21995_11_gram42_run32 := by decide +kernel

private def box21995_11_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram42_run32.bind (run row21995Orientation.signs 24 0x84ba63b942b681b46584618461b284b154b142b1b481b460b640864084ba40b1b481b46084ba40b1b481b46084ba40b1))).map Grid.toRows)
private def box21995_11_gram42_run64 : Option (Grid 12) := box21995_11_gram42_run64Rows.map Grid.ofRows
private theorem box21995_11_gram42_run64_eq : (box21995_11_gram42_run32.bind (run row21995Orientation.signs 24 0x84ba63b942b681b46584618461b284b154b142b1b481b460b640864084ba40b1b481b46084ba40b1b481b46084ba40b1)) = box21995_11_gram42_run64 := by decide +kernel

private theorem box21995_11_gram42_run : box21995_11_gram41_left.bind (run row21995Orientation.signs 88 0x84ba63b942b681b46584618461b284b154b142b1b481b460b640864084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084bab4814051b46084ba8675753286b176b184b154b140b1b4a1b460738561a4a164753284514051a6b054b1a0b1b4a1a051b46086a784a77385a1647532a8b176b1a5b14051a641a6b061a4a16454b1a0b1a6b0b4a0b460a16465b261b2a0b14051a6b0b690b310b210a1b8a8b7a0b285b154b1a0b1b781b251b051) = box21995_11_gram42_run64 :=
  run_from_eq row21995Orientation.signs 32 56 0x84ba63b942b681b46584618461b284b154b142b1b481b460b640864084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084bab4814051b46084ba8675753286b176b184b154b140b1b4a1b460738561a4a164753284514051a6b054b1a0b1b4a1a051b46086a784a77385a1647532a8b176b1a5b14051a641a6b061a4a16454b1a0b1a6b0b4a0b460a16465b261b2a0b14051a6b0b690b310b210a1b8a8b7a0b285b154b1a0b1b781b251b051 box21995_11_gram42_run0_eq (run_from_eq row21995Orientation.signs 32 24 0x84ba63b942b681b46584618461b284b154b142b1b481b460b640864084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084bab4814051b46084ba8675753286b176b184b154b140b1b4a1b460738561a4a164753284514051a6b054b1a0b1b4a1a051b46086a784a77385a164 box21995_11_gram42_run32_eq (box21995_11_gram42_run64_eq))

private def box21995_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram42_run64 0 0 0 5 (170624980428228) false).map Grid.toRows)
private def box21995_11_gram42_left : Option (Grid 12) := box21995_11_gram42_leftRows.map Grid.ofRows
private theorem box21995_11_gram42_left_eq : splitChild? row21995Orientation.signs box21995_11_gram42_run64 0 0 0 5 (170624980428228) false = box21995_11_gram42_left := by decide +kernel

private def box21995_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram42_run64 0 0 0 5 (170624980428228) true).map Grid.toRows)
private def box21995_11_gram42_right : Option (Grid 12) := box21995_11_gram42_rightRows.map Grid.ofRows
private theorem box21995_11_gram42_right_eq : splitChild? row21995Orientation.signs box21995_11_gram42_run64 0 0 0 5 (170624980428228) true = box21995_11_gram42_right := by decide +kernel

private def box21995_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram42_left.bind (run row21995Orientation.signs 15 0x60545483436263526052653285b142b1b48143614351b251635021505310))).map Grid.toRows)
private def box21995_11_gram43_run0 : Option (Grid 12) := box21995_11_gram43_run0Rows.map Grid.ofRows
private theorem box21995_11_gram43_run0_eq : (box21995_11_gram42_left.bind (run row21995Orientation.signs 15 0x60545483436263526052653285b142b1b48143614351b251635021505310)) = box21995_11_gram43_run0 := by decide +kernel

private theorem box21995_11_gram43_run : box21995_11_gram42_left.bind (run row21995Orientation.signs 15 0x60545483436263526052653285b142b1b48143614351b251635021505310) = box21995_11_gram43_run0 :=
  box21995_11_gram43_run0_eq

def box21995_11_gram43 : Tree 12 := .close 15 0x60545483436263526052653285b142b1b48143614351b251635021505310
private theorem box21995_11_gram43_checked : box21995_11_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram43_run (by decide +kernel)

private def box21995_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram42_right.bind (run row21995Orientation.signs 16 0x32b9b2649264924343626352653242b1b481b3514351b25194b0946021505310))).map Grid.toRows)
private def box21995_11_gram44_run0 : Option (Grid 12) := box21995_11_gram44_run0Rows.map Grid.ofRows
private theorem box21995_11_gram44_run0_eq : (box21995_11_gram42_right.bind (run row21995Orientation.signs 16 0x32b9b2649264924343626352653242b1b481b3514351b25194b0946021505310)) = box21995_11_gram44_run0 := by decide +kernel

private theorem box21995_11_gram44_run : box21995_11_gram42_right.bind (run row21995Orientation.signs 16 0x32b9b2649264924343626352653242b1b481b3514351b25194b0946021505310) = box21995_11_gram44_run0 :=
  box21995_11_gram44_run0_eq

def box21995_11_gram44 : Tree 12 := .close 16 0x32b9b2649264924343626352653242b1b481b3514351b25194b0946021505310
private theorem box21995_11_gram44_checked : box21995_11_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram44_run (by decide +kernel)

def box21995_11_gram42 : Tree 12 := .split 88 0x84ba63b942b681b46584618461b284b154b142b1b481b460b640864084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084bab4814051b46084ba8675753286b176b184b154b140b1b4a1b460738561a4a164753284514051a6b054b1a0b1b4a1a051b46086a784a77385a1647532a8b176b1a5b14051a641a6b061a4a16454b1a0b1a6b0b4a0b460a16465b261b2a0b14051a6b0b690b310b210a1b8a8b7a0b285b154b1a0b1b781b251b051 0 5 (170624980428228) box21995_11_gram43 box21995_11_gram44
private theorem box21995_11_gram42_checked : box21995_11_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram42_run box21995_11_gram42_left_eq box21995_11_gram42_right_eq box21995_11_gram43_checked box21995_11_gram44_checked

private def box21995_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram41_right.bind (run row21995Orientation.signs 32 0xa164a0b1a051a6b0a587a1647532a8b1a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a051a6b073857532a5b1a0b1a164a051a6b073857532a5b1a0b1a0517385a1647532a5b1a6b0a1b8a8b1a0b17385a16461b27532a6b0b690b210a1b8a8b773858253a0b285b1a0b1b781b251b051))).map Grid.toRows)
private def box21995_11_gram45_run0 : Option (Grid 12) := box21995_11_gram45_run0Rows.map Grid.ofRows
private theorem box21995_11_gram45_run0_eq : (box21995_11_gram41_right.bind (run row21995Orientation.signs 32 0xa164a0b1a051a6b0a587a1647532a8b1a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a051a6b073857532a5b1a0b1a164a051a6b073857532a5b1a0b1a0517385a1647532a5b1a6b0a1b8a8b1a0b17385a16461b27532a6b0b690b210a1b8a8b773858253a0b285b1a0b1b781b251b051)) = box21995_11_gram45_run0 := by decide +kernel

private def box21995_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram45_run0.bind (run row21995Orientation.signs 29 0xa164a0b1a051a6b0a587a1647532a8b1a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a051a6b073857532a5b1a0b1a164))).map Grid.toRows)
private def box21995_11_gram45_run32 : Option (Grid 12) := box21995_11_gram45_run32Rows.map Grid.ofRows
private theorem box21995_11_gram45_run32_eq : (box21995_11_gram45_run0.bind (run row21995Orientation.signs 29 0xa164a0b1a051a6b0a587a1647532a8b1a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a051a6b073857532a5b1a0b1a164)) = box21995_11_gram45_run32 := by decide +kernel

private theorem box21995_11_gram45_run : box21995_11_gram41_right.bind (run row21995Orientation.signs 61 0xa164a0b1a051a6b0a587a1647532a8b1a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a051a6b073857532a5b1a0b1a164a051a6b073857532a5b1a0b1a0517385a1647532a5b1a6b0a1b8a8b1a0b17385a16461b27532a6b0b690b210a1b8a8b773858253a0b285b1a0b1b781b251b051) = box21995_11_gram45_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xa164a0b1a051a6b0a587a1647532a8b1a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a051a6b073857532a5b1a0b1a164a051a6b073857532a5b1a0b1a0517385a1647532a5b1a6b0a1b8a8b1a0b17385a16461b27532a6b0b690b210a1b8a8b773858253a0b285b1a0b1b781b251b051 box21995_11_gram45_run0_eq (box21995_11_gram45_run32_eq)

private def box21995_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram45_run32 0 0 0 5 (170624980428228) false).map Grid.toRows)
private def box21995_11_gram45_left : Option (Grid 12) := box21995_11_gram45_leftRows.map Grid.ofRows
private theorem box21995_11_gram45_left_eq : splitChild? row21995Orientation.signs box21995_11_gram45_run32 0 0 0 5 (170624980428228) false = box21995_11_gram45_left := by decide +kernel

private def box21995_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram45_run32 0 0 0 5 (170624980428228) true).map Grid.toRows)
private def box21995_11_gram45_right : Option (Grid 12) := box21995_11_gram45_rightRows.map Grid.ofRows
private theorem box21995_11_gram45_right_eq : splitChild? row21995Orientation.signs box21995_11_gram45_run32 0 0 0 5 (170624980428228) true = box21995_11_gram45_right := by decide +kernel

private def box21995_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram45_left.bind (run row21995Orientation.signs 32 0xb261b251b6902130321061a490838053a132a6b1a2b1b251a321b69021303210a3b8a1b8a28761a4a16498b3825361b28132a8b182b1b351b251b051b321a6b021505310))).map Grid.toRows)
private def box21995_11_gram46_run0 : Option (Grid 12) := box21995_11_gram46_run0Rows.map Grid.ofRows
private theorem box21995_11_gram46_run0_eq : (box21995_11_gram45_left.bind (run row21995Orientation.signs 32 0xb261b251b6902130321061a490838053a132a6b1a2b1b251a321b69021303210a3b8a1b8a28761a4a16498b3825361b28132a8b182b1b351b251b051b321a6b021505310)) = box21995_11_gram46_run0 := by decide +kernel

private def box21995_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram46_run0.bind (run row21995Orientation.signs 2 0xb261b251))).map Grid.toRows)
private def box21995_11_gram46_run32 : Option (Grid 12) := box21995_11_gram46_run32Rows.map Grid.ofRows
private theorem box21995_11_gram46_run32_eq : (box21995_11_gram46_run0.bind (run row21995Orientation.signs 2 0xb261b251)) = box21995_11_gram46_run32 := by decide +kernel

private theorem box21995_11_gram46_run : box21995_11_gram45_left.bind (run row21995Orientation.signs 34 0xb261b251b6902130321061a490838053a132a6b1a2b1b251a321b69021303210a3b8a1b8a28761a4a16498b3825361b28132a8b182b1b351b251b051b321a6b021505310) = box21995_11_gram46_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xb261b251b6902130321061a490838053a132a6b1a2b1b251a321b69021303210a3b8a1b8a28761a4a16498b3825361b28132a8b182b1b351b251b051b321a6b021505310 box21995_11_gram46_run0_eq (box21995_11_gram46_run32_eq)

def box21995_11_gram46 : Tree 12 := .close 34 0xb261b251b6902130321061a490838053a132a6b1a2b1b251a321b69021303210a3b8a1b8a28761a4a16498b3825361b28132a8b182b1b351b251b051b321a6b021505310
private theorem box21995_11_gram46_checked : box21995_11_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram46_run (by decide +kernel)

private def box21995_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram45_right.bind (run row21995Orientation.signs 32 0x8621864084ba81baa1b882a7a28761a4a26461b2a8b1a6b186b184b182b142b1b4a1b251b690b4602130321084ba81baa1b8867561a4a164908382538153805365b261b2a8b176b185b140b1b4a1b251a6b0b46021303210a1b861a4a16498b3815361b2a0b140b1b4a1b351b251b051b321b46021505310))).map Grid.toRows)
private def box21995_11_gram47_run0 : Option (Grid 12) := box21995_11_gram47_run0Rows.map Grid.ofRows
private theorem box21995_11_gram47_run0_eq : (box21995_11_gram45_right.bind (run row21995Orientation.signs 32 0x8621864084ba81baa1b882a7a28761a4a26461b2a8b1a6b186b184b182b142b1b4a1b251b690b4602130321084ba81baa1b8867561a4a164908382538153805365b261b2a8b176b185b140b1b4a1b251a6b0b46021303210a1b861a4a16498b3815361b2a0b140b1b4a1b351b251b051b321b46021505310)) = box21995_11_gram47_run0 := by decide +kernel

private def box21995_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram47_run0.bind (run row21995Orientation.signs 28 0x8621864084ba81baa1b882a7a28761a4a26461b2a8b1a6b186b184b182b142b1b4a1b251b690b4602130321084ba81baa1b8867561a4a164))).map Grid.toRows)
private def box21995_11_gram47_run32 : Option (Grid 12) := box21995_11_gram47_run32Rows.map Grid.ofRows
private theorem box21995_11_gram47_run32_eq : (box21995_11_gram47_run0.bind (run row21995Orientation.signs 28 0x8621864084ba81baa1b882a7a28761a4a26461b2a8b1a6b186b184b182b142b1b4a1b251b690b4602130321084ba81baa1b8867561a4a164)) = box21995_11_gram47_run32 := by decide +kernel

private theorem box21995_11_gram47_run : box21995_11_gram45_right.bind (run row21995Orientation.signs 60 0x8621864084ba81baa1b882a7a28761a4a26461b2a8b1a6b186b184b182b142b1b4a1b251b690b4602130321084ba81baa1b8867561a4a164908382538153805365b261b2a8b176b185b140b1b4a1b251a6b0b46021303210a1b861a4a16498b3815361b2a0b140b1b4a1b351b251b051b321b46021505310) = box21995_11_gram47_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x8621864084ba81baa1b882a7a28761a4a26461b2a8b1a6b186b184b182b142b1b4a1b251b690b4602130321084ba81baa1b8867561a4a164908382538153805365b261b2a8b176b185b140b1b4a1b251a6b0b46021303210a1b861a4a16498b3815361b2a0b140b1b4a1b351b251b051b321b46021505310 box21995_11_gram47_run0_eq (box21995_11_gram47_run32_eq)

def box21995_11_gram47 : Tree 12 := .close 60 0x8621864084ba81baa1b882a7a28761a4a26461b2a8b1a6b186b184b182b142b1b4a1b251b690b4602130321084ba81baa1b8867561a4a164908382538153805365b261b2a8b176b185b140b1b4a1b251a6b0b46021303210a1b861a4a16498b3815361b2a0b140b1b4a1b351b251b051b321b46021505310
private theorem box21995_11_gram47_checked : box21995_11_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram47_run (by decide +kernel)

def box21995_11_gram45 : Tree 12 := .split 61 0xa164a0b1a051a6b0a587a1647532a8b1a0b1a051a6b0a5877385a1647532a8b1a0b1a051a6b07385a1647532a051a6b073857532a5b1a0b1a164a051a6b073857532a5b1a0b1a0517385a1647532a5b1a6b0a1b8a8b1a0b17385a16461b27532a6b0b690b210a1b8a8b773858253a0b285b1a0b1b781b251b051 0 5 (170624980428228) box21995_11_gram46 box21995_11_gram47
private theorem box21995_11_gram45_checked : box21995_11_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram45_run box21995_11_gram45_left_eq box21995_11_gram45_right_eq box21995_11_gram46_checked box21995_11_gram47_checked

def box21995_11_gram41 : Tree 12 := .split 22 0x21303210a1b8a8b7b7812130712032107053713221303210b46021303210b690213032107385b05121505310 1 11 (75871531539905) box21995_11_gram42 box21995_11_gram45
private theorem box21995_11_gram41_checked : box21995_11_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram41_run box21995_11_gram41_left_eq box21995_11_gram41_right_eq box21995_11_gram42_checked box21995_11_gram45_checked

private def box21995_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram40_right.bind (run row21995Orientation.signs 7 0x7132712032107053738521505310))).map Grid.toRows)
private def box21995_11_gram48_run0 : Option (Grid 12) := box21995_11_gram48_run0Rows.map Grid.ofRows
private theorem box21995_11_gram48_run0_eq : (box21995_11_gram40_right.bind (run row21995Orientation.signs 7 0x7132712032107053738521505310)) = box21995_11_gram48_run0 := by decide +kernel

private theorem box21995_11_gram48_run : box21995_11_gram40_right.bind (run row21995Orientation.signs 7 0x7132712032107053738521505310) = box21995_11_gram48_run0 :=
  box21995_11_gram48_run0_eq

private def box21995_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram48_run0 0 0 1 11 (75871531539905) false).map Grid.toRows)
private def box21995_11_gram48_left : Option (Grid 12) := box21995_11_gram48_leftRows.map Grid.ofRows
private theorem box21995_11_gram48_left_eq : splitChild? row21995Orientation.signs box21995_11_gram48_run0 0 0 1 11 (75871531539905) false = box21995_11_gram48_left := by decide +kernel

private def box21995_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram48_run0 0 0 1 11 (75871531539905) true).map Grid.toRows)
private def box21995_11_gram48_right : Option (Grid 12) := box21995_11_gram48_rightRows.map Grid.ofRows
private theorem box21995_11_gram48_right_eq : splitChild? row21995Orientation.signs box21995_11_gram48_run0 0 0 1 11 (75871531539905) true = box21995_11_gram48_right := by decide +kernel

private def box21995_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram48_left.bind (run row21995Orientation.signs 32 0x84ba61a440b1b481a6b0b46084ba86a776b184b140b1b4a0b460a64061a4a0b140b18451a6b0b4a0b46084baa1b8a8b154b1a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1a6b0b4a0a164a0b1a6b0b460a164a0b1a6b061b0b690a1b59083a532a2b1a0b1a1b8a18798b3b310a8b78053a3b2a0b2b781b351b251b051b310))).map Grid.toRows)
private def box21995_11_gram49_run0 : Option (Grid 12) := box21995_11_gram49_run0Rows.map Grid.ofRows
private theorem box21995_11_gram49_run0_eq : (box21995_11_gram48_left.bind (run row21995Orientation.signs 32 0x84ba61a440b1b481a6b0b46084ba86a776b184b140b1b4a0b460a64061a4a0b140b18451a6b0b4a0b46084baa1b8a8b154b1a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1a6b0b4a0a164a0b1a6b0b460a164a0b1a6b061b0b690a1b59083a532a2b1a0b1a1b8a18798b3b310a8b78053a3b2a0b2b781b351b251b051b310)) = box21995_11_gram49_run0 := by decide +kernel

private def box21995_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram49_run0.bind (run row21995Orientation.signs 32 0x84ba61a440b1b481a6b0b46084ba86a776b184b140b1b4a0b460a64061a4a0b140b18451a6b0b4a0b46084baa1b8a8b154b1a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460))).map Grid.toRows)
private def box21995_11_gram49_run32 : Option (Grid 12) := box21995_11_gram49_run32Rows.map Grid.ofRows
private theorem box21995_11_gram49_run32_eq : (box21995_11_gram49_run0.bind (run row21995Orientation.signs 32 0x84ba61a440b1b481a6b0b46084ba86a776b184b140b1b4a0b460a64061a4a0b140b18451a6b0b4a0b46084baa1b8a8b154b1a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460)) = box21995_11_gram49_run32 := by decide +kernel

private def box21995_11_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram49_run32.bind (run row21995Orientation.signs 6 0x84ba61a440b1b481a6b0b460))).map Grid.toRows)
private def box21995_11_gram49_run64 : Option (Grid 12) := box21995_11_gram49_run64Rows.map Grid.ofRows
private theorem box21995_11_gram49_run64_eq : (box21995_11_gram49_run32.bind (run row21995Orientation.signs 6 0x84ba61a440b1b481a6b0b460)) = box21995_11_gram49_run64 := by decide +kernel

private theorem box21995_11_gram49_run : box21995_11_gram48_left.bind (run row21995Orientation.signs 70 0x84ba61a440b1b481a6b0b46084ba86a776b184b140b1b4a0b460a64061a4a0b140b18451a6b0b4a0b46084baa1b8a8b154b1a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1a6b0b4a0a164a0b1a6b0b460a164a0b1a6b061b0b690a1b59083a532a2b1a0b1a1b8a18798b3b310a8b78053a3b2a0b2b781b351b251b051b310) = box21995_11_gram49_run64 :=
  run_from_eq row21995Orientation.signs 32 38 0x84ba61a440b1b481a6b0b46084ba86a776b184b140b1b4a0b460a64061a4a0b140b18451a6b0b4a0b46084baa1b8a8b154b1a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1a6b0b4a0a164a0b1a6b0b460a164a0b1a6b061b0b690a1b59083a532a2b1a0b1a1b8a18798b3b310a8b78053a3b2a0b2b781b351b251b051b310 box21995_11_gram49_run0_eq (run_from_eq row21995Orientation.signs 32 6 0x84ba61a440b1b481a6b0b46084ba86a776b184b140b1b4a0b460a64061a4a0b140b18451a6b0b4a0b46084baa1b8a8b154b1a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460 box21995_11_gram49_run32_eq (box21995_11_gram49_run64_eq))

private def box21995_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram49_run64 0 0 0 5 (181366732883508) false).map Grid.toRows)
private def box21995_11_gram49_left : Option (Grid 12) := box21995_11_gram49_leftRows.map Grid.ofRows
private theorem box21995_11_gram49_left_eq : splitChild? row21995Orientation.signs box21995_11_gram49_run64 0 0 0 5 (181366732883508) false = box21995_11_gram49_left := by decide +kernel

private def box21995_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram49_run64 0 0 0 5 (181366732883508) true).map Grid.toRows)
private def box21995_11_gram49_right : Option (Grid 12) := box21995_11_gram49_rightRows.map Grid.ofRows
private theorem box21995_11_gram49_right_eq : splitChild? row21995Orientation.signs box21995_11_gram49_run64 0 0 0 5 (181366732883508) true = box21995_11_gram49_right := by decide +kernel

private def box21995_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram49_left.bind (run row21995Orientation.signs 27 0x804343626352653242b1b48143516341321084ba63b943b842b680b4658486b184b154b142b1b481b351b251b4602150b64086405310))).map Grid.toRows)
private def box21995_11_gram50_run0 : Option (Grid 12) := box21995_11_gram50_run0Rows.map Grid.ofRows
private theorem box21995_11_gram50_run0_eq : (box21995_11_gram49_left.bind (run row21995Orientation.signs 27 0x804343626352653242b1b48143516341321084ba63b943b842b680b4658486b184b154b142b1b481b351b251b4602150b64086405310)) = box21995_11_gram50_run0 := by decide +kernel

private theorem box21995_11_gram50_run : box21995_11_gram49_left.bind (run row21995Orientation.signs 27 0x804343626352653242b1b48143516341321084ba63b943b842b680b4658486b184b154b142b1b481b351b251b4602150b64086405310) = box21995_11_gram50_run0 :=
  box21995_11_gram50_run0_eq

def box21995_11_gram50 : Tree 12 := .close 27 0x804343626352653242b1b48143516341321084ba63b943b842b680b4658486b184b154b142b1b481b351b251b4602150b64086405310
private theorem box21995_11_gram50_checked : box21995_11_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram50_run (by decide +kernel)

private def box21995_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram49_right.bind (run row21995Orientation.signs 25 0x80434362435163414231803161b0321084ba81ba63b943b842b6a1b484b154b142b1b481b351b251b051b4602150b6405310))).map Grid.toRows)
private def box21995_11_gram51_run0 : Option (Grid 12) := box21995_11_gram51_run0Rows.map Grid.ofRows
private theorem box21995_11_gram51_run0_eq : (box21995_11_gram49_right.bind (run row21995Orientation.signs 25 0x80434362435163414231803161b0321084ba81ba63b943b842b6a1b484b154b142b1b481b351b251b051b4602150b6405310)) = box21995_11_gram51_run0 := by decide +kernel

private theorem box21995_11_gram51_run : box21995_11_gram49_right.bind (run row21995Orientation.signs 25 0x80434362435163414231803161b0321084ba81ba63b943b842b6a1b484b154b142b1b481b351b251b051b4602150b6405310) = box21995_11_gram51_run0 :=
  box21995_11_gram51_run0_eq

def box21995_11_gram51 : Tree 12 := .close 25 0x80434362435163414231803161b0321084ba81ba63b943b842b6a1b484b154b142b1b481b351b251b051b4602150b6405310
private theorem box21995_11_gram51_checked : box21995_11_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram51_run (by decide +kernel)

def box21995_11_gram49 : Tree 12 := .split 70 0x84ba61a440b1b481a6b0b46084ba86a776b184b140b1b4a0b460a64061a4a0b140b18451a6b0b4a0b46084baa1b8a8b154b1a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a164a0b140b1a6b0b4a0a164a0b1a6b0b460a164a0b1a6b061b0b690a1b59083a532a2b1a0b1a1b8a18798b3b310a8b78053a3b2a0b2b781b351b251b051b310 0 5 (181366732883508) box21995_11_gram50 box21995_11_gram51
private theorem box21995_11_gram49_checked : box21995_11_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram49_run box21995_11_gram49_left_eq box21995_11_gram49_right_eq box21995_11_gram50_checked box21995_11_gram51_checked

private def box21995_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram48_right.bind (run row21995Orientation.signs 2 0x825385b1))).map Grid.toRows)
private def box21995_11_gram52_run0 : Option (Grid 12) := box21995_11_gram52_run0Rows.map Grid.ofRows
private theorem box21995_11_gram52_run0_eq : (box21995_11_gram48_right.bind (run row21995Orientation.signs 2 0x825385b1)) = box21995_11_gram52_run0 := by decide +kernel

private theorem box21995_11_gram52_run : box21995_11_gram48_right.bind (run row21995Orientation.signs 2 0x825385b1) = box21995_11_gram52_run0 :=
  box21995_11_gram52_run0_eq

private def box21995_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram52_run0 0 0 0 5 (181366732883508) false).map Grid.toRows)
private def box21995_11_gram52_left : Option (Grid 12) := box21995_11_gram52_leftRows.map Grid.ofRows
private theorem box21995_11_gram52_left_eq : splitChild? row21995Orientation.signs box21995_11_gram52_run0 0 0 0 5 (181366732883508) false = box21995_11_gram52_left := by decide +kernel

private def box21995_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram52_run0 0 0 0 5 (181366732883508) true).map Grid.toRows)
private def box21995_11_gram52_right : Option (Grid 12) := box21995_11_gram52_rightRows.map Grid.ofRows
private theorem box21995_11_gram52_right_eq : splitChild? row21995Orientation.signs box21995_11_gram52_run0 0 0 0 5 (181366732883508) true = box21995_11_gram52_right := by decide +kernel

private def box21995_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram52_left.bind (run row21995Orientation.signs 32 0xb621b69061a4a6b160b1a1b861a4a1648153a8b1a6b185b161b0b69061a4a1649083815385b1a6b061b0b690a1b8a8b798b3908381538053b73285b1a0b1b781b3103210a1b8a187738598b38153a8b2a0b27532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram53_run0 : Option (Grid 12) := box21995_11_gram53_run0Rows.map Grid.ofRows
private theorem box21995_11_gram53_run0_eq : (box21995_11_gram52_left.bind (run row21995Orientation.signs 32 0xb621b69061a4a6b160b1a1b861a4a1648153a8b1a6b185b161b0b69061a4a1649083815385b1a6b061b0b690a1b8a8b798b3908381538053b73285b1a0b1b781b3103210a1b8a187738598b38153a8b2a0b27532713282b1b351b251b051325021505310)) = box21995_11_gram53_run0 := by decide +kernel

private def box21995_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram53_run0.bind (run row21995Orientation.signs 18 0xb621b69061a4a6b160b1a1b861a4a1648153a8b1a6b185b161b0b69061a4a16490838153))).map Grid.toRows)
private def box21995_11_gram53_run32 : Option (Grid 12) := box21995_11_gram53_run32Rows.map Grid.ofRows
private theorem box21995_11_gram53_run32_eq : (box21995_11_gram53_run0.bind (run row21995Orientation.signs 18 0xb621b69061a4a6b160b1a1b861a4a1648153a8b1a6b185b161b0b69061a4a16490838153)) = box21995_11_gram53_run32 := by decide +kernel

private theorem box21995_11_gram53_run : box21995_11_gram52_left.bind (run row21995Orientation.signs 50 0xb621b69061a4a6b160b1a1b861a4a1648153a8b1a6b185b161b0b69061a4a1649083815385b1a6b061b0b690a1b8a8b798b3908381538053b73285b1a0b1b781b3103210a1b8a187738598b38153a8b2a0b27532713282b1b351b251b051325021505310) = box21995_11_gram53_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb621b69061a4a6b160b1a1b861a4a1648153a8b1a6b185b161b0b69061a4a1649083815385b1a6b061b0b690a1b8a8b798b3908381538053b73285b1a0b1b781b3103210a1b8a187738598b38153a8b2a0b27532713282b1b351b251b051325021505310 box21995_11_gram53_run0_eq (box21995_11_gram53_run32_eq)

def box21995_11_gram53 : Tree 12 := .close 50 0xb621b69061a4a6b160b1a1b861a4a1648153a8b1a6b185b161b0b69061a4a1649083815385b1a6b061b0b690a1b8a8b798b3908381538053b73285b1a0b1b781b3103210a1b8a187738598b38153a8b2a0b27532713282b1b351b251b051325021505310
private theorem box21995_11_gram53_checked : box21995_11_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram53_run (by decide +kernel)

private def box21995_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram52_right.bind (run row21995Orientation.signs 32 0xb1a4a18484b1b481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1b460a1b8a8b761a4a16440b1b781a6b061b0b4a0b690b490946090837132a0b171203210a1b8a187738598b38053a8b2a0b27132b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram54_run0 : Option (Grid 12) := box21995_11_gram54_run0Rows.map Grid.ofRows
private theorem box21995_11_gram54_run0_eq : (box21995_11_gram52_right.bind (run row21995Orientation.signs 32 0xb1a4a18484b1b481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1b460a1b8a8b761a4a16440b1b781a6b061b0b4a0b690b490946090837132a0b171203210a1b8a187738598b38053a8b2a0b27132b351b251b051325021505310)) = box21995_11_gram54_run0 := by decide +kernel

private def box21995_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram54_run0.bind (run row21995Orientation.signs 14 0xb1a4a18484b1b481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1))).map Grid.toRows)
private def box21995_11_gram54_run32 : Option (Grid 12) := box21995_11_gram54_run32Rows.map Grid.ofRows
private theorem box21995_11_gram54_run32_eq : (box21995_11_gram54_run0.bind (run row21995Orientation.signs 14 0xb1a4a18484b1b481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1)) = box21995_11_gram54_run32 := by decide +kernel

private theorem box21995_11_gram54_run : box21995_11_gram52_right.bind (run row21995Orientation.signs 46 0xb1a4a18484b1b481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1b460a1b8a8b761a4a16440b1b781a6b061b0b4a0b690b490946090837132a0b171203210a1b8a187738598b38053a8b2a0b27132b351b251b051325021505310) = box21995_11_gram54_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xb1a4a18484b1b481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1b460a1b8a8b761a4a16440b1b781a6b061b0b4a0b690b490946090837132a0b171203210a1b8a187738598b38053a8b2a0b27132b351b251b051325021505310 box21995_11_gram54_run0_eq (box21995_11_gram54_run32_eq)

def box21995_11_gram54 : Tree 12 := .close 46 0xb1a4a18484b1b481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1b460a1b8a8b761a4a16440b1b781a6b061b0b4a0b690b490946090837132a0b171203210a1b8a187738598b38053a8b2a0b27132b351b251b051325021505310
private theorem box21995_11_gram54_checked : box21995_11_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram54_run (by decide +kernel)

def box21995_11_gram52 : Tree 12 := .split 2 0x825385b1 0 5 (181366732883508) box21995_11_gram53 box21995_11_gram54
private theorem box21995_11_gram52_checked : box21995_11_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram52_run box21995_11_gram52_left_eq box21995_11_gram52_right_eq box21995_11_gram53_checked box21995_11_gram54_checked

def box21995_11_gram48 : Tree 12 := .split 7 0x7132712032107053738521505310 1 11 (75871531539905) box21995_11_gram49 box21995_11_gram52
private theorem box21995_11_gram48_checked : box21995_11_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram48_run box21995_11_gram48_left_eq box21995_11_gram48_right_eq box21995_11_gram49_checked box21995_11_gram52_checked

def box21995_11_gram40 : Tree 12 := .split 3 0xb720b251b051 0 5 (175995856655868) box21995_11_gram41 box21995_11_gram48
theorem box21995_11_gram40_checked : box21995_11_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram40_run box21995_11_gram40_left_eq box21995_11_gram40_right_eq box21995_11_gram41_checked box21995_11_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
