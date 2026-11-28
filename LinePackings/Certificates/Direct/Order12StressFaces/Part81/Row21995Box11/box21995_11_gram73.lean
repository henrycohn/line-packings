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
private theorem box21995_11_gram73_run : box21995_11_gram72_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram72_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram72_left

private def box21995_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram72_left 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box21995_11_gram73_left : Option (Grid 12) := box21995_11_gram73_leftRows.map Grid.ofRows
private theorem box21995_11_gram73_left_eq : splitChild? row21995Orientation.signs box21995_11_gram72_left 0 0 0 5 (197479361566427) false = box21995_11_gram73_left := by decide +kernel

private def box21995_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram72_left 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box21995_11_gram73_right : Option (Grid 12) := box21995_11_gram73_rightRows.map Grid.ofRows
private theorem box21995_11_gram73_right_eq : splitChild? row21995Orientation.signs box21995_11_gram72_left 0 0 0 5 (197479361566427) true = box21995_11_gram73_right := by decide +kernel

private def box21995_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram73_left.bind (run row21995Orientation.signs 4 0x3210805321505310))).map Grid.toRows)
private def box21995_11_gram74_run0 : Option (Grid 12) := box21995_11_gram74_run0Rows.map Grid.ofRows
private theorem box21995_11_gram74_run0_eq : (box21995_11_gram73_left.bind (run row21995Orientation.signs 4 0x3210805321505310)) = box21995_11_gram74_run0 := by decide +kernel

private theorem box21995_11_gram74_run : box21995_11_gram73_left.bind (run row21995Orientation.signs 4 0x3210805321505310) = box21995_11_gram74_run0 :=
  box21995_11_gram74_run0_eq

private def box21995_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram74_run0 0 0 1 11 (75871531539905) false).map Grid.toRows)
private def box21995_11_gram74_left : Option (Grid 12) := box21995_11_gram74_leftRows.map Grid.ofRows
private theorem box21995_11_gram74_left_eq : splitChild? row21995Orientation.signs box21995_11_gram74_run0 0 0 1 11 (75871531539905) false = box21995_11_gram74_left := by decide +kernel

private def box21995_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram74_run0 0 0 1 11 (75871531539905) true).map Grid.toRows)
private def box21995_11_gram74_right : Option (Grid 12) := box21995_11_gram74_rightRows.map Grid.ofRows
private theorem box21995_11_gram74_right_eq : splitChild? row21995Orientation.signs box21995_11_gram74_run0 0 0 1 11 (75871531539905) true = box21995_11_gram74_right := by decide +kernel

private def box21995_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram74_left.bind (run row21995Orientation.signs 32 0xb094b0649083b481b690b4909460984084ba908340b1b48194b0b460984084baa85484b154b140b1b481946084baa854a532a5b184b154b194b0b4a0b46084ba845340b184514351b4a0b460849354b1a2b140b1435143b0b4a0b460946054b140b1b4a0b460a0b1b690a1b8a1b59083a532a13298b3a2b3a3b2b310a3b8a8b2a0b280b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram75_run0 : Option (Grid 12) := box21995_11_gram75_run0Rows.map Grid.ofRows
private theorem box21995_11_gram75_run0_eq : (box21995_11_gram74_left.bind (run row21995Orientation.signs 32 0xb094b0649083b481b690b4909460984084ba908340b1b48194b0b460984084baa85484b154b140b1b481946084baa854a532a5b184b154b194b0b4a0b46084ba845340b184514351b4a0b460849354b1a2b140b1435143b0b4a0b460946054b140b1b4a0b460a0b1b690a1b8a1b59083a532a13298b3a2b3a3b2b310a3b8a8b2a0b280b1b351b251b051)) = box21995_11_gram75_run0 := by decide +kernel

private def box21995_11_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram75_run0.bind (run row21995Orientation.signs 32 0xb094b0649083b481b690b4909460984084ba908340b1b48194b0b460984084baa85484b154b140b1b481946084baa854a532a5b184b154b194b0b4a0b46084ba845340b184514351b4a0))).map Grid.toRows)
private def box21995_11_gram75_run32 : Option (Grid 12) := box21995_11_gram75_run32Rows.map Grid.ofRows
private theorem box21995_11_gram75_run32_eq : (box21995_11_gram75_run0.bind (run row21995Orientation.signs 32 0xb094b0649083b481b690b4909460984084ba908340b1b48194b0b460984084baa85484b154b140b1b481946084baa854a532a5b184b154b194b0b4a0b46084ba845340b184514351b4a0)) = box21995_11_gram75_run32 := by decide +kernel

private def box21995_11_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram75_run32.bind (run row21995Orientation.signs 5 0xb094b0649083b481b690))).map Grid.toRows)
private def box21995_11_gram75_run64 : Option (Grid 12) := box21995_11_gram75_run64Rows.map Grid.ofRows
private theorem box21995_11_gram75_run64_eq : (box21995_11_gram75_run32.bind (run row21995Orientation.signs 5 0xb094b0649083b481b690)) = box21995_11_gram75_run64 := by decide +kernel

private theorem box21995_11_gram75_run : box21995_11_gram74_left.bind (run row21995Orientation.signs 69 0xb094b0649083b481b690b4909460984084ba908340b1b48194b0b460984084baa85484b154b140b1b481946084baa854a532a5b184b154b194b0b4a0b46084ba845340b184514351b4a0b460849354b1a2b140b1435143b0b4a0b460946054b140b1b4a0b460a0b1b690a1b8a1b59083a532a13298b3a2b3a3b2b310a3b8a8b2a0b280b1b351b251b051) = box21995_11_gram75_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xb094b0649083b481b690b4909460984084ba908340b1b48194b0b460984084baa85484b154b140b1b481946084baa854a532a5b184b154b194b0b4a0b46084ba845340b184514351b4a0b460849354b1a2b140b1435143b0b4a0b460946054b140b1b4a0b460a0b1b690a1b8a1b59083a532a13298b3a2b3a3b2b310a3b8a8b2a0b280b1b351b251b051 box21995_11_gram75_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xb094b0649083b481b690b4909460984084ba908340b1b48194b0b460984084baa85484b154b140b1b481946084baa854a532a5b184b154b194b0b4a0b46084ba845340b184514351b4a0 box21995_11_gram75_run32_eq (box21995_11_gram75_run64_eq))

def box21995_11_gram75 : Tree 12 := .close 69 0xb094b0649083b481b690b4909460984084ba908340b1b48194b0b460984084baa85484b154b140b1b481946084baa854a532a5b184b154b194b0b4a0b46084ba845340b184514351b4a0b460849354b1a2b140b1435143b0b4a0b460946054b140b1b4a0b460a0b1b690a1b8a1b59083a532a13298b3a2b3a3b2b310a3b8a8b2a0b280b1b351b251b051
private theorem box21995_11_gram75_checked : box21995_11_gram75.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram74_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram75_run (by decide +kernel)

private def box21995_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram74_right.bind (run row21995Orientation.signs 8 0xa3b898b3b310a8b2a3b2b351b251b051))).map Grid.toRows)
private def box21995_11_gram76_run0 : Option (Grid 12) := box21995_11_gram76_run0Rows.map Grid.ofRows
private theorem box21995_11_gram76_run0_eq : (box21995_11_gram74_right.bind (run row21995Orientation.signs 8 0xa3b898b3b310a8b2a3b2b351b251b051)) = box21995_11_gram76_run0 := by decide +kernel

private theorem box21995_11_gram76_run : box21995_11_gram74_right.bind (run row21995Orientation.signs 8 0xa3b898b3b310a8b2a3b2b351b251b051) = box21995_11_gram76_run0 :=
  box21995_11_gram76_run0_eq

private def box21995_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram76_run0 0 0 0 5 (192108485338787) false).map Grid.toRows)
private def box21995_11_gram76_left : Option (Grid 12) := box21995_11_gram76_leftRows.map Grid.ofRows
private theorem box21995_11_gram76_left_eq : splitChild? row21995Orientation.signs box21995_11_gram76_run0 0 0 0 5 (192108485338787) false = box21995_11_gram76_left := by decide +kernel

private def box21995_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram76_run0 0 0 0 5 (192108485338787) true).map Grid.toRows)
private def box21995_11_gram76_right : Option (Grid 12) := box21995_11_gram76_rightRows.map Grid.ofRows
private theorem box21995_11_gram76_right_eq : splitChild? row21995Orientation.signs box21995_11_gram76_run0 0 0 0 5 (192108485338787) true = box21995_11_gram76_right := by decide +kernel

private def box21995_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram76_left.bind (run row21995Orientation.signs 32 0x406242b160b140b1b481b261b621b460b64084ba81ba61a4a164a8b1a6b140b1b4a161b0b690b460a1b861a4a1649083a832a2b140b1a6b061b0b4a0b690b460a1b898b390838253a832a2b1a0b1b3103210a1b898b382538053a8b2a3b2a0b2a132a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram77_run0 : Option (Grid 12) := box21995_11_gram77_run0Rows.map Grid.ofRows
private theorem box21995_11_gram77_run0_eq : (box21995_11_gram76_left.bind (run row21995Orientation.signs 32 0x406242b160b140b1b481b261b621b460b64084ba81ba61a4a164a8b1a6b140b1b4a161b0b690b460a1b861a4a1649083a832a2b140b1a6b061b0b4a0b690b460a1b898b390838253a832a2b1a0b1b3103210a1b898b382538053a8b2a3b2a0b2a132a2b1b351b251b051325021505310)) = box21995_11_gram77_run0 := by decide +kernel

private def box21995_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram77_run0.bind (run row21995Orientation.signs 24 0x406242b160b140b1b481b261b621b460b64084ba81ba61a4a164a8b1a6b140b1b4a161b0b690b460a1b861a4a1649083))).map Grid.toRows)
private def box21995_11_gram77_run32 : Option (Grid 12) := box21995_11_gram77_run32Rows.map Grid.ofRows
private theorem box21995_11_gram77_run32_eq : (box21995_11_gram77_run0.bind (run row21995Orientation.signs 24 0x406242b160b140b1b481b261b621b460b64084ba81ba61a4a164a8b1a6b140b1b4a161b0b690b460a1b861a4a1649083)) = box21995_11_gram77_run32 := by decide +kernel

private theorem box21995_11_gram77_run : box21995_11_gram76_left.bind (run row21995Orientation.signs 56 0x406242b160b140b1b481b261b621b460b64084ba81ba61a4a164a8b1a6b140b1b4a161b0b690b460a1b861a4a1649083a832a2b140b1a6b061b0b4a0b690b460a1b898b390838253a832a2b1a0b1b3103210a1b898b382538053a8b2a3b2a0b2a132a2b1b351b251b051325021505310) = box21995_11_gram77_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x406242b160b140b1b481b261b621b460b64084ba81ba61a4a164a8b1a6b140b1b4a161b0b690b460a1b861a4a1649083a832a2b140b1a6b061b0b4a0b690b460a1b898b390838253a832a2b1a0b1b3103210a1b898b382538053a8b2a3b2a0b2a132a2b1b351b251b051325021505310 box21995_11_gram77_run0_eq (box21995_11_gram77_run32_eq)

def box21995_11_gram77 : Tree 12 := .close 56 0x406242b160b140b1b481b261b621b460b64084ba81ba61a4a164a8b1a6b140b1b4a161b0b690b460a1b861a4a1649083a832a2b140b1a6b061b0b4a0b690b460a1b898b390838253a832a2b1a0b1b3103210a1b898b382538053a8b2a3b2a0b2a132a2b1b351b251b051325021505310
private theorem box21995_11_gram77_checked : box21995_11_gram77.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram77_run (by decide +kernel)

private def box21995_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram76_right.bind (run row21995Orientation.signs 32 0x219691a461a4a16492a39283825398b1a6b1a321946081baa3b8a1b861a4a1649083a8b140b1a6b091b061b0b4a0b690b4909460a16498b3a0b39083a6b061b0b690b3103210a3b8a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram78_run0 : Option (Grid 12) := box21995_11_gram78_run0Rows.map Grid.ofRows
private theorem box21995_11_gram78_run0_eq : (box21995_11_gram76_right.bind (run row21995Orientation.signs 32 0x219691a461a4a16492a39283825398b1a6b1a321946081baa3b8a1b861a4a1649083a8b140b1a6b091b061b0b4a0b690b4909460a16498b3a0b39083a6b061b0b690b3103210a3b8a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310)) = box21995_11_gram78_run0 := by decide +kernel

private def box21995_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram78_run0.bind (run row21995Orientation.signs 18 0x219691a461a4a16492a39283825398b1a6b1a321946081baa3b8a1b861a4a1649083a8b1))).map Grid.toRows)
private def box21995_11_gram78_run32 : Option (Grid 12) := box21995_11_gram78_run32Rows.map Grid.ofRows
private theorem box21995_11_gram78_run32_eq : (box21995_11_gram78_run0.bind (run row21995Orientation.signs 18 0x219691a461a4a16492a39283825398b1a6b1a321946081baa3b8a1b861a4a1649083a8b1)) = box21995_11_gram78_run32 := by decide +kernel

private theorem box21995_11_gram78_run : box21995_11_gram76_right.bind (run row21995Orientation.signs 50 0x219691a461a4a16492a39283825398b1a6b1a321946081baa3b8a1b861a4a1649083a8b140b1a6b091b061b0b4a0b690b4909460a16498b3a0b39083a6b061b0b690b3103210a3b8a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310) = box21995_11_gram78_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x219691a461a4a16492a39283825398b1a6b1a321946081baa3b8a1b861a4a1649083a8b140b1a6b091b061b0b4a0b690b4909460a16498b3a0b39083a6b061b0b690b3103210a3b8a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310 box21995_11_gram78_run0_eq (box21995_11_gram78_run32_eq)

def box21995_11_gram78 : Tree 12 := .close 50 0x219691a461a4a16492a39283825398b1a6b1a321946081baa3b8a1b861a4a1649083a8b140b1a6b091b061b0b4a0b690b4909460a16498b3a0b39083a6b061b0b690b3103210a3b8a1b898b3a0b390838053a8b2a0b2a132a2b1b351b251b05121505310
private theorem box21995_11_gram78_checked : box21995_11_gram78.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram78_run (by decide +kernel)

def box21995_11_gram76 : Tree 12 := .split 8 0xa3b898b3b310a8b2a3b2b351b251b051 0 5 (192108485338787) box21995_11_gram77 box21995_11_gram78
private theorem box21995_11_gram76_checked : box21995_11_gram76.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram74_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram76_run box21995_11_gram76_left_eq box21995_11_gram76_right_eq box21995_11_gram77_checked box21995_11_gram78_checked

def box21995_11_gram74 : Tree 12 := .split 4 0x3210805321505310 1 11 (75871531539905) box21995_11_gram75 box21995_11_gram76
private theorem box21995_11_gram74_checked : box21995_11_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram73_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram74_run box21995_11_gram74_left_eq box21995_11_gram74_right_eq box21995_11_gram75_checked box21995_11_gram76_checked

private def box21995_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram73_right.bind (run row21995Orientation.signs 13 0x3210a3b82153321021538053a8b2a3b2b351b251325021505310))).map Grid.toRows)
private def box21995_11_gram79_run0 : Option (Grid 12) := box21995_11_gram79_run0Rows.map Grid.ofRows
private theorem box21995_11_gram79_run0_eq : (box21995_11_gram73_right.bind (run row21995Orientation.signs 13 0x3210a3b82153321021538053a8b2a3b2b351b251325021505310)) = box21995_11_gram79_run0 := by decide +kernel

private theorem box21995_11_gram79_run : box21995_11_gram73_right.bind (run row21995Orientation.signs 13 0x3210a3b82153321021538053a8b2a3b2b351b251325021505310) = box21995_11_gram79_run0 :=
  box21995_11_gram79_run0_eq

private def box21995_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram79_run0 0 0 1 11 (75871531539905) false).map Grid.toRows)
private def box21995_11_gram79_left : Option (Grid 12) := box21995_11_gram79_leftRows.map Grid.ofRows
private theorem box21995_11_gram79_left_eq : splitChild? row21995Orientation.signs box21995_11_gram79_run0 0 0 1 11 (75871531539905) false = box21995_11_gram79_left := by decide +kernel

private def box21995_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram79_run0 0 0 1 11 (75871531539905) true).map Grid.toRows)
private def box21995_11_gram79_right : Option (Grid 12) := box21995_11_gram79_rightRows.map Grid.ofRows
private theorem box21995_11_gram79_right_eq : splitChild? row21995Orientation.signs box21995_11_gram79_run0 0 0 1 11 (75871531539905) true = box21995_11_gram79_right := by decide +kernel

private def box21995_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram79_left.bind (run row21995Orientation.signs 32 0x41baa1b881b4a1949184a16484b1b48194a0a690b490946084baa094a8b184b1a0b140b184918451b4a0b4609460a164849354b140b161b0b4a0b690a690b49094609083a0b1439191b0a1b598b39083a532a2b19460b310a1b898b3a8b2a3b2a0b2a132a2b180b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram80_run0 : Option (Grid 12) := box21995_11_gram80_run0Rows.map Grid.ofRows
private theorem box21995_11_gram80_run0_eq : (box21995_11_gram79_left.bind (run row21995Orientation.signs 32 0x41baa1b881b4a1949184a16484b1b48194a0a690b490946084baa094a8b184b1a0b140b184918451b4a0b4609460a164849354b140b161b0b4a0b690a690b49094609083a0b1439191b0a1b598b39083a532a2b19460b310a1b898b3a8b2a3b2a0b2a132a2b180b1b351b251b051)) = box21995_11_gram80_run0 := by decide +kernel

private def box21995_11_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram80_run0.bind (run row21995Orientation.signs 23 0x41baa1b881b4a1949184a16484b1b48194a0a690b490946084baa094a8b184b1a0b140b184918451b4a0b4609460))).map Grid.toRows)
private def box21995_11_gram80_run32 : Option (Grid 12) := box21995_11_gram80_run32Rows.map Grid.ofRows
private theorem box21995_11_gram80_run32_eq : (box21995_11_gram80_run0.bind (run row21995Orientation.signs 23 0x41baa1b881b4a1949184a16484b1b48194a0a690b490946084baa094a8b184b1a0b140b184918451b4a0b4609460)) = box21995_11_gram80_run32 := by decide +kernel

private theorem box21995_11_gram80_run : box21995_11_gram79_left.bind (run row21995Orientation.signs 55 0x41baa1b881b4a1949184a16484b1b48194a0a690b490946084baa094a8b184b1a0b140b184918451b4a0b4609460a164849354b140b161b0b4a0b690a690b49094609083a0b1439191b0a1b598b39083a532a2b19460b310a1b898b3a8b2a3b2a0b2a132a2b180b1b351b251b051) = box21995_11_gram80_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x41baa1b881b4a1949184a16484b1b48194a0a690b490946084baa094a8b184b1a0b140b184918451b4a0b4609460a164849354b140b161b0b4a0b690a690b49094609083a0b1439191b0a1b598b39083a532a2b19460b310a1b898b3a8b2a3b2a0b2a132a2b180b1b351b251b051 box21995_11_gram80_run0_eq (box21995_11_gram80_run32_eq)

def box21995_11_gram80 : Tree 12 := .close 55 0x41baa1b881b4a1949184a16484b1b48194a0a690b490946084baa094a8b184b1a0b140b184918451b4a0b4609460a164849354b140b161b0b4a0b690a690b49094609083a0b1439191b0a1b598b39083a532a2b19460b310a1b898b3a8b2a3b2a0b2a132a2b180b1b351b251b051
private theorem box21995_11_gram80_checked : box21995_11_gram80.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram80_run (by decide +kernel)

private def box21995_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram79_right.bind (run row21995Orientation.signs 15 0x40b1b690b4909460a3b898b39083b310738598b3a8b280b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram81_run0 : Option (Grid 12) := box21995_11_gram81_run0Rows.map Grid.ofRows
private theorem box21995_11_gram81_run0_eq : (box21995_11_gram79_right.bind (run row21995Orientation.signs 15 0x40b1b690b4909460a3b898b39083b310738598b3a8b280b1b351b251b051)) = box21995_11_gram81_run0 := by decide +kernel

private theorem box21995_11_gram81_run : box21995_11_gram79_right.bind (run row21995Orientation.signs 15 0x40b1b690b4909460a3b898b39083b310738598b3a8b280b1b351b251b051) = box21995_11_gram81_run0 :=
  box21995_11_gram81_run0_eq

private def box21995_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram81_run0 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram81_left : Option (Grid 12) := box21995_11_gram81_leftRows.map Grid.ofRows
private theorem box21995_11_gram81_left_eq : splitChild? row21995Orientation.signs box21995_11_gram81_run0 0 0 0 5 (202850237794067) false = box21995_11_gram81_left := by decide +kernel

private def box21995_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram81_run0 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram81_right : Option (Grid 12) := box21995_11_gram81_rightRows.map Grid.ofRows
private theorem box21995_11_gram81_right_eq : splitChild? row21995Orientation.signs box21995_11_gram81_run0 0 0 0 5 (202850237794067) true = box21995_11_gram81_right := by decide +kernel

private def box21995_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram81_left.bind (run row21995Orientation.signs 32 0x41baa1b8b1a481a4a1948153a8b185b184b1849194b091b0b4a0b490946084baa1b884a7a16498b3a0b39083815385b174b140b1a6b061b0b4a0b690b49094607120b310a3b898b3a0b390838053a8b2a0b2b762a1327032a2b140b1b351b251b051b490b46021505310))).map Grid.toRows)
private def box21995_11_gram82_run0 : Option (Grid 12) := box21995_11_gram82_run0Rows.map Grid.ofRows
private theorem box21995_11_gram82_run0_eq : (box21995_11_gram81_left.bind (run row21995Orientation.signs 32 0x41baa1b8b1a481a4a1948153a8b185b184b1849194b091b0b4a0b490946084baa1b884a7a16498b3a0b39083815385b174b140b1a6b061b0b4a0b690b49094607120b310a3b898b3a0b390838053a8b2a0b2b762a1327032a2b140b1b351b251b051b490b46021505310)) = box21995_11_gram82_run0 := by decide +kernel

private def box21995_11_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram82_run0.bind (run row21995Orientation.signs 21 0x41baa1b8b1a481a4a1948153a8b185b184b1849194b091b0b4a0b490946084baa1b884a7a16498b3a0b3))).map Grid.toRows)
private def box21995_11_gram82_run32 : Option (Grid 12) := box21995_11_gram82_run32Rows.map Grid.ofRows
private theorem box21995_11_gram82_run32_eq : (box21995_11_gram82_run0.bind (run row21995Orientation.signs 21 0x41baa1b8b1a481a4a1948153a8b185b184b1849194b091b0b4a0b490946084baa1b884a7a16498b3a0b3)) = box21995_11_gram82_run32 := by decide +kernel

private theorem box21995_11_gram82_run : box21995_11_gram81_left.bind (run row21995Orientation.signs 53 0x41baa1b8b1a481a4a1948153a8b185b184b1849194b091b0b4a0b490946084baa1b884a7a16498b3a0b39083815385b174b140b1a6b061b0b4a0b690b49094607120b310a3b898b3a0b390838053a8b2a0b2b762a1327032a2b140b1b351b251b051b490b46021505310) = box21995_11_gram82_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x41baa1b8b1a481a4a1948153a8b185b184b1849194b091b0b4a0b490946084baa1b884a7a16498b3a0b39083815385b174b140b1a6b061b0b4a0b690b49094607120b310a3b898b3a0b390838053a8b2a0b2b762a1327032a2b140b1b351b251b051b490b46021505310 box21995_11_gram82_run0_eq (box21995_11_gram82_run32_eq)

def box21995_11_gram82 : Tree 12 := .close 53 0x41baa1b8b1a481a4a1948153a8b185b184b1849194b091b0b4a0b490946084baa1b884a7a16498b3a0b39083815385b174b140b1a6b061b0b4a0b690b49094607120b310a3b898b3a0b390838053a8b2a0b2b762a1327032a2b140b1b351b251b051b490b46021505310
private theorem box21995_11_gram82_checked : box21995_11_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram81_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram82_run (by decide +kernel)

private def box21995_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram81_right.bind (run row21995Orientation.signs 28 0xb4a0b4909460a064a0b39083805385b140b1a641a6b094b061b0b4a0b460a3b8a1b898b3a0b38153a8b2a0b240b1b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram83_run0 : Option (Grid 12) := box21995_11_gram83_run0Rows.map Grid.ofRows
private theorem box21995_11_gram83_run0_eq : (box21995_11_gram81_right.bind (run row21995Orientation.signs 28 0xb4a0b4909460a064a0b39083805385b140b1a641a6b094b061b0b4a0b460a3b8a1b898b3a0b38153a8b2a0b240b1b351b251b05121505310)) = box21995_11_gram83_run0 := by decide +kernel

private theorem box21995_11_gram83_run : box21995_11_gram81_right.bind (run row21995Orientation.signs 28 0xb4a0b4909460a064a0b39083805385b140b1a641a6b094b061b0b4a0b460a3b8a1b898b3a0b38153a8b2a0b240b1b351b251b05121505310) = box21995_11_gram83_run0 :=
  box21995_11_gram83_run0_eq

def box21995_11_gram83 : Tree 12 := .close 28 0xb4a0b4909460a064a0b39083805385b140b1a641a6b094b061b0b4a0b460a3b8a1b898b3a0b38153a8b2a0b240b1b351b251b05121505310
private theorem box21995_11_gram83_checked : box21995_11_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram83_run (by decide +kernel)

def box21995_11_gram81 : Tree 12 := .split 15 0x40b1b690b4909460a3b898b39083b310738598b3a8b280b1b351b251b051 0 5 (202850237794067) box21995_11_gram82 box21995_11_gram83
private theorem box21995_11_gram81_checked : box21995_11_gram81.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram79_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram81_run box21995_11_gram81_left_eq box21995_11_gram81_right_eq box21995_11_gram82_checked box21995_11_gram83_checked

def box21995_11_gram79 : Tree 12 := .split 13 0x3210a3b82153321021538053a8b2a3b2b351b251325021505310 1 11 (75871531539905) box21995_11_gram80 box21995_11_gram81
private theorem box21995_11_gram79_checked : box21995_11_gram79.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram79_run box21995_11_gram79_left_eq box21995_11_gram79_right_eq box21995_11_gram80_checked box21995_11_gram81_checked

def box21995_11_gram73 : Tree 12 := .split 0 0x0 0 5 (197479361566427) box21995_11_gram74 box21995_11_gram79
theorem box21995_11_gram73_checked : box21995_11_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram73_run box21995_11_gram73_left_eq box21995_11_gram73_right_eq box21995_11_gram74_checked box21995_11_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
