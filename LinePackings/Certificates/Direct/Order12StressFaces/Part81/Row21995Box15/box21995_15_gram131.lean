module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram115_right.bind (run row21995Orientation.signs 4 0x7032325021505310))).map Grid.toRows)
private def box21995_15_gram131_run0 : Option (Grid 12) := box21995_15_gram131_run0Rows.map Grid.ofRows
private theorem box21995_15_gram131_run0_eq : (box21995_15_gram115_right.bind (run row21995Orientation.signs 4 0x7032325021505310)) = box21995_15_gram131_run0 := by decide +kernel

private theorem box21995_15_gram131_run : box21995_15_gram115_right.bind (run row21995Orientation.signs 4 0x7032325021505310) = box21995_15_gram131_run0 :=
  box21995_15_gram131_run0_eq

private def box21995_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram131_run0 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box21995_15_gram131_left : Option (Grid 12) := box21995_15_gram131_leftRows.map Grid.ofRows
private theorem box21995_15_gram131_left_eq : splitChild? row21995Orientation.signs box21995_15_gram131_run0 0 0 1 11 (88635463576268) false = box21995_15_gram131_left := by decide +kernel

private def box21995_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram131_run0 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box21995_15_gram131_right : Option (Grid 12) := box21995_15_gram131_rightRows.map Grid.ofRows
private theorem box21995_15_gram131_right_eq : splitChild? row21995Orientation.signs box21995_15_gram131_run0 0 0 1 11 (88635463576268) true = box21995_15_gram131_right := by decide +kernel

private def box21995_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram131_left.bind (run row21995Orientation.signs 4 0xa3b8a8b2b351b251))).map Grid.toRows)
private def box21995_15_gram132_run0 : Option (Grid 12) := box21995_15_gram132_run0Rows.map Grid.ofRows
private theorem box21995_15_gram132_run0_eq : (box21995_15_gram131_left.bind (run row21995Orientation.signs 4 0xa3b8a8b2b351b251)) = box21995_15_gram132_run0 := by decide +kernel

private theorem box21995_15_gram132_run : box21995_15_gram131_left.bind (run row21995Orientation.signs 4 0xa3b8a8b2b351b251) = box21995_15_gram132_run0 :=
  box21995_15_gram132_run0_eq

private def box21995_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram132_run0 0 0 0 5 (185525263623367) false).map Grid.toRows)
private def box21995_15_gram132_left : Option (Grid 12) := box21995_15_gram132_leftRows.map Grid.ofRows
private theorem box21995_15_gram132_left_eq : splitChild? row21995Orientation.signs box21995_15_gram132_run0 0 0 0 5 (185525263623367) false = box21995_15_gram132_left := by decide +kernel

private def box21995_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram132_run0 0 0 0 5 (185525263623367) true).map Grid.toRows)
private def box21995_15_gram132_right : Option (Grid 12) := box21995_15_gram132_rightRows.map Grid.ofRows
private theorem box21995_15_gram132_right_eq : splitChild? row21995Orientation.signs box21995_15_gram132_run0 0 0 0 5 (185525263623367) true = box21995_15_gram132_right := by decide +kernel

private def box21995_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram132_left.bind (run row21995Orientation.signs 32 0xa164a13240b1a6b0b4a0b460a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a087a16461b2705275328132713240b1a6b0b4a0b690b460a3b8a0877385908382537052a832753271203210738598b3a2b382b382538053a3b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram133_run0 : Option (Grid 12) := box21995_15_gram133_run0Rows.map Grid.ofRows
private theorem box21995_15_gram133_run0_eq : (box21995_15_gram132_left.bind (run row21995Orientation.signs 32 0xa164a13240b1a6b0b4a0b460a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a087a16461b2705275328132713240b1a6b0b4a0b690b460a3b8a0877385908382537052a832753271203210738598b3a2b382b382538053a3b2a0b2b351b251b051325021505310)) = box21995_15_gram133_run0 := by decide +kernel

private def box21995_15_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram133_run0.bind (run row21995Orientation.signs 23 0xa164a13240b1a6b0b4a0b460a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a087a16461b27052))).map Grid.toRows)
private def box21995_15_gram133_run32 : Option (Grid 12) := box21995_15_gram133_run32Rows.map Grid.ofRows
private theorem box21995_15_gram133_run32_eq : (box21995_15_gram133_run0.bind (run row21995Orientation.signs 23 0xa164a13240b1a6b0b4a0b460a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a087a16461b27052)) = box21995_15_gram133_run32 := by decide +kernel

private theorem box21995_15_gram133_run : box21995_15_gram132_left.bind (run row21995Orientation.signs 55 0xa164a13240b1a6b0b4a0b460a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a087a16461b2705275328132713240b1a6b0b4a0b690b460a3b8a0877385908382537052a832753271203210738598b3a2b382b382538053a3b2a0b2b351b251b051325021505310) = box21995_15_gram133_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xa164a13240b1a6b0b4a0b460a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a087a16461b2705275328132713240b1a6b0b4a0b690b460a3b8a0877385908382537052a832753271203210738598b3a2b382b382538053a3b2a0b2b351b251b051325021505310 box21995_15_gram133_run0_eq (box21995_15_gram133_run32_eq)

private def box21995_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram133_run32 0 0 1 11 (85964595775238) false).map Grid.toRows)
private def box21995_15_gram133_left : Option (Grid 12) := box21995_15_gram133_leftRows.map Grid.ofRows
private theorem box21995_15_gram133_left_eq : splitChild? row21995Orientation.signs box21995_15_gram133_run32 0 0 1 11 (85964595775238) false = box21995_15_gram133_left := by decide +kernel

private def box21995_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram133_run32 0 0 1 11 (85964595775238) true).map Grid.toRows)
private def box21995_15_gram133_right : Option (Grid 12) := box21995_15_gram133_rightRows.map Grid.ofRows
private theorem box21995_15_gram133_right_eq : splitChild? row21995Orientation.signs box21995_15_gram133_run32 0 0 1 11 (85964595775238) true = box21995_15_gram133_right := by decide +kernel

private def box21995_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram133_left.bind (run row21995Orientation.signs 32 0xa24343a2a2b14321a3b84296a164928361b2a132a2b1a6b094b0a3b0b4a0b690b310a3b8a287a16498b382b3a0b361b2a8b1a0b140b1b351b251b051b4a0b460))).map Grid.toRows)
private def box21995_15_gram134_run0 : Option (Grid 12) := box21995_15_gram134_run0Rows.map Grid.ofRows
private theorem box21995_15_gram134_run0_eq : (box21995_15_gram133_left.bind (run row21995Orientation.signs 32 0xa24343a2a2b14321a3b84296a164928361b2a132a2b1a6b094b0a3b0b4a0b690b310a3b8a287a16498b382b3a0b361b2a8b1a0b140b1b351b251b051b4a0b460)) = box21995_15_gram134_run0 := by decide +kernel

private theorem box21995_15_gram134_run : box21995_15_gram133_left.bind (run row21995Orientation.signs 32 0xa24343a2a2b14321a3b84296a164928361b2a132a2b1a6b094b0a3b0b4a0b690b310a3b8a287a16498b382b3a0b361b2a8b1a0b140b1b351b251b051b4a0b460) = box21995_15_gram134_run0 :=
  box21995_15_gram134_run0_eq

def box21995_15_gram134 : Tree 12 := .close 32 0xa24343a2a2b14321a3b84296a164928361b2a132a2b1a6b094b0a3b0b4a0b690b310a3b8a287a16498b382b3a0b361b2a8b1a0b140b1b351b251b051b4a0b460
private theorem box21995_15_gram134_checked : box21995_15_gram134.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram133_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram134_run (by decide +kernel)

private def box21995_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram133_right.bind (run row21995Orientation.signs 32 0x219661a492a39283a132a6b1a2b1a271a3b091b0b69071baa3b861a4a16498b3908361b2a132a2b1b721a6b0b690b310a3b8a28798b382b3a0b3a8b1a0b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram135_run0 : Option (Grid 12) := box21995_15_gram135_run0Rows.map Grid.ofRows
private theorem box21995_15_gram135_run0_eq : (box21995_15_gram133_right.bind (run row21995Orientation.signs 32 0x219661a492a39283a132a6b1a2b1a271a3b091b0b69071baa3b861a4a16498b3908361b2a132a2b1b721a6b0b690b310a3b8a28798b382b3a0b3a8b1a0b1b351b251b051)) = box21995_15_gram135_run0 := by decide +kernel

private def box21995_15_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram135_run0.bind (run row21995Orientation.signs 2 0x219661a4))).map Grid.toRows)
private def box21995_15_gram135_run32 : Option (Grid 12) := box21995_15_gram135_run32Rows.map Grid.ofRows
private theorem box21995_15_gram135_run32_eq : (box21995_15_gram135_run0.bind (run row21995Orientation.signs 2 0x219661a4)) = box21995_15_gram135_run32 := by decide +kernel

private theorem box21995_15_gram135_run : box21995_15_gram133_right.bind (run row21995Orientation.signs 34 0x219661a492a39283a132a6b1a2b1a271a3b091b0b69071baa3b861a4a16498b3908361b2a132a2b1b721a6b0b690b310a3b8a28798b382b3a0b3a8b1a0b1b351b251b051) = box21995_15_gram135_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x219661a492a39283a132a6b1a2b1a271a3b091b0b69071baa3b861a4a16498b3908361b2a132a2b1b721a6b0b690b310a3b8a28798b382b3a0b3a8b1a0b1b351b251b051 box21995_15_gram135_run0_eq (box21995_15_gram135_run32_eq)

def box21995_15_gram135 : Tree 12 := .close 34 0x219661a492a39283a132a6b1a2b1a271a3b091b0b69071baa3b861a4a16498b3908361b2a132a2b1b721a6b0b690b310a3b8a28798b382b3a0b3a8b1a0b1b351b251b051
private theorem box21995_15_gram135_checked : box21995_15_gram135.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram133_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram135_run (by decide +kernel)

def box21995_15_gram133 : Tree 12 := .split 55 0xa164a13240b1a6b0b4a0b460a0b140b1b4a0b460a16440b1a6b0b4a0b460a0b140b1b4a0b460a087a16461b2705275328132713240b1a6b0b4a0b690b460a3b8a0877385908382537052a832753271203210738598b3a2b382b382538053a3b2a0b2b351b251b051325021505310 1 11 (85964595775238) box21995_15_gram134 box21995_15_gram135
private theorem box21995_15_gram133_checked : box21995_15_gram133.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram132_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram133_run box21995_15_gram133_left_eq box21995_15_gram133_right_eq box21995_15_gram134_checked box21995_15_gram135_checked

private def box21995_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram132_right.bind (run row21995Orientation.signs 32 0x84ba81baa164a132a8b184b1a2b1a0b140b1a271a6b0b4a0b460a164a132a2b1a0b140b1a271a6b0a3b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a087a164705275327132a0b140b18491a6b0b4a0b460a1b8a08773858475a16461b270527532813274b154b140b1b781a6b091b0b4a0b690b4609460a3b8a087738582b3908382537052a8327532713271203210a1b5738598b3a5b3a2b382538053a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_15_gram136_run0 : Option (Grid 12) := box21995_15_gram136_run0Rows.map Grid.ofRows
private theorem box21995_15_gram136_run0_eq : (box21995_15_gram132_right.bind (run row21995Orientation.signs 32 0x84ba81baa164a132a8b184b1a2b1a0b140b1a271a6b0b4a0b460a164a132a2b1a0b140b1a271a6b0a3b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a087a164705275327132a0b140b18491a6b0b4a0b460a1b8a08773858475a16461b270527532813274b154b140b1b781a6b091b0b4a0b690b4609460a3b8a087738582b3908382537052a8327532713271203210a1b5738598b3a5b3a2b382538053a3b2a0b2b351b251b05121505310)) = box21995_15_gram136_run0 := by decide +kernel

private def box21995_15_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram136_run0.bind (run row21995Orientation.signs 32 0x84ba81baa164a132a8b184b1a2b1a0b140b1a271a6b0b4a0b460a164a132a2b1a0b140b1a271a6b0a3b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a087a164705275327132a0b140b18491a6b0b4a0b460a1b8a08773858475a16461b270527532813274b154b140b1b781))).map Grid.toRows)
private def box21995_15_gram136_run32 : Option (Grid 12) := box21995_15_gram136_run32Rows.map Grid.ofRows
private theorem box21995_15_gram136_run32_eq : (box21995_15_gram136_run0.bind (run row21995Orientation.signs 32 0x84ba81baa164a132a8b184b1a2b1a0b140b1a271a6b0b4a0b460a164a132a2b1a0b140b1a271a6b0a3b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a087a164705275327132a0b140b18491a6b0b4a0b460a1b8a08773858475a16461b270527532813274b154b140b1b781)) = box21995_15_gram136_run32 := by decide +kernel

private def box21995_15_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram136_run32.bind (run row21995Orientation.signs 27 0x84ba81baa164a132a8b184b1a2b1a0b140b1a271a6b0b4a0b460a164a132a2b1a0b140b1a271a6b0a3b0b4a0b460a164a0b140b1a6b0))).map Grid.toRows)
private def box21995_15_gram136_run64 : Option (Grid 12) := box21995_15_gram136_run64Rows.map Grid.ofRows
private theorem box21995_15_gram136_run64_eq : (box21995_15_gram136_run32.bind (run row21995Orientation.signs 27 0x84ba81baa164a132a8b184b1a2b1a0b140b1a271a6b0b4a0b460a164a132a2b1a0b140b1a271a6b0a3b0b4a0b460a164a0b140b1a6b0)) = box21995_15_gram136_run64 := by decide +kernel

private theorem box21995_15_gram136_run : box21995_15_gram132_right.bind (run row21995Orientation.signs 91 0x84ba81baa164a132a8b184b1a2b1a0b140b1a271a6b0b4a0b460a164a132a2b1a0b140b1a271a6b0a3b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a087a164705275327132a0b140b18491a6b0b4a0b460a1b8a08773858475a16461b270527532813274b154b140b1b781a6b091b0b4a0b690b4609460a3b8a087738582b3908382537052a8327532713271203210a1b5738598b3a5b3a2b382538053a3b2a0b2b351b251b05121505310) = box21995_15_gram136_run64 :=
  run_from_eq row21995Orientation.signs 32 59 0x84ba81baa164a132a8b184b1a2b1a0b140b1a271a6b0b4a0b460a164a132a2b1a0b140b1a271a6b0a3b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a087a164705275327132a0b140b18491a6b0b4a0b460a1b8a08773858475a16461b270527532813274b154b140b1b781a6b091b0b4a0b690b4609460a3b8a087738582b3908382537052a8327532713271203210a1b5738598b3a5b3a2b382538053a3b2a0b2b351b251b05121505310 box21995_15_gram136_run0_eq (run_from_eq row21995Orientation.signs 32 27 0x84ba81baa164a132a8b184b1a2b1a0b140b1a271a6b0b4a0b460a164a132a2b1a0b140b1a271a6b0a3b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a087a164705275327132a0b140b18491a6b0b4a0b460a1b8a08773858475a16461b270527532813274b154b140b1b781 box21995_15_gram136_run32_eq (box21995_15_gram136_run64_eq))

private def box21995_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram136_run64 0 0 1 11 (85964595775238) false).map Grid.toRows)
private def box21995_15_gram136_left : Option (Grid 12) := box21995_15_gram136_leftRows.map Grid.ofRows
private theorem box21995_15_gram136_left_eq : splitChild? row21995Orientation.signs box21995_15_gram136_run64 0 0 1 11 (85964595775238) false = box21995_15_gram136_left := by decide +kernel

private def box21995_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram136_run64 0 0 1 11 (85964595775238) true).map Grid.toRows)
private def box21995_15_gram136_right : Option (Grid 12) := box21995_15_gram136_rightRows.map Grid.ofRows
private theorem box21995_15_gram136_right_eq : splitChild? row21995Orientation.signs box21995_15_gram136_run64 0 0 1 11 (85964595775238) true = box21995_15_gram136_right := by decide +kernel

private def box21995_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram136_left.bind (run row21995Orientation.signs 32 0xa241a231a3b8a1b84296a1649283815361b285b1b641a6b094b0b4a0b690b31081ba61a4a16498b3a0b3815361b2a132a8b185b1a2b1a0b140b1b481b351b251b051a6b0b460))).map Grid.toRows)
private def box21995_15_gram137_run0 : Option (Grid 12) := box21995_15_gram137_run0Rows.map Grid.ofRows
private theorem box21995_15_gram137_run0_eq : (box21995_15_gram136_left.bind (run row21995Orientation.signs 32 0xa241a231a3b8a1b84296a1649283815361b285b1b641a6b094b0b4a0b690b31081ba61a4a16498b3a0b3815361b2a132a8b185b1a2b1a0b140b1b481b351b251b051a6b0b460)) = box21995_15_gram137_run0 := by decide +kernel

private def box21995_15_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram137_run0.bind (run row21995Orientation.signs 3 0xa241a231a3b8))).map Grid.toRows)
private def box21995_15_gram137_run32 : Option (Grid 12) := box21995_15_gram137_run32Rows.map Grid.ofRows
private theorem box21995_15_gram137_run32_eq : (box21995_15_gram137_run0.bind (run row21995Orientation.signs 3 0xa241a231a3b8)) = box21995_15_gram137_run32 := by decide +kernel

private theorem box21995_15_gram137_run : box21995_15_gram136_left.bind (run row21995Orientation.signs 35 0xa241a231a3b8a1b84296a1649283815361b285b1b641a6b094b0b4a0b690b31081ba61a4a16498b3a0b3815361b2a132a8b185b1a2b1a0b140b1b481b351b251b051a6b0b460) = box21995_15_gram137_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xa241a231a3b8a1b84296a1649283815361b285b1b641a6b094b0b4a0b690b31081ba61a4a16498b3a0b3815361b2a132a8b185b1a2b1a0b140b1b481b351b251b051a6b0b460 box21995_15_gram137_run0_eq (box21995_15_gram137_run32_eq)

def box21995_15_gram137 : Tree 12 := .close 35 0xa241a231a3b8a1b84296a1649283815361b285b1b641a6b094b0b4a0b690b31081ba61a4a16498b3a0b3815361b2a132a8b185b1a2b1a0b140b1b481b351b251b051a6b0b460
private theorem box21995_15_gram137_checked : box21995_15_gram137.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram136_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram137_run (by decide +kernel)

private def box21995_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram136_right.bind (run row21995Orientation.signs 20 0xa34242b1a241a2314321a3b84296a164928361b2a6b094b0b4a0b69098b3a0b340b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram138_run0 : Option (Grid 12) := box21995_15_gram138_run0Rows.map Grid.ofRows
private theorem box21995_15_gram138_run0_eq : (box21995_15_gram136_right.bind (run row21995Orientation.signs 20 0xa34242b1a241a2314321a3b84296a164928361b2a6b094b0b4a0b69098b3a0b340b1b351b251b051)) = box21995_15_gram138_run0 := by decide +kernel

private theorem box21995_15_gram138_run : box21995_15_gram136_right.bind (run row21995Orientation.signs 20 0xa34242b1a241a2314321a3b84296a164928361b2a6b094b0b4a0b69098b3a0b340b1b351b251b051) = box21995_15_gram138_run0 :=
  box21995_15_gram138_run0_eq

def box21995_15_gram138 : Tree 12 := .close 20 0xa34242b1a241a2314321a3b84296a164928361b2a6b094b0b4a0b69098b3a0b340b1b351b251b051
private theorem box21995_15_gram138_checked : box21995_15_gram138.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram136_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram138_run (by decide +kernel)

def box21995_15_gram136 : Tree 12 := .split 91 0x84ba81baa164a132a8b184b1a2b1a0b140b1a271a6b0b4a0b460a164a132a2b1a0b140b1a271a6b0a3b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a087a164705275327132a0b140b18491a6b0b4a0b460a1b8a08773858475a16461b270527532813274b154b140b1b781a6b091b0b4a0b690b4609460a3b8a087738582b3908382537052a8327532713271203210a1b5738598b3a5b3a2b382538053a3b2a0b2b351b251b05121505310 1 11 (85964595775238) box21995_15_gram137 box21995_15_gram138
private theorem box21995_15_gram136_checked : box21995_15_gram136.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram132_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram136_run box21995_15_gram136_left_eq box21995_15_gram136_right_eq box21995_15_gram137_checked box21995_15_gram138_checked

def box21995_15_gram132 : Tree 12 := .split 4 0xa3b8a8b2b351b251 0 5 (185525263623367) box21995_15_gram133 box21995_15_gram136
private theorem box21995_15_gram132_checked : box21995_15_gram132.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram131_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram132_run box21995_15_gram132_left_eq box21995_15_gram132_right_eq box21995_15_gram133_checked box21995_15_gram136_checked

private theorem box21995_15_gram139_run : box21995_15_gram131_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram131_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram131_right

private def box21995_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram131_right 0 0 0 5 (185525263623367) false).map Grid.toRows)
private def box21995_15_gram139_left : Option (Grid 12) := box21995_15_gram139_leftRows.map Grid.ofRows
private theorem box21995_15_gram139_left_eq : splitChild? row21995Orientation.signs box21995_15_gram131_right 0 0 0 5 (185525263623367) false = box21995_15_gram139_left := by decide +kernel

private def box21995_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram131_right 0 0 0 5 (185525263623367) true).map Grid.toRows)
private def box21995_15_gram139_right : Option (Grid 12) := box21995_15_gram139_rightRows.map Grid.ofRows
private theorem box21995_15_gram139_right_eq : splitChild? row21995Orientation.signs box21995_15_gram131_right 0 0 0 5 (185525263623367) true = box21995_15_gram139_right := by decide +kernel

private def box21995_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram139_left.bind (run row21995Orientation.signs 32 0xa0b1a164a6b0a0b1a164a6b0a1327132a0b1a0877385a16470527532a832a6b0a3b0a0877385a2b370527532a0b17385a164a8b261b275328132a6b0b690a087738582b390838253a8b27052753271203210a3b8738598b382b380b38053a8b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_15_gram140_run0 : Option (Grid 12) := box21995_15_gram140_run0Rows.map Grid.ofRows
private theorem box21995_15_gram140_run0_eq : (box21995_15_gram139_left.bind (run row21995Orientation.signs 32 0xa0b1a164a6b0a0b1a164a6b0a1327132a0b1a0877385a16470527532a832a6b0a3b0a0877385a2b370527532a0b17385a164a8b261b275328132a6b0b690a087738582b390838253a8b27052753271203210a3b8738598b382b380b38053a8b2a0b2b351b251b051325021505310)) = box21995_15_gram140_run0 := by decide +kernel

private def box21995_15_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram140_run0.bind (run row21995Orientation.signs 23 0xa0b1a164a6b0a0b1a164a6b0a1327132a0b1a0877385a16470527532a832a6b0a3b0a0877385a2b370527532a0b1))).map Grid.toRows)
private def box21995_15_gram140_run32 : Option (Grid 12) := box21995_15_gram140_run32Rows.map Grid.ofRows
private theorem box21995_15_gram140_run32_eq : (box21995_15_gram140_run0.bind (run row21995Orientation.signs 23 0xa0b1a164a6b0a0b1a164a6b0a1327132a0b1a0877385a16470527532a832a6b0a3b0a0877385a2b370527532a0b1)) = box21995_15_gram140_run32 := by decide +kernel

private theorem box21995_15_gram140_run : box21995_15_gram139_left.bind (run row21995Orientation.signs 55 0xa0b1a164a6b0a0b1a164a6b0a1327132a0b1a0877385a16470527532a832a6b0a3b0a0877385a2b370527532a0b17385a164a8b261b275328132a6b0b690a087738582b390838253a8b27052753271203210a3b8738598b382b380b38053a8b2a0b2b351b251b051325021505310) = box21995_15_gram140_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xa0b1a164a6b0a0b1a164a6b0a1327132a0b1a0877385a16470527532a832a6b0a3b0a0877385a2b370527532a0b17385a164a8b261b275328132a6b0b690a087738582b390838253a8b27052753271203210a3b8738598b382b380b38053a8b2a0b2b351b251b051325021505310 box21995_15_gram140_run0_eq (box21995_15_gram140_run32_eq)

private def box21995_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram140_run32 0 0 1 11 (91306331377298) false).map Grid.toRows)
private def box21995_15_gram140_left : Option (Grid 12) := box21995_15_gram140_leftRows.map Grid.ofRows
private theorem box21995_15_gram140_left_eq : splitChild? row21995Orientation.signs box21995_15_gram140_run32 0 0 1 11 (91306331377298) false = box21995_15_gram140_left := by decide +kernel

private def box21995_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram140_run32 0 0 1 11 (91306331377298) true).map Grid.toRows)
private def box21995_15_gram140_right : Option (Grid 12) := box21995_15_gram140_rightRows.map Grid.ofRows
private theorem box21995_15_gram140_right_eq : splitChild? row21995Orientation.signs box21995_15_gram140_run32 0 0 1 11 (91306331377298) true = box21995_15_gram140_right := by decide +kernel

private def box21995_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram140_left.bind (run row21995Orientation.signs 32 0x219661a4928361b2a132a2b1a2718271a6b091b0b69081ba71baa3b8a16498b39083815361b260b2a072a132a8b185b1a2b1a0b1b721a321a6b0b6908130b31071baa3b8a1b8a287a087a16498b382b380b3815361b260b2a8b185b1a0b1b351b251b051b721a6b0))).map Grid.toRows)
private def box21995_15_gram141_run0 : Option (Grid 12) := box21995_15_gram141_run0Rows.map Grid.ofRows
private theorem box21995_15_gram141_run0_eq : (box21995_15_gram140_left.bind (run row21995Orientation.signs 32 0x219661a4928361b2a132a2b1a2718271a6b091b0b69081ba71baa3b8a16498b39083815361b260b2a072a132a8b185b1a2b1a0b1b721a321a6b0b6908130b31071baa3b8a1b8a287a087a16498b382b380b3815361b260b2a8b185b1a0b1b351b251b051b721a6b0)) = box21995_15_gram141_run0 := by decide +kernel

private def box21995_15_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram141_run0.bind (run row21995Orientation.signs 20 0x219661a4928361b2a132a2b1a2718271a6b091b0b69081ba71baa3b8a16498b39083815361b260b2))).map Grid.toRows)
private def box21995_15_gram141_run32 : Option (Grid 12) := box21995_15_gram141_run32Rows.map Grid.ofRows
private theorem box21995_15_gram141_run32_eq : (box21995_15_gram141_run0.bind (run row21995Orientation.signs 20 0x219661a4928361b2a132a2b1a2718271a6b091b0b69081ba71baa3b8a16498b39083815361b260b2)) = box21995_15_gram141_run32 := by decide +kernel

private theorem box21995_15_gram141_run : box21995_15_gram140_left.bind (run row21995Orientation.signs 52 0x219661a4928361b2a132a2b1a2718271a6b091b0b69081ba71baa3b8a16498b39083815361b260b2a072a132a8b185b1a2b1a0b1b721a321a6b0b6908130b31071baa3b8a1b8a287a087a16498b382b380b3815361b260b2a8b185b1a0b1b351b251b051b721a6b0) = box21995_15_gram141_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0x219661a4928361b2a132a2b1a2718271a6b091b0b69081ba71baa3b8a16498b39083815361b260b2a072a132a8b185b1a2b1a0b1b721a321a6b0b6908130b31071baa3b8a1b8a287a087a16498b382b380b3815361b260b2a8b185b1a0b1b351b251b051b721a6b0 box21995_15_gram141_run0_eq (box21995_15_gram141_run32_eq)

def box21995_15_gram141 : Tree 12 := .close 52 0x219661a4928361b2a132a2b1a2718271a6b091b0b69081ba71baa3b8a16498b39083815361b260b2a072a132a8b185b1a2b1a0b1b721a321a6b0b6908130b31071baa3b8a1b8a287a087a16498b382b380b3815361b260b2a8b185b1a0b1b351b251b051b721a6b0
private theorem box21995_15_gram141_checked : box21995_15_gram141.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram140_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram141_run (by decide +kernel)

private def box21995_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram140_right.bind (run row21995Orientation.signs 27 0xa072a2b1a0b1a27171baa16461b2a132b721a321a6b0b69071baa3b8a287a087a16482b380b361b260b2a8b1a0b1b351b251b051b721))).map Grid.toRows)
private def box21995_15_gram142_run0 : Option (Grid 12) := box21995_15_gram142_run0Rows.map Grid.ofRows
private theorem box21995_15_gram142_run0_eq : (box21995_15_gram140_right.bind (run row21995Orientation.signs 27 0xa072a2b1a0b1a27171baa16461b2a132b721a321a6b0b69071baa3b8a287a087a16482b380b361b260b2a8b1a0b1b351b251b051b721)) = box21995_15_gram142_run0 := by decide +kernel

private theorem box21995_15_gram142_run : box21995_15_gram140_right.bind (run row21995Orientation.signs 27 0xa072a2b1a0b1a27171baa16461b2a132b721a321a6b0b69071baa3b8a287a087a16482b380b361b260b2a8b1a0b1b351b251b051b721) = box21995_15_gram142_run0 :=
  box21995_15_gram142_run0_eq

def box21995_15_gram142 : Tree 12 := .close 27 0xa072a2b1a0b1a27171baa16461b2a132b721a321a6b0b69071baa3b8a287a087a16482b380b361b260b2a8b1a0b1b351b251b051b721
private theorem box21995_15_gram142_checked : box21995_15_gram142.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram142_run (by decide +kernel)

def box21995_15_gram140 : Tree 12 := .split 55 0xa0b1a164a6b0a0b1a164a6b0a1327132a0b1a0877385a16470527532a832a6b0a3b0a0877385a2b370527532a0b17385a164a8b261b275328132a6b0b690a087738582b390838253a8b27052753271203210a3b8738598b382b380b38053a8b2a0b2b351b251b051325021505310 1 11 (91306331377298) box21995_15_gram141 box21995_15_gram142
private theorem box21995_15_gram140_checked : box21995_15_gram140.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram139_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram140_run box21995_15_gram140_left_eq box21995_15_gram140_right_eq box21995_15_gram141_checked box21995_15_gram142_checked

private def box21995_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram139_right.bind (run row21995Orientation.signs 32 0xa0b1a164a1327052a83275327132a6b0a3b0a0877385a0b1a164a8b261b2705275328132a6b0b690a0877385a2b382b39083825370527532732171203210a3b8738598b38053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_15_gram143_run0 : Option (Grid 12) := box21995_15_gram143_run0Rows.map Grid.ofRows
private theorem box21995_15_gram143_run0_eq : (box21995_15_gram139_right.bind (run row21995Orientation.signs 32 0xa0b1a164a1327052a83275327132a6b0a3b0a0877385a0b1a164a8b261b2705275328132a6b0b690a0877385a2b382b39083825370527532732171203210a3b8738598b38053a8b2a0b2b351b251b05121505310)) = box21995_15_gram143_run0 := by decide +kernel

private def box21995_15_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram143_run0.bind (run row21995Orientation.signs 10 0xa0b1a164a1327052a83275327132a6b0a3b0a087))).map Grid.toRows)
private def box21995_15_gram143_run32 : Option (Grid 12) := box21995_15_gram143_run32Rows.map Grid.ofRows
private theorem box21995_15_gram143_run32_eq : (box21995_15_gram143_run0.bind (run row21995Orientation.signs 10 0xa0b1a164a1327052a83275327132a6b0a3b0a087)) = box21995_15_gram143_run32 := by decide +kernel

private theorem box21995_15_gram143_run : box21995_15_gram139_right.bind (run row21995Orientation.signs 42 0xa0b1a164a1327052a83275327132a6b0a3b0a0877385a0b1a164a8b261b2705275328132a6b0b690a0877385a2b382b39083825370527532732171203210a3b8738598b38053a8b2a0b2b351b251b05121505310) = box21995_15_gram143_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xa0b1a164a1327052a83275327132a6b0a3b0a0877385a0b1a164a8b261b2705275328132a6b0b690a0877385a2b382b39083825370527532732171203210a3b8738598b38053a8b2a0b2b351b251b05121505310 box21995_15_gram143_run0_eq (box21995_15_gram143_run32_eq)

private def box21995_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram143_run32 0 0 1 11 (91306331377298) false).map Grid.toRows)
private def box21995_15_gram143_left : Option (Grid 12) := box21995_15_gram143_leftRows.map Grid.ofRows
private theorem box21995_15_gram143_left_eq : splitChild? row21995Orientation.signs box21995_15_gram143_run32 0 0 1 11 (91306331377298) false = box21995_15_gram143_left := by decide +kernel

private def box21995_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram143_run32 0 0 1 11 (91306331377298) true).map Grid.toRows)
private def box21995_15_gram143_right : Option (Grid 12) := box21995_15_gram143_rightRows.map Grid.ofRows
private theorem box21995_15_gram143_right_eq : splitChild? row21995Orientation.signs box21995_15_gram143_run32 0 0 1 11 (91306331377298) true = box21995_15_gram143_right := by decide +kernel

private def box21995_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram143_left.bind (run row21995Orientation.signs 32 0x219661a492a3928361b2a132a2b1a271a6b091b0b69071baa3b8a16498b3a0b3908361b260b2a132a2b1a0b1b721a321a6b0b690b310a3b8a1b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051a6b0))).map Grid.toRows)
private def box21995_15_gram144_run0 : Option (Grid 12) := box21995_15_gram144_run0Rows.map Grid.ofRows
private theorem box21995_15_gram144_run0_eq : (box21995_15_gram143_left.bind (run row21995Orientation.signs 32 0x219661a492a3928361b2a132a2b1a271a6b091b0b69071baa3b8a16498b3a0b3908361b260b2a132a2b1a0b1b721a321a6b0b690b310a3b8a1b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051a6b0)) = box21995_15_gram144_run0 := by decide +kernel

private def box21995_15_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram144_run0.bind (run row21995Orientation.signs 11 0x219661a492a3928361b2a132a2b1a271a6b091b0b690))).map Grid.toRows)
private def box21995_15_gram144_run32 : Option (Grid 12) := box21995_15_gram144_run32Rows.map Grid.ofRows
private theorem box21995_15_gram144_run32_eq : (box21995_15_gram144_run0.bind (run row21995Orientation.signs 11 0x219661a492a3928361b2a132a2b1a271a6b091b0b690)) = box21995_15_gram144_run32 := by decide +kernel

private theorem box21995_15_gram144_run : box21995_15_gram143_left.bind (run row21995Orientation.signs 43 0x219661a492a3928361b2a132a2b1a271a6b091b0b69071baa3b8a16498b3a0b3908361b260b2a132a2b1a0b1b721a321a6b0b690b310a3b8a1b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051a6b0) = box21995_15_gram144_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x219661a492a3928361b2a132a2b1a271a6b091b0b69071baa3b8a16498b3a0b3908361b260b2a132a2b1a0b1b721a321a6b0b690b310a3b8a1b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051a6b0 box21995_15_gram144_run0_eq (box21995_15_gram144_run32_eq)

def box21995_15_gram144 : Tree 12 := .close 43 0x219661a492a3928361b2a132a2b1a271a6b091b0b69071baa3b8a16498b3a0b3908361b260b2a132a2b1a0b1b721a321a6b0b690b310a3b8a1b8a287a087a16498b382b380b361b260b2a8b1a0b1b351b251b051a6b0
private theorem box21995_15_gram144_checked : box21995_15_gram144.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram143_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram144_run (by decide +kernel)

private def box21995_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram143_right.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a27171baa16461b2a132a2b1b721a321a6b0b69071baa3b8a287a087a16482b380b361b260b2b732a8b1a0b1b351b251b051a6b0))).map Grid.toRows)
private def box21995_15_gram145_run0 : Option (Grid 12) := box21995_15_gram145_run0Rows.map Grid.ofRows
private theorem box21995_15_gram145_run0_eq : (box21995_15_gram143_right.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a27171baa16461b2a132a2b1b721a321a6b0b69071baa3b8a287a087a16482b380b361b260b2b732a8b1a0b1b351b251b051a6b0)) = box21995_15_gram145_run0 := by decide +kernel

private theorem box21995_15_gram145_run : box21995_15_gram143_right.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a27171baa16461b2a132a2b1b721a321a6b0b69071baa3b8a287a087a16482b380b361b260b2b732a8b1a0b1b351b251b051a6b0) = box21995_15_gram145_run0 :=
  box21995_15_gram145_run0_eq

def box21995_15_gram145 : Tree 12 := .close 29 0xa072a2b1a0b1a27171baa16461b2a132a2b1b721a321a6b0b69071baa3b8a287a087a16482b380b361b260b2b732a8b1a0b1b351b251b051a6b0
private theorem box21995_15_gram145_checked : box21995_15_gram145.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram143_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram145_run (by decide +kernel)

def box21995_15_gram143 : Tree 12 := .split 42 0xa0b1a164a1327052a83275327132a6b0a3b0a0877385a0b1a164a8b261b2705275328132a6b0b690a0877385a2b382b39083825370527532732171203210a3b8738598b38053a8b2a0b2b351b251b05121505310 1 11 (91306331377298) box21995_15_gram144 box21995_15_gram145
private theorem box21995_15_gram143_checked : box21995_15_gram143.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram139_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram143_run box21995_15_gram143_left_eq box21995_15_gram143_right_eq box21995_15_gram144_checked box21995_15_gram145_checked

def box21995_15_gram139 : Tree 12 := .split 0 0x0 0 5 (185525263623367) box21995_15_gram140 box21995_15_gram143
private theorem box21995_15_gram139_checked : box21995_15_gram139.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram131_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram139_run box21995_15_gram139_left_eq box21995_15_gram139_right_eq box21995_15_gram140_checked box21995_15_gram143_checked

def box21995_15_gram131 : Tree 12 := .split 4 0x7032325021505310 1 11 (88635463576268) box21995_15_gram132 box21995_15_gram139
theorem box21995_15_gram131_checked : box21995_15_gram131.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram115_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram131_run box21995_15_gram131_left_eq box21995_15_gram131_right_eq box21995_15_gram132_checked box21995_15_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
