module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

/-! # Gram checks for row 23860 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_20_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram47_left.bind (run row23860Orientation.signs 3 0x738570325310))).map Grid.toRows)
private def box23860_20_gram48_run0 : Option (Grid 12) := box23860_20_gram48_run0Rows.map Grid.ofRows
private theorem box23860_20_gram48_run0_eq : (box23860_20_gram47_left.bind (run row23860Orientation.signs 3 0x738570325310)) = box23860_20_gram48_run0 := by decide +kernel

private theorem box23860_20_gram48_run : box23860_20_gram47_left.bind (run row23860Orientation.signs 3 0x738570325310) = box23860_20_gram48_run0 :=
  box23860_20_gram48_run0_eq

private def box23860_20_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram48_run0 0 0 1 11 (103296592444767) false).map Grid.toRows)
private def box23860_20_gram48_left : Option (Grid 12) := box23860_20_gram48_leftRows.map Grid.ofRows
private theorem box23860_20_gram48_left_eq : splitChild? row23860Orientation.signs box23860_20_gram48_run0 0 0 1 11 (103296592444767) false = box23860_20_gram48_left := by decide +kernel

private def box23860_20_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram48_run0 0 0 1 11 (103296592444767) true).map Grid.toRows)
private def box23860_20_gram48_right : Option (Grid 12) := box23860_20_gram48_rightRows.map Grid.ofRows
private theorem box23860_20_gram48_right_eq : splitChild? row23860Orientation.signs box23860_20_gram48_run0 0 0 1 11 (103296592444767) true = box23860_20_gram48_right := by decide +kernel

private def box23860_20_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram48_left.bind (run row23860Orientation.signs 3 0x4310405154b1))).map Grid.toRows)
private def box23860_20_gram49_run0 : Option (Grid 12) := box23860_20_gram49_run0Rows.map Grid.ofRows
private theorem box23860_20_gram49_run0_eq : (box23860_20_gram48_left.bind (run row23860Orientation.signs 3 0x4310405154b1)) = box23860_20_gram49_run0 := by decide +kernel

private theorem box23860_20_gram49_run : box23860_20_gram48_left.bind (run row23860Orientation.signs 3 0x4310405154b1) = box23860_20_gram49_run0 :=
  box23860_20_gram49_run0_eq

private def box23860_20_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram49_run0 0 0 0 5 (176928170969642) false).map Grid.toRows)
private def box23860_20_gram49_left : Option (Grid 12) := box23860_20_gram49_leftRows.map Grid.ofRows
private theorem box23860_20_gram49_left_eq : splitChild? row23860Orientation.signs box23860_20_gram49_run0 0 0 0 5 (176928170969642) false = box23860_20_gram49_left := by decide +kernel

private def box23860_20_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram49_run0 0 0 0 5 (176928170969642) true).map Grid.toRows)
private def box23860_20_gram49_right : Option (Grid 12) := box23860_20_gram49_rightRows.map Grid.ofRows
private theorem box23860_20_gram49_right_eq : splitChild? row23860Orientation.signs box23860_20_gram49_run0 0 0 0 5 (176928170969642) true = box23860_20_gram49_right := by decide +kernel

private def box23860_20_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram49_left.bind (run row23860Orientation.signs 32 0x7385954095b6a394a2437532813271324251b96094602130712032107385a3948253425370536052753264b0946065402130321073856052753264b06540213032107385a5b4ba64605264b06540614021304310321060524351b0514051215065405310))).map Grid.toRows)
private def box23860_20_gram50_run0 : Option (Grid 12) := box23860_20_gram50_run0Rows.map Grid.ofRows
private theorem box23860_20_gram50_run0_eq : (box23860_20_gram49_left.bind (run row23860Orientation.signs 32 0x7385954095b6a394a2437532813271324251b96094602130712032107385a3948253425370536052753264b0946065402130321073856052753264b06540213032107385a5b4ba64605264b06540614021304310321060524351b0514051215065405310)) = box23860_20_gram50_run0 := by decide +kernel

private def box23860_20_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram50_run0.bind (run row23860Orientation.signs 18 0x7385954095b6a394a2437532813271324251b96094602130712032107385a39482534253))).map Grid.toRows)
private def box23860_20_gram50_run32 : Option (Grid 12) := box23860_20_gram50_run32Rows.map Grid.ofRows
private theorem box23860_20_gram50_run32_eq : (box23860_20_gram50_run0.bind (run row23860Orientation.signs 18 0x7385954095b6a394a2437532813271324251b96094602130712032107385a39482534253)) = box23860_20_gram50_run32 := by decide +kernel

private theorem box23860_20_gram50_run : box23860_20_gram49_left.bind (run row23860Orientation.signs 50 0x7385954095b6a394a2437532813271324251b96094602130712032107385a3948253425370536052753264b0946065402130321073856052753264b06540213032107385a5b4ba64605264b06540614021304310321060524351b0514051215065405310) = box23860_20_gram50_run32 :=
  run_from_eq row23860Orientation.signs 32 18 0x7385954095b6a394a2437532813271324251b96094602130712032107385a3948253425370536052753264b0946065402130321073856052753264b06540213032107385a5b4ba64605264b06540614021304310321060524351b0514051215065405310 box23860_20_gram50_run0_eq (box23860_20_gram50_run32_eq)

private def box23860_20_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram50_run32 0 0 1 11 (97661530046158) false).map Grid.toRows)
private def box23860_20_gram50_left : Option (Grid 12) := box23860_20_gram50_leftRows.map Grid.ofRows
private theorem box23860_20_gram50_left_eq : splitChild? row23860Orientation.signs box23860_20_gram50_run32 0 0 1 11 (97661530046158) false = box23860_20_gram50_left := by decide +kernel

private def box23860_20_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram50_run32 0 0 1 11 (97661530046158) true).map Grid.toRows)
private def box23860_20_gram50_right : Option (Grid 12) := box23860_20_gram50_rightRows.map Grid.ofRows
private theorem box23860_20_gram50_right_eq : splitChild? row23860Orientation.signs box23860_20_gram50_run32 0 0 1 11 (97661530046158) true = box23860_20_gram50_right := by decide +kernel

private def box23860_20_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram50_left.bind (run row23860Orientation.signs 32 0x74a994a797a59753a543a372753294607420431074a994a795b697a5a395738595b39753a543a2436042753285b1435142514051b9607420b310a395738595b342538153a543753285b154b1b351b051))).map Grid.toRows)
private def box23860_20_gram51_run0 : Option (Grid 12) := box23860_20_gram51_run0Rows.map Grid.ofRows
private theorem box23860_20_gram51_run0_eq : (box23860_20_gram50_left.bind (run row23860Orientation.signs 32 0x74a994a797a59753a543a372753294607420431074a994a795b697a5a395738595b39753a543a2436042753285b1435142514051b9607420b310a395738595b342538153a543753285b154b1b351b051)) = box23860_20_gram51_run0 := by decide +kernel

private def box23860_20_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram51_run0.bind (run row23860Orientation.signs 8 0x74a994a797a59753a543a37275329460))).map Grid.toRows)
private def box23860_20_gram51_run32 : Option (Grid 12) := box23860_20_gram51_run32Rows.map Grid.ofRows
private theorem box23860_20_gram51_run32_eq : (box23860_20_gram51_run0.bind (run row23860Orientation.signs 8 0x74a994a797a59753a543a37275329460)) = box23860_20_gram51_run32 := by decide +kernel

private theorem box23860_20_gram51_run : box23860_20_gram50_left.bind (run row23860Orientation.signs 40 0x74a994a797a59753a543a372753294607420431074a994a795b697a5a395738595b39753a543a2436042753285b1435142514051b9607420b310a395738595b342538153a543753285b154b1b351b051) = box23860_20_gram51_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x74a994a797a59753a543a372753294607420431074a994a795b697a5a395738595b39753a543a2436042753285b1435142514051b9607420b310a395738595b342538153a543753285b154b1b351b051 box23860_20_gram51_run0_eq (box23860_20_gram51_run32_eq)

def box23860_20_gram51 : Tree 12 := .close 40 0x74a994a797a59753a543a372753294607420431074a994a795b697a5a395738595b39753a543a2436042753285b1435142514051b9607420b310a395738595b342538153a543753285b154b1b351b051
private theorem box23860_20_gram51_checked : box23860_20_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram50_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram51_run (by decide +kernel)

private def box23860_20_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram50_right.bind (run row23860Orientation.signs 32 0x5397957697a573a5a39573859753a54395437642753285b16541762164b061b04310a3b974a994a795b697a5a3957385a375975342538153a543753285b143514251405194b0b960ba407420b310a395738595b342538153a543a0726052753285b165b154b1b351b05161b0))).map Grid.toRows)
private def box23860_20_gram52_run0 : Option (Grid 12) := box23860_20_gram52_run0Rows.map Grid.ofRows
private theorem box23860_20_gram52_run0_eq : (box23860_20_gram50_right.bind (run row23860Orientation.signs 32 0x5397957697a573a5a39573859753a54395437642753285b16541762164b061b04310a3b974a994a795b697a5a3957385a375975342538153a543753285b143514251405194b0b960ba407420b310a395738595b342538153a543a0726052753285b165b154b1b351b05161b0)) = box23860_20_gram52_run0 := by decide +kernel

private def box23860_20_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram52_run0.bind (run row23860Orientation.signs 22 0x5397957697a573a5a39573859753a54395437642753285b16541762164b061b04310a3b974a994a795b697a5))).map Grid.toRows)
private def box23860_20_gram52_run32 : Option (Grid 12) := box23860_20_gram52_run32Rows.map Grid.ofRows
private theorem box23860_20_gram52_run32_eq : (box23860_20_gram52_run0.bind (run row23860Orientation.signs 22 0x5397957697a573a5a39573859753a54395437642753285b16541762164b061b04310a3b974a994a795b697a5)) = box23860_20_gram52_run32 := by decide +kernel

private theorem box23860_20_gram52_run : box23860_20_gram50_right.bind (run row23860Orientation.signs 54 0x5397957697a573a5a39573859753a54395437642753285b16541762164b061b04310a3b974a994a795b697a5a3957385a375975342538153a543753285b143514251405194b0b960ba407420b310a395738595b342538153a543a0726052753285b165b154b1b351b05161b0) = box23860_20_gram52_run32 :=
  run_from_eq row23860Orientation.signs 32 22 0x5397957697a573a5a39573859753a54395437642753285b16541762164b061b04310a3b974a994a795b697a5a3957385a375975342538153a543753285b143514251405194b0b960ba407420b310a395738595b342538153a543a0726052753285b165b154b1b351b05161b0 box23860_20_gram52_run0_eq (box23860_20_gram52_run32_eq)

def box23860_20_gram52 : Tree 12 := .close 54 0x5397957697a573a5a39573859753a54395437642753285b16541762164b061b04310a3b974a994a795b697a5a3957385a375975342538153a543753285b143514251405194b0b960ba407420b310a395738595b342538153a543a0726052753285b165b154b1b351b05161b0
private theorem box23860_20_gram52_checked : box23860_20_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram50_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram52_run (by decide +kernel)

def box23860_20_gram50 : Tree 12 := .split 50 0x7385954095b6a394a2437532813271324251b96094602130712032107385a3948253425370536052753264b0946065402130321073856052753264b06540213032107385a5b4ba64605264b06540614021304310321060524351b0514051215065405310 1 11 (97661530046158) box23860_20_gram51 box23860_20_gram52
private theorem box23860_20_gram50_checked : box23860_20_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram49_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram50_run box23860_20_gram50_left_eq box23860_20_gram50_right_eq box23860_20_gram51_checked box23860_20_gram52_checked

private def box23860_20_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram49_right.bind (run row23860Orientation.signs 15 0xa372a5b4a243a3726540321073854253a243a37243514251325021505310))).map Grid.toRows)
private def box23860_20_gram53_run0 : Option (Grid 12) := box23860_20_gram53_run0Rows.map Grid.ofRows
private theorem box23860_20_gram53_run0_eq : (box23860_20_gram49_right.bind (run row23860Orientation.signs 15 0xa372a5b4a243a3726540321073854253a243a37243514251325021505310)) = box23860_20_gram53_run0 := by decide +kernel

private theorem box23860_20_gram53_run : box23860_20_gram49_right.bind (run row23860Orientation.signs 15 0xa372a5b4a243a3726540321073854253a243a37243514251325021505310) = box23860_20_gram53_run0 :=
  box23860_20_gram53_run0_eq

private def box23860_20_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram53_run0 0 0 1 11 (97661530046158) false).map Grid.toRows)
private def box23860_20_gram53_left : Option (Grid 12) := box23860_20_gram53_leftRows.map Grid.ofRows
private theorem box23860_20_gram53_left_eq : splitChild? row23860Orientation.signs box23860_20_gram53_run0 0 0 1 11 (97661530046158) false = box23860_20_gram53_left := by decide +kernel

private def box23860_20_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram53_run0 0 0 1 11 (97661530046158) true).map Grid.toRows)
private def box23860_20_gram53_right : Option (Grid 12) := box23860_20_gram53_rightRows.map Grid.ofRows
private theorem box23860_20_gram53_right_eq : splitChild? row23860Orientation.signs box23860_20_gram53_run0 0 0 1 11 (97661530046158) true = box23860_20_gram53_right := by decide +kernel

private def box23860_20_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram53_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a875a853a5437532ba40a6406340a3b9a0b9a3967385a072753264b0a690b960ba40a6407385a094a243a043a07260427532a3944253a24394b0634032407385a3944253705375324351405194b064b0b960b3107385605285b154b1b051))).map Grid.toRows)
private def box23860_20_gram54_run0 : Option (Grid 12) := box23860_20_gram54_run0Rows.map Grid.ofRows
private theorem box23860_20_gram54_run0_eq : (box23860_20_gram53_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a875a853a5437532ba40a6406340a3b9a0b9a3967385a072753264b0a690b960ba40a6407385a094a243a043a07260427532a3944253a24394b0634032407385a3944253705375324351405194b064b0b960b3107385605285b154b1b051)) = box23860_20_gram54_run0 := by decide +kernel

private def box23860_20_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram54_run0.bind (run row23860Orientation.signs 17 0x63a9a3b8a875a853a5437532ba40a6406340a3b9a0b9a3967385a072753264b0a690))).map Grid.toRows)
private def box23860_20_gram54_run32 : Option (Grid 12) := box23860_20_gram54_run32Rows.map Grid.ofRows
private theorem box23860_20_gram54_run32_eq : (box23860_20_gram54_run0.bind (run row23860Orientation.signs 17 0x63a9a3b8a875a853a5437532ba40a6406340a3b9a0b9a3967385a072753264b0a690)) = box23860_20_gram54_run32 := by decide +kernel

private theorem box23860_20_gram54_run : box23860_20_gram53_left.bind (run row23860Orientation.signs 49 0x63a9a3b8a875a853a5437532ba40a6406340a3b9a0b9a3967385a072753264b0a690b960ba40a6407385a094a243a043a07260427532a3944253a24394b0634032407385a3944253705375324351405194b064b0b960b3107385605285b154b1b051) = box23860_20_gram54_run32 :=
  run_from_eq row23860Orientation.signs 32 17 0x63a9a3b8a875a853a5437532ba40a6406340a3b9a0b9a3967385a072753264b0a690b960ba40a6407385a094a243a043a07260427532a3944253a24394b0634032407385a3944253705375324351405194b064b0b960b3107385605285b154b1b051 box23860_20_gram54_run0_eq (box23860_20_gram54_run32_eq)

def box23860_20_gram54 : Tree 12 := .close 49 0x63a9a3b8a875a853a5437532ba40a6406340a3b9a0b9a3967385a072753264b0a690b960ba40a6407385a094a243a043a07260427532a3944253a24394b0634032407385a3944253705375324351405194b064b0b960b3107385605285b154b1b051
private theorem box23860_20_gram54_checked : box23860_20_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram53_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram54_run (by decide +kernel)

private def box23860_20_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram53_right.bind (run row23860Orientation.signs 32 0x613063a9a3b8a875a543634260427532ba40a640a3b9a0b9a3957385a3754253a543a072753264b0b960ba4095b6a3957385a543a243a07260427532b9609540324095b67385a39442537053a243604275324351405194b064b0b960b31061b5738542536052753285b154b1b051))).map Grid.toRows)
private def box23860_20_gram55_run0 : Option (Grid 12) := box23860_20_gram55_run0Rows.map Grid.ofRows
private theorem box23860_20_gram55_run0_eq : (box23860_20_gram53_right.bind (run row23860Orientation.signs 32 0x613063a9a3b8a875a543634260427532ba40a640a3b9a0b9a3957385a3754253a543a072753264b0b960ba4095b6a3957385a543a243a07260427532b9609540324095b67385a39442537053a243604275324351405194b064b0b960b31061b5738542536052753285b154b1b051)) = box23860_20_gram55_run0 := by decide +kernel

private def box23860_20_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram55_run0.bind (run row23860Orientation.signs 23 0x613063a9a3b8a875a543634260427532ba40a640a3b9a0b9a3957385a3754253a543a072753264b0b960ba4095b6))).map Grid.toRows)
private def box23860_20_gram55_run32 : Option (Grid 12) := box23860_20_gram55_run32Rows.map Grid.ofRows
private theorem box23860_20_gram55_run32_eq : (box23860_20_gram55_run0.bind (run row23860Orientation.signs 23 0x613063a9a3b8a875a543634260427532ba40a640a3b9a0b9a3957385a3754253a543a072753264b0b960ba4095b6)) = box23860_20_gram55_run32 := by decide +kernel

private theorem box23860_20_gram55_run : box23860_20_gram53_right.bind (run row23860Orientation.signs 55 0x613063a9a3b8a875a543634260427532ba40a640a3b9a0b9a3957385a3754253a543a072753264b0b960ba4095b6a3957385a543a243a07260427532b9609540324095b67385a39442537053a243604275324351405194b064b0b960b31061b5738542536052753285b154b1b051) = box23860_20_gram55_run32 :=
  run_from_eq row23860Orientation.signs 32 23 0x613063a9a3b8a875a543634260427532ba40a640a3b9a0b9a3957385a3754253a543a072753264b0b960ba4095b6a3957385a543a243a07260427532b9609540324095b67385a39442537053a243604275324351405194b064b0b960b31061b5738542536052753285b154b1b051 box23860_20_gram55_run0_eq (box23860_20_gram55_run32_eq)

def box23860_20_gram55 : Tree 12 := .close 55 0x613063a9a3b8a875a543634260427532ba40a640a3b9a0b9a3957385a3754253a543a072753264b0b960ba4095b6a3957385a543a243a07260427532b9609540324095b67385a39442537053a243604275324351405194b064b0b960b31061b5738542536052753285b154b1b051
private theorem box23860_20_gram55_checked : box23860_20_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram53_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram55_run (by decide +kernel)

def box23860_20_gram53 : Tree 12 := .split 15 0xa372a5b4a243a3726540321073854253a243a37243514251325021505310 1 11 (97661530046158) box23860_20_gram54 box23860_20_gram55
private theorem box23860_20_gram53_checked : box23860_20_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram49_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram53_run box23860_20_gram53_left_eq box23860_20_gram53_right_eq box23860_20_gram54_checked box23860_20_gram55_checked

def box23860_20_gram49 : Tree 12 := .split 3 0x4310405154b1 0 5 (176928170969642) box23860_20_gram50 box23860_20_gram53
private theorem box23860_20_gram49_checked : box23860_20_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram48_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram49_run box23860_20_gram49_left_eq box23860_20_gram49_right_eq box23860_20_gram50_checked box23860_20_gram53_checked

private def box23860_20_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram48_right.bind (run row23860Orientation.signs 18 0xa5b4ba6460527681654164b095b686b161b0b9604310605240516540712061b554b1b051))).map Grid.toRows)
private def box23860_20_gram56_run0 : Option (Grid 12) := box23860_20_gram56_run0Rows.map Grid.ofRows
private theorem box23860_20_gram56_run0_eq : (box23860_20_gram48_right.bind (run row23860Orientation.signs 18 0xa5b4ba6460527681654164b095b686b161b0b9604310605240516540712061b554b1b051)) = box23860_20_gram56_run0 := by decide +kernel

private theorem box23860_20_gram56_run : box23860_20_gram48_right.bind (run row23860Orientation.signs 18 0xa5b4ba6460527681654164b095b686b161b0b9604310605240516540712061b554b1b051) = box23860_20_gram56_run0 :=
  box23860_20_gram56_run0_eq

private def box23860_20_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram56_run0 0 0 0 5 (176928170969642) false).map Grid.toRows)
private def box23860_20_gram56_left : Option (Grid 12) := box23860_20_gram56_leftRows.map Grid.ofRows
private theorem box23860_20_gram56_left_eq : splitChild? row23860Orientation.signs box23860_20_gram56_run0 0 0 0 5 (176928170969642) false = box23860_20_gram56_left := by decide +kernel

private def box23860_20_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram56_run0 0 0 0 5 (176928170969642) true).map Grid.toRows)
private def box23860_20_gram56_right : Option (Grid 12) := box23860_20_gram56_rightRows.map Grid.ofRows
private theorem box23860_20_gram56_right_eq : splitChild? row23860Orientation.signs box23860_20_gram56_run0 0 0 0 5 (176928170969642) true = box23860_20_gram56_right := by decide +kernel

private def box23860_20_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram56_left.bind (run row23860Orientation.signs 32 0x76a4a69363527642742074a963a994a797a5a395a675a375a543a532753242517621321095b6a3957385a37595b39753a543a243753271326541432161b0b96094604260a640213074207120321095b6a3957385a39495b3a543a372a0726052753294b064b0b960956065402130321073857053a243a3726052b35143514251b05140513250215065405310))).map Grid.toRows)
private def box23860_20_gram57_run0 : Option (Grid 12) := box23860_20_gram57_run0Rows.map Grid.ofRows
private theorem box23860_20_gram57_run0_eq : (box23860_20_gram56_left.bind (run row23860Orientation.signs 32 0x76a4a69363527642742074a963a994a797a5a395a675a375a543a532753242517621321095b6a3957385a37595b39753a543a243753271326541432161b0b96094604260a640213074207120321095b6a3957385a39495b3a543a372a0726052753294b064b0b960956065402130321073857053a243a3726052b35143514251b05140513250215065405310)) = box23860_20_gram57_run0 := by decide +kernel

private def box23860_20_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram57_run0.bind (run row23860Orientation.signs 32 0x76a4a69363527642742074a963a994a797a5a395a675a375a543a532753242517621321095b6a3957385a37595b39753a543a243753271326541432161b0b96094604260a640213074207120))).map Grid.toRows)
private def box23860_20_gram57_run32 : Option (Grid 12) := box23860_20_gram57_run32Rows.map Grid.ofRows
private theorem box23860_20_gram57_run32_eq : (box23860_20_gram57_run0.bind (run row23860Orientation.signs 32 0x76a4a69363527642742074a963a994a797a5a395a675a375a543a532753242517621321095b6a3957385a37595b39753a543a243753271326541432161b0b96094604260a640213074207120)) = box23860_20_gram57_run32 := by decide +kernel

private def box23860_20_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram57_run32.bind (run row23860Orientation.signs 6 0x76a4a69363527642742074a9))).map Grid.toRows)
private def box23860_20_gram57_run64 : Option (Grid 12) := box23860_20_gram57_run64Rows.map Grid.ofRows
private theorem box23860_20_gram57_run64_eq : (box23860_20_gram57_run32.bind (run row23860Orientation.signs 6 0x76a4a69363527642742074a9)) = box23860_20_gram57_run64 := by decide +kernel

private theorem box23860_20_gram57_run : box23860_20_gram56_left.bind (run row23860Orientation.signs 70 0x76a4a69363527642742074a963a994a797a5a395a675a375a543a532753242517621321095b6a3957385a37595b39753a543a243753271326541432161b0b96094604260a640213074207120321095b6a3957385a39495b3a543a372a0726052753294b064b0b960956065402130321073857053a243a3726052b35143514251b05140513250215065405310) = box23860_20_gram57_run64 :=
  run_from_eq row23860Orientation.signs 32 38 0x76a4a69363527642742074a963a994a797a5a395a675a375a543a532753242517621321095b6a3957385a37595b39753a543a243753271326541432161b0b96094604260a640213074207120321095b6a3957385a39495b3a543a372a0726052753294b064b0b960956065402130321073857053a243a3726052b35143514251b05140513250215065405310 box23860_20_gram57_run0_eq (run_from_eq row23860Orientation.signs 32 6 0x76a4a69363527642742074a963a994a797a5a395a675a375a543a532753242517621321095b6a3957385a37595b39753a543a243753271326541432161b0b96094604260a640213074207120 box23860_20_gram57_run32_eq (box23860_20_gram57_run64_eq))

def box23860_20_gram57 : Tree 12 := .close 70 0x76a4a69363527642742074a963a994a797a5a395a675a375a543a532753242517621321095b6a3957385a37595b39753a543a243753271326541432161b0b96094604260a640213074207120321095b6a3957385a39495b3a543a372a0726052753294b064b0b960956065402130321073857053a243a3726052b35143514251b05140513250215065405310
private theorem box23860_20_gram57_checked : box23860_20_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram56_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram57_run (by decide +kernel)

private def box23860_20_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram56_right.bind (run row23860Orientation.signs 32 0x60a770a5a5b4a09490649043a0726052a5327532653294b094a064a0ba90a690b960ba40a3b9a0b963a973a590a4a253a5439043a072a53294b0b9a094a0ba40a640a340a3b990a4a24376a2a072ba40a3b9a243a043a072a690b9604260ba40a240a3b9a396a640a0b9a072ba40a243a07260526541a394a24394b064b061b0b9604260a3944253705363526052654194b064b061b0b960321073856052b3514351b0514051215065405310))).map Grid.toRows)
private def box23860_20_gram58_run0 : Option (Grid 12) := box23860_20_gram58_run0Rows.map Grid.ofRows
private theorem box23860_20_gram58_run0_eq : (box23860_20_gram56_right.bind (run row23860Orientation.signs 32 0x60a770a5a5b4a09490649043a0726052a5327532653294b094a064a0ba90a690b960ba40a3b9a0b963a973a590a4a253a5439043a072a53294b0b9a094a0ba40a640a340a3b990a4a24376a2a072ba40a3b9a243a043a072a690b9604260ba40a240a3b9a396a640a0b9a072ba40a243a07260526541a394a24394b064b061b0b9604260a3944253705363526052654194b064b061b0b960321073856052b3514351b0514051215065405310)) = box23860_20_gram58_run0 := by decide +kernel

private def box23860_20_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram58_run0.bind (run row23860Orientation.signs 32 0x60a770a5a5b4a09490649043a0726052a5327532653294b094a064a0ba90a690b960ba40a3b9a0b963a973a590a4a253a5439043a072a53294b0b9a094a0ba40a640a340a3b990a4a24376a2a072ba40a3b9a243a043a072a690b9604260ba40a240a3b9a396a640a0b9a072))).map Grid.toRows)
private def box23860_20_gram58_run32 : Option (Grid 12) := box23860_20_gram58_run32Rows.map Grid.ofRows
private theorem box23860_20_gram58_run32_eq : (box23860_20_gram58_run0.bind (run row23860Orientation.signs 32 0x60a770a5a5b4a09490649043a0726052a5327532653294b094a064a0ba90a690b960ba40a3b9a0b963a973a590a4a253a5439043a072a53294b0b9a094a0ba40a640a340a3b990a4a24376a2a072ba40a3b9a243a043a072a690b9604260ba40a240a3b9a396a640a0b9a072)) = box23860_20_gram58_run32 := by decide +kernel

private def box23860_20_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram58_run32.bind (run row23860Orientation.signs 22 0x60a770a5a5b4a09490649043a0726052a5327532653294b094a064a0ba90a690b960ba40a3b9a0b963a973a5))).map Grid.toRows)
private def box23860_20_gram58_run64 : Option (Grid 12) := box23860_20_gram58_run64Rows.map Grid.ofRows
private theorem box23860_20_gram58_run64_eq : (box23860_20_gram58_run32.bind (run row23860Orientation.signs 22 0x60a770a5a5b4a09490649043a0726052a5327532653294b094a064a0ba90a690b960ba40a3b9a0b963a973a5)) = box23860_20_gram58_run64 := by decide +kernel

private theorem box23860_20_gram58_run : box23860_20_gram56_right.bind (run row23860Orientation.signs 86 0x60a770a5a5b4a09490649043a0726052a5327532653294b094a064a0ba90a690b960ba40a3b9a0b963a973a590a4a253a5439043a072a53294b0b9a094a0ba40a640a340a3b990a4a24376a2a072ba40a3b9a243a043a072a690b9604260ba40a240a3b9a396a640a0b9a072ba40a243a07260526541a394a24394b064b061b0b9604260a3944253705363526052654194b064b061b0b960321073856052b3514351b0514051215065405310) = box23860_20_gram58_run64 :=
  run_from_eq row23860Orientation.signs 32 54 0x60a770a5a5b4a09490649043a0726052a5327532653294b094a064a0ba90a690b960ba40a3b9a0b963a973a590a4a253a5439043a072a53294b0b9a094a0ba40a640a340a3b990a4a24376a2a072ba40a3b9a243a043a072a690b9604260ba40a240a3b9a396a640a0b9a072ba40a243a07260526541a394a24394b064b061b0b9604260a3944253705363526052654194b064b061b0b960321073856052b3514351b0514051215065405310 box23860_20_gram58_run0_eq (run_from_eq row23860Orientation.signs 32 22 0x60a770a5a5b4a09490649043a0726052a5327532653294b094a064a0ba90a690b960ba40a3b9a0b963a973a590a4a253a5439043a072a53294b0b9a094a0ba40a640a340a3b990a4a24376a2a072ba40a3b9a243a043a072a690b9604260ba40a240a3b9a396a640a0b9a072 box23860_20_gram58_run32_eq (box23860_20_gram58_run64_eq))

def box23860_20_gram58 : Tree 12 := .close 86 0x60a770a5a5b4a09490649043a0726052a5327532653294b094a064a0ba90a690b960ba40a3b9a0b963a973a590a4a253a5439043a072a53294b0b9a094a0ba40a640a340a3b990a4a24376a2a072ba40a3b9a243a043a072a690b9604260ba40a240a3b9a396a640a0b9a072ba40a243a07260526541a394a24394b064b061b0b9604260a3944253705363526052654194b064b061b0b960321073856052b3514351b0514051215065405310
private theorem box23860_20_gram58_checked : box23860_20_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram56_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram58_run (by decide +kernel)

def box23860_20_gram56 : Tree 12 := .split 18 0xa5b4ba6460527681654164b095b686b161b0b9604310605240516540712061b554b1b051 0 5 (176928170969642) box23860_20_gram57 box23860_20_gram58
private theorem box23860_20_gram56_checked : box23860_20_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram48_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram56_run box23860_20_gram56_left_eq box23860_20_gram56_right_eq box23860_20_gram57_checked box23860_20_gram58_checked

def box23860_20_gram48 : Tree 12 := .split 3 0x738570325310 1 11 (103296592444767) box23860_20_gram49 box23860_20_gram56
theorem box23860_20_gram48_checked : box23860_20_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram47_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram48_run box23860_20_gram48_left_eq box23860_20_gram48_right_eq box23860_20_gram49_checked box23860_20_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
