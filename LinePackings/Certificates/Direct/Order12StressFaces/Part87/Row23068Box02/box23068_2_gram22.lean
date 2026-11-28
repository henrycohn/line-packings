module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box02.Bounds

/-! # Gram checks for row 23068 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram0_right.bind (run row23068Orientation.signs 21 0x85b1502121303210b185215385b121303210215321303210b18521532130321021537032ba8121303210))).map Grid.toRows)
private def box23068_2_gram22_run0 : Option (Grid 12) := box23068_2_gram22_run0Rows.map Grid.ofRows
private theorem box23068_2_gram22_run0_eq : (box23068_2_gram0_right.bind (run row23068Orientation.signs 21 0x85b1502121303210b185215385b121303210215321303210b18521532130321021537032ba8121303210)) = box23068_2_gram22_run0 := by decide +kernel

private theorem box23068_2_gram22_run : box23068_2_gram0_right.bind (run row23068Orientation.signs 21 0x85b1502121303210b185215385b121303210215321303210b18521532130321021537032ba8121303210) = box23068_2_gram22_run0 :=
  box23068_2_gram22_run0_eq

private def box23068_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram22_run0 0 0 0 5 (161737370168327) false).map Grid.toRows)
private def box23068_2_gram22_left : Option (Grid 12) := box23068_2_gram22_leftRows.map Grid.ofRows
private theorem box23068_2_gram22_left_eq : splitChild? row23068Orientation.signs box23068_2_gram22_run0 0 0 0 5 (161737370168327) false = box23068_2_gram22_left := by decide +kernel

private def box23068_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram22_run0 0 0 0 5 (161737370168327) true).map Grid.toRows)
private def box23068_2_gram22_right : Option (Grid 12) := box23068_2_gram22_rightRows.map Grid.ofRows
private theorem box23068_2_gram22_right_eq : splitChild? row23068Orientation.signs box23068_2_gram22_run0 0 0 0 5 (161737370168327) true = box23068_2_gram22_right := by decide +kernel

private def box23068_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram22_left.bind (run row23068Orientation.signs 32 0xb083b0538053b382b352803285b182b1b281b261b251823180315321215021305320321082b581b5b185615285b1b261b251853150212150213053203210b185615285315021215021306510531032106052502161b0657021502130321061b57053b0515021215065405310))).map Grid.toRows)
private def box23068_2_gram23_run0 : Option (Grid 12) := box23068_2_gram23_run0Rows.map Grid.ofRows
private theorem box23068_2_gram23_run0_eq : (box23068_2_gram22_left.bind (run row23068Orientation.signs 32 0xb083b0538053b382b352803285b182b1b281b261b251823180315321215021305320321082b581b5b185615285b1b261b251853150212150213053203210b185615285315021215021306510531032106052502161b0657021502130321061b57053b0515021215065405310)) = box23068_2_gram23_run0 := by decide +kernel

private def box23068_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram23_run0.bind (run row23068Orientation.signs 22 0xb083b0538053b382b352803285b182b1b281b261b251823180315321215021305320321082b581b5b1856152))).map Grid.toRows)
private def box23068_2_gram23_run32 : Option (Grid 12) := box23068_2_gram23_run32Rows.map Grid.ofRows
private theorem box23068_2_gram23_run32_eq : (box23068_2_gram23_run0.bind (run row23068Orientation.signs 22 0xb083b0538053b382b352803285b182b1b281b261b251823180315321215021305320321082b581b5b1856152)) = box23068_2_gram23_run32 := by decide +kernel

private theorem box23068_2_gram23_run : box23068_2_gram22_left.bind (run row23068Orientation.signs 54 0xb083b0538053b382b352803285b182b1b281b261b251823180315321215021305320321082b581b5b185615285b1b261b251853150212150213053203210b185615285315021215021306510531032106052502161b0657021502130321061b57053b0515021215065405310) = box23068_2_gram23_run32 :=
  run_from_eq row23068Orientation.signs 32 22 0xb083b0538053b382b352803285b182b1b281b261b251823180315321215021305320321082b581b5b185615285b1b261b251853150212150213053203210b185615285315021215021306510531032106052502161b0657021502130321061b57053b0515021215065405310 box23068_2_gram23_run0_eq (box23068_2_gram23_run32_eq)

def box23068_2_gram23 : Tree 12 := .close 54 0xb083b0538053b382b352803285b182b1b281b261b251823180315321215021305320321082b581b5b185615285b1b261b251853150212150213053203210b185615285315021215021306510531032106052502161b0657021502130321061b57053b0515021215065405310
private theorem box23068_2_gram23_checked : box23068_2_gram23.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box23068_2_gram23_run (by decide +kernel)

private def box23068_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram22_right.bind (run row23068Orientation.signs 6 0x917375327132321021535310))).map Grid.toRows)
private def box23068_2_gram24_run0 : Option (Grid 12) := box23068_2_gram24_run0Rows.map Grid.ofRows
private theorem box23068_2_gram24_run0_eq : (box23068_2_gram22_right.bind (run row23068Orientation.signs 6 0x917375327132321021535310)) = box23068_2_gram24_run0 := by decide +kernel

private theorem box23068_2_gram24_run : box23068_2_gram22_right.bind (run row23068Orientation.signs 6 0x917375327132321021535310) = box23068_2_gram24_run0 :=
  box23068_2_gram24_run0_eq

private def box23068_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram24_run0 0 0 1 11 (109239541659686) false).map Grid.toRows)
private def box23068_2_gram24_left : Option (Grid 12) := box23068_2_gram24_leftRows.map Grid.ofRows
private theorem box23068_2_gram24_left_eq : splitChild? row23068Orientation.signs box23068_2_gram24_run0 0 0 1 11 (109239541659686) false = box23068_2_gram24_left := by decide +kernel

private def box23068_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram24_run0 0 0 1 11 (109239541659686) true).map Grid.toRows)
private def box23068_2_gram24_right : Option (Grid 12) := box23068_2_gram24_rightRows.map Grid.ofRows
private theorem box23068_2_gram24_right_eq : splitChild? row23068Orientation.signs box23068_2_gram24_run0 0 0 1 11 (109239541659686) true = box23068_2_gram24_right := by decide +kernel

private def box23068_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram24_left.bind (run row23068Orientation.signs 3 0xa184843085b1))).map Grid.toRows)
private def box23068_2_gram25_run0 : Option (Grid 12) := box23068_2_gram25_run0Rows.map Grid.ofRows
private theorem box23068_2_gram25_run0_eq : (box23068_2_gram24_left.bind (run row23068Orientation.signs 3 0xa184843085b1)) = box23068_2_gram25_run0 := by decide +kernel

private theorem box23068_2_gram25_run : box23068_2_gram24_left.bind (run row23068Orientation.signs 3 0xa184843085b1) = box23068_2_gram25_run0 :=
  box23068_2_gram25_run0_eq

private def box23068_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram25_run0 0 0 0 5 (183316780513819) false).map Grid.toRows)
private def box23068_2_gram25_left : Option (Grid 12) := box23068_2_gram25_leftRows.map Grid.ofRows
private theorem box23068_2_gram25_left_eq : splitChild? row23068Orientation.signs box23068_2_gram25_run0 0 0 0 5 (183316780513819) false = box23068_2_gram25_left := by decide +kernel

private def box23068_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram25_run0 0 0 0 5 (183316780513819) true).map Grid.toRows)
private def box23068_2_gram25_right : Option (Grid 12) := box23068_2_gram25_rightRows.map Grid.ofRows
private theorem box23068_2_gram25_right_eq : splitChild? row23068Orientation.signs box23068_2_gram25_run0 0 0 0 5 (183316780513819) true = box23068_2_gram25_right := by decide +kernel

private def box23068_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram25_left.bind (run row23068Orientation.signs 32 0xb7a87194875321537132b46074607640843021303210215375327032406164904390746091607640213032107094a184406161b0649084302130321061b52153b752605275322130762065103210215360526510b25161b02130321061b5b051805121505310))).map Grid.toRows)
private def box23068_2_gram26_run0 : Option (Grid 12) := box23068_2_gram26_run0Rows.map Grid.ofRows
private theorem box23068_2_gram26_run0_eq : (box23068_2_gram25_left.bind (run row23068Orientation.signs 32 0xb7a87194875321537132b46074607640843021303210215375327032406164904390746091607640213032107094a184406161b0649084302130321061b52153b752605275322130762065103210215360526510b25161b02130321061b5b051805121505310)) = box23068_2_gram26_run0 := by decide +kernel

private def box23068_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram26_run0.bind (run row23068Orientation.signs 19 0xb7a87194875321537132b4607460764084302130321021537532703240616490439074609160))).map Grid.toRows)
private def box23068_2_gram26_run32 : Option (Grid 12) := box23068_2_gram26_run32Rows.map Grid.ofRows
private theorem box23068_2_gram26_run32_eq : (box23068_2_gram26_run0.bind (run row23068Orientation.signs 19 0xb7a87194875321537132b4607460764084302130321021537532703240616490439074609160)) = box23068_2_gram26_run32 := by decide +kernel

private theorem box23068_2_gram26_run : box23068_2_gram25_left.bind (run row23068Orientation.signs 51 0xb7a87194875321537132b46074607640843021303210215375327032406164904390746091607640213032107094a184406161b0649084302130321061b52153b752605275322130762065103210215360526510b25161b02130321061b5b051805121505310) = box23068_2_gram26_run32 :=
  run_from_eq row23068Orientation.signs 32 19 0xb7a87194875321537132b46074607640843021303210215375327032406164904390746091607640213032107094a184406161b0649084302130321061b52153b752605275322130762065103210215360526510b25161b02130321061b5b051805121505310 box23068_2_gram26_run0_eq (box23068_2_gram26_run32_eq)

private def box23068_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram26_run32 0 0 1 11 (94195037158044) false).map Grid.toRows)
private def box23068_2_gram26_left : Option (Grid 12) := box23068_2_gram26_leftRows.map Grid.ofRows
private theorem box23068_2_gram26_left_eq : splitChild? row23068Orientation.signs box23068_2_gram26_run32 0 0 1 11 (94195037158044) false = box23068_2_gram26_left := by decide +kernel

private def box23068_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram26_run32 0 0 1 11 (94195037158044) true).map Grid.toRows)
private def box23068_2_gram26_right : Option (Grid 12) := box23068_2_gram26_rightRows.map Grid.ofRows
private theorem box23068_2_gram26_right_eq : splitChild? row23068Orientation.signs box23068_2_gram26_run32 0 0 1 11 (94195037158044) true = box23068_2_gram26_right := by decide +kernel

private def box23068_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram26_left.bind (run row23068Orientation.signs 32 0x81b5817587a485a471a4a184a573a13274b154b1a5818461b7516490b460a3b8b7a874a884a7a1b4719487a3a27386b174b1ba7184614061b75191b061b0b960b460a3b8b7a861b57194a18487537532713286b185b184b174b1ba71b751b351b0512130b3103210))).map Grid.toRows)
private def box23068_2_gram27_run0 : Option (Grid 12) := box23068_2_gram27_run0Rows.map Grid.ofRows
private theorem box23068_2_gram27_run0_eq : (box23068_2_gram26_left.bind (run row23068Orientation.signs 32 0x81b5817587a485a471a4a184a573a13274b154b1a5818461b7516490b460a3b8b7a874a884a7a1b4719487a3a27386b174b1ba7184614061b75191b061b0b960b460a3b8b7a861b57194a18487537532713286b185b184b174b1ba71b751b351b0512130b3103210)) = box23068_2_gram27_run0 := by decide +kernel

private def box23068_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram27_run0.bind (run row23068Orientation.signs 20 0x81b5817587a485a471a4a184a573a13274b154b1a5818461b7516490b460a3b8b7a874a884a7a1b4))).map Grid.toRows)
private def box23068_2_gram27_run32 : Option (Grid 12) := box23068_2_gram27_run32Rows.map Grid.ofRows
private theorem box23068_2_gram27_run32_eq : (box23068_2_gram27_run0.bind (run row23068Orientation.signs 20 0x81b5817587a485a471a4a184a573a13274b154b1a5818461b7516490b460a3b8b7a874a884a7a1b4)) = box23068_2_gram27_run32 := by decide +kernel

private theorem box23068_2_gram27_run : box23068_2_gram26_left.bind (run row23068Orientation.signs 52 0x81b5817587a485a471a4a184a573a13274b154b1a5818461b7516490b460a3b8b7a874a884a7a1b4719487a3a27386b174b1ba7184614061b75191b061b0b960b460a3b8b7a861b57194a18487537532713286b185b184b174b1ba71b751b351b0512130b3103210) = box23068_2_gram27_run32 :=
  run_from_eq row23068Orientation.signs 32 20 0x81b5817587a485a471a4a184a573a13274b154b1a5818461b7516490b460a3b8b7a874a884a7a1b4719487a3a27386b174b1ba7184614061b75191b061b0b960b460a3b8b7a861b57194a18487537532713286b185b184b174b1ba71b751b351b0512130b3103210 box23068_2_gram27_run0_eq (box23068_2_gram27_run32_eq)

def box23068_2_gram27 : Tree 12 := .close 52 0x81b5817587a485a471a4a184a573a13274b154b1a5818461b7516490b460a3b8b7a874a884a7a1b4719487a3a27386b174b1ba7184614061b75191b061b0b960b460a3b8b7a861b57194a18487537532713286b185b184b174b1ba71b751b351b0512130b3103210
private theorem box23068_2_gram27_checked : box23068_2_gram27.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box23068_2_gram27_run (by decide +kernel)

private def box23068_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram26_right.bind (run row23068Orientation.signs 31 0xb18585a4a573a581846164905470a3b8a1b4709486b174b154b1ba714061b75161b0b460b7a861b57194a18485b184b174b1ba814061b751b351b05161b0))).map Grid.toRows)
private def box23068_2_gram28_run0 : Option (Grid 12) := box23068_2_gram28_run0Rows.map Grid.ofRows
private theorem box23068_2_gram28_run0_eq : (box23068_2_gram26_right.bind (run row23068Orientation.signs 31 0xb18585a4a573a581846164905470a3b8a1b4709486b174b154b1ba714061b75161b0b460b7a861b57194a18485b184b174b1ba814061b751b351b05161b0)) = box23068_2_gram28_run0 := by decide +kernel

private theorem box23068_2_gram28_run : box23068_2_gram26_right.bind (run row23068Orientation.signs 31 0xb18585a4a573a581846164905470a3b8a1b4709486b174b154b1ba714061b75161b0b460b7a861b57194a18485b184b174b1ba814061b751b351b05161b0) = box23068_2_gram28_run0 :=
  box23068_2_gram28_run0_eq

def box23068_2_gram28 : Tree 12 := .close 31 0xb18585a4a573a581846164905470a3b8a1b4709486b174b154b1ba714061b75161b0b460b7a861b57194a18485b184b174b1ba814061b751b351b05161b0
private theorem box23068_2_gram28_checked : box23068_2_gram28.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box23068_2_gram28_run (by decide +kernel)

def box23068_2_gram26 : Tree 12 := .split 51 0xb7a87194875321537132b46074607640843021303210215375327032406164904390746091607640213032107094a184406161b0649084302130321061b52153b752605275322130762065103210215360526510b25161b02130321061b5b051805121505310 1 11 (94195037158044) box23068_2_gram27 box23068_2_gram28
private theorem box23068_2_gram26_checked : box23068_2_gram26.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box23068_2_gram26_run box23068_2_gram26_left_eq box23068_2_gram26_right_eq box23068_2_gram27_checked box23068_2_gram28_checked

private def box23068_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram25_right.bind (run row23068Orientation.signs 26 0x7194743171947532713274313210719421537132743132107194215374313210719421537132321091b0b9602153b05121505310))).map Grid.toRows)
private def box23068_2_gram29_run0 : Option (Grid 12) := box23068_2_gram29_run0Rows.map Grid.ofRows
private theorem box23068_2_gram29_run0_eq : (box23068_2_gram25_right.bind (run row23068Orientation.signs 26 0x7194743171947532713274313210719421537132743132107194215374313210719421537132321091b0b9602153b05121505310)) = box23068_2_gram29_run0 := by decide +kernel

private theorem box23068_2_gram29_run : box23068_2_gram25_right.bind (run row23068Orientation.signs 26 0x7194743171947532713274313210719421537132743132107194215374313210719421537132321091b0b9602153b05121505310) = box23068_2_gram29_run0 :=
  box23068_2_gram29_run0_eq

private def box23068_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram29_run0 0 0 1 11 (94195037158044) false).map Grid.toRows)
private def box23068_2_gram29_left : Option (Grid 12) := box23068_2_gram29_leftRows.map Grid.ofRows
private theorem box23068_2_gram29_left_eq : splitChild? row23068Orientation.signs box23068_2_gram29_run0 0 0 1 11 (94195037158044) false = box23068_2_gram29_left := by decide +kernel

private def box23068_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram29_run0 0 0 1 11 (94195037158044) true).map Grid.toRows)
private def box23068_2_gram29_right : Option (Grid 12) := box23068_2_gram29_rightRows.map Grid.ofRows
private theorem box23068_2_gram29_right_eq : splitChild? row23068Orientation.signs box23068_2_gram29_run0 0 0 1 11 (94195037158044) true = box23068_2_gram29_right := by decide +kernel

private def box23068_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram29_left.bind (run row23068Orientation.signs 32 0x7532537132717531732171a4a184a132a3b884a787a3ba73a27374b1b751a3b8b7a8719487a374b1ba71b751a3b8b7a87194a18484b174b1ba71b751b460b7a8b7857194875385b1b351b05191b0))).map Grid.toRows)
private def box23068_2_gram30_run0 : Option (Grid 12) := box23068_2_gram30_run0Rows.map Grid.ofRows
private theorem box23068_2_gram30_run0_eq : (box23068_2_gram29_left.bind (run row23068Orientation.signs 32 0x7532537132717531732171a4a184a132a3b884a787a3ba73a27374b1b751a3b8b7a8719487a374b1ba71b751a3b8b7a87194a18484b174b1ba71b751b460b7a8b7857194875385b1b351b05191b0)) = box23068_2_gram30_run0 := by decide +kernel

private def box23068_2_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram30_run0.bind (run row23068Orientation.signs 7 0x7532537132717531732171a4a184))).map Grid.toRows)
private def box23068_2_gram30_run32 : Option (Grid 12) := box23068_2_gram30_run32Rows.map Grid.ofRows
private theorem box23068_2_gram30_run32_eq : (box23068_2_gram30_run0.bind (run row23068Orientation.signs 7 0x7532537132717531732171a4a184)) = box23068_2_gram30_run32 := by decide +kernel

private theorem box23068_2_gram30_run : box23068_2_gram29_left.bind (run row23068Orientation.signs 39 0x7532537132717531732171a4a184a132a3b884a787a3ba73a27374b1b751a3b8b7a8719487a374b1ba71b751a3b8b7a87194a18484b174b1ba71b751b460b7a8b7857194875385b1b351b05191b0) = box23068_2_gram30_run32 :=
  run_from_eq row23068Orientation.signs 32 7 0x7532537132717531732171a4a184a132a3b884a787a3ba73a27374b1b751a3b8b7a8719487a374b1ba71b751a3b8b7a87194a18484b174b1ba71b751b460b7a8b7857194875385b1b351b05191b0 box23068_2_gram30_run0_eq (box23068_2_gram30_run32_eq)

def box23068_2_gram30 : Tree 12 := .close 39 0x7532537132717531732171a4a184a132a3b884a787a3ba73a27374b1b751a3b8b7a8719487a374b1ba71b751a3b8b7a87194a18484b174b1ba71b751b460b7a8b7857194875385b1b351b05191b0
private theorem box23068_2_gram30_checked : box23068_2_gram30.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box23068_2_gram30_run (by decide +kernel)

private def box23068_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram29_right.bind (run row23068Orientation.signs 32 0x817581a471a4a18487a3753284b1b471b7513210a3b8b7a884a7a1b571b5719487a3ba73a573217387b174b1b751a3b8b7a8719487a374b1ba71b751a5b8a3b8b7a87194a18484b174b1ba71b75191b0b490b960b460843080b9b7a898b38753b75285b1ba81b351b251b051))).map Grid.toRows)
private def box23068_2_gram31_run0 : Option (Grid 12) := box23068_2_gram31_run0Rows.map Grid.ofRows
private theorem box23068_2_gram31_run0_eq : (box23068_2_gram29_right.bind (run row23068Orientation.signs 32 0x817581a471a4a18487a3753284b1b471b7513210a3b8b7a884a7a1b571b5719487a3ba73a573217387b174b1b751a3b8b7a8719487a374b1ba71b751a5b8a3b8b7a87194a18484b174b1ba71b75191b0b490b960b460843080b9b7a898b38753b75285b1ba81b351b251b051)) = box23068_2_gram31_run0 := by decide +kernel

private def box23068_2_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram31_run0.bind (run row23068Orientation.signs 22 0x817581a471a4a18487a3753284b1b471b7513210a3b8b7a884a7a1b571b5719487a3ba73a573217387b174b1))).map Grid.toRows)
private def box23068_2_gram31_run32 : Option (Grid 12) := box23068_2_gram31_run32Rows.map Grid.ofRows
private theorem box23068_2_gram31_run32_eq : (box23068_2_gram31_run0.bind (run row23068Orientation.signs 22 0x817581a471a4a18487a3753284b1b471b7513210a3b8b7a884a7a1b571b5719487a3ba73a573217387b174b1)) = box23068_2_gram31_run32 := by decide +kernel

private theorem box23068_2_gram31_run : box23068_2_gram29_right.bind (run row23068Orientation.signs 54 0x817581a471a4a18487a3753284b1b471b7513210a3b8b7a884a7a1b571b5719487a3ba73a573217387b174b1b751a3b8b7a8719487a374b1ba71b751a5b8a3b8b7a87194a18484b174b1ba71b75191b0b490b960b460843080b9b7a898b38753b75285b1ba81b351b251b051) = box23068_2_gram31_run32 :=
  run_from_eq row23068Orientation.signs 32 22 0x817581a471a4a18487a3753284b1b471b7513210a3b8b7a884a7a1b571b5719487a3ba73a573217387b174b1b751a3b8b7a8719487a374b1ba71b751a5b8a3b8b7a87194a18484b174b1ba71b75191b0b490b960b460843080b9b7a898b38753b75285b1ba81b351b251b051 box23068_2_gram31_run0_eq (box23068_2_gram31_run32_eq)

def box23068_2_gram31 : Tree 12 := .close 54 0x817581a471a4a18487a3753284b1b471b7513210a3b8b7a884a7a1b571b5719487a3ba73a573217387b174b1b751a3b8b7a8719487a374b1ba71b751a5b8a3b8b7a87194a18484b174b1ba71b75191b0b490b960b460843080b9b7a898b38753b75285b1ba81b351b251b051
private theorem box23068_2_gram31_checked : box23068_2_gram31.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box23068_2_gram31_run (by decide +kernel)

def box23068_2_gram29 : Tree 12 := .split 26 0x7194743171947532713274313210719421537132743132107194215374313210719421537132321091b0b9602153b05121505310 1 11 (94195037158044) box23068_2_gram30 box23068_2_gram31
private theorem box23068_2_gram29_checked : box23068_2_gram29.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram25_right = true :=
  Tree.checkToFrom_split_eq box23068_2_gram29_run box23068_2_gram29_left_eq box23068_2_gram29_right_eq box23068_2_gram30_checked box23068_2_gram31_checked

def box23068_2_gram25 : Tree 12 := .split 3 0xa184843085b1 0 5 (183316780513819) box23068_2_gram26 box23068_2_gram29
private theorem box23068_2_gram25_checked : box23068_2_gram25.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box23068_2_gram25_run box23068_2_gram25_left_eq box23068_2_gram25_right_eq box23068_2_gram26_checked box23068_2_gram29_checked

private def box23068_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram24_right.bind (run row23068Orientation.signs 32 0x71947460916061b5a1847632406184516490651061b5635254b1406161b0b460651085b1b05161b061b5b18585b16510b185b73285b1b781b05161b0b1858753b25385b1b38181b561b5b18585b1ba81b251b051))).map Grid.toRows)
private def box23068_2_gram32_run0 : Option (Grid 12) := box23068_2_gram32_run0Rows.map Grid.ofRows
private theorem box23068_2_gram32_run0_eq : (box23068_2_gram24_right.bind (run row23068Orientation.signs 32 0x71947460916061b5a1847632406184516490651061b5635254b1406161b0b460651085b1b05161b061b5b18585b16510b185b73285b1b781b05161b0b1858753b25385b1b38181b561b5b18585b1ba81b251b051)) = box23068_2_gram32_run0 := by decide +kernel

private def box23068_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram32_run0.bind (run row23068Orientation.signs 10 0x71947460916061b5a18476324061845164906510))).map Grid.toRows)
private def box23068_2_gram32_run32 : Option (Grid 12) := box23068_2_gram32_run32Rows.map Grid.ofRows
private theorem box23068_2_gram32_run32_eq : (box23068_2_gram32_run0.bind (run row23068Orientation.signs 10 0x71947460916061b5a18476324061845164906510)) = box23068_2_gram32_run32 := by decide +kernel

private theorem box23068_2_gram32_run : box23068_2_gram24_right.bind (run row23068Orientation.signs 42 0x71947460916061b5a1847632406184516490651061b5635254b1406161b0b460651085b1b05161b061b5b18585b16510b185b73285b1b781b05161b0b1858753b25385b1b38181b561b5b18585b1ba81b251b051) = box23068_2_gram32_run32 :=
  run_from_eq row23068Orientation.signs 32 10 0x71947460916061b5a1847632406184516490651061b5635254b1406161b0b460651085b1b05161b061b5b18585b16510b185b73285b1b781b05161b0b1858753b25385b1b38181b561b5b18585b1ba81b251b051 box23068_2_gram32_run0_eq (box23068_2_gram32_run32_eq)

private def box23068_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram32_run32 0 0 0 5 (183316780513819) false).map Grid.toRows)
private def box23068_2_gram32_left : Option (Grid 12) := box23068_2_gram32_leftRows.map Grid.ofRows
private theorem box23068_2_gram32_left_eq : splitChild? row23068Orientation.signs box23068_2_gram32_run32 0 0 0 5 (183316780513819) false = box23068_2_gram32_left := by decide +kernel

private def box23068_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram32_run32 0 0 0 5 (183316780513819) true).map Grid.toRows)
private def box23068_2_gram32_right : Option (Grid 12) := box23068_2_gram32_rightRows.map Grid.ofRows
private theorem box23068_2_gram32_right_eq : splitChild? row23068Orientation.signs box23068_2_gram32_run32 0 0 0 5 (183316780513819) true = box23068_2_gram32_right := by decide +kernel

private def box23068_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram32_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_2_gram33_run0 : Option (Grid 12) := box23068_2_gram33_run0Rows.map Grid.ofRows
private theorem box23068_2_gram33_run0_eq : (box23068_2_gram32_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_2_gram33_run0 := by decide +kernel

private theorem box23068_2_gram33_run : box23068_2_gram32_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_2_gram33_run0 :=
  box23068_2_gram33_run0_eq

def box23068_2_gram33 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_2_gram33_checked : box23068_2_gram33.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box23068_2_gram33_run (by decide +kernel)

private def box23068_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram32_right.bind (run row23068Orientation.signs 32 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194a184a573753274b1a581b751b4603210a5b8a3b8b7a884a771b57194a18487532153753274b1ba714061b7518451b4903210b7a87194875321537532713274b154b1ba71b7516490b46091603210b7a87194875321537532713274b14061b75161b0b960b46091603210b7a861b58753215375327132b351b051215065105310))).map Grid.toRows)
private def box23068_2_gram34_run0 : Option (Grid 12) := box23068_2_gram34_run0Rows.map Grid.ofRows
private theorem box23068_2_gram34_run0_eq : (box23068_2_gram32_right.bind (run row23068Orientation.signs 32 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194a184a573753274b1a581b751b4603210a5b8a3b8b7a884a771b57194a18487532153753274b1ba714061b7518451b4903210b7a87194875321537532713274b154b1ba71b7516490b46091603210b7a87194875321537532713274b14061b75161b0b960b46091603210b7a861b58753215375327132b351b051215065105310)) = box23068_2_gram34_run0 := by decide +kernel

private def box23068_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram34_run0.bind (run row23068Orientation.signs 32 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194a184a573753274b1a581b751b4603210a5b8a3b8b7a884a771b57194a18487532153753274b1ba714061b7518451b4903210b7a87194875321537532713274b1))).map Grid.toRows)
private def box23068_2_gram34_run32 : Option (Grid 12) := box23068_2_gram34_run32Rows.map Grid.ofRows
private theorem box23068_2_gram34_run32_eq : (box23068_2_gram34_run0.bind (run row23068Orientation.signs 32 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194a184a573753274b1a581b751b4603210a5b8a3b8b7a884a771b57194a18487532153753274b1ba714061b7518451b4903210b7a87194875321537532713274b1)) = box23068_2_gram34_run32 := by decide +kernel

private def box23068_2_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram34_run32.bind (run row23068Orientation.signs 32 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194))).map Grid.toRows)
private def box23068_2_gram34_run64 : Option (Grid 12) := box23068_2_gram34_run64Rows.map Grid.ofRows
private theorem box23068_2_gram34_run64_eq : (box23068_2_gram34_run32.bind (run row23068Orientation.signs 32 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194)) = box23068_2_gram34_run64 := by decide +kernel

private def box23068_2_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram34_run64.bind (run row23068Orientation.signs 9 0x41a7a18771b587a471a4a174753287b184b1))).map Grid.toRows)
private def box23068_2_gram34_run96 : Option (Grid 12) := box23068_2_gram34_run96Rows.map Grid.ofRows
private theorem box23068_2_gram34_run96_eq : (box23068_2_gram34_run64.bind (run row23068Orientation.signs 9 0x41a7a18771b587a471a4a174753287b184b1)) = box23068_2_gram34_run96 := by decide +kernel

private theorem box23068_2_gram34_run : box23068_2_gram32_right.bind (run row23068Orientation.signs 105 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194a184a573753274b1a581b751b4603210a5b8a3b8b7a884a771b57194a18487532153753274b1ba714061b7518451b4903210b7a87194875321537532713274b154b1ba71b7516490b46091603210b7a87194875321537532713274b14061b75161b0b960b46091603210b7a861b58753215375327132b351b051215065105310) = box23068_2_gram34_run96 :=
  run_from_eq row23068Orientation.signs 32 73 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194a184a573753274b1a581b751b4603210a5b8a3b8b7a884a771b57194a18487532153753274b1ba714061b7518451b4903210b7a87194875321537532713274b154b1ba71b7516490b46091603210b7a87194875321537532713274b14061b75161b0b960b46091603210b7a861b58753215375327132b351b051215065105310 box23068_2_gram34_run0_eq (run_from_eq row23068Orientation.signs 32 41 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194a184a573753274b1a581b751b4603210a5b8a3b8b7a884a771b57194a18487532153753274b1ba714061b7518451b4903210b7a87194875321537532713274b1 box23068_2_gram34_run32_eq (run_from_eq row23068Orientation.signs 32 9 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194 box23068_2_gram34_run64_eq (box23068_2_gram34_run96_eq)))

def box23068_2_gram34 : Tree 12 := .close 105 0x41a7a18771b587a471a4a174753287b184b174b1b471b7513210b7a884a7a1b571b5719487a3a5732173753287b1b75174903210b7a8a3857194709487a3a5732153703287b174b1a581b75171b5a3857194a184a573753274b1a581b751b4603210a5b8a3b8b7a884a771b57194a18487532153753274b1ba714061b7518451b4903210b7a87194875321537532713274b154b1ba71b7516490b46091603210b7a87194875321537532713274b14061b75161b0b960b46091603210b7a861b58753215375327132b351b051215065105310
private theorem box23068_2_gram34_checked : box23068_2_gram34.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box23068_2_gram34_run (by decide +kernel)

def box23068_2_gram32 : Tree 12 := .split 42 0x71947460916061b5a1847632406184516490651061b5635254b1406161b0b460651085b1b05161b061b5b18585b16510b185b73285b1b781b05161b0b1858753b25385b1b38181b561b5b18585b1ba81b251b051 0 5 (183316780513819) box23068_2_gram33 box23068_2_gram34
private theorem box23068_2_gram32_checked : box23068_2_gram32.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box23068_2_gram32_run box23068_2_gram32_left_eq box23068_2_gram32_right_eq box23068_2_gram33_checked box23068_2_gram34_checked

def box23068_2_gram24 : Tree 12 := .split 6 0x917375327132321021535310 1 11 (109239541659686) box23068_2_gram25 box23068_2_gram32
private theorem box23068_2_gram24_checked : box23068_2_gram24.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box23068_2_gram24_run box23068_2_gram24_left_eq box23068_2_gram24_right_eq box23068_2_gram25_checked box23068_2_gram32_checked

def box23068_2_gram22 : Tree 12 := .split 21 0x85b1502121303210b185215385b121303210215321303210b18521532130321021537032ba8121303210 0 5 (161737370168327) box23068_2_gram23 box23068_2_gram24
theorem box23068_2_gram22_checked : box23068_2_gram22.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_2_gram22_run box23068_2_gram22_left_eq box23068_2_gram22_right_eq box23068_2_gram23_checked box23068_2_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
