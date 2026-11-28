module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box03.Bounds

/-! # Gram checks for row 23068 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram0_right.bind (run row23068Orientation.signs 14 0x213032102153502121303210b1852153213032102153ba8121303210))).map Grid.toRows)
private def box23068_3_gram24_run0 : Option (Grid 12) := box23068_3_gram24_run0Rows.map Grid.ofRows
private theorem box23068_3_gram24_run0_eq : (box23068_3_gram0_right.bind (run row23068Orientation.signs 14 0x213032102153502121303210b1852153213032102153ba8121303210)) = box23068_3_gram24_run0 := by decide +kernel

private theorem box23068_3_gram24_run : box23068_3_gram0_right.bind (run row23068Orientation.signs 14 0x213032102153502121303210b1852153213032102153ba8121303210) = box23068_3_gram24_run0 :=
  box23068_3_gram24_run0_eq

private def box23068_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram24_run0 0 0 0 5 (162140989418750) false).map Grid.toRows)
private def box23068_3_gram24_left : Option (Grid 12) := box23068_3_gram24_leftRows.map Grid.ofRows
private theorem box23068_3_gram24_left_eq : splitChild? row23068Orientation.signs box23068_3_gram24_run0 0 0 0 5 (162140989418750) false = box23068_3_gram24_left := by decide +kernel

private def box23068_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram24_run0 0 0 0 5 (162140989418750) true).map Grid.toRows)
private def box23068_3_gram24_right : Option (Grid 12) := box23068_3_gram24_rightRows.map Grid.ofRows
private theorem box23068_3_gram24_right_eq : splitChild? row23068Orientation.signs box23068_3_gram24_run0 0 0 0 5 (162140989418750) true = box23068_3_gram24_right := by decide +kernel

private def box23068_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram24_left.bind (run row23068Orientation.signs 29 0xb18585b185315320321081b5b18585b185312150213053203210b18585b15021215021303210b18585b15021215021303210b18585b150212150))).map Grid.toRows)
private def box23068_3_gram25_run0 : Option (Grid 12) := box23068_3_gram25_run0Rows.map Grid.ofRows
private theorem box23068_3_gram25_run0_eq : (box23068_3_gram24_left.bind (run row23068Orientation.signs 29 0xb18585b185315320321081b5b18585b185312150213053203210b18585b15021215021303210b18585b15021215021303210b18585b150212150)) = box23068_3_gram25_run0 := by decide +kernel

private theorem box23068_3_gram25_run : box23068_3_gram24_left.bind (run row23068Orientation.signs 29 0xb18585b185315320321081b5b18585b185312150213053203210b18585b15021215021303210b18585b15021215021303210b18585b150212150) = box23068_3_gram25_run0 :=
  box23068_3_gram25_run0_eq

def box23068_3_gram25 : Tree 12 := .close 29 0xb18585b185315320321081b5b18585b185312150213053203210b18585b15021215021303210b18585b15021215021303210b18585b150212150
private theorem box23068_3_gram25_checked : box23068_3_gram25.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram25_run (by decide +kernel)

private def box23068_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram24_right.bind (run row23068Orientation.signs 21 0x3210b1859173215375327132703285b121303210b185215385b121303210b18585b1b185215385b15310))).map Grid.toRows)
private def box23068_3_gram26_run0 : Option (Grid 12) := box23068_3_gram26_run0Rows.map Grid.ofRows
private theorem box23068_3_gram26_run0_eq : (box23068_3_gram24_right.bind (run row23068Orientation.signs 21 0x3210b1859173215375327132703285b121303210b185215385b121303210b18585b1b185215385b15310)) = box23068_3_gram26_run0 := by decide +kernel

private theorem box23068_3_gram26_run : box23068_3_gram24_right.bind (run row23068Orientation.signs 21 0x3210b1859173215375327132703285b121303210b185215385b121303210b18585b1b185215385b15310) = box23068_3_gram26_run0 :=
  box23068_3_gram26_run0_eq

private def box23068_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram26_run0 0 0 1 11 (109592994484711) false).map Grid.toRows)
private def box23068_3_gram26_left : Option (Grid 12) := box23068_3_gram26_leftRows.map Grid.ofRows
private theorem box23068_3_gram26_left_eq : splitChild? row23068Orientation.signs box23068_3_gram26_run0 0 0 1 11 (109592994484711) false = box23068_3_gram26_left := by decide +kernel

private def box23068_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram26_run0 0 0 1 11 (109592994484711) true).map Grid.toRows)
private def box23068_3_gram26_right : Option (Grid 12) := box23068_3_gram26_rightRows.map Grid.ofRows
private theorem box23068_3_gram26_right_eq : splitChild? row23068Orientation.signs box23068_3_gram26_run0 0 0 1 11 (109592994484711) true = box23068_3_gram26_right := by decide +kernel

private def box23068_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram26_left.bind (run row23068Orientation.signs 2 0x805185b1))).map Grid.toRows)
private def box23068_3_gram27_run0 : Option (Grid 12) := box23068_3_gram27_run0Rows.map Grid.ofRows
private theorem box23068_3_gram27_run0_eq : (box23068_3_gram26_left.bind (run row23068Orientation.signs 2 0x805185b1)) = box23068_3_gram27_run0 := by decide +kernel

private theorem box23068_3_gram27_run : box23068_3_gram26_left.bind (run row23068Orientation.signs 2 0x805185b1) = box23068_3_gram27_run0 :=
  box23068_3_gram27_run0_eq

private def box23068_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram27_run0 0 0 0 5 (183703308092497) false).map Grid.toRows)
private def box23068_3_gram27_left : Option (Grid 12) := box23068_3_gram27_leftRows.map Grid.ofRows
private theorem box23068_3_gram27_left_eq : splitChild? row23068Orientation.signs box23068_3_gram27_run0 0 0 0 5 (183703308092497) false = box23068_3_gram27_left := by decide +kernel

private def box23068_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram27_run0 0 0 0 5 (183703308092497) true).map Grid.toRows)
private def box23068_3_gram27_right : Option (Grid 12) := box23068_3_gram27_rightRows.map Grid.ofRows
private theorem box23068_3_gram27_right_eq : splitChild? row23068Orientation.signs box23068_3_gram27_run0 0 0 0 5 (183703308092497) true = box23068_3_gram27_right := by decide +kernel

private def box23068_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram27_left.bind (run row23068Orientation.signs 32 0xb7a8213032107194a18487532153753271326490b46074609160764084302130321061b52153b752605275327032b25161b0213076206510321021536052651061b02130321061b5b05121505310))).map Grid.toRows)
private def box23068_3_gram28_run0 : Option (Grid 12) := box23068_3_gram28_run0Rows.map Grid.ofRows
private theorem box23068_3_gram28_run0_eq : (box23068_3_gram27_left.bind (run row23068Orientation.signs 32 0xb7a8213032107194a18487532153753271326490b46074609160764084302130321061b52153b752605275327032b25161b0213076206510321021536052651061b02130321061b5b05121505310)) = box23068_3_gram28_run0 := by decide +kernel

private def box23068_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram28_run0.bind (run row23068Orientation.signs 7 0xb7a8213032107194a18487532153))).map Grid.toRows)
private def box23068_3_gram28_run32 : Option (Grid 12) := box23068_3_gram28_run32Rows.map Grid.ofRows
private theorem box23068_3_gram28_run32_eq : (box23068_3_gram28_run0.bind (run row23068Orientation.signs 7 0xb7a8213032107194a18487532153)) = box23068_3_gram28_run32 := by decide +kernel

private theorem box23068_3_gram28_run : box23068_3_gram27_left.bind (run row23068Orientation.signs 39 0xb7a8213032107194a18487532153753271326490b46074609160764084302130321061b52153b752605275327032b25161b0213076206510321021536052651061b02130321061b5b05121505310) = box23068_3_gram28_run32 :=
  run_from_eq row23068Orientation.signs 32 7 0xb7a8213032107194a18487532153753271326490b46074609160764084302130321061b52153b752605275327032b25161b0213076206510321021536052651061b02130321061b5b05121505310 box23068_3_gram28_run0_eq (box23068_3_gram28_run32_eq)

private def box23068_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram28_run32 0 0 1 11 (94626652582332) false).map Grid.toRows)
private def box23068_3_gram28_left : Option (Grid 12) := box23068_3_gram28_leftRows.map Grid.ofRows
private theorem box23068_3_gram28_left_eq : splitChild? row23068Orientation.signs box23068_3_gram28_run32 0 0 1 11 (94626652582332) false = box23068_3_gram28_left := by decide +kernel

private def box23068_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram28_run32 0 0 1 11 (94626652582332) true).map Grid.toRows)
private def box23068_3_gram28_right : Option (Grid 12) := box23068_3_gram28_rightRows.map Grid.ofRows
private theorem box23068_3_gram28_right_eq : splitChild? row23068Orientation.signs box23068_3_gram28_run32 0 0 1 11 (94626652582332) true = box23068_3_gram28_right := by decide +kernel

private def box23068_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram28_left.bind (run row23068Orientation.signs 32 0x71a4a174a1327490a3b874a884a787a3a27387b174b1ba71b3718461b75140516490a3b8b7a8a1b47194709487a374b154b1ba714061b7516490b460a3b8b7a8a1b4719486b174b1ba714061b75191b061b0b960b460b7a861b57194a184875375327132703285b184b174b1b751b351b051b3213210))).map Grid.toRows)
private def box23068_3_gram29_run0 : Option (Grid 12) := box23068_3_gram29_run0Rows.map Grid.ofRows
private theorem box23068_3_gram29_run0_eq : (box23068_3_gram28_left.bind (run row23068Orientation.signs 32 0x71a4a174a1327490a3b874a884a787a3a27387b174b1ba71b3718461b75140516490a3b8b7a8a1b47194709487a374b154b1ba714061b7516490b460a3b8b7a8a1b4719486b174b1ba714061b75191b061b0b960b460b7a861b57194a184875375327132703285b184b174b1b751b351b051b3213210)) = box23068_3_gram29_run0 := by decide +kernel

private def box23068_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram29_run0.bind (run row23068Orientation.signs 27 0x71a4a174a1327490a3b874a884a787a3a27387b174b1ba71b3718461b75140516490a3b8b7a8a1b47194709487a374b154b1ba714061))).map Grid.toRows)
private def box23068_3_gram29_run32 : Option (Grid 12) := box23068_3_gram29_run32Rows.map Grid.ofRows
private theorem box23068_3_gram29_run32_eq : (box23068_3_gram29_run0.bind (run row23068Orientation.signs 27 0x71a4a174a1327490a3b874a884a787a3a27387b174b1ba71b3718461b75140516490a3b8b7a8a1b47194709487a374b154b1ba714061)) = box23068_3_gram29_run32 := by decide +kernel

private theorem box23068_3_gram29_run : box23068_3_gram28_left.bind (run row23068Orientation.signs 59 0x71a4a174a1327490a3b874a884a787a3a27387b174b1ba71b3718461b75140516490a3b8b7a8a1b47194709487a374b154b1ba714061b7516490b460a3b8b7a8a1b4719486b174b1ba714061b75191b061b0b960b460b7a861b57194a184875375327132703285b184b174b1b751b351b051b3213210) = box23068_3_gram29_run32 :=
  run_from_eq row23068Orientation.signs 32 27 0x71a4a174a1327490a3b874a884a787a3a27387b174b1ba71b3718461b75140516490a3b8b7a8a1b47194709487a374b154b1ba714061b7516490b460a3b8b7a8a1b4719486b174b1ba714061b75191b061b0b960b460b7a861b57194a184875375327132703285b184b174b1b751b351b051b3213210 box23068_3_gram29_run0_eq (box23068_3_gram29_run32_eq)

def box23068_3_gram29 : Tree 12 := .close 59 0x71a4a174a1327490a3b874a884a787a3a27387b174b1ba71b3718461b75140516490a3b8b7a8a1b47194709487a374b154b1ba714061b7516490b460a3b8b7a8a1b4719486b174b1ba714061b75191b061b0b960b460b7a861b57194a184875375327132703285b184b174b1b751b351b051b3213210
private theorem box23068_3_gram29_checked : box23068_3_gram29.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram29_run (by decide +kernel)

private def box23068_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram28_right.bind (run row23068Orientation.signs 32 0x7052753275417321547074a871a884a787a47094a174a16487b18461b7514051749064905470a6b8b7a884a77194709486b174b154b1ba714061b75161b06490b4609160b7a861b57194875375327132703285b174b1ba814061b751b05161b021303210))).map Grid.toRows)
private def box23068_3_gram30_run0 : Option (Grid 12) := box23068_3_gram30_run0Rows.map Grid.ofRows
private theorem box23068_3_gram30_run0_eq : (box23068_3_gram28_right.bind (run row23068Orientation.signs 32 0x7052753275417321547074a871a884a787a47094a174a16487b18461b7514051749064905470a6b8b7a884a77194709486b174b154b1ba714061b75161b06490b4609160b7a861b57194875375327132703285b174b1ba814061b751b05161b021303210)) = box23068_3_gram30_run0 := by decide +kernel

private def box23068_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram30_run0.bind (run row23068Orientation.signs 18 0x7052753275417321547074a871a884a787a47094a174a16487b18461b751405174906490))).map Grid.toRows)
private def box23068_3_gram30_run32 : Option (Grid 12) := box23068_3_gram30_run32Rows.map Grid.ofRows
private theorem box23068_3_gram30_run32_eq : (box23068_3_gram30_run0.bind (run row23068Orientation.signs 18 0x7052753275417321547074a871a884a787a47094a174a16487b18461b751405174906490)) = box23068_3_gram30_run32 := by decide +kernel

private theorem box23068_3_gram30_run : box23068_3_gram28_right.bind (run row23068Orientation.signs 50 0x7052753275417321547074a871a884a787a47094a174a16487b18461b7514051749064905470a6b8b7a884a77194709486b174b154b1ba714061b75161b06490b4609160b7a861b57194875375327132703285b174b1ba814061b751b05161b021303210) = box23068_3_gram30_run32 :=
  run_from_eq row23068Orientation.signs 32 18 0x7052753275417321547074a871a884a787a47094a174a16487b18461b7514051749064905470a6b8b7a884a77194709486b174b154b1ba714061b75161b06490b4609160b7a861b57194875375327132703285b174b1ba814061b751b05161b021303210 box23068_3_gram30_run0_eq (box23068_3_gram30_run32_eq)

def box23068_3_gram30 : Tree 12 := .close 50 0x7052753275417321547074a871a884a787a47094a174a16487b18461b7514051749064905470a6b8b7a884a77194709486b174b154b1ba714061b75161b06490b4609160b7a861b57194875375327132703285b174b1ba814061b751b05161b021303210
private theorem box23068_3_gram30_checked : box23068_3_gram30.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box23068_3_gram30_run (by decide +kernel)

def box23068_3_gram28 : Tree 12 := .split 39 0xb7a8213032107194a18487532153753271326490b46074609160764084302130321061b52153b752605275327032b25161b0213076206510321021536052651061b02130321061b5b05121505310 1 11 (94626652582332) box23068_3_gram29 box23068_3_gram30
private theorem box23068_3_gram28_checked : box23068_3_gram28.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box23068_3_gram28_run box23068_3_gram28_left_eq box23068_3_gram28_right_eq box23068_3_gram29_checked box23068_3_gram30_checked

private def box23068_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram27_right.bind (run row23068Orientation.signs 20 0x71947532713274603210215370323210215376903210215391b0b960b46032102153b05121505310))).map Grid.toRows)
private def box23068_3_gram31_run0 : Option (Grid 12) := box23068_3_gram31_run0Rows.map Grid.ofRows
private theorem box23068_3_gram31_run0_eq : (box23068_3_gram27_right.bind (run row23068Orientation.signs 20 0x71947532713274603210215370323210215376903210215391b0b960b46032102153b05121505310)) = box23068_3_gram31_run0 := by decide +kernel

private theorem box23068_3_gram31_run : box23068_3_gram27_right.bind (run row23068Orientation.signs 20 0x71947532713274603210215370323210215376903210215391b0b960b46032102153b05121505310) = box23068_3_gram31_run0 :=
  box23068_3_gram31_run0_eq

private def box23068_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram31_run0 0 0 1 11 (94626652582332) false).map Grid.toRows)
private def box23068_3_gram31_left : Option (Grid 12) := box23068_3_gram31_leftRows.map Grid.ofRows
private theorem box23068_3_gram31_left_eq : splitChild? row23068Orientation.signs box23068_3_gram31_run0 0 0 1 11 (94626652582332) false = box23068_3_gram31_left := by decide +kernel

private def box23068_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram31_run0 0 0 1 11 (94626652582332) true).map Grid.toRows)
private def box23068_3_gram31_right : Option (Grid 12) := box23068_3_gram31_rightRows.map Grid.ofRows
private theorem box23068_3_gram31_right_eq : splitChild? row23068Orientation.signs box23068_3_gram31_run0 0 0 1 11 (94626652582332) true = box23068_3_gram31_right := by decide +kernel

private def box23068_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram31_left.bind (run row23068Orientation.signs 32 0x70527032327175317031732171a4a184a1323210a3b884a787a3a273217387b174b1ba71b751a3b8b7a871a4a18487a3a132ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a7719487a3a27374b1ba71b751a3b8b7a8719487a3ba71b7517451a3b8b7a87194ba71b7517451a18484b154b1b781b490b960b4608430b7a87194875385b180b1b351b05191b0))).map Grid.toRows)
private def box23068_3_gram32_run0 : Option (Grid 12) := box23068_3_gram32_run0Rows.map Grid.ofRows
private theorem box23068_3_gram32_run0_eq : (box23068_3_gram31_left.bind (run row23068Orientation.signs 32 0x70527032327175317031732171a4a184a1323210a3b884a787a3a273217387b174b1ba71b751a3b8b7a871a4a18487a3a132ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a7719487a3a27374b1ba71b751a3b8b7a8719487a3ba71b7517451a3b8b7a87194ba71b7517451a18484b154b1b781b490b960b4608430b7a87194875385b180b1b351b05191b0)) = box23068_3_gram32_run0 := by decide +kernel

private def box23068_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram32_run0.bind (run row23068Orientation.signs 32 0x70527032327175317031732171a4a184a1323210a3b884a787a3a273217387b174b1ba71b751a3b8b7a871a4a18487a3a132ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a7719487a3a273))).map Grid.toRows)
private def box23068_3_gram32_run32 : Option (Grid 12) := box23068_3_gram32_run32Rows.map Grid.ofRows
private theorem box23068_3_gram32_run32_eq : (box23068_3_gram32_run0.bind (run row23068Orientation.signs 32 0x70527032327175317031732171a4a184a1323210a3b884a787a3a273217387b174b1ba71b751a3b8b7a871a4a18487a3a132ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a7719487a3a273)) = box23068_3_gram32_run32 := by decide +kernel

private def box23068_3_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram32_run32.bind (run row23068Orientation.signs 23 0x70527032327175317031732171a4a184a1323210a3b884a787a3a273217387b174b1ba71b751a3b8b7a871a4a184))).map Grid.toRows)
private def box23068_3_gram32_run64 : Option (Grid 12) := box23068_3_gram32_run64Rows.map Grid.ofRows
private theorem box23068_3_gram32_run64_eq : (box23068_3_gram32_run32.bind (run row23068Orientation.signs 23 0x70527032327175317031732171a4a184a1323210a3b884a787a3a273217387b174b1ba71b751a3b8b7a871a4a184)) = box23068_3_gram32_run64 := by decide +kernel

private theorem box23068_3_gram32_run : box23068_3_gram31_left.bind (run row23068Orientation.signs 87 0x70527032327175317031732171a4a184a1323210a3b884a787a3a273217387b174b1ba71b751a3b8b7a871a4a18487a3a132ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a7719487a3a27374b1ba71b751a3b8b7a8719487a3ba71b7517451a3b8b7a87194ba71b7517451a18484b154b1b781b490b960b4608430b7a87194875385b180b1b351b05191b0) = box23068_3_gram32_run64 :=
  run_from_eq row23068Orientation.signs 32 55 0x70527032327175317031732171a4a184a1323210a3b884a787a3a273217387b174b1ba71b751a3b8b7a871a4a18487a3a132ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a7719487a3a27374b1ba71b751a3b8b7a8719487a3ba71b7517451a3b8b7a87194ba71b7517451a18484b154b1b781b490b960b4608430b7a87194875385b180b1b351b05191b0 box23068_3_gram32_run0_eq (run_from_eq row23068Orientation.signs 32 23 0x70527032327175317031732171a4a184a1323210a3b884a787a3a273217387b174b1ba71b751a3b8b7a871a4a18487a3a132ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a7719487a3a273 box23068_3_gram32_run32_eq (box23068_3_gram32_run64_eq))

def box23068_3_gram32 : Tree 12 := .close 87 0x70527032327175317031732171a4a184a1323210a3b884a787a3a273217387b174b1ba71b751a3b8b7a871a4a18487a3a132ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a77194a18487a3a273a13274b1ba71b751a3b8b7a884a7719487a3a27374b1ba71b751a3b8b7a8719487a3ba71b7517451a3b8b7a87194ba71b7517451a18484b154b1b781b490b960b4608430b7a87194875385b180b1b351b05191b0
private theorem box23068_3_gram32_checked : box23068_3_gram32.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram32_run (by decide +kernel)

private def box23068_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram31_right.bind (run row23068Orientation.signs 32 0xb17571a4b7a3a173715375325371327173213210a3b871a4a1842173ba7184a7a1b5719487a3ba73a57374b1b751a3b8b7a8719487a3ba7374b1b751a3b8b7a8719487a374b1ba71b751a5b8a3b8b7a87194a18474b1ba71b75184307194a1847451805191b0b460b7a88753b75285b154b1ba81b351b251b051))).map Grid.toRows)
private def box23068_3_gram33_run0 : Option (Grid 12) := box23068_3_gram33_run0Rows.map Grid.ofRows
private theorem box23068_3_gram33_run0_eq : (box23068_3_gram31_right.bind (run row23068Orientation.signs 32 0xb17571a4b7a3a173715375325371327173213210a3b871a4a1842173ba7184a7a1b5719487a3ba73a57374b1b751a3b8b7a8719487a3ba7374b1b751a3b8b7a8719487a374b1ba71b751a5b8a3b8b7a87194a18474b1ba71b75184307194a1847451805191b0b460b7a88753b75285b154b1ba81b351b251b051)) = box23068_3_gram33_run0 := by decide +kernel

private def box23068_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram33_run0.bind (run row23068Orientation.signs 29 0xb17571a4b7a3a173715375325371327173213210a3b871a4a1842173ba7184a7a1b5719487a3ba73a57374b1b751a3b8b7a8719487a3ba7374b1))).map Grid.toRows)
private def box23068_3_gram33_run32 : Option (Grid 12) := box23068_3_gram33_run32Rows.map Grid.ofRows
private theorem box23068_3_gram33_run32_eq : (box23068_3_gram33_run0.bind (run row23068Orientation.signs 29 0xb17571a4b7a3a173715375325371327173213210a3b871a4a1842173ba7184a7a1b5719487a3ba73a57374b1b751a3b8b7a8719487a3ba7374b1)) = box23068_3_gram33_run32 := by decide +kernel

private theorem box23068_3_gram33_run : box23068_3_gram31_right.bind (run row23068Orientation.signs 61 0xb17571a4b7a3a173715375325371327173213210a3b871a4a1842173ba7184a7a1b5719487a3ba73a57374b1b751a3b8b7a8719487a3ba7374b1b751a3b8b7a8719487a374b1ba71b751a5b8a3b8b7a87194a18474b1ba71b75184307194a1847451805191b0b460b7a88753b75285b154b1ba81b351b251b051) = box23068_3_gram33_run32 :=
  run_from_eq row23068Orientation.signs 32 29 0xb17571a4b7a3a173715375325371327173213210a3b871a4a1842173ba7184a7a1b5719487a3ba73a57374b1b751a3b8b7a8719487a3ba7374b1b751a3b8b7a8719487a374b1ba71b751a5b8a3b8b7a87194a18474b1ba71b75184307194a1847451805191b0b460b7a88753b75285b154b1ba81b351b251b051 box23068_3_gram33_run0_eq (box23068_3_gram33_run32_eq)

def box23068_3_gram33 : Tree 12 := .close 61 0xb17571a4b7a3a173715375325371327173213210a3b871a4a1842173ba7184a7a1b5719487a3ba73a57374b1b751a3b8b7a8719487a3ba7374b1b751a3b8b7a8719487a374b1ba71b751a5b8a3b8b7a87194a18474b1ba71b75184307194a1847451805191b0b460b7a88753b75285b154b1ba81b351b251b051
private theorem box23068_3_gram33_checked : box23068_3_gram33.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box23068_3_gram33_run (by decide +kernel)

def box23068_3_gram31 : Tree 12 := .split 20 0x71947532713274603210215370323210215376903210215391b0b960b46032102153b05121505310 1 11 (94626652582332) box23068_3_gram32 box23068_3_gram33
private theorem box23068_3_gram31_checked : box23068_3_gram31.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram31_run box23068_3_gram31_left_eq box23068_3_gram31_right_eq box23068_3_gram32_checked box23068_3_gram33_checked

def box23068_3_gram27 : Tree 12 := .split 2 0x805185b1 0 5 (183703308092497) box23068_3_gram28 box23068_3_gram31
private theorem box23068_3_gram27_checked : box23068_3_gram27.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box23068_3_gram27_run box23068_3_gram27_left_eq box23068_3_gram27_right_eq box23068_3_gram28_checked box23068_3_gram31_checked

private def box23068_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram26_right.bind (run row23068Orientation.signs 31 0x85b161b07460b185763285b1b185a184635285b16510b185b73285b1b781b381b05161b061b5b18582738753b25385b1b38181b5b18585b1ba81b251b051))).map Grid.toRows)
private def box23068_3_gram34_run0 : Option (Grid 12) := box23068_3_gram34_run0Rows.map Grid.ofRows
private theorem box23068_3_gram34_run0_eq : (box23068_3_gram26_right.bind (run row23068Orientation.signs 31 0x85b161b07460b185763285b1b185a184635285b16510b185b73285b1b781b381b05161b061b5b18582738753b25385b1b38181b5b18585b1ba81b251b051)) = box23068_3_gram34_run0 := by decide +kernel

private theorem box23068_3_gram34_run : box23068_3_gram26_right.bind (run row23068Orientation.signs 31 0x85b161b07460b185763285b1b185a184635285b16510b185b73285b1b781b381b05161b061b5b18582738753b25385b1b38181b5b18585b1ba81b251b051) = box23068_3_gram34_run0 :=
  box23068_3_gram34_run0_eq

private def box23068_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram34_run0 0 0 0 5 (183703308092497) false).map Grid.toRows)
private def box23068_3_gram34_left : Option (Grid 12) := box23068_3_gram34_leftRows.map Grid.ofRows
private theorem box23068_3_gram34_left_eq : splitChild? row23068Orientation.signs box23068_3_gram34_run0 0 0 0 5 (183703308092497) false = box23068_3_gram34_left := by decide +kernel

private def box23068_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram34_run0 0 0 0 5 (183703308092497) true).map Grid.toRows)
private def box23068_3_gram34_right : Option (Grid 12) := box23068_3_gram34_rightRows.map Grid.ofRows
private theorem box23068_3_gram34_right_eq : splitChild? row23068Orientation.signs box23068_3_gram34_run0 0 0 0 5 (183703308092497) true = box23068_3_gram34_right := by decide +kernel

private def box23068_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram34_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_3_gram35_run0 : Option (Grid 12) := box23068_3_gram35_run0Rows.map Grid.ofRows
private theorem box23068_3_gram35_run0_eq : (box23068_3_gram34_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_3_gram35_run0 := by decide +kernel

private theorem box23068_3_gram35_run : box23068_3_gram34_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_3_gram35_run0 :=
  box23068_3_gram35_run0_eq

def box23068_3_gram35 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_3_gram35_checked : box23068_3_gram35.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram35_run (by decide +kernel)

private def box23068_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram34_right.bind (run row23068Orientation.signs 32 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a3857194a57387532153753274b1b751a5b8a3b8b7a8719474b1ba71b751b7a87194713274b1a581ba71b7513210b7a87194a184875321537532713274b1ba71b75184513210b7a87194875321537532713274b154b1ba71b751b46091603210b7a871948753215375327132406161b09160321061b52153b351b051215065105310))).map Grid.toRows)
private def box23068_3_gram36_run0 : Option (Grid 12) := box23068_3_gram36_run0Rows.map Grid.ofRows
private theorem box23068_3_gram36_run0_eq : (box23068_3_gram34_right.bind (run row23068Orientation.signs 32 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a3857194a57387532153753274b1b751a5b8a3b8b7a8719474b1ba71b751b7a87194713274b1a581ba71b7513210b7a87194a184875321537532713274b1ba71b75184513210b7a87194875321537532713274b154b1ba71b751b46091603210b7a871948753215375327132406161b09160321061b52153b351b051215065105310)) = box23068_3_gram36_run0 := by decide +kernel

private def box23068_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram36_run0.bind (run row23068Orientation.signs 32 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a3857194a57387532153753274b1b751a5b8a3b8b7a8719474b1ba71b751b7a87194713274b1a581ba71b7513210b7a87194a184875321537532713274b1ba71b751))).map Grid.toRows)
private def box23068_3_gram36_run32 : Option (Grid 12) := box23068_3_gram36_run32Rows.map Grid.ofRows
private theorem box23068_3_gram36_run32_eq : (box23068_3_gram36_run0.bind (run row23068Orientation.signs 32 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a3857194a57387532153753274b1b751a5b8a3b8b7a8719474b1ba71b751b7a87194713274b1a581ba71b7513210b7a87194a184875321537532713274b1ba71b751)) = box23068_3_gram36_run32 := by decide +kernel

private def box23068_3_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram36_run32.bind (run row23068Orientation.signs 32 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a385))).map Grid.toRows)
private def box23068_3_gram36_run64 : Option (Grid 12) := box23068_3_gram36_run64Rows.map Grid.ofRows
private theorem box23068_3_gram36_run64_eq : (box23068_3_gram36_run32.bind (run row23068Orientation.signs 32 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a385)) = box23068_3_gram36_run64 := by decide +kernel

private def box23068_3_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram36_run64.bind (run row23068Orientation.signs 28 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a184))).map Grid.toRows)
private def box23068_3_gram36_run96 : Option (Grid 12) := box23068_3_gram36_run96Rows.map Grid.ofRows
private theorem box23068_3_gram36_run96_eq : (box23068_3_gram36_run64.bind (run row23068Orientation.signs 28 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a184)) = box23068_3_gram36_run96 := by decide +kernel

private theorem box23068_3_gram36_run : box23068_3_gram34_right.bind (run row23068Orientation.signs 124 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a3857194a57387532153753274b1b751a5b8a3b8b7a8719474b1ba71b751b7a87194713274b1a581ba71b7513210b7a87194a184875321537532713274b1ba71b75184513210b7a87194875321537532713274b154b1ba71b751b46091603210b7a871948753215375327132406161b09160321061b52153b351b051215065105310) = box23068_3_gram36_run96 :=
  run_from_eq row23068Orientation.signs 32 92 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a3857194a57387532153753274b1b751a5b8a3b8b7a8719474b1ba71b751b7a87194713274b1a581ba71b7513210b7a87194a184875321537532713274b1ba71b75184513210b7a87194875321537532713274b154b1ba71b751b46091603210b7a871948753215375327132406161b09160321061b52153b351b051215065105310 box23068_3_gram36_run0_eq (run_from_eq row23068Orientation.signs 32 60 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a3857194a57387532153753274b1b751a5b8a3b8b7a8719474b1ba71b751b7a87194713274b1a581ba71b7513210b7a87194a184875321537532713274b1ba71b751 box23068_3_gram36_run32_eq (run_from_eq row23068Orientation.signs 32 28 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a385 box23068_3_gram36_run64_eq (box23068_3_gram36_run96_eq)))

private def box23068_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram36_run96 0 0 1 11 (121751391275896) false).map Grid.toRows)
private def box23068_3_gram36_left : Option (Grid 12) := box23068_3_gram36_leftRows.map Grid.ofRows
private theorem box23068_3_gram36_left_eq : splitChild? row23068Orientation.signs box23068_3_gram36_run96 0 0 1 11 (121751391275896) false = box23068_3_gram36_left := by decide +kernel

private def box23068_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram36_run96 0 0 1 11 (121751391275896) true).map Grid.toRows)
private def box23068_3_gram36_right : Option (Grid 12) := box23068_3_gram36_rightRows.map Grid.ofRows
private theorem box23068_3_gram36_right_eq : splitChild? row23068Orientation.signs box23068_3_gram36_run96 0 0 1 11 (121751391275896) true = box23068_3_gram36_right := by decide +kernel

private def box23068_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram36_left.bind (run row23068Orientation.signs 18 0x71a881a7a18781b57185a1b487a485a47194a57387b185b184b174b154b1a581b471b751))).map Grid.toRows)
private def box23068_3_gram37_run0 : Option (Grid 12) := box23068_3_gram37_run0Rows.map Grid.ofRows
private theorem box23068_3_gram37_run0_eq : (box23068_3_gram36_left.bind (run row23068Orientation.signs 18 0x71a881a7a18781b57185a1b487a485a47194a57387b185b184b174b154b1a581b471b751)) = box23068_3_gram37_run0 := by decide +kernel

private theorem box23068_3_gram37_run : box23068_3_gram36_left.bind (run row23068Orientation.signs 18 0x71a881a7a18781b57185a1b487a485a47194a57387b185b184b174b154b1a581b471b751) = box23068_3_gram37_run0 :=
  box23068_3_gram37_run0_eq

def box23068_3_gram37 : Tree 12 := .close 18 0x71a881a7a18781b57185a1b487a485a47194a57387b185b184b174b154b1a581b471b751
private theorem box23068_3_gram37_checked : box23068_3_gram37.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram37_run (by decide +kernel)

private def box23068_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram36_right.bind (run row23068Orientation.signs 22 0x8741873174318421425084a742a781b571b543757194a2b3ba73a273b253825387b185b174b154b1b751b351))).map Grid.toRows)
private def box23068_3_gram38_run0 : Option (Grid 12) := box23068_3_gram38_run0Rows.map Grid.ofRows
private theorem box23068_3_gram38_run0_eq : (box23068_3_gram36_right.bind (run row23068Orientation.signs 22 0x8741873174318421425084a742a781b571b543757194a2b3ba73a273b253825387b185b174b154b1b751b351)) = box23068_3_gram38_run0 := by decide +kernel

private theorem box23068_3_gram38_run : box23068_3_gram36_right.bind (run row23068Orientation.signs 22 0x8741873174318421425084a742a781b571b543757194a2b3ba73a273b253825387b185b174b154b1b751b351) = box23068_3_gram38_run0 :=
  box23068_3_gram38_run0_eq

def box23068_3_gram38 : Tree 12 := .close 22 0x8741873174318421425084a742a781b571b543757194a2b3ba73a273b253825387b185b174b154b1b751b351
private theorem box23068_3_gram38_checked : box23068_3_gram38.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box23068_3_gram38_run (by decide +kernel)

def box23068_3_gram36 : Tree 12 := .split 124 0xb7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a57374b1a581b751b7a884a771b5a3857194a18487a3a573753274b1b7513210b7a884a771b5a3857194a57387532153753274b1b7513210b7a871b5a3857194a57387532153753274b1b751a5b8a3b8b7a8719474b1ba71b751b7a87194713274b1a581ba71b7513210b7a87194a184875321537532713274b1ba71b75184513210b7a87194875321537532713274b154b1ba71b751b46091603210b7a871948753215375327132406161b09160321061b52153b351b051215065105310 1 11 (121751391275896) box23068_3_gram37 box23068_3_gram38
private theorem box23068_3_gram36_checked : box23068_3_gram36.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram36_run box23068_3_gram36_left_eq box23068_3_gram36_right_eq box23068_3_gram37_checked box23068_3_gram38_checked

def box23068_3_gram34 : Tree 12 := .split 31 0x85b161b07460b185763285b1b185a184635285b16510b185b73285b1b781b381b05161b061b5b18582738753b25385b1b38181b5b18585b1ba81b251b051 0 5 (183703308092497) box23068_3_gram35 box23068_3_gram36
private theorem box23068_3_gram34_checked : box23068_3_gram34.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram34_run box23068_3_gram34_left_eq box23068_3_gram34_right_eq box23068_3_gram35_checked box23068_3_gram36_checked

def box23068_3_gram26 : Tree 12 := .split 21 0x3210b1859173215375327132703285b121303210b185215385b121303210b18585b1b185215385b15310 1 11 (109592994484711) box23068_3_gram27 box23068_3_gram34
private theorem box23068_3_gram26_checked : box23068_3_gram26.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram26_run box23068_3_gram26_left_eq box23068_3_gram26_right_eq box23068_3_gram27_checked box23068_3_gram34_checked

def box23068_3_gram24 : Tree 12 := .split 14 0x213032102153502121303210b1852153213032102153ba8121303210 0 5 (162140989418750) box23068_3_gram25 box23068_3_gram26
theorem box23068_3_gram24_checked : box23068_3_gram24.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram24_run box23068_3_gram24_left_eq box23068_3_gram24_right_eq box23068_3_gram25_checked box23068_3_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
