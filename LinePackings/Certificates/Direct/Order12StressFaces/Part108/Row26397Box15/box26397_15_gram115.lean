module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

/-! # Gram checks for row 26397 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_15_gram115_run : box26397_15_gram114_left.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram114_left :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram114_left

private def box26397_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram114_left 0 0 2 4 (-67394756856869) false).map Grid.toRows)
private def box26397_15_gram115_left : Option (Grid 12) := box26397_15_gram115_leftRows.map Grid.ofRows
private theorem box26397_15_gram115_left_eq : splitChild? row26397Orientation.signs box26397_15_gram114_left 0 0 2 4 (-67394756856869) false = box26397_15_gram115_left := by decide +kernel

private def box26397_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram114_left 0 0 2 4 (-67394756856869) true).map Grid.toRows)
private def box26397_15_gram115_right : Option (Grid 12) := box26397_15_gram115_rightRows.map Grid.ofRows
private theorem box26397_15_gram115_right_eq : splitChild? row26397Orientation.signs box26397_15_gram114_left 0 0 2 4 (-67394756856869) true = box26397_15_gram115_right := by decide +kernel

private theorem box26397_15_gram116_run : box26397_15_gram115_left.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram115_left :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram115_left

private def box26397_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram115_left 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box26397_15_gram116_left : Option (Grid 12) := box26397_15_gram116_leftRows.map Grid.ofRows
private theorem box26397_15_gram116_left_eq : splitChild? row26397Orientation.signs box26397_15_gram115_left 0 0 4 7 (-97309804089542) false = box26397_15_gram116_left := by decide +kernel

private def box26397_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram115_left 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box26397_15_gram116_right : Option (Grid 12) := box26397_15_gram116_rightRows.map Grid.ofRows
private theorem box26397_15_gram116_right_eq : splitChild? row26397Orientation.signs box26397_15_gram115_left 0 0 4 7 (-97309804089542) true = box26397_15_gram116_right := by decide +kernel

private def box26397_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram116_left.bind (run row26397Orientation.signs 2 0xa2979274))).map Grid.toRows)
private def box26397_15_gram117_run0 : Option (Grid 12) := box26397_15_gram117_run0Rows.map Grid.ofRows
private theorem box26397_15_gram117_run0_eq : (box26397_15_gram116_left.bind (run row26397Orientation.signs 2 0xa2979274)) = box26397_15_gram117_run0 := by decide +kernel

private theorem box26397_15_gram117_run : box26397_15_gram116_left.bind (run row26397Orientation.signs 2 0xa2979274) = box26397_15_gram117_run0 :=
  box26397_15_gram117_run0_eq

private def box26397_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram117_run0 0 0 2 4 (-86153949308502) false).map Grid.toRows)
private def box26397_15_gram117_left : Option (Grid 12) := box26397_15_gram117_leftRows.map Grid.ofRows
private theorem box26397_15_gram117_left_eq : splitChild? row26397Orientation.signs box26397_15_gram117_run0 0 0 2 4 (-86153949308502) false = box26397_15_gram117_left := by decide +kernel

private def box26397_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram117_run0 0 0 2 4 (-86153949308502) true).map Grid.toRows)
private def box26397_15_gram117_right : Option (Grid 12) := box26397_15_gram117_rightRows.map Grid.ofRows
private theorem box26397_15_gram117_right_eq : splitChild? row26397Orientation.signs box26397_15_gram117_run0 0 0 2 4 (-86153949308502) true = box26397_15_gram117_right := by decide +kernel

private def box26397_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram117_left.bind (run row26397Orientation.signs 32 0xb460b0845293804384328271b460213071203210ba7321307364b061b9606340324061402140b387b07621947364326491646042b471716063407140614063106072b9627042709490429674927484727642))).map Grid.toRows)
private def box26397_15_gram118_run0 : Option (Grid 12) := box26397_15_gram118_run0Rows.map Grid.ofRows
private theorem box26397_15_gram118_run0_eq : (box26397_15_gram117_left.bind (run row26397Orientation.signs 32 0xb460b0845293804384328271b460213071203210ba7321307364b061b9606340324061402140b387b07621947364326491646042b471716063407140614063106072b9627042709490429674927484727642)) = box26397_15_gram118_run0 := by decide +kernel

private def box26397_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram118_run0.bind (run row26397Orientation.signs 9 0xb460b0845293804384328271b46021307120))).map Grid.toRows)
private def box26397_15_gram118_run32 : Option (Grid 12) := box26397_15_gram118_run32Rows.map Grid.ofRows
private theorem box26397_15_gram118_run32_eq : (box26397_15_gram118_run0.bind (run row26397Orientation.signs 9 0xb460b0845293804384328271b46021307120)) = box26397_15_gram118_run32 := by decide +kernel

private theorem box26397_15_gram118_run : box26397_15_gram117_left.bind (run row26397Orientation.signs 41 0xb460b0845293804384328271b460213071203210ba7321307364b061b9606340324061402140b387b07621947364326491646042b471716063407140614063106072b9627042709490429674927484727642) = box26397_15_gram118_run32 :=
  run_from_eq row26397Orientation.signs 32 9 0xb460b0845293804384328271b460213071203210ba7321307364b061b9606340324061402140b387b07621947364326491646042b471716063407140614063106072b9627042709490429674927484727642 box26397_15_gram118_run0_eq (box26397_15_gram118_run32_eq)

private def box26397_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram118_run32 0 0 4 7 (-108548709445532) false).map Grid.toRows)
private def box26397_15_gram118_left : Option (Grid 12) := box26397_15_gram118_leftRows.map Grid.ofRows
private theorem box26397_15_gram118_left_eq : splitChild? row26397Orientation.signs box26397_15_gram118_run32 0 0 4 7 (-108548709445532) false = box26397_15_gram118_left := by decide +kernel

private def box26397_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram118_run32 0 0 4 7 (-108548709445532) true).map Grid.toRows)
private def box26397_15_gram118_right : Option (Grid 12) := box26397_15_gram118_rightRows.map Grid.ofRows
private theorem box26397_15_gram118_right_eq : splitChild? row26397Orientation.signs box26397_15_gram118_run32 0 0 4 7 (-108548709445532) true = box26397_15_gram118_right := by decide +kernel

private def box26397_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram118_left.bind (run row26397Orientation.signs 32 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97a497a1b5b1a5a794a784b0647532a132b960a6b8a4b8b7a8ba97b497a497a1b5b9a5a794a784b0647593a253953284327132b9603210a4b8b7a8ba97b497a497b9a5a784a793a2935293b0838273807390429532843286718271213071203210a4b8ba97b387b9a5a784b9749674927473645293764295328432713221303210))).map Grid.toRows)
private def box26397_15_gram119_run0 : Option (Grid 12) := box26397_15_gram119_run0Rows.map Grid.ofRows
private theorem box26397_15_gram119_run0_eq : (box26397_15_gram118_left.bind (run row26397Orientation.signs 32 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97a497a1b5b1a5a794a784b0647532a132b960a6b8a4b8b7a8ba97b497a497a1b5b9a5a794a784b0647593a253953284327132b9603210a4b8b7a8ba97b497a497b9a5a784a793a2935293b0838273807390429532843286718271213071203210a4b8ba97b387b9a5a784b9749674927473645293764295328432713221303210)) = box26397_15_gram119_run0 := by decide +kernel

private def box26397_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram119_run0.bind (run row26397Orientation.signs 32 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97a497a1b5b1a5a794a784b0647532a132b960a6b8a4b8b7a8ba97b497a497a1b5b9a5a794a784b0647593a253953284327132b9603210a4b8b7a8ba97b497a497))).map Grid.toRows)
private def box26397_15_gram119_run32 : Option (Grid 12) := box26397_15_gram119_run32Rows.map Grid.ofRows
private theorem box26397_15_gram119_run32_eq : (box26397_15_gram119_run0.bind (run row26397Orientation.signs 32 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97a497a1b5b1a5a794a784b0647532a132b960a6b8a4b8b7a8ba97b497a497a1b5b9a5a794a784b0647593a253953284327132b9603210a4b8b7a8ba97b497a497)) = box26397_15_gram119_run32 := by decide +kernel

private def box26397_15_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram119_run32.bind (run row26397Orientation.signs 32 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97))).map Grid.toRows)
private def box26397_15_gram119_run64 : Option (Grid 12) := box26397_15_gram119_run64Rows.map Grid.ofRows
private theorem box26397_15_gram119_run64_eq : (box26397_15_gram119_run32.bind (run row26397Orientation.signs 32 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97)) = box26397_15_gram119_run64 := by decide +kernel

private def box26397_15_gram119_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram119_run64.bind (run row26397Orientation.signs 28 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7))).map Grid.toRows)
private def box26397_15_gram119_run96 : Option (Grid 12) := box26397_15_gram119_run96Rows.map Grid.ofRows
private theorem box26397_15_gram119_run96_eq : (box26397_15_gram119_run64.bind (run row26397Orientation.signs 28 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7)) = box26397_15_gram119_run96 := by decide +kernel

private theorem box26397_15_gram119_run : box26397_15_gram118_left.bind (run row26397Orientation.signs 124 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97a497a1b5b1a5a794a784b0647532a132b960a6b8a4b8b7a8ba97b497a497a1b5b9a5a794a784b0647593a253953284327132b9603210a4b8b7a8ba97b497a497b9a5a784a793a2935293b0838273807390429532843286718271213071203210a4b8ba97b387b9a5a784b9749674927473645293764295328432713221303210) = box26397_15_gram119_run96 :=
  run_from_eq row26397Orientation.signs 32 92 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97a497a1b5b1a5a794a784b0647532a132b960a6b8a4b8b7a8ba97b497a497a1b5b9a5a794a784b0647593a253953284327132b9603210a4b8b7a8ba97b497a497b9a5a784a793a2935293b0838273807390429532843286718271213071203210a4b8ba97b387b9a5a784b9749674927473645293764295328432713221303210 box26397_15_gram119_run0_eq (run_from_eq row26397Orientation.signs 32 60 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97a497a1b5b1a5a794a784b0647532a132b960a6b8a4b8b7a8ba97b497a497a1b5b9a5a794a784b0647593a253953284327132b9603210a4b8b7a8ba97b497a497 box26397_15_gram119_run32_eq (run_from_eq row26397Orientation.signs 32 28 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97 box26397_15_gram119_run64_eq (box26397_15_gram119_run96_eq)))

def box26397_15_gram119 : Tree 12 := .close 124 0x70a6a796a096a076a6b576a490a4a794a6749674a054a0435043a7b1a6b176b165b150b154a16571b061a05171ba75a9a4b8a3b8b7a8a1b7ba97b497a497b387b476a1b5b9a5b1a5a794a78495a3a132a2b1b261b960a4b8a3b8b7a8a1b7ba97a497b387b476a1b5b1a5a794b371b0615021b960b7a8ba97a497a1b5b1a5a794a784b0647532a132b960a6b8a4b8b7a8ba97b497a497a1b5b9a5a794a784b0647593a253953284327132b9603210a4b8b7a8ba97b497a497b9a5a784a793a2935293b0838273807390429532843286718271213071203210a4b8ba97b387b9a5a784b9749674927473645293764295328432713221303210
private theorem box26397_15_gram119_checked : box26397_15_gram119.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram119_run (by decide +kernel)

private def box26397_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram118_right.bind (run row26397Orientation.signs 32 0xa4b8b261b460ba97b1a5b061b960ba97a1b5b1a5b061b960ba97a1b5b1a5b061b960b7a8ba97a1b5b1a5a794b061a490b7a8ba97a1b5b1a5a794a784a043a042a132a490b960a6b8a4b8b9a8ba97b9a5a784b0849874a253a043a042983284328671a4b8ba97b9a5a784a29352938273807390429532a432843271328271b96021307120321096749274b07490747364a29376427042))).map Grid.toRows)
private def box26397_15_gram120_run0 : Option (Grid 12) := box26397_15_gram120_run0Rows.map Grid.ofRows
private theorem box26397_15_gram120_run0_eq : (box26397_15_gram118_right.bind (run row26397Orientation.signs 32 0xa4b8b261b460ba97b1a5b061b960ba97a1b5b1a5b061b960ba97a1b5b1a5b061b960b7a8ba97a1b5b1a5a794b061a490b7a8ba97a1b5b1a5a794a784a043a042a132a490b960a6b8a4b8b9a8ba97b9a5a784b0849874a253a043a042983284328671a4b8ba97b9a5a784a29352938273807390429532a432843271328271b96021307120321096749274b07490747364a29376427042)) = box26397_15_gram120_run0 := by decide +kernel

private def box26397_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram120_run0.bind (run row26397Orientation.signs 32 0xa4b8b261b460ba97b1a5b061b960ba97a1b5b1a5b061b960ba97a1b5b1a5b061b960b7a8ba97a1b5b1a5a794b061a490b7a8ba97a1b5b1a5a794a784a043a042a132a490b960a6b8a4b8b9a8ba97b9a5a784b0849874))).map Grid.toRows)
private def box26397_15_gram120_run32 : Option (Grid 12) := box26397_15_gram120_run32Rows.map Grid.ofRows
private theorem box26397_15_gram120_run32_eq : (box26397_15_gram120_run0.bind (run row26397Orientation.signs 32 0xa4b8b261b460ba97b1a5b061b960ba97a1b5b1a5b061b960ba97a1b5b1a5b061b960b7a8ba97a1b5b1a5a794b061a490b7a8ba97a1b5b1a5a794a784a043a042a132a490b960a6b8a4b8b9a8ba97b9a5a784b0849874)) = box26397_15_gram120_run32 := by decide +kernel

private def box26397_15_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram120_run32.bind (run row26397Orientation.signs 11 0xa4b8b261b460ba97b1a5b061b960ba97a1b5b1a5b061))).map Grid.toRows)
private def box26397_15_gram120_run64 : Option (Grid 12) := box26397_15_gram120_run64Rows.map Grid.ofRows
private theorem box26397_15_gram120_run64_eq : (box26397_15_gram120_run32.bind (run row26397Orientation.signs 11 0xa4b8b261b460ba97b1a5b061b960ba97a1b5b1a5b061)) = box26397_15_gram120_run64 := by decide +kernel

private theorem box26397_15_gram120_run : box26397_15_gram118_right.bind (run row26397Orientation.signs 75 0xa4b8b261b460ba97b1a5b061b960ba97a1b5b1a5b061b960ba97a1b5b1a5b061b960b7a8ba97a1b5b1a5a794b061a490b7a8ba97a1b5b1a5a794a784a043a042a132a490b960a6b8a4b8b9a8ba97b9a5a784b0849874a253a043a042983284328671a4b8ba97b9a5a784a29352938273807390429532a432843271328271b96021307120321096749274b07490747364a29376427042) = box26397_15_gram120_run64 :=
  run_from_eq row26397Orientation.signs 32 43 0xa4b8b261b460ba97b1a5b061b960ba97a1b5b1a5b061b960ba97a1b5b1a5b061b960b7a8ba97a1b5b1a5a794b061a490b7a8ba97a1b5b1a5a794a784a043a042a132a490b960a6b8a4b8b9a8ba97b9a5a784b0849874a253a043a042983284328671a4b8ba97b9a5a784a29352938273807390429532a432843271328271b96021307120321096749274b07490747364a29376427042 box26397_15_gram120_run0_eq (run_from_eq row26397Orientation.signs 32 11 0xa4b8b261b460ba97b1a5b061b960ba97a1b5b1a5b061b960ba97a1b5b1a5b061b960b7a8ba97a1b5b1a5a794b061a490b7a8ba97a1b5b1a5a794a784a043a042a132a490b960a6b8a4b8b9a8ba97b9a5a784b0849874 box26397_15_gram120_run32_eq (box26397_15_gram120_run64_eq))

private def box26397_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram120_run64 0 0 2 4 (-95533545534319) false).map Grid.toRows)
private def box26397_15_gram120_left : Option (Grid 12) := box26397_15_gram120_leftRows.map Grid.ofRows
private theorem box26397_15_gram120_left_eq : splitChild? row26397Orientation.signs box26397_15_gram120_run64 0 0 2 4 (-95533545534319) false = box26397_15_gram120_left := by decide +kernel

private def box26397_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram120_run64 0 0 2 4 (-95533545534319) true).map Grid.toRows)
private def box26397_15_gram120_right : Option (Grid 12) := box26397_15_gram120_rightRows.map Grid.ofRows
private theorem box26397_15_gram120_right_eq : splitChild? row26397Orientation.signs box26397_15_gram120_run64 0 0 2 4 (-95533545534319) true = box26397_15_gram120_right := by decide +kernel

private def box26397_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram120_left.bind (run row26397Orientation.signs 11 0xb7a9b7a8a794a784b960a4b8b476b076967476426042))).map Grid.toRows)
private def box26397_15_gram121_run0 : Option (Grid 12) := box26397_15_gram121_run0Rows.map Grid.ofRows
private theorem box26397_15_gram121_run0_eq : (box26397_15_gram120_left.bind (run row26397Orientation.signs 11 0xb7a9b7a8a794a784b960a4b8b476b076967476426042)) = box26397_15_gram121_run0 := by decide +kernel

private theorem box26397_15_gram121_run : box26397_15_gram120_left.bind (run row26397Orientation.signs 11 0xb7a9b7a8a794a784b960a4b8b476b076967476426042) = box26397_15_gram121_run0 :=
  box26397_15_gram121_run0_eq

def box26397_15_gram121 : Tree 12 := .close 11 0xb7a9b7a8a794a784b960a4b8b476b076967476426042
private theorem box26397_15_gram121_checked : box26397_15_gram121.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram120_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram121_run (by decide +kernel)

private def box26397_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram120_right.bind (run row26397Orientation.signs 32 0x40a9a4b8b49790b6b476b9a5a065a094967495a3659376429342634260429532843265b150b18271b06142315321a6b0a69063406140213071203210a4b8b7a8b1a5a065a794a7849674927495a352a3a6936593a293a093a25376429342634290427042604295328432a132813265b150b18271b021a69032402140))).map Grid.toRows)
private def box26397_15_gram122_run0 : Option (Grid 12) := box26397_15_gram122_run0Rows.map Grid.ofRows
private theorem box26397_15_gram122_run0_eq : (box26397_15_gram120_right.bind (run row26397Orientation.signs 32 0x40a9a4b8b49790b6b476b9a5a065a094967495a3659376429342634260429532843265b150b18271b06142315321a6b0a69063406140213071203210a4b8b7a8b1a5a065a794a7849674927495a352a3a6936593a293a093a25376429342634290427042604295328432a132813265b150b18271b021a69032402140)) = box26397_15_gram122_run0 := by decide +kernel

private def box26397_15_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram122_run0.bind (run row26397Orientation.signs 30 0x40a9a4b8b49790b6b476b9a5a065a094967495a3659376429342634260429532843265b150b18271b06142315321a6b0a69063406140213071203210))).map Grid.toRows)
private def box26397_15_gram122_run32 : Option (Grid 12) := box26397_15_gram122_run32Rows.map Grid.ofRows
private theorem box26397_15_gram122_run32_eq : (box26397_15_gram122_run0.bind (run row26397Orientation.signs 30 0x40a9a4b8b49790b6b476b9a5a065a094967495a3659376429342634260429532843265b150b18271b06142315321a6b0a69063406140213071203210)) = box26397_15_gram122_run32 := by decide +kernel

private theorem box26397_15_gram122_run : box26397_15_gram120_right.bind (run row26397Orientation.signs 62 0x40a9a4b8b49790b6b476b9a5a065a094967495a3659376429342634260429532843265b150b18271b06142315321a6b0a69063406140213071203210a4b8b7a8b1a5a065a794a7849674927495a352a3a6936593a293a093a25376429342634290427042604295328432a132813265b150b18271b021a69032402140) = box26397_15_gram122_run32 :=
  run_from_eq row26397Orientation.signs 32 30 0x40a9a4b8b49790b6b476b9a5a065a094967495a3659376429342634260429532843265b150b18271b06142315321a6b0a69063406140213071203210a4b8b7a8b1a5a065a794a7849674927495a352a3a6936593a293a093a25376429342634290427042604295328432a132813265b150b18271b021a69032402140 box26397_15_gram122_run0_eq (box26397_15_gram122_run32_eq)

def box26397_15_gram122 : Tree 12 := .close 62 0x40a9a4b8b49790b6b476b9a5a065a094967495a3659376429342634260429532843265b150b18271b06142315321a6b0a69063406140213071203210a4b8b7a8b1a5a065a794a7849674927495a352a3a6936593a293a093a25376429342634290427042604295328432a132813265b150b18271b021a69032402140
private theorem box26397_15_gram122_checked : box26397_15_gram122.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram122_run (by decide +kernel)

def box26397_15_gram120 : Tree 12 := .split 75 0xa4b8b261b460ba97b1a5b061b960ba97a1b5b1a5b061b960ba97a1b5b1a5b061b960b7a8ba97a1b5b1a5a794b061a490b7a8ba97a1b5b1a5a794a784a043a042a132a490b960a6b8a4b8b9a8ba97b9a5a784b0849874a253a043a042983284328671a4b8ba97b9a5a784a29352938273807390429532a432843271328271b96021307120321096749274b07490747364a29376427042 2 4 (-95533545534319) box26397_15_gram121 box26397_15_gram122
private theorem box26397_15_gram120_checked : box26397_15_gram120.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram118_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram120_run box26397_15_gram120_left_eq box26397_15_gram120_right_eq box26397_15_gram121_checked box26397_15_gram122_checked

def box26397_15_gram118 : Tree 12 := .split 41 0xb460b0845293804384328271b460213071203210ba7321307364b061b9606340324061402140b387b07621947364326491646042b471716063407140614063106072b9627042709490429674927484727642 4 7 (-108548709445532) box26397_15_gram119 box26397_15_gram120
private theorem box26397_15_gram118_checked : box26397_15_gram118.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram118_run box26397_15_gram118_left_eq box26397_15_gram118_right_eq box26397_15_gram119_checked box26397_15_gram120_checked

private def box26397_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram117_right.bind (run row26397Orientation.signs 11 0x21402130324032102194916421606094967492747642))).map Grid.toRows)
private def box26397_15_gram123_run0 : Option (Grid 12) := box26397_15_gram123_run0Rows.map Grid.ofRows
private theorem box26397_15_gram123_run0_eq : (box26397_15_gram117_right.bind (run row26397Orientation.signs 11 0x21402130324032102194916421606094967492747642)) = box26397_15_gram123_run0 := by decide +kernel

private theorem box26397_15_gram123_run : box26397_15_gram117_right.bind (run row26397Orientation.signs 11 0x21402130324032102194916421606094967492747642) = box26397_15_gram123_run0 :=
  box26397_15_gram123_run0_eq

def box26397_15_gram123 : Tree 12 := .close 11 0x21402130324032102194916421606094967492747642
private theorem box26397_15_gram123_checked : box26397_15_gram123.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram117_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram123_run (by decide +kernel)

def box26397_15_gram117 : Tree 12 := .split 2 0xa2979274 2 4 (-86153949308502) box26397_15_gram118 box26397_15_gram123
private theorem box26397_15_gram117_checked : box26397_15_gram117.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram117_run box26397_15_gram117_left_eq box26397_15_gram117_right_eq box26397_15_gram118_checked box26397_15_gram123_checked

private theorem box26397_15_gram124_run : box26397_15_gram116_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram116_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram116_right

private def box26397_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram116_right 0 0 2 4 (-86153949308502) false).map Grid.toRows)
private def box26397_15_gram124_left : Option (Grid 12) := box26397_15_gram124_leftRows.map Grid.ofRows
private theorem box26397_15_gram124_left_eq : splitChild? row26397Orientation.signs box26397_15_gram116_right 0 0 2 4 (-86153949308502) false = box26397_15_gram124_left := by decide +kernel

private def box26397_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram116_right 0 0 2 4 (-86153949308502) true).map Grid.toRows)
private def box26397_15_gram124_right : Option (Grid 12) := box26397_15_gram124_rightRows.map Grid.ofRows
private theorem box26397_15_gram124_right_eq : splitChild? row26397Orientation.signs box26397_15_gram116_right 0 0 2 4 (-86153949308502) true = box26397_15_gram124_right := by decide +kernel

private def box26397_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram124_left.bind (run row26397Orientation.signs 1 0x2140))).map Grid.toRows)
private def box26397_15_gram125_run0 : Option (Grid 12) := box26397_15_gram125_run0Rows.map Grid.ofRows
private theorem box26397_15_gram125_run0_eq : (box26397_15_gram124_left.bind (run row26397Orientation.signs 1 0x2140)) = box26397_15_gram125_run0 := by decide +kernel

private theorem box26397_15_gram125_run : box26397_15_gram124_left.bind (run row26397Orientation.signs 1 0x2140) = box26397_15_gram125_run0 :=
  box26397_15_gram125_run0_eq

private def box26397_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram125_run0 0 0 4 7 (-86070898733552) false).map Grid.toRows)
private def box26397_15_gram125_left : Option (Grid 12) := box26397_15_gram125_leftRows.map Grid.ofRows
private theorem box26397_15_gram125_left_eq : splitChild? row26397Orientation.signs box26397_15_gram125_run0 0 0 4 7 (-86070898733552) false = box26397_15_gram125_left := by decide +kernel

private def box26397_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram125_run0 0 0 4 7 (-86070898733552) true).map Grid.toRows)
private def box26397_15_gram125_right : Option (Grid 12) := box26397_15_gram125_rightRows.map Grid.ofRows
private theorem box26397_15_gram125_right_eq : splitChild? row26397Orientation.signs box26397_15_gram125_run0 0 0 4 7 (-86070898733552) true = box26397_15_gram125_right := by decide +kernel

private def box26397_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram125_left.bind (run row26397Orientation.signs 32 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432a132b96021303210b9a8b0849874a29352938273ba63a253804398328432ba81b32121303210a6b8b2838273ba53a432a1322130b387b4767364a693a29352938671b261b061b4606340324071406140214032102194b0749074916470426042b4718471716091406140706460929042a697a2976394a7849674927471647642))).map Grid.toRows)
private def box26397_15_gram126_run0 : Option (Grid 12) := box26397_15_gram126_run0Rows.map Grid.ofRows
private theorem box26397_15_gram126_run0_eq : (box26397_15_gram125_left.bind (run row26397Orientation.signs 32 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432a132b96021303210b9a8b0849874a29352938273ba63a253804398328432ba81b32121303210a6b8b2838273ba53a432a1322130b387b4767364a693a29352938671b261b061b4606340324071406140214032102194b0749074916470426042b4718471716091406140706460929042a697a2976394a7849674927471647642)) = box26397_15_gram126_run0 := by decide +kernel

private def box26397_15_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram126_run0.bind (run row26397Orientation.signs 32 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432a132b96021303210b9a8b0849874a29352938273ba63a253804398328432ba81b32121303210a6b8b2838273ba53a432a1322130b387b4767364a693a2935293))).map Grid.toRows)
private def box26397_15_gram126_run32 : Option (Grid 12) := box26397_15_gram126_run32Rows.map Grid.ofRows
private theorem box26397_15_gram126_run32_eq : (box26397_15_gram126_run0.bind (run row26397Orientation.signs 32 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432a132b96021303210b9a8b0849874a29352938273ba63a253804398328432ba81b32121303210a6b8b2838273ba53a432a1322130b387b4767364a693a2935293)) = box26397_15_gram126_run32 := by decide +kernel

private def box26397_15_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram126_run32.bind (run row26397Orientation.signs 32 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432))).map Grid.toRows)
private def box26397_15_gram126_run64 : Option (Grid 12) := box26397_15_gram126_run64Rows.map Grid.ofRows
private theorem box26397_15_gram126_run64_eq : (box26397_15_gram126_run32.bind (run row26397Orientation.signs 32 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432)) = box26397_15_gram126_run64 := by decide +kernel

private def box26397_15_gram126_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram126_run64.bind (run row26397Orientation.signs 23 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210))).map Grid.toRows)
private def box26397_15_gram126_run96 : Option (Grid 12) := box26397_15_gram126_run96Rows.map Grid.ofRows
private theorem box26397_15_gram126_run96_eq : (box26397_15_gram126_run64.bind (run row26397Orientation.signs 23 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210)) = box26397_15_gram126_run96 := by decide +kernel

private theorem box26397_15_gram126_run : box26397_15_gram125_left.bind (run row26397Orientation.signs 119 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432a132b96021303210b9a8b0849874a29352938273ba63a253804398328432ba81b32121303210a6b8b2838273ba53a432a1322130b387b4767364a693a29352938671b261b061b4606340324071406140214032102194b0749074916470426042b4718471716091406140706460929042a697a2976394a7849674927471647642) = box26397_15_gram126_run96 :=
  run_from_eq row26397Orientation.signs 32 87 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432a132b96021303210b9a8b0849874a29352938273ba63a253804398328432ba81b32121303210a6b8b2838273ba53a432a1322130b387b4767364a693a29352938671b261b061b4606340324071406140214032102194b0749074916470426042b4718471716091406140706460929042a697a2976394a7849674927471647642 box26397_15_gram126_run0_eq (run_from_eq row26397Orientation.signs 32 55 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432a132b96021303210b9a8b0849874a29352938273ba63a253804398328432ba81b32121303210a6b8b2838273ba53a432a1322130b387b4767364a693a2935293 box26397_15_gram126_run32_eq (run_from_eq row26397Orientation.signs 32 23 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432 box26397_15_gram126_run64_eq (box26397_15_gram126_run96_eq)))

private def box26397_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram126_run96 0 0 2 4 (-95533545534319) false).map Grid.toRows)
private def box26397_15_gram126_left : Option (Grid 12) := box26397_15_gram126_leftRows.map Grid.ofRows
private theorem box26397_15_gram126_left_eq : splitChild? row26397Orientation.signs box26397_15_gram126_run96 0 0 2 4 (-95533545534319) false = box26397_15_gram126_left := by decide +kernel

private def box26397_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram126_run96 0 0 2 4 (-95533545534319) true).map Grid.toRows)
private def box26397_15_gram126_right : Option (Grid 12) := box26397_15_gram126_rightRows.map Grid.ofRows
private theorem box26397_15_gram126_right_eq : splitChild? row26397Orientation.signs box26397_15_gram126_run96 0 0 2 4 (-95533545534319) true = box26397_15_gram126_right := by decide +kernel

private def box26397_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram126_left.bind (run row26397Orientation.signs 30 0xa761a6b0a7b9b7a9b0a9b9a8b7a8a1b5a794a094a7849874a043b061ba90b96061407120a4b8b476b076a094967490747642a0427042604284323240))).map Grid.toRows)
private def box26397_15_gram127_run0 : Option (Grid 12) := box26397_15_gram127_run0Rows.map Grid.ofRows
private theorem box26397_15_gram127_run0_eq : (box26397_15_gram126_left.bind (run row26397Orientation.signs 30 0xa761a6b0a7b9b7a9b0a9b9a8b7a8a1b5a794a094a7849874a043b061ba90b96061407120a4b8b476b076a094967490747642a0427042604284323240)) = box26397_15_gram127_run0 := by decide +kernel

private theorem box26397_15_gram127_run : box26397_15_gram126_left.bind (run row26397Orientation.signs 30 0xa761a6b0a7b9b7a9b0a9b9a8b7a8a1b5a794a094a7849874a043b061ba90b96061407120a4b8b476b076a094967490747642a0427042604284323240) = box26397_15_gram127_run0 :=
  box26397_15_gram127_run0_eq

def box26397_15_gram127 : Tree 12 := .close 30 0xa761a6b0a7b9b7a9b0a9b9a8b7a8a1b5a794a094a7849874a043b061ba90b96061407120a4b8b476b076a094967490747642a0427042604284323240
private theorem box26397_15_gram127_checked : box26397_15_gram127.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram126_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram127_run (by decide +kernel)

private def box26397_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram126_right.bind (run row26397Orientation.signs 32 0x90b690a6a096b076a065a0949674659376429342634290426042953265b150b1b06142315321a69096406340924061402130742042103210a6b8a4b8b9a8b7a8ba978697b1a5a794a194a094a7849874967492749174907495a352a3a293a093a0437642934290426042843271328271b96092403240714021407420))).map Grid.toRows)
private def box26397_15_gram128_run0 : Option (Grid 12) := box26397_15_gram128_run0Rows.map Grid.ofRows
private theorem box26397_15_gram128_run0_eq : (box26397_15_gram126_right.bind (run row26397Orientation.signs 32 0x90b690a6a096b076a065a0949674659376429342634290426042953265b150b1b06142315321a69096406340924061402130742042103210a6b8a4b8b9a8b7a8ba978697b1a5a794a194a094a7849874967492749174907495a352a3a293a093a0437642934290426042843271328271b96092403240714021407420)) = box26397_15_gram128_run0 := by decide +kernel

private def box26397_15_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram128_run0.bind (run row26397Orientation.signs 30 0x90b690a6a096b076a065a0949674659376429342634290426042953265b150b1b06142315321a69096406340924061402130742042103210a6b8a4b8))).map Grid.toRows)
private def box26397_15_gram128_run32 : Option (Grid 12) := box26397_15_gram128_run32Rows.map Grid.ofRows
private theorem box26397_15_gram128_run32_eq : (box26397_15_gram128_run0.bind (run row26397Orientation.signs 30 0x90b690a6a096b076a065a0949674659376429342634290426042953265b150b1b06142315321a69096406340924061402130742042103210a6b8a4b8)) = box26397_15_gram128_run32 := by decide +kernel

private theorem box26397_15_gram128_run : box26397_15_gram126_right.bind (run row26397Orientation.signs 62 0x90b690a6a096b076a065a0949674659376429342634290426042953265b150b1b06142315321a69096406340924061402130742042103210a6b8a4b8b9a8b7a8ba978697b1a5a794a194a094a7849874967492749174907495a352a3a293a093a0437642934290426042843271328271b96092403240714021407420) = box26397_15_gram128_run32 :=
  run_from_eq row26397Orientation.signs 32 30 0x90b690a6a096b076a065a0949674659376429342634290426042953265b150b1b06142315321a69096406340924061402130742042103210a6b8a4b8b9a8b7a8ba978697b1a5a794a194a094a7849874967492749174907495a352a3a293a093a0437642934290426042843271328271b96092403240714021407420 box26397_15_gram128_run0_eq (box26397_15_gram128_run32_eq)

def box26397_15_gram128 : Tree 12 := .close 62 0x90b690a6a096b076a065a0949674659376429342634290426042953265b150b1b06142315321a69096406340924061402130742042103210a6b8a4b8b9a8b7a8ba978697b1a5a794a194a094a7849874967492749174907495a352a3a293a093a0437642934290426042843271328271b96092403240714021407420
private theorem box26397_15_gram128_checked : box26397_15_gram128.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram128_run (by decide +kernel)

def box26397_15_gram126 : Tree 12 := .split 119 0xa4b8b9a8b7a8ba97b476a784987482738432b061b9603210a4b8b7a8ba97b1a5a7948432a132b061b96021303210b9a8ba97b1a5a7849874b061a490b9602130a4b8ba97b1a58432a132b061b960ba97b1a5a784b084a2938273a253a0438043a0423210a4b8b9a8ba9798748432a132b96021303210b9a8b0849874a29352938273ba63a253804398328432ba81b32121303210a6b8b2838273ba53a432a1322130b387b4767364a693a29352938671b261b061b4606340324071406140214032102194b0749074916470426042b4718471716091406140706460929042a697a2976394a7849674927471647642 2 4 (-95533545534319) box26397_15_gram127 box26397_15_gram128
private theorem box26397_15_gram126_checked : box26397_15_gram126.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram125_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram126_run box26397_15_gram126_left_eq box26397_15_gram126_right_eq box26397_15_gram127_checked box26397_15_gram128_checked

private def box26397_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram125_right.bind (run row26397Orientation.signs 32 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97a087b1a5a794a1948432a490b960b4602130a4b8b9a8ba97a087b084ba749874b074827380738043983284328271a490b960b46032402140a497a187a08791742174b07493647364a79332709640734063407140614084b7b4769074807470426042b47171607130742071947364916470646092b96290426394967492747642))).map Grid.toRows)
private def box26397_15_gram129_run0 : Option (Grid 12) := box26397_15_gram129_run0Rows.map Grid.ofRows
private theorem box26397_15_gram129_run0_eq : (box26397_15_gram125_right.bind (run row26397Orientation.signs 32 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97a087b1a5a794a1948432a490b960b4602130a4b8b9a8ba97a087b084ba749874b074827380738043983284328271a490b960b46032402140a497a187a08791742174b07493647364a79332709640734063407140614084b7b4769074807470426042b47171607130742071947364916470646092b96290426394967492747642)) = box26397_15_gram129_run0 := by decide +kernel

private def box26397_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram129_run0.bind (run row26397Orientation.signs 32 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97a087b1a5a794a1948432a490b960b4602130a4b8b9a8ba97a087b084ba749874b074827380738043983284328271a490b960b46032402140a497a187a0879174))).map Grid.toRows)
private def box26397_15_gram129_run32 : Option (Grid 12) := box26397_15_gram129_run32Rows.map Grid.ofRows
private theorem box26397_15_gram129_run32_eq : (box26397_15_gram129_run0.bind (run row26397Orientation.signs 32 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97a087b1a5a794a1948432a490b960b4602130a4b8b9a8ba97a087b084ba749874b074827380738043983284328271a490b960b46032402140a497a187a0879174)) = box26397_15_gram129_run32 := by decide +kernel

private def box26397_15_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram129_run32.bind (run row26397Orientation.signs 32 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97))).map Grid.toRows)
private def box26397_15_gram129_run64 : Option (Grid 12) := box26397_15_gram129_run64Rows.map Grid.ofRows
private theorem box26397_15_gram129_run64_eq : (box26397_15_gram129_run32.bind (run row26397Orientation.signs 32 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97)) = box26397_15_gram129_run64 := by decide +kernel

private def box26397_15_gram129_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram129_run64.bind (run row26397Orientation.signs 12 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094))).map Grid.toRows)
private def box26397_15_gram129_run96 : Option (Grid 12) := box26397_15_gram129_run96Rows.map Grid.ofRows
private theorem box26397_15_gram129_run96_eq : (box26397_15_gram129_run64.bind (run row26397Orientation.signs 12 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094)) = box26397_15_gram129_run96 := by decide +kernel

private theorem box26397_15_gram129_run : box26397_15_gram125_right.bind (run row26397Orientation.signs 108 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97a087b1a5a794a1948432a490b960b4602130a4b8b9a8ba97a087b084ba749874b074827380738043983284328271a490b960b46032402140a497a187a08791742174b07493647364a79332709640734063407140614084b7b4769074807470426042b47171607130742071947364916470646092b96290426394967492747642) = box26397_15_gram129_run96 :=
  run_from_eq row26397Orientation.signs 32 76 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97a087b1a5a794a1948432a490b960b4602130a4b8b9a8ba97a087b084ba749874b074827380738043983284328271a490b960b46032402140a497a187a08791742174b07493647364a79332709640734063407140614084b7b4769074807470426042b47171607130742071947364916470646092b96290426394967492747642 box26397_15_gram129_run0_eq (run_from_eq row26397Orientation.signs 32 44 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97a087b1a5a794a1948432a490b960b4602130a4b8b9a8ba97a087b084ba749874b074827380738043983284328271a490b960b46032402140a497a187a0879174 box26397_15_gram129_run32_eq (run_from_eq row26397Orientation.signs 32 12 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97 box26397_15_gram129_run64_eq (box26397_15_gram129_run96_eq)))

def box26397_15_gram129 : Tree 12 := .close 108 0xb1a9a1b5b1a5a1949174b9a0ba90b960a4b8a1b5a065a094b074843265b150b1b471b061ba90a690b960b46071203210a6b8a4b8b9a8b1a5a194a09498749174b074a0938273a04384328671b061213071203210a4b8ba97a087b1a5a794a1948432a490b960b4602130a4b8b9a8ba97a087b084ba749874b074827380738043983284328271a490b960b46032402140a497a187a08791742174b07493647364a79332709640734063407140614084b7b4769074807470426042b47171607130742071947364916470646092b96290426394967492747642
private theorem box26397_15_gram129_checked : box26397_15_gram129.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram125_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram129_run (by decide +kernel)

def box26397_15_gram125 : Tree 12 := .split 1 0x2140 4 7 (-86070898733552) box26397_15_gram126 box26397_15_gram129
private theorem box26397_15_gram125_checked : box26397_15_gram125.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram124_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram125_run box26397_15_gram125_left_eq box26397_15_gram125_right_eq box26397_15_gram126_checked box26397_15_gram129_checked

private def box26397_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram124_right.bind (run row26397Orientation.signs 9 0x724070427064609290426094967492747642))).map Grid.toRows)
private def box26397_15_gram130_run0 : Option (Grid 12) := box26397_15_gram130_run0Rows.map Grid.ofRows
private theorem box26397_15_gram130_run0_eq : (box26397_15_gram124_right.bind (run row26397Orientation.signs 9 0x724070427064609290426094967492747642)) = box26397_15_gram130_run0 := by decide +kernel

private theorem box26397_15_gram130_run : box26397_15_gram124_right.bind (run row26397Orientation.signs 9 0x724070427064609290426094967492747642) = box26397_15_gram130_run0 :=
  box26397_15_gram130_run0_eq

def box26397_15_gram130 : Tree 12 := .close 9 0x724070427064609290426094967492747642
private theorem box26397_15_gram130_checked : box26397_15_gram130.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram124_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram130_run (by decide +kernel)

def box26397_15_gram124 : Tree 12 := .split 0 0x0 2 4 (-86153949308502) box26397_15_gram125 box26397_15_gram130
private theorem box26397_15_gram124_checked : box26397_15_gram124.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram116_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram124_run box26397_15_gram124_left_eq box26397_15_gram124_right_eq box26397_15_gram125_checked box26397_15_gram130_checked

def box26397_15_gram116 : Tree 12 := .split 0 0x0 4 7 (-97309804089542) box26397_15_gram117 box26397_15_gram124
private theorem box26397_15_gram116_checked : box26397_15_gram116.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram116_run box26397_15_gram116_left_eq box26397_15_gram116_right_eq box26397_15_gram117_checked box26397_15_gram124_checked

private def box26397_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram115_right.bind (run row26397Orientation.signs 4 0x3210216076426042))).map Grid.toRows)
private def box26397_15_gram131_run0 : Option (Grid 12) := box26397_15_gram131_run0Rows.map Grid.ofRows
private theorem box26397_15_gram131_run0_eq : (box26397_15_gram115_right.bind (run row26397Orientation.signs 4 0x3210216076426042)) = box26397_15_gram131_run0 := by decide +kernel

private theorem box26397_15_gram131_run : box26397_15_gram115_right.bind (run row26397Orientation.signs 4 0x3210216076426042) = box26397_15_gram131_run0 :=
  box26397_15_gram131_run0_eq

private def box26397_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram131_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box26397_15_gram131_left : Option (Grid 12) := box26397_15_gram131_leftRows.map Grid.ofRows
private theorem box26397_15_gram131_left_eq : splitChild? row26397Orientation.signs box26397_15_gram131_run0 0 0 4 7 (-97309804089542) false = box26397_15_gram131_left := by decide +kernel

private def box26397_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram131_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box26397_15_gram131_right : Option (Grid 12) := box26397_15_gram131_rightRows.map Grid.ofRows
private theorem box26397_15_gram131_right_eq : splitChild? row26397Orientation.signs box26397_15_gram131_run0 0 0 4 7 (-97309804089542) true = box26397_15_gram131_right := by decide +kernel

private def box26397_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram131_left.bind (run row26397Orientation.signs 11 0x40727062764274207094906290429674927470627642))).map Grid.toRows)
private def box26397_15_gram132_run0 : Option (Grid 12) := box26397_15_gram132_run0Rows.map Grid.ofRows
private theorem box26397_15_gram132_run0_eq : (box26397_15_gram131_left.bind (run row26397Orientation.signs 11 0x40727062764274207094906290429674927470627642)) = box26397_15_gram132_run0 := by decide +kernel

private theorem box26397_15_gram132_run : box26397_15_gram131_left.bind (run row26397Orientation.signs 11 0x40727062764274207094906290429674927470627642) = box26397_15_gram132_run0 :=
  box26397_15_gram132_run0_eq

def box26397_15_gram132 : Tree 12 := .close 11 0x40727062764274207094906290429674927470627642
private theorem box26397_15_gram132_checked : box26397_15_gram132.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram131_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram132_run (by decide +kernel)

private def box26397_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram131_right.bind (run row26397Orientation.signs 8 0x31202143324032909062904296749274))).map Grid.toRows)
private def box26397_15_gram133_run0 : Option (Grid 12) := box26397_15_gram133_run0Rows.map Grid.ofRows
private theorem box26397_15_gram133_run0_eq : (box26397_15_gram131_right.bind (run row26397Orientation.signs 8 0x31202143324032909062904296749274)) = box26397_15_gram133_run0 := by decide +kernel

private theorem box26397_15_gram133_run : box26397_15_gram131_right.bind (run row26397Orientation.signs 8 0x31202143324032909062904296749274) = box26397_15_gram133_run0 :=
  box26397_15_gram133_run0_eq

def box26397_15_gram133 : Tree 12 := .close 8 0x31202143324032909062904296749274
private theorem box26397_15_gram133_checked : box26397_15_gram133.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram131_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram133_run (by decide +kernel)

def box26397_15_gram131 : Tree 12 := .split 4 0x3210216076426042 4 7 (-97309804089542) box26397_15_gram132 box26397_15_gram133
private theorem box26397_15_gram131_checked : box26397_15_gram131.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram115_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram131_run box26397_15_gram131_left_eq box26397_15_gram131_right_eq box26397_15_gram132_checked box26397_15_gram133_checked

def box26397_15_gram115 : Tree 12 := .split 0 0x0 2 4 (-67394756856869) box26397_15_gram116 box26397_15_gram131
theorem box26397_15_gram115_checked : box26397_15_gram115.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram115_run box26397_15_gram115_left_eq box26397_15_gram115_right_eq box26397_15_gram116_checked box26397_15_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
