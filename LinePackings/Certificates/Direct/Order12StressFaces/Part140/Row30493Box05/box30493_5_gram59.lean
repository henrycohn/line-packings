module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

/-! # Gram checks for row 30493 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_5_gram59_run : box30493_5_gram39_right.bind (run row30493Orientation.signs 0 0x0) = box30493_5_gram39_right :=
  run_from_zero row30493Orientation.signs 0 box30493_5_gram39_right

private def box30493_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram39_right 0 0 2 3 (77427599344693) false).map Grid.toRows)
private def box30493_5_gram59_left : Option (Grid 12) := box30493_5_gram59_leftRows.map Grid.ofRows
private theorem box30493_5_gram59_left_eq : splitChild? row30493Orientation.signs box30493_5_gram39_right 0 0 2 3 (77427599344693) false = box30493_5_gram59_left := by decide +kernel

private def box30493_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram39_right 0 0 2 3 (77427599344693) true).map Grid.toRows)
private def box30493_5_gram59_right : Option (Grid 12) := box30493_5_gram59_rightRows.map Grid.ofRows
private theorem box30493_5_gram59_right_eq : splitChild? row30493Orientation.signs box30493_5_gram39_right 0 0 2 3 (77427599344693) true = box30493_5_gram59_right := by decide +kernel

private def box30493_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram59_left.bind (run row30493Orientation.signs 5 0xb072b253b37575327032))).map Grid.toRows)
private def box30493_5_gram60_run0 : Option (Grid 12) := box30493_5_gram60_run0Rows.map Grid.ofRows
private theorem box30493_5_gram60_run0_eq : (box30493_5_gram59_left.bind (run row30493Orientation.signs 5 0xb072b253b37575327032)) = box30493_5_gram60_run0 := by decide +kernel

private theorem box30493_5_gram60_run : box30493_5_gram59_left.bind (run row30493Orientation.signs 5 0xb072b253b37575327032) = box30493_5_gram60_run0 :=
  box30493_5_gram60_run0_eq

private def box30493_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram60_run0 0 0 3 5 (-77427599344694) false).map Grid.toRows)
private def box30493_5_gram60_left : Option (Grid 12) := box30493_5_gram60_leftRows.map Grid.ofRows
private theorem box30493_5_gram60_left_eq : splitChild? row30493Orientation.signs box30493_5_gram60_run0 0 0 3 5 (-77427599344694) false = box30493_5_gram60_left := by decide +kernel

private def box30493_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram60_run0 0 0 3 5 (-77427599344694) true).map Grid.toRows)
private def box30493_5_gram60_right : Option (Grid 12) := box30493_5_gram60_rightRows.map Grid.ofRows
private theorem box30493_5_gram60_right_eq : splitChild? row30493Orientation.signs box30493_5_gram60_run0 0 0 3 5 (-77427599344694) true = box30493_5_gram60_right := by decide +kernel

private def box30493_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram60_left.bind (run row30493Orientation.signs 32 0x803181ba31baa185b194a194a5b3b953a982a382957191a4a2b3a982a382a185a5b3a2b3a382a2b3a3828160b1759175a2b381207120a3b8a2b792b6a7b3b953b8539853b253b86071602150a3b876b5b375b07580739563b8538753865382536352605275325032))).map Grid.toRows)
private def box30493_5_gram61_run0 : Option (Grid 12) := box30493_5_gram61_run0Rows.map Grid.ofRows
private theorem box30493_5_gram61_run0_eq : (box30493_5_gram60_left.bind (run row30493Orientation.signs 32 0x803181ba31baa185b194a194a5b3b953a982a382957191a4a2b3a982a382a185a5b3a2b3a382a2b3a3828160b1759175a2b381207120a3b8a2b792b6a7b3b953b8539853b253b86071602150a3b876b5b375b07580739563b8538753865382536352605275325032)) = box30493_5_gram61_run0 := by decide +kernel

private def box30493_5_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram61_run0.bind (run row30493Orientation.signs 20 0x803181ba31baa185b194a194a5b3b953a982a382957191a4a2b3a982a382a185a5b3a2b3a382a2b3))).map Grid.toRows)
private def box30493_5_gram61_run32 : Option (Grid 12) := box30493_5_gram61_run32Rows.map Grid.ofRows
private theorem box30493_5_gram61_run32_eq : (box30493_5_gram61_run0.bind (run row30493Orientation.signs 20 0x803181ba31baa185b194a194a5b3b953a982a382957191a4a2b3a982a382a185a5b3a2b3a382a2b3)) = box30493_5_gram61_run32 := by decide +kernel

private theorem box30493_5_gram61_run : box30493_5_gram60_left.bind (run row30493Orientation.signs 52 0x803181ba31baa185b194a194a5b3b953a982a382957191a4a2b3a982a382a185a5b3a2b3a382a2b3a3828160b1759175a2b381207120a3b8a2b792b6a7b3b953b8539853b253b86071602150a3b876b5b375b07580739563b8538753865382536352605275325032) = box30493_5_gram61_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x803181ba31baa185b194a194a5b3b953a982a382957191a4a2b3a982a382a185a5b3a2b3a382a2b3a3828160b1759175a2b381207120a3b8a2b792b6a7b3b953b8539853b253b86071602150a3b876b5b375b07580739563b8538753865382536352605275325032 box30493_5_gram61_run0_eq (box30493_5_gram61_run32_eq)

def box30493_5_gram61 : Tree 12 := .close 52 0x803181ba31baa185b194a194a5b3b953a982a382957191a4a2b3a982a382a185a5b3a2b3a382a2b3a3828160b1759175a2b381207120a3b8a2b792b6a7b3b953b8539853b253b86071602150a3b876b5b375b07580739563b8538753865382536352605275325032
private theorem box30493_5_gram61_checked : box30493_5_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram61_run (by decide +kernel)

private def box30493_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram60_right.bind (run row30493Orientation.signs 32 0x803181ba31bab1a8a185b175a194a5b3a982a3829832816092b691756175a2b3b9539753b253a3829532716092b6a2b3b953953281207120a3b8a2b792b676b5b375a7b3b563b953b853b253b86021602150b3757683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_5_gram62_run0 : Option (Grid 12) := box30493_5_gram62_run0Rows.map Grid.ofRows
private theorem box30493_5_gram62_run0_eq : (box30493_5_gram60_right.bind (run row30493Orientation.signs 32 0x803181ba31bab1a8a185b175a194a5b3a982a3829832816092b691756175a2b3b9539753b253a3829532716092b6a2b3b953953281207120a3b8a2b792b676b5b375a7b3b563b953b853b253b86021602150b3757683807395638753865382536352605275325032)) = box30493_5_gram62_run0 := by decide +kernel

private def box30493_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram62_run0.bind (run row30493Orientation.signs 20 0x803181ba31bab1a8a185b175a194a5b3a982a3829832816092b691756175a2b3b9539753b253a382))).map Grid.toRows)
private def box30493_5_gram62_run32 : Option (Grid 12) := box30493_5_gram62_run32Rows.map Grid.ofRows
private theorem box30493_5_gram62_run32_eq : (box30493_5_gram62_run0.bind (run row30493Orientation.signs 20 0x803181ba31bab1a8a185b175a194a5b3a982a3829832816092b691756175a2b3b9539753b253a382)) = box30493_5_gram62_run32 := by decide +kernel

private theorem box30493_5_gram62_run : box30493_5_gram60_right.bind (run row30493Orientation.signs 52 0x803181ba31bab1a8a185b175a194a5b3a982a3829832816092b691756175a2b3b9539753b253a3829532716092b6a2b3b953953281207120a3b8a2b792b676b5b375a7b3b563b953b853b253b86021602150b3757683807395638753865382536352605275325032) = box30493_5_gram62_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x803181ba31bab1a8a185b175a194a5b3a982a3829832816092b691756175a2b3b9539753b253a3829532716092b6a2b3b953953281207120a3b8a2b792b676b5b375a7b3b563b953b853b253b86021602150b3757683807395638753865382536352605275325032 box30493_5_gram62_run0_eq (box30493_5_gram62_run32_eq)

def box30493_5_gram62 : Tree 12 := .close 52 0x803181ba31bab1a8a185b175a194a5b3a982a3829832816092b691756175a2b3b9539753b253a3829532716092b6a2b3b953953281207120a3b8a2b792b676b5b375a7b3b563b953b853b253b86021602150b3757683807395638753865382536352605275325032
private theorem box30493_5_gram62_checked : box30493_5_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram62_run (by decide +kernel)

def box30493_5_gram60 : Tree 12 := .split 5 0xb072b253b37575327032 3 5 (-77427599344694) box30493_5_gram61 box30493_5_gram62
private theorem box30493_5_gram60_checked : box30493_5_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram60_run box30493_5_gram60_left_eq box30493_5_gram60_right_eq box30493_5_gram61_checked box30493_5_gram62_checked

private def box30493_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram59_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_5_gram63_run0 : Option (Grid 12) := box30493_5_gram63_run0Rows.map Grid.ofRows
private theorem box30493_5_gram63_run0_eq : (box30493_5_gram59_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_5_gram63_run0 := by decide +kernel

private theorem box30493_5_gram63_run : box30493_5_gram59_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_5_gram63_run0 :=
  box30493_5_gram63_run0_eq

private def box30493_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram63_run0 0 0 3 5 (-77427599344694) false).map Grid.toRows)
private def box30493_5_gram63_left : Option (Grid 12) := box30493_5_gram63_leftRows.map Grid.ofRows
private theorem box30493_5_gram63_left_eq : splitChild? row30493Orientation.signs box30493_5_gram63_run0 0 0 3 5 (-77427599344694) false = box30493_5_gram63_left := by decide +kernel

private def box30493_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram63_run0 0 0 3 5 (-77427599344694) true).map Grid.toRows)
private def box30493_5_gram63_right : Option (Grid 12) := box30493_5_gram63_rightRows.map Grid.ofRows
private theorem box30493_5_gram63_right_eq : splitChild? row30493Orientation.signs box30493_5_gram63_run0 0 0 3 5 (-77427599344694) true = box30493_5_gram63_right := by decide +kernel

private def box30493_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram63_left.bind (run row30493Orientation.signs 5 0xb853b375215395327532))).map Grid.toRows)
private def box30493_5_gram64_run0 : Option (Grid 12) := box30493_5_gram64_run0Rows.map Grid.ofRows
private theorem box30493_5_gram64_run0_eq : (box30493_5_gram63_left.bind (run row30493Orientation.signs 5 0xb853b375215395327532)) = box30493_5_gram64_run0 := by decide +kernel

private theorem box30493_5_gram64_run : box30493_5_gram63_left.bind (run row30493Orientation.signs 5 0xb853b375215395327532) = box30493_5_gram64_run0 :=
  box30493_5_gram64_run0_eq

private def box30493_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram64_run0 0 0 2 3 (83272003855394) false).map Grid.toRows)
private def box30493_5_gram64_left : Option (Grid 12) := box30493_5_gram64_leftRows.map Grid.ofRows
private theorem box30493_5_gram64_left_eq : splitChild? row30493Orientation.signs box30493_5_gram64_run0 0 0 2 3 (83272003855394) false = box30493_5_gram64_left := by decide +kernel

private def box30493_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram64_run0 0 0 2 3 (83272003855394) true).map Grid.toRows)
private def box30493_5_gram64_right : Option (Grid 12) := box30493_5_gram64_rightRows.map Grid.ofRows
private theorem box30493_5_gram64_right_eq : splitChild? row30493Orientation.signs box30493_5_gram64_run0 0 0 2 3 (83272003855394) true = box30493_5_gram64_right := by decide +kernel

private def box30493_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram64_left.bind (run row30493Orientation.signs 32 0x821081bab1a8a185a194a5b3a982a3828160b17591756175a2b381207120a3b8a2b792b6a7b3b953b85398539753b253b8602150b375b07576838073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_5_gram65_run0 : Option (Grid 12) := box30493_5_gram65_run0Rows.map Grid.ofRows
private theorem box30493_5_gram65_run0_eq : (box30493_5_gram64_left.bind (run row30493Orientation.signs 32 0x821081bab1a8a185a194a5b3a982a3828160b17591756175a2b381207120a3b8a2b792b6a7b3b953b85398539753b253b8602150b375b07576838073956387538653825363526052753270325032)) = box30493_5_gram65_run0 := by decide +kernel

private def box30493_5_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram65_run0.bind (run row30493Orientation.signs 7 0x821081bab1a8a185a194a5b3a982))).map Grid.toRows)
private def box30493_5_gram65_run32 : Option (Grid 12) := box30493_5_gram65_run32Rows.map Grid.ofRows
private theorem box30493_5_gram65_run32_eq : (box30493_5_gram65_run0.bind (run row30493Orientation.signs 7 0x821081bab1a8a185a194a5b3a982)) = box30493_5_gram65_run32 := by decide +kernel

private theorem box30493_5_gram65_run : box30493_5_gram64_left.bind (run row30493Orientation.signs 39 0x821081bab1a8a185a194a5b3a982a3828160b17591756175a2b381207120a3b8a2b792b6a7b3b953b85398539753b253b8602150b375b07576838073956387538653825363526052753270325032) = box30493_5_gram65_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x821081bab1a8a185a194a5b3a982a3828160b17591756175a2b381207120a3b8a2b792b6a7b3b953b85398539753b253b8602150b375b07576838073956387538653825363526052753270325032 box30493_5_gram65_run0_eq (box30493_5_gram65_run32_eq)

def box30493_5_gram65 : Tree 12 := .close 39 0x821081bab1a8a185a194a5b3a982a3828160b17591756175a2b381207120a3b8a2b792b6a7b3b953b85398539753b253b8602150b375b07576838073956387538653825363526052753270325032
private theorem box30493_5_gram65_checked : box30493_5_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram64_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram65_run (by decide +kernel)

private def box30493_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram64_right.bind (run row30493Orientation.signs 32 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680b860641040b8b0a8a076a061a6b0b8a0a76084bab496a076a6b3a382a761a061a6b0a680816064106175a2b3a1b3a283a083a0414031812071203120a3b8a185a5b38073b953b8539853b253873276324051b860b160816021508120a3b8b375b075807395638753865376538253215363526052983295327532703250323120))).map Grid.toRows)
private def box30493_5_gram66_run0 : Option (Grid 12) := box30493_5_gram66_run0Rows.map Grid.ofRows
private theorem box30493_5_gram66_run0_eq : (box30493_5_gram64_right.bind (run row30493Orientation.signs 32 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680b860641040b8b0a8a076a061a6b0b8a0a76084bab496a076a6b3a382a761a061a6b0a680816064106175a2b3a1b3a283a083a0414031812071203120a3b8a185a5b38073b953b8539853b253873276324051b860b160816021508120a3b8b375b075807395638753865376538253215363526052983295327532703250323120)) = box30493_5_gram66_run0 := by decide +kernel

private def box30493_5_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram66_run0.bind (run row30493Orientation.signs 32 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680b860641040b8b0a8a076a061a6b0b8a0a76084bab496a076a6b3a382a761a061a6b0a680816064106175a2b3a1b3a283a083a0414031812071203120a3b8a185))).map Grid.toRows)
private def box30493_5_gram66_run32 : Option (Grid 12) := box30493_5_gram66_run32Rows.map Grid.ofRows
private theorem box30493_5_gram66_run32_eq : (box30493_5_gram66_run0.bind (run row30493Orientation.signs 32 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680b860641040b8b0a8a076a061a6b0b8a0a76084bab496a076a6b3a382a761a061a6b0a680816064106175a2b3a1b3a283a083a0414031812071203120a3b8a185)) = box30493_5_gram66_run32 := by decide +kernel

private def box30493_5_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram66_run32.bind (run row30493Orientation.signs 32 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680))).map Grid.toRows)
private def box30493_5_gram66_run64 : Option (Grid 12) := box30493_5_gram66_run64Rows.map Grid.ofRows
private theorem box30493_5_gram66_run64_eq : (box30493_5_gram66_run32.bind (run row30493Orientation.signs 32 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680)) = box30493_5_gram66_run64 := by decide +kernel

private def box30493_5_gram66_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram66_run64.bind (run row30493Orientation.signs 7 0xa164a15464935493a58395634392))).map Grid.toRows)
private def box30493_5_gram66_run96 : Option (Grid 12) := box30493_5_gram66_run96Rows.map Grid.ofRows
private theorem box30493_5_gram66_run96_eq : (box30493_5_gram66_run64.bind (run row30493Orientation.signs 7 0xa164a15464935493a58395634392)) = box30493_5_gram66_run96 := by decide +kernel

private theorem box30493_5_gram66_run : box30493_5_gram64_right.bind (run row30493Orientation.signs 103 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680b860641040b8b0a8a076a061a6b0b8a0a76084bab496a076a6b3a382a761a061a6b0a680816064106175a2b3a1b3a283a083a0414031812071203120a3b8a185a5b38073b953b8539853b253873276324051b860b160816021508120a3b8b375b075807395638753865376538253215363526052983295327532703250323120) = box30493_5_gram66_run96 :=
  run_from_eq row30493Orientation.signs 32 71 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680b860641040b8b0a8a076a061a6b0b8a0a76084bab496a076a6b3a382a761a061a6b0a680816064106175a2b3a1b3a283a083a0414031812071203120a3b8a185a5b38073b953b8539853b253873276324051b860b160816021508120a3b8b375b075807395638753865376538253215363526052983295327532703250323120 box30493_5_gram66_run0_eq (run_from_eq row30493Orientation.signs 32 39 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680b860641040b8b0a8a076a061a6b0b8a0a76084bab496a076a6b3a382a761a061a6b0a680816064106175a2b3a1b3a283a083a0414031812071203120a3b8a185 box30493_5_gram66_run32_eq (run_from_eq row30493Orientation.signs 32 7 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680 box30493_5_gram66_run64_eq (box30493_5_gram66_run96_eq)))

def box30493_5_gram66 : Tree 12 := .close 103 0xa164a15464935493a5839563439263825471a361a6b086b0b8a0a160745064105410421074ba43ba80ba40baa7b8a3b8a0b8b0a8b49692866185b375b0758265b583a761a061a6b086b0b8a0a680b860641040b8b0a8a076a061a6b0b8a0a76084bab496a076a6b3a382a761a061a6b0a680816064106175a2b3a1b3a283a083a0414031812071203120a3b8a185a5b38073b953b8539853b253873276324051b860b160816021508120a3b8b375b075807395638753865376538253215363526052983295327532703250323120
private theorem box30493_5_gram66_checked : box30493_5_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram66_run (by decide +kernel)

def box30493_5_gram64 : Tree 12 := .split 5 0xb853b375215395327532 2 3 (83272003855394) box30493_5_gram65 box30493_5_gram66
private theorem box30493_5_gram64_checked : box30493_5_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram63_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram64_run box30493_5_gram64_left_eq box30493_5_gram64_right_eq box30493_5_gram65_checked box30493_5_gram66_checked

private def box30493_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram63_right.bind (run row30493Orientation.signs 19 0xa2b3a3b8a2b7a7b3b8539853b253b860b375b075807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_5_gram67_run0 : Option (Grid 12) := box30493_5_gram67_run0Rows.map Grid.ofRows
private theorem box30493_5_gram67_run0_eq : (box30493_5_gram63_right.bind (run row30493Orientation.signs 19 0xa2b3a3b8a2b7a7b3b8539853b253b860b375b075807395638753865382536352605275325032)) = box30493_5_gram67_run0 := by decide +kernel

private theorem box30493_5_gram67_run : box30493_5_gram63_right.bind (run row30493Orientation.signs 19 0xa2b3a3b8a2b7a7b3b8539853b253b860b375b075807395638753865382536352605275325032) = box30493_5_gram67_run0 :=
  box30493_5_gram67_run0_eq

private def box30493_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram67_run0 0 0 2 3 (83272003855394) false).map Grid.toRows)
private def box30493_5_gram67_left : Option (Grid 12) := box30493_5_gram67_leftRows.map Grid.ofRows
private theorem box30493_5_gram67_left_eq : splitChild? row30493Orientation.signs box30493_5_gram67_run0 0 0 2 3 (83272003855394) false = box30493_5_gram67_left := by decide +kernel

private def box30493_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram67_run0 0 0 2 3 (83272003855394) true).map Grid.toRows)
private def box30493_5_gram67_right : Option (Grid 12) := box30493_5_gram67_rightRows.map Grid.ofRows
private theorem box30493_5_gram67_right_eq : splitChild? row30493Orientation.signs box30493_5_gram67_run0 0 0 2 3 (83272003855394) true = box30493_5_gram67_right := by decide +kernel

private def box30493_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram67_left.bind (run row30493Orientation.signs 32 0x31bab1a8a185b175a194a5b3a982a38281207120312092b69175a2b3b95398539753a3829832716021602150b375a2b376839563b2638253a38263526052753270325032))).map Grid.toRows)
private def box30493_5_gram68_run0 : Option (Grid 12) := box30493_5_gram68_run0Rows.map Grid.ofRows
private theorem box30493_5_gram68_run0_eq : (box30493_5_gram67_left.bind (run row30493Orientation.signs 32 0x31bab1a8a185b175a194a5b3a982a38281207120312092b69175a2b3b95398539753a3829832716021602150b375a2b376839563b2638253a38263526052753270325032)) = box30493_5_gram68_run0 := by decide +kernel

private def box30493_5_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram68_run0.bind (run row30493Orientation.signs 2 0x31bab1a8))).map Grid.toRows)
private def box30493_5_gram68_run32 : Option (Grid 12) := box30493_5_gram68_run32Rows.map Grid.ofRows
private theorem box30493_5_gram68_run32_eq : (box30493_5_gram68_run0.bind (run row30493Orientation.signs 2 0x31bab1a8)) = box30493_5_gram68_run32 := by decide +kernel

private theorem box30493_5_gram68_run : box30493_5_gram67_left.bind (run row30493Orientation.signs 34 0x31bab1a8a185b175a194a5b3a982a38281207120312092b69175a2b3b95398539753a3829832716021602150b375a2b376839563b2638253a38263526052753270325032) = box30493_5_gram68_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x31bab1a8a185b175a194a5b3a982a38281207120312092b69175a2b3b95398539753a3829832716021602150b375a2b376839563b2638253a38263526052753270325032 box30493_5_gram68_run0_eq (box30493_5_gram68_run32_eq)

def box30493_5_gram68 : Tree 12 := .close 34 0x31bab1a8a185b175a194a5b3a982a38281207120312092b69175a2b3b95398539753a3829832716021602150b375a2b376839563b2638253a38263526052753270325032
private theorem box30493_5_gram68_checked : box30493_5_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram67_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram68_run (by decide +kernel)

private def box30493_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram67_right.bind (run row30493Orientation.signs 32 0xb1a4a194a982b431a280b194a2b3a0b3a3824391a051b4503120a076a185b1759175a6b3a5b3a2b3215354814031a68081607160812071203120a3b8a083b953b8539853975384924051b86021602150a3b8b896b975b375b075807395639753875386537653825342536352605298329532753270325032))).map Grid.toRows)
private def box30493_5_gram69_run0 : Option (Grid 12) := box30493_5_gram69_run0Rows.map Grid.ofRows
private theorem box30493_5_gram69_run0_eq : (box30493_5_gram67_right.bind (run row30493Orientation.signs 32 0xb1a4a194a982b431a280b194a2b3a0b3a3824391a051b4503120a076a185b1759175a6b3a5b3a2b3215354814031a68081607160812071203120a3b8a083b953b8539853975384924051b86021602150a3b8b896b975b375b075807395639753875386537653825342536352605298329532753270325032)) = box30493_5_gram69_run0 := by decide +kernel

private def box30493_5_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram69_run0.bind (run row30493Orientation.signs 28 0xb1a4a194a982b431a280b194a2b3a0b3a3824391a051b4503120a076a185b1759175a6b3a5b3a2b3215354814031a6808160716081207120))).map Grid.toRows)
private def box30493_5_gram69_run32 : Option (Grid 12) := box30493_5_gram69_run32Rows.map Grid.ofRows
private theorem box30493_5_gram69_run32_eq : (box30493_5_gram69_run0.bind (run row30493Orientation.signs 28 0xb1a4a194a982b431a280b194a2b3a0b3a3824391a051b4503120a076a185b1759175a6b3a5b3a2b3215354814031a6808160716081207120)) = box30493_5_gram69_run32 := by decide +kernel

private theorem box30493_5_gram69_run : box30493_5_gram67_right.bind (run row30493Orientation.signs 60 0xb1a4a194a982b431a280b194a2b3a0b3a3824391a051b4503120a076a185b1759175a6b3a5b3a2b3215354814031a68081607160812071203120a3b8a083b953b8539853975384924051b86021602150a3b8b896b975b375b075807395639753875386537653825342536352605298329532753270325032) = box30493_5_gram69_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0xb1a4a194a982b431a280b194a2b3a0b3a3824391a051b4503120a076a185b1759175a6b3a5b3a2b3215354814031a68081607160812071203120a3b8a083b953b8539853975384924051b86021602150a3b8b896b975b375b075807395639753875386537653825342536352605298329532753270325032 box30493_5_gram69_run0_eq (box30493_5_gram69_run32_eq)

def box30493_5_gram69 : Tree 12 := .close 60 0xb1a4a194a982b431a280b194a2b3a0b3a3824391a051b4503120a076a185b1759175a6b3a5b3a2b3215354814031a68081607160812071203120a3b8a083b953b8539853975384924051b86021602150a3b8b896b975b375b075807395639753875386537653825342536352605298329532753270325032
private theorem box30493_5_gram69_checked : box30493_5_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram67_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram69_run (by decide +kernel)

def box30493_5_gram67 : Tree 12 := .split 19 0xa2b3a3b8a2b7a7b3b8539853b253b860b375b075807395638753865382536352605275325032 2 3 (83272003855394) box30493_5_gram68 box30493_5_gram69
private theorem box30493_5_gram67_checked : box30493_5_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram63_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram67_run box30493_5_gram67_left_eq box30493_5_gram67_right_eq box30493_5_gram68_checked box30493_5_gram69_checked

def box30493_5_gram63 : Tree 12 := .split 1 0x7032 3 5 (-77427599344694) box30493_5_gram64 box30493_5_gram67
private theorem box30493_5_gram63_checked : box30493_5_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram63_run box30493_5_gram63_left_eq box30493_5_gram63_right_eq box30493_5_gram64_checked box30493_5_gram67_checked

def box30493_5_gram59 : Tree 12 := .split 0 0x0 2 3 (77427599344693) box30493_5_gram60 box30493_5_gram63
theorem box30493_5_gram59_checked : box30493_5_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram59_run box30493_5_gram59_left_eq box30493_5_gram59_right_eq box30493_5_gram60_checked box30493_5_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
