module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

/-! # Gram checks for row 27785 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram36_right.bind (run row27785Orientation.signs 8 0xa19797b454a3b4939143a04390434031))).map Grid.toRows)
private def box27785_11_gram46_run0 : Option (Grid 12) := box27785_11_gram46_run0Rows.map Grid.ofRows
private theorem box27785_11_gram46_run0_eq : (box27785_11_gram36_right.bind (run row27785Orientation.signs 8 0xa19797b454a3b4939143a04390434031)) = box27785_11_gram46_run0 := by decide +kernel

private theorem box27785_11_gram46_run : box27785_11_gram36_right.bind (run row27785Orientation.signs 8 0xa19797b454a3b4939143a04390434031) = box27785_11_gram46_run0 :=
  box27785_11_gram46_run0_eq

private def box27785_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram46_run0 0 0 4 8 (-77487647771907) false).map Grid.toRows)
private def box27785_11_gram46_left : Option (Grid 12) := box27785_11_gram46_leftRows.map Grid.ofRows
private theorem box27785_11_gram46_left_eq : splitChild? row27785Orientation.signs box27785_11_gram46_run0 0 0 4 8 (-77487647771907) false = box27785_11_gram46_left := by decide +kernel

private def box27785_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram46_run0 0 0 4 8 (-77487647771907) true).map Grid.toRows)
private def box27785_11_gram46_right : Option (Grid 12) := box27785_11_gram46_rightRows.map Grid.ofRows
private theorem box27785_11_gram46_right_eq : splitChild? row27785Orientation.signs box27785_11_gram46_run0 0 0 4 8 (-77487647771907) true = box27785_11_gram46_right := by decide +kernel

private def box27785_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram46_left.bind (run row27785Orientation.signs 26 0xa27332a0a27332a0a27332a0a27332a0a27332a0a273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a1848043))).map Grid.toRows)
private def box27785_11_gram47_run0 : Option (Grid 12) := box27785_11_gram47_run0Rows.map Grid.ofRows
private theorem box27785_11_gram47_run0_eq : (box27785_11_gram46_left.bind (run row27785Orientation.signs 26 0xa27332a0a27332a0a27332a0a27332a0a27332a0a273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a1848043)) = box27785_11_gram47_run0 := by decide +kernel

private theorem box27785_11_gram47_run : box27785_11_gram46_left.bind (run row27785Orientation.signs 26 0xa27332a0a27332a0a27332a0a27332a0a27332a0a273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a1848043) = box27785_11_gram47_run0 :=
  box27785_11_gram47_run0_eq

private def box27785_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram47_run0 0 0 3 4 (115869262314295) false).map Grid.toRows)
private def box27785_11_gram47_left : Option (Grid 12) := box27785_11_gram47_leftRows.map Grid.ofRows
private theorem box27785_11_gram47_left_eq : splitChild? row27785Orientation.signs box27785_11_gram47_run0 0 0 3 4 (115869262314295) false = box27785_11_gram47_left := by decide +kernel

private def box27785_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram47_run0 0 0 3 4 (115869262314295) true).map Grid.toRows)
private def box27785_11_gram47_right : Option (Grid 12) := box27785_11_gram47_rightRows.map Grid.ofRows
private theorem box27785_11_gram47_right_eq : splitChild? row27785Orientation.signs box27785_11_gram47_run0 0 0 3 4 (115869262314295) true = box27785_11_gram47_right := by decide +kernel

private def box27785_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram47_left.bind (run row27785Orientation.signs 20 0xa27332a0a27332a0a3b8ba84a27332a0b490ba407384b193b0839143b043a0439043804354314031))).map Grid.toRows)
private def box27785_11_gram48_run0 : Option (Grid 12) := box27785_11_gram48_run0Rows.map Grid.ofRows
private theorem box27785_11_gram48_run0_eq : (box27785_11_gram47_left.bind (run row27785Orientation.signs 20 0xa27332a0a27332a0a3b8ba84a27332a0b490ba407384b193b0839143b043a0439043804354314031)) = box27785_11_gram48_run0 := by decide +kernel

private theorem box27785_11_gram48_run : box27785_11_gram47_left.bind (run row27785Orientation.signs 20 0xa27332a0a27332a0a3b8ba84a27332a0b490ba407384b193b0839143b043a0439043804354314031) = box27785_11_gram48_run0 :=
  box27785_11_gram48_run0_eq

private def box27785_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram48_run0 0 0 4 8 (-82686815508588) false).map Grid.toRows)
private def box27785_11_gram48_left : Option (Grid 12) := box27785_11_gram48_leftRows.map Grid.ofRows
private theorem box27785_11_gram48_left_eq : splitChild? row27785Orientation.signs box27785_11_gram48_run0 0 0 4 8 (-82686815508588) false = box27785_11_gram48_left := by decide +kernel

private def box27785_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram48_run0 0 0 4 8 (-82686815508588) true).map Grid.toRows)
private def box27785_11_gram48_right : Option (Grid 12) := box27785_11_gram48_rightRows.map Grid.ofRows
private theorem box27785_11_gram48_right_eq : splitChild? row27785Orientation.signs box27785_11_gram48_run0 0 0 4 8 (-82686815508588) true = box27785_11_gram48_right := by decide +kernel

private def box27785_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram48_left.bind (run row27785Orientation.signs 32 0x706276b1617560b475a376327532534132a064b763b752b661a5648586b463b485a473a470a454a352a3b273a273a04332a06340a6207620a3b8b7a864b7648586b463b460b485a473a470a4ba8454a3a273a0436072b571534132a0b490a3b8b7a864b773a470a4ba8475a354a3b193b083a273a04332a0b490a3b8b7a875a473a471a4ba84a784b3847384a184b084a273a0438043867132a0))).map Grid.toRows)
private def box27785_11_gram49_run0 : Option (Grid 12) := box27785_11_gram49_run0Rows.map Grid.ofRows
private theorem box27785_11_gram49_run0_eq : (box27785_11_gram48_left.bind (run row27785Orientation.signs 32 0x706276b1617560b475a376327532534132a064b763b752b661a5648586b463b485a473a470a454a352a3b273a273a04332a06340a6207620a3b8b7a864b7648586b463b460b485a473a470a4ba8454a3a273a0436072b571534132a0b490a3b8b7a864b773a470a4ba8475a354a3b193b083a273a04332a0b490a3b8b7a875a473a471a4ba84a784b3847384a184b084a273a0438043867132a0)) = box27785_11_gram49_run0 := by decide +kernel

private def box27785_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram49_run0.bind (run row27785Orientation.signs 32 0x706276b1617560b475a376327532534132a064b763b752b661a5648586b463b485a473a470a454a352a3b273a273a04332a06340a6207620a3b8b7a864b7648586b463b460b485a473a470a4ba8454a3a273a0436072b5715341))).map Grid.toRows)
private def box27785_11_gram49_run32 : Option (Grid 12) := box27785_11_gram49_run32Rows.map Grid.ofRows
private theorem box27785_11_gram49_run32_eq : (box27785_11_gram49_run0.bind (run row27785Orientation.signs 32 0x706276b1617560b475a376327532534132a064b763b752b661a5648586b463b485a473a470a454a352a3b273a273a04332a06340a6207620a3b8b7a864b7648586b463b460b485a473a470a4ba8454a3a273a0436072b5715341)) = box27785_11_gram49_run32 := by decide +kernel

private def box27785_11_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram49_run32.bind (run row27785Orientation.signs 13 0x706276b1617560b475a376327532534132a064b763b752b661a5))).map Grid.toRows)
private def box27785_11_gram49_run64 : Option (Grid 12) := box27785_11_gram49_run64Rows.map Grid.ofRows
private theorem box27785_11_gram49_run64_eq : (box27785_11_gram49_run32.bind (run row27785Orientation.signs 13 0x706276b1617560b475a376327532534132a064b763b752b661a5)) = box27785_11_gram49_run64 := by decide +kernel

private theorem box27785_11_gram49_run : box27785_11_gram48_left.bind (run row27785Orientation.signs 77 0x706276b1617560b475a376327532534132a064b763b752b661a5648586b463b485a473a470a454a352a3b273a273a04332a06340a6207620a3b8b7a864b7648586b463b460b485a473a470a4ba8454a3a273a0436072b571534132a0b490a3b8b7a864b773a470a4ba8475a354a3b193b083a273a04332a0b490a3b8b7a875a473a471a4ba84a784b3847384a184b084a273a0438043867132a0) = box27785_11_gram49_run64 :=
  run_from_eq row27785Orientation.signs 32 45 0x706276b1617560b475a376327532534132a064b763b752b661a5648586b463b485a473a470a454a352a3b273a273a04332a06340a6207620a3b8b7a864b7648586b463b460b485a473a470a4ba8454a3a273a0436072b571534132a0b490a3b8b7a864b773a470a4ba8475a354a3b193b083a273a04332a0b490a3b8b7a875a473a471a4ba84a784b3847384a184b084a273a0438043867132a0 box27785_11_gram49_run0_eq (run_from_eq row27785Orientation.signs 32 13 0x706276b1617560b475a376327532534132a064b763b752b661a5648586b463b485a473a470a454a352a3b273a273a04332a06340a6207620a3b8b7a864b7648586b463b460b485a473a470a4ba8454a3a273a0436072b5715341 box27785_11_gram49_run32_eq (box27785_11_gram49_run64_eq))

def box27785_11_gram49 : Tree 12 := .close 77 0x706276b1617560b475a376327532534132a064b763b752b661a5648586b463b485a473a470a454a352a3b273a273a04332a06340a6207620a3b8b7a864b7648586b463b460b485a473a470a4ba8454a3a273a0436072b571534132a0b490a3b8b7a864b773a470a4ba8475a354a3b193b083a273a04332a0b490a3b8b7a875a473a471a4ba84a784b3847384a184b084a273a0438043867132a0
private theorem box27785_11_gram49_checked : box27785_11_gram49.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram49_run (by decide +kernel)

private def box27785_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram48_right.bind (run row27785Orientation.signs 32 0xb760762060b4b064607276b164b761a5648586b4a620762060b4a27332a064b7648586b4a27332a0762085a9b7a8648586b460b485a4a18495a354a38193a273984360726481954132a0b490ba40a940984064b773a471a470a4a784a3847384a184a084b083814380438671))).map Grid.toRows)
private def box27785_11_gram50_run0 : Option (Grid 12) := box27785_11_gram50_run0Rows.map Grid.ofRows
private theorem box27785_11_gram50_run0_eq : (box27785_11_gram48_right.bind (run row27785Orientation.signs 32 0xb760762060b4b064607276b164b761a5648586b4a620762060b4a27332a064b7648586b4a27332a0762085a9b7a8648586b460b485a4a18495a354a38193a273984360726481954132a0b490ba40a940984064b773a471a470a4a784a3847384a184a084b083814380438671)) = box27785_11_gram50_run0 := by decide +kernel

private def box27785_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram50_run0.bind (run row27785Orientation.signs 22 0xb760762060b4b064607276b164b761a5648586b4a620762060b4a27332a064b7648586b4a27332a0762085a9))).map Grid.toRows)
private def box27785_11_gram50_run32 : Option (Grid 12) := box27785_11_gram50_run32Rows.map Grid.ofRows
private theorem box27785_11_gram50_run32_eq : (box27785_11_gram50_run0.bind (run row27785Orientation.signs 22 0xb760762060b4b064607276b164b761a5648586b4a620762060b4a27332a064b7648586b4a27332a0762085a9)) = box27785_11_gram50_run32 := by decide +kernel

private theorem box27785_11_gram50_run : box27785_11_gram48_right.bind (run row27785Orientation.signs 54 0xb760762060b4b064607276b164b761a5648586b4a620762060b4a27332a064b7648586b4a27332a0762085a9b7a8648586b460b485a4a18495a354a38193a273984360726481954132a0b490ba40a940984064b773a471a470a4a784a3847384a184a084b083814380438671) = box27785_11_gram50_run32 :=
  run_from_eq row27785Orientation.signs 32 22 0xb760762060b4b064607276b164b761a5648586b4a620762060b4a27332a064b7648586b4a27332a0762085a9b7a8648586b460b485a4a18495a354a38193a273984360726481954132a0b490ba40a940984064b773a471a470a4a784a3847384a184a084b083814380438671 box27785_11_gram50_run0_eq (box27785_11_gram50_run32_eq)

def box27785_11_gram50 : Tree 12 := .close 54 0xb760762060b4b064607276b164b761a5648586b4a620762060b4a27332a064b7648586b4a27332a0762085a9b7a8648586b460b485a4a18495a354a38193a273984360726481954132a0b490ba40a940984064b773a471a470a4a784a3847384a184a084b083814380438671
private theorem box27785_11_gram50_checked : box27785_11_gram50.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram50_run (by decide +kernel)

def box27785_11_gram48 : Tree 12 := .split 20 0xa27332a0a27332a0a3b8ba84a27332a0b490ba407384b193b0839143b043a0439043804354314031 4 8 (-82686815508588) box27785_11_gram49 box27785_11_gram50
private theorem box27785_11_gram48_checked : box27785_11_gram48.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram48_run box27785_11_gram48_left_eq box27785_11_gram48_right_eq box27785_11_gram49_checked box27785_11_gram50_checked

private def box27785_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram47_right.bind (run row27785Orientation.signs 32 0xb42042b7b26552a3a273b043b562b57132a0b49052b6b26571a4b394a18475a352a3b193a193b273a273b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba8475a354a352a3b193b273a273b043a043b54132a0b490a3b8b7a8b394ba8454a3b193a273b043a04332a0b490a3b8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a04390438043403132a0))).map Grid.toRows)
private def box27785_11_gram51_run0 : Option (Grid 12) := box27785_11_gram51_run0Rows.map Grid.ofRows
private theorem box27785_11_gram51_run0_eq : (box27785_11_gram47_right.bind (run row27785Orientation.signs 32 0xb42042b7b26552a3a273b043b562b57132a0b49052b6b26571a4b394a18475a352a3b193a193b273a273b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba8475a354a352a3b193b273a273b043a043b54132a0b490a3b8b7a8b394ba8454a3b193a273b043a04332a0b490a3b8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a04390438043403132a0)) = box27785_11_gram51_run0 := by decide +kernel

private def box27785_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram51_run0.bind (run row27785Orientation.signs 32 0xb42042b7b26552a3a273b043b562b57132a0b49052b6b26571a4b394a18475a352a3b193a193b273a273b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba8475a354a352a3b193b273a273b043a043b54132a0b490a3b8))).map Grid.toRows)
private def box27785_11_gram51_run32 : Option (Grid 12) := box27785_11_gram51_run32Rows.map Grid.ofRows
private theorem box27785_11_gram51_run32_eq : (box27785_11_gram51_run0.bind (run row27785Orientation.signs 32 0xb42042b7b26552a3a273b043b562b57132a0b49052b6b26571a4b394a18475a352a3b193a193b273a273b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba8475a354a352a3b193b273a273b043a043b54132a0b490a3b8)) = box27785_11_gram51_run32 := by decide +kernel

private def box27785_11_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram51_run32.bind (run row27785Orientation.signs 14 0xb42042b7b26552a3a273b043b562b57132a0b49052b6b26571a4b394))).map Grid.toRows)
private def box27785_11_gram51_run64 : Option (Grid 12) := box27785_11_gram51_run64Rows.map Grid.ofRows
private theorem box27785_11_gram51_run64_eq : (box27785_11_gram51_run32.bind (run row27785Orientation.signs 14 0xb42042b7b26552a3a273b043b562b57132a0b49052b6b26571a4b394)) = box27785_11_gram51_run64 := by decide +kernel

private theorem box27785_11_gram51_run : box27785_11_gram47_right.bind (run row27785Orientation.signs 78 0xb42042b7b26552a3a273b043b562b57132a0b49052b6b26571a4b394a18475a352a3b193a193b273a273b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba8475a354a352a3b193b273a273b043a043b54132a0b490a3b8b7a8b394ba8454a3b193a273b043a04332a0b490a3b8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a04390438043403132a0) = box27785_11_gram51_run64 :=
  run_from_eq row27785Orientation.signs 32 46 0xb42042b7b26552a3a273b043b562b57132a0b49052b6b26571a4b394a18475a352a3b193a193b273a273b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba8475a354a352a3b193b273a273b043a043b54132a0b490a3b8b7a8b394ba8454a3b193a273b043a04332a0b490a3b8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a04390438043403132a0 box27785_11_gram51_run0_eq (run_from_eq row27785Orientation.signs 32 14 0xb42042b7b26552a3a273b043b562b57132a0b49052b6b26571a4b394a18475a352a3b193a193b273a273b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba8475a354a352a3b193b273a273b043a043b54132a0b490a3b8 box27785_11_gram51_run32_eq (box27785_11_gram51_run64_eq))

def box27785_11_gram51 : Tree 12 := .close 78 0xb42042b7b26552a3a273b043b562b57132a0b49052b6b26571a4b394a18475a352a3b193a193b273a273b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba8475a354a352a3b193b273a273b043a043b54132a0b490a3b8b7a8b394ba8454a3b193a273b043a04332a0b490a3b8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a04390438043403132a0
private theorem box27785_11_gram51_checked : box27785_11_gram51.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram51_run (by decide +kernel)

def box27785_11_gram47 : Tree 12 := .split 26 0xa27332a0a27332a0a27332a0a27332a0a27332a0a273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a1848043 3 4 (115869262314295) box27785_11_gram48 box27785_11_gram51
private theorem box27785_11_gram47_checked : box27785_11_gram47.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram47_run box27785_11_gram47_left_eq box27785_11_gram47_right_eq box27785_11_gram48_checked box27785_11_gram51_checked

private def box27785_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram46_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184))).map Grid.toRows)
private def box27785_11_gram52_run0 : Option (Grid 12) := box27785_11_gram52_run0Rows.map Grid.ofRows
private theorem box27785_11_gram52_run0_eq : (box27785_11_gram46_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184)) = box27785_11_gram52_run0 := by decide +kernel

private theorem box27785_11_gram52_run : box27785_11_gram46_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184) = box27785_11_gram52_run0 :=
  box27785_11_gram52_run0_eq

private def box27785_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram52_run0 0 0 3 4 (115869262314295) false).map Grid.toRows)
private def box27785_11_gram52_left : Option (Grid 12) := box27785_11_gram52_leftRows.map Grid.ofRows
private theorem box27785_11_gram52_left_eq : splitChild? row27785Orientation.signs box27785_11_gram52_run0 0 0 3 4 (115869262314295) false = box27785_11_gram52_left := by decide +kernel

private def box27785_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram52_run0 0 0 3 4 (115869262314295) true).map Grid.toRows)
private def box27785_11_gram52_right : Option (Grid 12) := box27785_11_gram52_rightRows.map Grid.ofRows
private theorem box27785_11_gram52_right_eq : splitChild? row27785Orientation.signs box27785_11_gram52_run0 0 0 3 4 (115869262314295) true = box27785_11_gram52_right := by decide +kernel

private def box27785_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram52_left.bind (run row27785Orientation.signs 32 0xa273753232a052b652a3a273b5717532b27132a052b652a3b193a273b571b27132a0b7a864b7ba84b384b193a27332a0b490ba40b7a871a4ba84b384b08495a375a354a3a193a273867182719541b49073a471a4a384a184b084a193819398436072ba90b490218082703270ba40a9409840a34070a47384b084a084b0839143a0439043804354314031))).map Grid.toRows)
private def box27785_11_gram53_run0 : Option (Grid 12) := box27785_11_gram53_run0Rows.map Grid.ofRows
private theorem box27785_11_gram53_run0_eq : (box27785_11_gram52_left.bind (run row27785Orientation.signs 32 0xa273753232a052b652a3a273b5717532b27132a052b652a3b193a273b571b27132a0b7a864b7ba84b384b193a27332a0b490ba40b7a871a4ba84b384b08495a375a354a3a193a273867182719541b49073a471a4a384a184b084a193819398436072ba90b490218082703270ba40a9409840a34070a47384b084a084b0839143a0439043804354314031)) = box27785_11_gram53_run0 := by decide +kernel

private def box27785_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram53_run0.bind (run row27785Orientation.signs 32 0xa273753232a052b652a3a273b5717532b27132a052b652a3b193a273b571b27132a0b7a864b7ba84b384b193a27332a0b490ba40b7a871a4ba84b384b08495a375a354a3a193a2738671))).map Grid.toRows)
private def box27785_11_gram53_run32 : Option (Grid 12) := box27785_11_gram53_run32Rows.map Grid.ofRows
private theorem box27785_11_gram53_run32_eq : (box27785_11_gram53_run0.bind (run row27785Orientation.signs 32 0xa273753232a052b652a3a273b5717532b27132a052b652a3b193a273b571b27132a0b7a864b7ba84b384b193a27332a0b490ba40b7a871a4ba84b384b08495a375a354a3a193a2738671)) = box27785_11_gram53_run32 := by decide +kernel

private def box27785_11_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram53_run32.bind (run row27785Orientation.signs 5 0xa273753232a052b652a3))).map Grid.toRows)
private def box27785_11_gram53_run64 : Option (Grid 12) := box27785_11_gram53_run64Rows.map Grid.ofRows
private theorem box27785_11_gram53_run64_eq : (box27785_11_gram53_run32.bind (run row27785Orientation.signs 5 0xa273753232a052b652a3)) = box27785_11_gram53_run64 := by decide +kernel

private theorem box27785_11_gram53_run : box27785_11_gram52_left.bind (run row27785Orientation.signs 69 0xa273753232a052b652a3a273b5717532b27132a052b652a3b193a273b571b27132a0b7a864b7ba84b384b193a27332a0b490ba40b7a871a4ba84b384b08495a375a354a3a193a273867182719541b49073a471a4a384a184b084a193819398436072ba90b490218082703270ba40a9409840a34070a47384b084a084b0839143a0439043804354314031) = box27785_11_gram53_run64 :=
  run_from_eq row27785Orientation.signs 32 37 0xa273753232a052b652a3a273b5717532b27132a052b652a3b193a273b571b27132a0b7a864b7ba84b384b193a27332a0b490ba40b7a871a4ba84b384b08495a375a354a3a193a273867182719541b49073a471a4a384a184b084a193819398436072ba90b490218082703270ba40a9409840a34070a47384b084a084b0839143a0439043804354314031 box27785_11_gram53_run0_eq (run_from_eq row27785Orientation.signs 32 5 0xa273753232a052b652a3a273b5717532b27132a052b652a3b193a273b571b27132a0b7a864b7ba84b384b193a27332a0b490ba40b7a871a4ba84b384b08495a375a354a3a193a2738671 box27785_11_gram53_run32_eq (box27785_11_gram53_run64_eq))

private def box27785_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram53_run64 0 0 4 8 (-72288480035226) false).map Grid.toRows)
private def box27785_11_gram53_left : Option (Grid 12) := box27785_11_gram53_leftRows.map Grid.ofRows
private theorem box27785_11_gram53_left_eq : splitChild? row27785Orientation.signs box27785_11_gram53_run64 0 0 4 8 (-72288480035226) false = box27785_11_gram53_left := by decide +kernel

private def box27785_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram53_run64 0 0 4 8 (-72288480035226) true).map Grid.toRows)
private def box27785_11_gram53_right : Option (Grid 12) := box27785_11_gram53_rightRows.map Grid.ofRows
private theorem box27785_11_gram53_right_eq : splitChild? row27785Orientation.signs box27785_11_gram53_run64 0 0 4 8 (-72288480035226) true = box27785_11_gram53_right := by decide +kernel

private def box27785_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram53_left.bind (run row27785Orientation.signs 32 0xb640b420642042b76485b26560b485a4b084b06454a352a3a273a2536072b56286b176b1b571b271534132a0b490218085a9b7a864b752b664856175b26586b485a471a4ba84b08495a375a352a390a3b193a193a273753254a1b571b271827132a0b4902180a940762085a9b7a8b39852b661a5648586b460b485a471a470a4ba84a784b384a3847384b184a184b084a084a2739843804375326481b57132a0))).map Grid.toRows)
private def box27785_11_gram54_run0 : Option (Grid 12) := box27785_11_gram54_run0Rows.map Grid.ofRows
private theorem box27785_11_gram54_run0_eq : (box27785_11_gram53_left.bind (run row27785Orientation.signs 32 0xb640b420642042b76485b26560b485a4b084b06454a352a3a273a2536072b56286b176b1b571b271534132a0b490218085a9b7a864b752b664856175b26586b485a471a4ba84b08495a375a352a390a3b193a193a273753254a1b571b271827132a0b4902180a940762085a9b7a8b39852b661a5648586b460b485a471a470a4ba84a784b384a3847384b184a184b084a084a2739843804375326481b57132a0)) = box27785_11_gram54_run0 := by decide +kernel

private def box27785_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram54_run0.bind (run row27785Orientation.signs 32 0xb640b420642042b76485b26560b485a4b084b06454a352a3a273a2536072b56286b176b1b571b271534132a0b490218085a9b7a864b752b664856175b26586b485a471a4ba84b08495a375a352a390a3b193a193a273753254a1b571b2718271))).map Grid.toRows)
private def box27785_11_gram54_run32 : Option (Grid 12) := box27785_11_gram54_run32Rows.map Grid.ofRows
private theorem box27785_11_gram54_run32_eq : (box27785_11_gram54_run0.bind (run row27785Orientation.signs 32 0xb640b420642042b76485b26560b485a4b084b06454a352a3a273a2536072b56286b176b1b571b271534132a0b490218085a9b7a864b752b664856175b26586b485a471a4ba84b08495a375a352a390a3b193a193a273753254a1b571b2718271)) = box27785_11_gram54_run32 := by decide +kernel

private def box27785_11_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram54_run32.bind (run row27785Orientation.signs 16 0xb640b420642042b76485b26560b485a4b084b06454a352a3a273a2536072b562))).map Grid.toRows)
private def box27785_11_gram54_run64 : Option (Grid 12) := box27785_11_gram54_run64Rows.map Grid.ofRows
private theorem box27785_11_gram54_run64_eq : (box27785_11_gram54_run32.bind (run row27785Orientation.signs 16 0xb640b420642042b76485b26560b485a4b084b06454a352a3a273a2536072b562)) = box27785_11_gram54_run64 := by decide +kernel

private theorem box27785_11_gram54_run : box27785_11_gram53_left.bind (run row27785Orientation.signs 80 0xb640b420642042b76485b26560b485a4b084b06454a352a3a273a2536072b56286b176b1b571b271534132a0b490218085a9b7a864b752b664856175b26586b485a471a4ba84b08495a375a352a390a3b193a193a273753254a1b571b271827132a0b4902180a940762085a9b7a8b39852b661a5648586b460b485a471a470a4ba84a784b384a3847384b184a184b084a084a2739843804375326481b57132a0) = box27785_11_gram54_run64 :=
  run_from_eq row27785Orientation.signs 32 48 0xb640b420642042b76485b26560b485a4b084b06454a352a3a273a2536072b56286b176b1b571b271534132a0b490218085a9b7a864b752b664856175b26586b485a471a4ba84b08495a375a352a390a3b193a193a273753254a1b571b271827132a0b4902180a940762085a9b7a8b39852b661a5648586b460b485a471a470a4ba84a784b384a3847384b184a184b084a084a2739843804375326481b57132a0 box27785_11_gram54_run0_eq (run_from_eq row27785Orientation.signs 32 16 0xb640b420642042b76485b26560b485a4b084b06454a352a3a273a2536072b56286b176b1b571b271534132a0b490218085a9b7a864b752b664856175b26586b485a471a4ba84b08495a375a352a390a3b193a193a273753254a1b571b2718271 box27785_11_gram54_run32_eq (box27785_11_gram54_run64_eq))

def box27785_11_gram54 : Tree 12 := .close 80 0xb640b420642042b76485b26560b485a4b084b06454a352a3a273a2536072b56286b176b1b571b271534132a0b490218085a9b7a864b752b664856175b26586b485a471a4ba84b08495a375a352a390a3b193a193a273753254a1b571b271827132a0b4902180a940762085a9b7a8b39852b661a5648586b460b485a471a470a4ba84a784b384a3847384b184a184b084a084a2739843804375326481b57132a0
private theorem box27785_11_gram54_checked : box27785_11_gram54.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram54_run (by decide +kernel)

private def box27785_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram53_right.bind (run row27785Orientation.signs 13 0x52b652a3a273b562b571b2712180a3847384b184819398438043))).map Grid.toRows)
private def box27785_11_gram55_run0 : Option (Grid 12) := box27785_11_gram55_run0Rows.map Grid.ofRows
private theorem box27785_11_gram55_run0_eq : (box27785_11_gram53_right.bind (run row27785Orientation.signs 13 0x52b652a3a273b562b571b2712180a3847384b184819398438043)) = box27785_11_gram55_run0 := by decide +kernel

private theorem box27785_11_gram55_run : box27785_11_gram53_right.bind (run row27785Orientation.signs 13 0x52b652a3a273b562b571b2712180a3847384b184819398438043) = box27785_11_gram55_run0 :=
  box27785_11_gram55_run0_eq

def box27785_11_gram55 : Tree 12 := .close 13 0x52b652a3a273b562b571b2712180a3847384b184819398438043
private theorem box27785_11_gram55_checked : box27785_11_gram55.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram55_run (by decide +kernel)

def box27785_11_gram53 : Tree 12 := .split 69 0xa273753232a052b652a3a273b5717532b27132a052b652a3b193a273b571b27132a0b7a864b7ba84b384b193a27332a0b490ba40b7a871a4ba84b384b08495a375a354a3a193a273867182719541b49073a471a4a384a184b084a193819398436072ba90b490218082703270ba40a9409840a34070a47384b084a084b0839143a0439043804354314031 4 8 (-72288480035226) box27785_11_gram54 box27785_11_gram55
private theorem box27785_11_gram53_checked : box27785_11_gram53.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram53_run box27785_11_gram53_left_eq box27785_11_gram53_right_eq box27785_11_gram54_checked box27785_11_gram55_checked

private def box27785_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram52_right.bind (run row27785Orientation.signs 32 0xa273b043a04332a0a3b8b394ba84a193a27332a0b490a940a273b043a04332a0a3b8b394ba84a27332a0b490a3b8ba84b043ba74b083a27353419031b490327070a4b3847384b084a08454a3b0839143a04380434031))).map Grid.toRows)
private def box27785_11_gram56_run0 : Option (Grid 12) := box27785_11_gram56_run0Rows.map Grid.ofRows
private theorem box27785_11_gram56_run0_eq : (box27785_11_gram52_right.bind (run row27785Orientation.signs 32 0xa273b043a04332a0a3b8b394ba84a193a27332a0b490a940a273b043a04332a0a3b8b394ba84a27332a0b490a3b8ba84b043ba74b083a27353419031b490327070a4b3847384b084a08454a3b0839143a04380434031)) = box27785_11_gram56_run0 := by decide +kernel

private def box27785_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram56_run0.bind (run row27785Orientation.signs 11 0xa273b043a04332a0a3b8b394ba84a193a27332a0b490))).map Grid.toRows)
private def box27785_11_gram56_run32 : Option (Grid 12) := box27785_11_gram56_run32Rows.map Grid.ofRows
private theorem box27785_11_gram56_run32_eq : (box27785_11_gram56_run0.bind (run row27785Orientation.signs 11 0xa273b043a04332a0a3b8b394ba84a193a27332a0b490)) = box27785_11_gram56_run32 := by decide +kernel

private theorem box27785_11_gram56_run : box27785_11_gram52_right.bind (run row27785Orientation.signs 43 0xa273b043a04332a0a3b8b394ba84a193a27332a0b490a940a273b043a04332a0a3b8b394ba84a27332a0b490a3b8ba84b043ba74b083a27353419031b490327070a4b3847384b084a08454a3b0839143a04380434031) = box27785_11_gram56_run32 :=
  run_from_eq row27785Orientation.signs 32 11 0xa273b043a04332a0a3b8b394ba84a193a27332a0b490a940a273b043a04332a0a3b8b394ba84a27332a0b490a3b8ba84b043ba74b083a27353419031b490327070a4b3847384b084a08454a3b0839143a04380434031 box27785_11_gram56_run0_eq (box27785_11_gram56_run32_eq)

private def box27785_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram56_run32 0 0 4 8 (-72288480035226) false).map Grid.toRows)
private def box27785_11_gram56_left : Option (Grid 12) := box27785_11_gram56_leftRows.map Grid.ofRows
private theorem box27785_11_gram56_left_eq : splitChild? row27785Orientation.signs box27785_11_gram56_run32 0 0 4 8 (-72288480035226) false = box27785_11_gram56_left := by decide +kernel

private def box27785_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram56_run32 0 0 4 8 (-72288480035226) true).map Grid.toRows)
private def box27785_11_gram56_right : Option (Grid 12) := box27785_11_gram56_rightRows.map Grid.ofRows
private theorem box27785_11_gram56_right_eq : splitChild? row27785Orientation.signs box27785_11_gram56_run32 0 0 4 8 (-72288480035226) true = box27785_11_gram56_right := by decide +kernel

private def box27785_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram56_left.bind (run row27785Orientation.signs 32 0x52b6b562b571b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b852b671a4b394b193a193b273a273b043a043b57132a0b490a3b8b7a8b394ba8475a352a3b193b083a273a04332a0b490a3b871a4ba84a784b3847384a184b0848043))).map Grid.toRows)
private def box27785_11_gram57_run0 : Option (Grid 12) := box27785_11_gram57_run0Rows.map Grid.ofRows
private theorem box27785_11_gram57_run0_eq : (box27785_11_gram56_left.bind (run row27785Orientation.signs 32 0x52b6b562b571b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b852b671a4b394b193a193b273a273b043a043b57132a0b490a3b8b7a8b394ba8475a352a3b193b083a273a04332a0b490a3b871a4ba84a784b3847384a184b0848043)) = box27785_11_gram57_run0 := by decide +kernel

private def box27785_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram57_run0.bind (run row27785Orientation.signs 21 0x52b6b562b571b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b852b6))).map Grid.toRows)
private def box27785_11_gram57_run32 : Option (Grid 12) := box27785_11_gram57_run32Rows.map Grid.ofRows
private theorem box27785_11_gram57_run32_eq : (box27785_11_gram57_run0.bind (run row27785Orientation.signs 21 0x52b6b562b571b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b852b6)) = box27785_11_gram57_run32 := by decide +kernel

private theorem box27785_11_gram57_run : box27785_11_gram56_left.bind (run row27785Orientation.signs 53 0x52b6b562b571b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b852b671a4b394b193a193b273a273b043a043b57132a0b490a3b8b7a8b394ba8475a352a3b193b083a273a04332a0b490a3b871a4ba84a784b3847384a184b0848043) = box27785_11_gram57_run32 :=
  run_from_eq row27785Orientation.signs 32 21 0x52b6b562b571b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b852b671a4b394b193a193b273a273b043a043b57132a0b490a3b8b7a8b394ba8475a352a3b193b083a273a04332a0b490a3b871a4ba84a784b3847384a184b0848043 box27785_11_gram57_run0_eq (box27785_11_gram57_run32_eq)

def box27785_11_gram57 : Tree 12 := .close 53 0x52b6b562b571b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b852b671a4b394b193a193b273a273b043a043b57132a0b490a3b8b7a8b394ba8475a352a3b193b083a273a04332a0b490a3b871a4ba84a784b3847384a184b0848043
private theorem box27785_11_gram57_checked : box27785_11_gram57.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram56_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram57_run (by decide +kernel)

private def box27785_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram56_right.bind (run row27785Orientation.signs 32 0x21b721a5b26552a3a273a253b562b571534132a0213052b6b276a18475a352a3b193a1938193b273a273984354a1b57132a0a9409840b7a875a473a471a4ba84a784b384a3847384a184a08475a354a3b193a2738143804332a0b490))).map Grid.toRows)
private def box27785_11_gram58_run0 : Option (Grid 12) := box27785_11_gram58_run0Rows.map Grid.ofRows
private theorem box27785_11_gram58_run0_eq : (box27785_11_gram56_right.bind (run row27785Orientation.signs 32 0x21b721a5b26552a3a273a253b562b571534132a0213052b6b276a18475a352a3b193a1938193b273a273984354a1b57132a0a9409840b7a875a473a471a4ba84a784b384a3847384a184a08475a354a3b193a2738143804332a0b490)) = box27785_11_gram58_run0 := by decide +kernel

private def box27785_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram58_run0.bind (run row27785Orientation.signs 14 0x21b721a5b26552a3a273a253b562b571534132a0213052b6b276a184))).map Grid.toRows)
private def box27785_11_gram58_run32 : Option (Grid 12) := box27785_11_gram58_run32Rows.map Grid.ofRows
private theorem box27785_11_gram58_run32_eq : (box27785_11_gram58_run0.bind (run row27785Orientation.signs 14 0x21b721a5b26552a3a273a253b562b571534132a0213052b6b276a184)) = box27785_11_gram58_run32 := by decide +kernel

private theorem box27785_11_gram58_run : box27785_11_gram56_right.bind (run row27785Orientation.signs 46 0x21b721a5b26552a3a273a253b562b571534132a0213052b6b276a18475a352a3b193a1938193b273a273984354a1b57132a0a9409840b7a875a473a471a4ba84a784b384a3847384a184a08475a354a3b193a2738143804332a0b490) = box27785_11_gram58_run32 :=
  run_from_eq row27785Orientation.signs 32 14 0x21b721a5b26552a3a273a253b562b571534132a0213052b6b276a18475a352a3b193a1938193b273a273984354a1b57132a0a9409840b7a875a473a471a4ba84a784b384a3847384a184a08475a354a3b193a2738143804332a0b490 box27785_11_gram58_run0_eq (box27785_11_gram58_run32_eq)

def box27785_11_gram58 : Tree 12 := .close 46 0x21b721a5b26552a3a273a253b562b571534132a0213052b6b276a18475a352a3b193a1938193b273a273984354a1b57132a0a9409840b7a875a473a471a4ba84a784b384a3847384a184a08475a354a3b193a2738143804332a0b490
private theorem box27785_11_gram58_checked : box27785_11_gram58.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram58_run (by decide +kernel)

def box27785_11_gram56 : Tree 12 := .split 43 0xa273b043a04332a0a3b8b394ba84a193a27332a0b490a940a273b043a04332a0a3b8b394ba84a27332a0b490a3b8ba84b043ba74b083a27353419031b490327070a4b3847384b084a08454a3b0839143a04380434031 4 8 (-72288480035226) box27785_11_gram57 box27785_11_gram58
private theorem box27785_11_gram56_checked : box27785_11_gram56.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram56_run box27785_11_gram56_left_eq box27785_11_gram56_right_eq box27785_11_gram57_checked box27785_11_gram58_checked

def box27785_11_gram52 : Tree 12 := .split 5 0xa041a28775a4a784a184 3 4 (115869262314295) box27785_11_gram53 box27785_11_gram56
private theorem box27785_11_gram52_checked : box27785_11_gram52.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram52_run box27785_11_gram52_left_eq box27785_11_gram52_right_eq box27785_11_gram53_checked box27785_11_gram56_checked

def box27785_11_gram46 : Tree 12 := .split 8 0xa19797b454a3b4939143a04390434031 4 8 (-77487647771907) box27785_11_gram47 box27785_11_gram52
theorem box27785_11_gram46_checked : box27785_11_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram46_run box27785_11_gram46_left_eq box27785_11_gram46_right_eq box27785_11_gram47_checked box27785_11_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
