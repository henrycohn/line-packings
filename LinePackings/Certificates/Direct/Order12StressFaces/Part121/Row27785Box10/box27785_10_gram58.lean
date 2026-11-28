module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds

/-! # Gram checks for row 27785 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram10_right.bind (run row27785Orientation.signs 2 0x54a3a743))).map Grid.toRows)
private def box27785_10_gram58_run0 : Option (Grid 12) := box27785_10_gram58_run0Rows.map Grid.ofRows
private theorem box27785_10_gram58_run0_eq : (box27785_10_gram10_right.bind (run row27785Orientation.signs 2 0x54a3a743)) = box27785_10_gram58_run0 := by decide +kernel

private theorem box27785_10_gram58_run : box27785_10_gram10_right.bind (run row27785Orientation.signs 2 0x54a3a743) = box27785_10_gram58_run0 :=
  box27785_10_gram58_run0_eq

private def box27785_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram58_run0 0 0 4 8 (-66419593966142) false).map Grid.toRows)
private def box27785_10_gram58_left : Option (Grid 12) := box27785_10_gram58_leftRows.map Grid.ofRows
private theorem box27785_10_gram58_left_eq : splitChild? row27785Orientation.signs box27785_10_gram58_run0 0 0 4 8 (-66419593966142) false = box27785_10_gram58_left := by decide +kernel

private def box27785_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram58_run0 0 0 4 8 (-66419593966142) true).map Grid.toRows)
private def box27785_10_gram58_right : Option (Grid 12) := box27785_10_gram58_rightRows.map Grid.ofRows
private theorem box27785_10_gram58_right_eq : splitChild? row27785Orientation.signs box27785_10_gram58_run0 0 0 4 8 (-66419593966142) true = box27785_10_gram58_right := by decide +kernel

private def box27785_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram58_left.bind (run row27785Orientation.signs 14 0xa19797b4b493b0839143804395415341403143b9b384b48391839843))).map Grid.toRows)
private def box27785_10_gram59_run0 : Option (Grid 12) := box27785_10_gram59_run0Rows.map Grid.ofRows
private theorem box27785_10_gram59_run0_eq : (box27785_10_gram58_left.bind (run row27785Orientation.signs 14 0xa19797b4b493b0839143804395415341403143b9b384b48391839843)) = box27785_10_gram59_run0 := by decide +kernel

private theorem box27785_10_gram59_run : box27785_10_gram58_left.bind (run row27785Orientation.signs 14 0xa19797b4b493b0839143804395415341403143b9b384b48391839843) = box27785_10_gram59_run0 :=
  box27785_10_gram59_run0_eq

private def box27785_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram59_run0 0 0 4 8 (-87426531517088) false).map Grid.toRows)
private def box27785_10_gram59_left : Option (Grid 12) := box27785_10_gram59_leftRows.map Grid.ofRows
private theorem box27785_10_gram59_left_eq : splitChild? row27785Orientation.signs box27785_10_gram59_run0 0 0 4 8 (-87426531517088) false = box27785_10_gram59_left := by decide +kernel

private def box27785_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram59_run0 0 0 4 8 (-87426531517088) true).map Grid.toRows)
private def box27785_10_gram59_right : Option (Grid 12) := box27785_10_gram59_rightRows.map Grid.ofRows
private theorem box27785_10_gram59_right_eq : splitChild? row27785Orientation.signs box27785_10_gram59_run0 0 0 4 8 (-87426531517088) true = box27785_10_gram59_right := by decide +kernel

private def box27785_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram59_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_10_gram60_run0 : Option (Grid 12) := box27785_10_gram60_run0Rows.map Grid.ofRows
private theorem box27785_10_gram60_run0_eq : (box27785_10_gram59_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_10_gram60_run0 := by decide +kernel

private theorem box27785_10_gram60_run : box27785_10_gram59_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_10_gram60_run0 :=
  box27785_10_gram60_run0_eq

def box27785_10_gram60 : Tree 12 := .close 1 0x8043
private theorem box27785_10_gram60_checked : box27785_10_gram60.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram60_run (by decide +kernel)

private def box27785_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram59_right.bind (run row27785Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a075a3a27332a0a3b8b7a8b394ba84b49064b7b083a273a04390438043a041403132a043b9a3b8b7a897b4b394ba84b49043b97384b083a273a043904380434031b49043b9a3b8b394b08390438043a0414031b49043b9a28775a4b394ba84a7847384a184ba749043b490))).map Grid.toRows)
private def box27785_10_gram61_run0 : Option (Grid 12) := box27785_10_gram61_run0Rows.map Grid.ofRows
private theorem box27785_10_gram61_run0_eq : (box27785_10_gram59_right.bind (run row27785Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a075a3a27332a0a3b8b7a8b394ba84b49064b7b083a273a04390438043a041403132a043b9a3b8b7a897b4b394ba84b49043b97384b083a273a043904380434031b49043b9a3b8b394b08390438043a0414031b49043b9a28775a4b394ba84a7847384a184ba749043b490)) = box27785_10_gram61_run0 := by decide +kernel

private def box27785_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram61_run0.bind (run row27785Orientation.signs 29 0xa27332a0a27332a0a27332a0a27332a075a3a27332a0a3b8b7a8b394ba84b49064b7b083a273a04390438043a041403132a043b9a3b8b7a897b4))).map Grid.toRows)
private def box27785_10_gram61_run32 : Option (Grid 12) := box27785_10_gram61_run32Rows.map Grid.ofRows
private theorem box27785_10_gram61_run32_eq : (box27785_10_gram61_run0.bind (run row27785Orientation.signs 29 0xa27332a0a27332a0a27332a0a27332a075a3a27332a0a3b8b7a8b394ba84b49064b7b083a273a04390438043a041403132a043b9a3b8b7a897b4)) = box27785_10_gram61_run32 := by decide +kernel

private theorem box27785_10_gram61_run : box27785_10_gram59_right.bind (run row27785Orientation.signs 61 0xa27332a0a27332a0a27332a0a27332a075a3a27332a0a3b8b7a8b394ba84b49064b7b083a273a04390438043a041403132a043b9a3b8b7a897b4b394ba84b49043b97384b083a273a043904380434031b49043b9a3b8b394b08390438043a0414031b49043b9a28775a4b394ba84a7847384a184ba749043b490) = box27785_10_gram61_run32 :=
  run_from_eq row27785Orientation.signs 32 29 0xa27332a0a27332a0a27332a0a27332a075a3a27332a0a3b8b7a8b394ba84b49064b7b083a273a04390438043a041403132a043b9a3b8b7a897b4b394ba84b49043b97384b083a273a043904380434031b49043b9a3b8b394b08390438043a0414031b49043b9a28775a4b394ba84a7847384a184ba749043b490 box27785_10_gram61_run0_eq (box27785_10_gram61_run32_eq)

private def box27785_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram61_run32 0 0 3 4 (136080499206946) false).map Grid.toRows)
private def box27785_10_gram61_left : Option (Grid 12) := box27785_10_gram61_leftRows.map Grid.ofRows
private theorem box27785_10_gram61_left_eq : splitChild? row27785Orientation.signs box27785_10_gram61_run32 0 0 3 4 (136080499206946) false = box27785_10_gram61_left := by decide +kernel

private def box27785_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram61_run32 0 0 3 4 (136080499206946) true).map Grid.toRows)
private def box27785_10_gram61_right : Option (Grid 12) := box27785_10_gram61_rightRows.map Grid.ofRows
private theorem box27785_10_gram61_right_eq : splitChild? row27785Orientation.signs box27785_10_gram61_run32 0 0 3 4 (136080499206946) true = box27785_10_gram61_right := by decide +kernel

private def box27785_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram61_left.bind (run row27785Orientation.signs 32 0x756276527632753276b163b952b6617596a375a352a3b193b273a273a6536352615276327532b54132a0213063b9a3b8b7a852b6968586b4b39498b395a354a352a3b193b273a273a253b5719571857132a0ba90b49085a9a3b8b7a852b697b4b39475a352a3b193a273b04398b164818671b571957132a0ba90b490a940a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0))).map Grid.toRows)
private def box27785_10_gram62_run0 : Option (Grid 12) := box27785_10_gram62_run0Rows.map Grid.ofRows
private theorem box27785_10_gram62_run0_eq : (box27785_10_gram61_left.bind (run row27785Orientation.signs 32 0x756276527632753276b163b952b6617596a375a352a3b193b273a273a6536352615276327532b54132a0213063b9a3b8b7a852b6968586b4b39498b395a354a352a3b193b273a273a253b5719571857132a0ba90b49085a9a3b8b7a852b697b4b39475a352a3b193a273b04398b164818671b571957132a0ba90b490a940a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0)) = box27785_10_gram62_run0 := by decide +kernel

private def box27785_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram62_run0.bind (run row27785Orientation.signs 32 0x756276527632753276b163b952b6617596a375a352a3b193b273a273a6536352615276327532b54132a0213063b9a3b8b7a852b6968586b4b39498b395a354a352a3b193b273a273a253b5719571857132a0ba90b49085a9a3b8b7a852b697b4b39475a352a3b193))).map Grid.toRows)
private def box27785_10_gram62_run32 : Option (Grid 12) := box27785_10_gram62_run32Rows.map Grid.ofRows
private theorem box27785_10_gram62_run32_eq : (box27785_10_gram62_run0.bind (run row27785Orientation.signs 32 0x756276527632753276b163b952b6617596a375a352a3b193b273a273a6536352615276327532b54132a0213063b9a3b8b7a852b6968586b4b39498b395a354a352a3b193b273a273a253b5719571857132a0ba90b49085a9a3b8b7a852b697b4b39475a352a3b193)) = box27785_10_gram62_run32 := by decide +kernel

private def box27785_10_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram62_run32.bind (run row27785Orientation.signs 20 0x756276527632753276b163b952b6617596a375a352a3b193b273a273a6536352615276327532b541))).map Grid.toRows)
private def box27785_10_gram62_run64 : Option (Grid 12) := box27785_10_gram62_run64Rows.map Grid.ofRows
private theorem box27785_10_gram62_run64_eq : (box27785_10_gram62_run32.bind (run row27785Orientation.signs 20 0x756276527632753276b163b952b6617596a375a352a3b193b273a273a6536352615276327532b541)) = box27785_10_gram62_run64 := by decide +kernel

private theorem box27785_10_gram62_run : box27785_10_gram61_left.bind (run row27785Orientation.signs 84 0x756276527632753276b163b952b6617596a375a352a3b193b273a273a6536352615276327532b54132a0213063b9a3b8b7a852b6968586b4b39498b395a354a352a3b193b273a273a253b5719571857132a0ba90b49085a9a3b8b7a852b697b4b39475a352a3b193a273b04398b164818671b571957132a0ba90b490a940a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0) = box27785_10_gram62_run64 :=
  run_from_eq row27785Orientation.signs 32 52 0x756276527632753276b163b952b6617596a375a352a3b193b273a273a6536352615276327532b54132a0213063b9a3b8b7a852b6968586b4b39498b395a354a352a3b193b273a273a253b5719571857132a0ba90b49085a9a3b8b7a852b697b4b39475a352a3b193a273b04398b164818671b571957132a0ba90b490a940a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0 box27785_10_gram62_run0_eq (run_from_eq row27785Orientation.signs 32 20 0x756276527632753276b163b952b6617596a375a352a3b193b273a273a6536352615276327532b54132a0213063b9a3b8b7a852b6968586b4b39498b395a354a352a3b193b273a273a253b5719571857132a0ba90b49085a9a3b8b7a852b697b4b39475a352a3b193 box27785_10_gram62_run32_eq (box27785_10_gram62_run64_eq))

def box27785_10_gram62 : Tree 12 := .close 84 0x756276527632753276b163b952b6617596a375a352a3b193b273a273a6536352615276327532b54132a0213063b9a3b8b7a852b6968586b4b39498b395a354a352a3b193b273a273a253b5719571857132a0ba90b49085a9a3b8b7a852b697b4b39475a352a3b193a273b04398b164818671b571957132a0ba90b490a940a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0
private theorem box27785_10_gram62_checked : box27785_10_gram62.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram62_run (by decide +kernel)

private def box27785_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram61_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_10_gram63_run0 : Option (Grid 12) := box27785_10_gram63_run0Rows.map Grid.ofRows
private theorem box27785_10_gram63_run0_eq : (box27785_10_gram61_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_10_gram63_run0 := by decide +kernel

private theorem box27785_10_gram63_run : box27785_10_gram61_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_10_gram63_run0 :=
  box27785_10_gram63_run0_eq

def box27785_10_gram63 : Tree 12 := .close 1 0x8043
private theorem box27785_10_gram63_checked : box27785_10_gram63.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram63_run (by decide +kernel)

def box27785_10_gram61 : Tree 12 := .split 61 0xa27332a0a27332a0a27332a0a27332a075a3a27332a0a3b8b7a8b394ba84b49064b7b083a273a04390438043a041403132a043b9a3b8b7a897b4b394ba84b49043b97384b083a273a043904380434031b49043b9a3b8b394b08390438043a0414031b49043b9a28775a4b394ba84a7847384a184ba749043b490 3 4 (136080499206946) box27785_10_gram62 box27785_10_gram63
private theorem box27785_10_gram61_checked : box27785_10_gram61.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram61_run box27785_10_gram61_left_eq box27785_10_gram61_right_eq box27785_10_gram62_checked box27785_10_gram63_checked

def box27785_10_gram59 : Tree 12 := .split 14 0xa19797b4b493b0839143804395415341403143b9b384b48391839843 4 8 (-87426531517088) box27785_10_gram60 box27785_10_gram61
private theorem box27785_10_gram59_checked : box27785_10_gram59.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram59_run box27785_10_gram59_left_eq box27785_10_gram59_right_eq box27785_10_gram60_checked box27785_10_gram61_checked

private def box27785_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram58_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_10_gram64_run0 : Option (Grid 12) := box27785_10_gram64_run0Rows.map Grid.ofRows
private theorem box27785_10_gram64_run0_eq : (box27785_10_gram58_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_10_gram64_run0 := by decide +kernel

private theorem box27785_10_gram64_run : box27785_10_gram58_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_10_gram64_run0 :=
  box27785_10_gram64_run0_eq

def box27785_10_gram64 : Tree 12 := .close 2 0xa487a784
private theorem box27785_10_gram64_checked : box27785_10_gram64.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram64_run (by decide +kernel)

def box27785_10_gram58 : Tree 12 := .split 2 0x54a3a743 4 8 (-66419593966142) box27785_10_gram59 box27785_10_gram64
theorem box27785_10_gram58_checked : box27785_10_gram58.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram58_run box27785_10_gram58_left_eq box27785_10_gram58_right_eq box27785_10_gram59_checked box27785_10_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
