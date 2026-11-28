module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02.Bounds

/-! # Gram checks for row 21995 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram0_right.bind (run row21995Orientation.signs 14 0x50212130321021532130321021532130321021303210215398b13210))).map Grid.toRows)
private def box21995_2_gram48_run0 : Option (Grid 12) := box21995_2_gram48_run0Rows.map Grid.ofRows
private theorem box21995_2_gram48_run0_eq : (box21995_2_gram0_right.bind (run row21995Orientation.signs 14 0x50212130321021532130321021532130321021303210215398b13210)) = box21995_2_gram48_run0 := by decide +kernel

private theorem box21995_2_gram48_run : box21995_2_gram0_right.bind (run row21995Orientation.signs 14 0x50212130321021532130321021532130321021303210215398b13210) = box21995_2_gram48_run0 :=
  box21995_2_gram48_run0_eq

private def box21995_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram48_run0 0 0 1 11 (157610525625455) false).map Grid.toRows)
private def box21995_2_gram48_left : Option (Grid 12) := box21995_2_gram48_leftRows.map Grid.ofRows
private theorem box21995_2_gram48_left_eq : splitChild? row21995Orientation.signs box21995_2_gram48_run0 0 0 1 11 (157610525625455) false = box21995_2_gram48_left := by decide +kernel

private def box21995_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram48_run0 0 0 1 11 (157610525625455) true).map Grid.toRows)
private def box21995_2_gram48_right : Option (Grid 12) := box21995_2_gram48_rightRows.map Grid.ofRows
private theorem box21995_2_gram48_right_eq : splitChild? row21995Orientation.signs box21995_2_gram48_run0 0 0 1 11 (157610525625455) true = box21995_2_gram48_right := by decide +kernel

private theorem box21995_2_gram49_run : box21995_2_gram48_left.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram48_left :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram48_left

private def box21995_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram48_left 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box21995_2_gram49_left : Option (Grid 12) := box21995_2_gram49_leftRows.map Grid.ofRows
private theorem box21995_2_gram49_left_eq : splitChild? row21995Orientation.signs box21995_2_gram48_left 0 0 0 5 (161737369898638) false = box21995_2_gram49_left := by decide +kernel

private def box21995_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram48_left 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box21995_2_gram49_right : Option (Grid 12) := box21995_2_gram49_rightRows.map Grid.ofRows
private theorem box21995_2_gram49_right_eq : splitChild? row21995Orientation.signs box21995_2_gram48_left 0 0 0 5 (161737369898638) true = box21995_2_gram49_right := by decide +kernel

private def box21995_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram49_left.bind (run row21995Orientation.signs 32 0x7543739243727532749197815471974142317450215053109210321074ba97b873857153b73275327132703298b154b1b251b321502191b0b49021508130213053103210738580537532b251b0515021215021305320321073857532502121505310))).map Grid.toRows)
private def box21995_2_gram50_run0 : Option (Grid 12) := box21995_2_gram50_run0Rows.map Grid.ofRows
private theorem box21995_2_gram50_run0_eq : (box21995_2_gram49_left.bind (run row21995Orientation.signs 32 0x7543739243727532749197815471974142317450215053109210321074ba97b873857153b73275327132703298b154b1b251b321502191b0b49021508130213053103210738580537532b251b0515021215021305320321073857532502121505310)) = box21995_2_gram50_run0 := by decide +kernel

private def box21995_2_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram50_run0.bind (run row21995Orientation.signs 17 0x7543739243727532749197815471974142317450215053109210321074ba97b87385))).map Grid.toRows)
private def box21995_2_gram50_run32 : Option (Grid 12) := box21995_2_gram50_run32Rows.map Grid.ofRows
private theorem box21995_2_gram50_run32_eq : (box21995_2_gram50_run0.bind (run row21995Orientation.signs 17 0x7543739243727532749197815471974142317450215053109210321074ba97b87385)) = box21995_2_gram50_run32 := by decide +kernel

private theorem box21995_2_gram50_run : box21995_2_gram49_left.bind (run row21995Orientation.signs 49 0x7543739243727532749197815471974142317450215053109210321074ba97b873857153b73275327132703298b154b1b251b321502191b0b49021508130213053103210738580537532b251b0515021215021305320321073857532502121505310) = box21995_2_gram50_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x7543739243727532749197815471974142317450215053109210321074ba97b873857153b73275327132703298b154b1b251b321502191b0b49021508130213053103210738580537532b251b0515021215021305320321073857532502121505310 box21995_2_gram50_run0_eq (box21995_2_gram50_run32_eq)

def box21995_2_gram50 : Tree 12 := .close 49 0x7543739243727532749197815471974142317450215053109210321074ba97b873857153b73275327132703298b154b1b251b321502191b0b49021508130213053103210738580537532b251b0515021215021305320321073857532502121505310
private theorem box21995_2_gram50_checked : box21995_2_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram50_run (by decide +kernel)

private theorem box21995_2_gram51_run : box21995_2_gram49_right.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram49_right :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram49_right

private def box21995_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram49_right 0 0 1 11 (133967693008527) false).map Grid.toRows)
private def box21995_2_gram51_left : Option (Grid 12) := box21995_2_gram51_leftRows.map Grid.ofRows
private theorem box21995_2_gram51_left_eq : splitChild? row21995Orientation.signs box21995_2_gram49_right 0 0 1 11 (133967693008527) false = box21995_2_gram51_left := by decide +kernel

private def box21995_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram49_right 0 0 1 11 (133967693008527) true).map Grid.toRows)
private def box21995_2_gram51_right : Option (Grid 12) := box21995_2_gram51_rightRows.map Grid.ofRows
private theorem box21995_2_gram51_right_eq : splitChild? row21995Orientation.signs box21995_2_gram49_right 0 0 1 11 (133967693008527) true = box21995_2_gram51_right := by decide +kernel

private def box21995_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram51_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_2_gram52_run0 : Option (Grid 12) := box21995_2_gram52_run0Rows.map Grid.ofRows
private theorem box21995_2_gram52_run0_eq : (box21995_2_gram51_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_2_gram52_run0 := by decide +kernel

private theorem box21995_2_gram52_run : box21995_2_gram51_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_2_gram52_run0 :=
  box21995_2_gram52_run0_eq

private def box21995_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram52_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box21995_2_gram52_left : Option (Grid 12) := box21995_2_gram52_leftRows.map Grid.ofRows
private theorem box21995_2_gram52_left_eq : splitChild? row21995Orientation.signs box21995_2_gram52_run0 0 0 0 5 (183316780378975) false = box21995_2_gram52_left := by decide +kernel

private def box21995_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram52_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box21995_2_gram52_right : Option (Grid 12) := box21995_2_gram52_rightRows.map Grid.ofRows
private theorem box21995_2_gram52_right_eq : splitChild? row21995Orientation.signs box21995_2_gram52_run0 0 0 0 5 (183316780378975) true = box21995_2_gram52_right := by decide +kernel

private def box21995_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram52_left.bind (run row21995Orientation.signs 32 0x2130321074ba738571859783b7537153215375322130321073857532738521537532a891b460213032107385753291b0b6902130321073858053b351b05121505310))).map Grid.toRows)
private def box21995_2_gram53_run0 : Option (Grid 12) := box21995_2_gram53_run0Rows.map Grid.ofRows
private theorem box21995_2_gram53_run0_eq : (box21995_2_gram52_left.bind (run row21995Orientation.signs 32 0x2130321074ba738571859783b7537153215375322130321073857532738521537532a891b460213032107385753291b0b6902130321073858053b351b05121505310)) = box21995_2_gram53_run0 := by decide +kernel

private def box21995_2_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram53_run0.bind (run row21995Orientation.signs 1 0x2130))).map Grid.toRows)
private def box21995_2_gram53_run32 : Option (Grid 12) := box21995_2_gram53_run32Rows.map Grid.ofRows
private theorem box21995_2_gram53_run32_eq : (box21995_2_gram53_run0.bind (run row21995Orientation.signs 1 0x2130)) = box21995_2_gram53_run32 := by decide +kernel

private theorem box21995_2_gram53_run : box21995_2_gram52_left.bind (run row21995Orientation.signs 33 0x2130321074ba738571859783b7537153215375322130321073857532738521537532a891b460213032107385753291b0b6902130321073858053b351b05121505310) = box21995_2_gram53_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x2130321074ba738571859783b7537153215375322130321073857532738521537532a891b460213032107385753291b0b6902130321073858053b351b05121505310 box21995_2_gram53_run0_eq (box21995_2_gram53_run32_eq)

private def box21995_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram53_run32 0 0 1 11 (122146276700063) false).map Grid.toRows)
private def box21995_2_gram53_left : Option (Grid 12) := box21995_2_gram53_leftRows.map Grid.ofRows
private theorem box21995_2_gram53_left_eq : splitChild? row21995Orientation.signs box21995_2_gram53_run32 0 0 1 11 (122146276700063) false = box21995_2_gram53_left := by decide +kernel

private def box21995_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram53_run32 0 0 1 11 (122146276700063) true).map Grid.toRows)
private def box21995_2_gram53_right : Option (Grid 12) := box21995_2_gram53_rightRows.map Grid.ofRows
private theorem box21995_2_gram53_right_eq : splitChild? row21995Orientation.signs box21995_2_gram53_run32 0 0 1 11 (122146276700063) true = box21995_2_gram53_right := by decide +kernel

private def box21995_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram53_left.bind (run row21995Orientation.signs 32 0xb4909470974074ba97b8b4a7b7a474914091978170519841b741b4609460841074ba718584757194b7537532703254b174914091978191b0b690b490b460b31074ba84a773857185b7537153753274919781b351b0513210))).map Grid.toRows)
private def box21995_2_gram54_run0 : Option (Grid 12) := box21995_2_gram54_run0Rows.map Grid.ofRows
private theorem box21995_2_gram54_run0_eq : (box21995_2_gram53_left.bind (run row21995Orientation.signs 32 0xb4909470974074ba97b8b4a7b7a474914091978170519841b741b4609460841074ba718584757194b7537532703254b174914091978191b0b690b490b460b31074ba84a773857185b7537153753274919781b351b0513210)) = box21995_2_gram54_run0 := by decide +kernel

private def box21995_2_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram54_run0.bind (run row21995Orientation.signs 12 0xb4909470974074ba97b8b4a7b7a474914091978170519841))).map Grid.toRows)
private def box21995_2_gram54_run32 : Option (Grid 12) := box21995_2_gram54_run32Rows.map Grid.ofRows
private theorem box21995_2_gram54_run32_eq : (box21995_2_gram54_run0.bind (run row21995Orientation.signs 12 0xb4909470974074ba97b8b4a7b7a474914091978170519841)) = box21995_2_gram54_run32 := by decide +kernel

private theorem box21995_2_gram54_run : box21995_2_gram53_left.bind (run row21995Orientation.signs 44 0xb4909470974074ba97b8b4a7b7a474914091978170519841b741b4609460841074ba718584757194b7537532703254b174914091978191b0b690b490b460b31074ba84a773857185b7537153753274919781b351b0513210) = box21995_2_gram54_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xb4909470974074ba97b8b4a7b7a474914091978170519841b741b4609460841074ba718584757194b7537532703254b174914091978191b0b690b490b460b31074ba84a773857185b7537153753274919781b351b0513210 box21995_2_gram54_run0_eq (box21995_2_gram54_run32_eq)

def box21995_2_gram54 : Tree 12 := .close 44 0xb4909470974074ba97b8b4a7b7a474914091978170519841b741b4609460841074ba718584757194b7537532703254b174914091978191b0b690b490b460b31074ba84a773857185b7537153753274919781b351b0513210
private theorem box21995_2_gram54_checked : box21995_2_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram53_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram54_run (by decide +kernel)

private def box21995_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram53_right.bind (run row21995Orientation.signs 11 0x9781974174ba97b8719498b3b75374919781b35191b0))).map Grid.toRows)
private def box21995_2_gram55_run0 : Option (Grid 12) := box21995_2_gram55_run0Rows.map Grid.ofRows
private theorem box21995_2_gram55_run0_eq : (box21995_2_gram53_right.bind (run row21995Orientation.signs 11 0x9781974174ba97b8719498b3b75374919781b35191b0)) = box21995_2_gram55_run0 := by decide +kernel

private theorem box21995_2_gram55_run : box21995_2_gram53_right.bind (run row21995Orientation.signs 11 0x9781974174ba97b8719498b3b75374919781b35191b0) = box21995_2_gram55_run0 :=
  box21995_2_gram55_run0_eq

def box21995_2_gram55 : Tree 12 := .close 11 0x9781974174ba97b8719498b3b75374919781b35191b0
private theorem box21995_2_gram55_checked : box21995_2_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram53_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram55_run (by decide +kernel)

def box21995_2_gram53 : Tree 12 := .split 33 0x2130321074ba738571859783b7537153215375322130321073857532738521537532a891b460213032107385753291b0b6902130321073858053b351b05121505310 1 11 (122146276700063) box21995_2_gram54 box21995_2_gram55
private theorem box21995_2_gram53_checked : box21995_2_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram52_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram53_run box21995_2_gram53_left_eq box21995_2_gram53_right_eq box21995_2_gram54_checked box21995_2_gram55_checked

private def box21995_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram52_right.bind (run row21995Orientation.signs 15 0x738582537532321073852153753232107385215375323210215321505310))).map Grid.toRows)
private def box21995_2_gram56_run0 : Option (Grid 12) := box21995_2_gram56_run0Rows.map Grid.ofRows
private theorem box21995_2_gram56_run0_eq : (box21995_2_gram52_right.bind (run row21995Orientation.signs 15 0x738582537532321073852153753232107385215375323210215321505310)) = box21995_2_gram56_run0 := by decide +kernel

private theorem box21995_2_gram56_run : box21995_2_gram52_right.bind (run row21995Orientation.signs 15 0x738582537532321073852153753232107385215375323210215321505310) = box21995_2_gram56_run0 :=
  box21995_2_gram56_run0_eq

private def box21995_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram56_run0 0 0 1 11 (122146276700063) false).map Grid.toRows)
private def box21995_2_gram56_left : Option (Grid 12) := box21995_2_gram56_leftRows.map Grid.ofRows
private theorem box21995_2_gram56_left_eq : splitChild? row21995Orientation.signs box21995_2_gram56_run0 0 0 1 11 (122146276700063) false = box21995_2_gram56_left := by decide +kernel

private def box21995_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram56_run0 0 0 1 11 (122146276700063) true).map Grid.toRows)
private def box21995_2_gram56_right : Option (Grid 12) := box21995_2_gram56_rightRows.map Grid.ofRows
private theorem box21995_2_gram56_right_eq : splitChild? row21995Orientation.signs box21995_2_gram56_run0 0 0 1 11 (122146276700063) true = box21995_2_gram56_right := by decide +kernel

private def box21995_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram56_left.bind (run row21995Orientation.signs 4 0xb690b4909783b051))).map Grid.toRows)
private def box21995_2_gram57_run0 : Option (Grid 12) := box21995_2_gram57_run0Rows.map Grid.ofRows
private theorem box21995_2_gram57_run0_eq : (box21995_2_gram56_left.bind (run row21995Orientation.signs 4 0xb690b4909783b051)) = box21995_2_gram57_run0 := by decide +kernel

private theorem box21995_2_gram57_run : box21995_2_gram56_left.bind (run row21995Orientation.signs 4 0xb690b4909783b051) = box21995_2_gram57_run0 :=
  box21995_2_gram57_run0_eq

private def box21995_2_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram57_run0 0 0 0 5 (194106485619143) false).map Grid.toRows)
private def box21995_2_gram57_left : Option (Grid 12) := box21995_2_gram57_leftRows.map Grid.ofRows
private theorem box21995_2_gram57_left_eq : splitChild? row21995Orientation.signs box21995_2_gram57_run0 0 0 0 5 (194106485619143) false = box21995_2_gram57_left := by decide +kernel

private def box21995_2_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram57_run0 0 0 0 5 (194106485619143) true).map Grid.toRows)
private def box21995_2_gram57_right : Option (Grid 12) := box21995_2_gram57_rightRows.map Grid.ofRows
private theorem box21995_2_gram57_right_eq : splitChild? row21995Orientation.signs box21995_2_gram57_run0 0 0 0 5 (194106485619143) true = box21995_2_gram57_right := by decide +kernel

private def box21995_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram57_left.bind (run row21995Orientation.signs 30 0x917497b174919781b741b46074ba71947153b73271327491978191b0b490321074ba738598b3b753b253715375327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_2_gram58_run0 : Option (Grid 12) := box21995_2_gram58_run0Rows.map Grid.ofRows
private theorem box21995_2_gram58_run0_eq : (box21995_2_gram57_left.bind (run row21995Orientation.signs 30 0x917497b174919781b741b46074ba71947153b73271327491978191b0b490321074ba738598b3b753b253715375327132b351b251b051325021505310)) = box21995_2_gram58_run0 := by decide +kernel

private theorem box21995_2_gram58_run : box21995_2_gram57_left.bind (run row21995Orientation.signs 30 0x917497b174919781b741b46074ba71947153b73271327491978191b0b490321074ba738598b3b753b253715375327132b351b251b051325021505310) = box21995_2_gram58_run0 :=
  box21995_2_gram58_run0_eq

def box21995_2_gram58 : Tree 12 := .close 30 0x917497b174919781b741b46074ba71947153b73271327491978191b0b490321074ba738598b3b753b253715375327132b351b251b051325021505310
private theorem box21995_2_gram58_checked : box21995_2_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram57_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram58_run (by decide +kernel)

private def box21995_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram57_right.bind (run row21995Orientation.signs 32 0x74ba745354714351b741543174ba738543757153b7327532713254b17491978191b0b460321074ba97b8738598b3b753b253715375327132b351b251b05121505310))).map Grid.toRows)
private def box21995_2_gram59_run0 : Option (Grid 12) := box21995_2_gram59_run0Rows.map Grid.ofRows
private theorem box21995_2_gram59_run0_eq : (box21995_2_gram57_right.bind (run row21995Orientation.signs 32 0x74ba745354714351b741543174ba738543757153b7327532713254b17491978191b0b460321074ba97b8738598b3b753b253715375327132b351b251b05121505310)) = box21995_2_gram59_run0 := by decide +kernel

private def box21995_2_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram59_run0.bind (run row21995Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box21995_2_gram59_run32 : Option (Grid 12) := box21995_2_gram59_run32Rows.map Grid.ofRows
private theorem box21995_2_gram59_run32_eq : (box21995_2_gram59_run0.bind (run row21995Orientation.signs 1 0x74ba)) = box21995_2_gram59_run32 := by decide +kernel

private theorem box21995_2_gram59_run : box21995_2_gram57_right.bind (run row21995Orientation.signs 33 0x74ba745354714351b741543174ba738543757153b7327532713254b17491978191b0b460321074ba97b8738598b3b753b253715375327132b351b251b05121505310) = box21995_2_gram59_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x74ba745354714351b741543174ba738543757153b7327532713254b17491978191b0b460321074ba97b8738598b3b753b253715375327132b351b251b05121505310 box21995_2_gram59_run0_eq (box21995_2_gram59_run32_eq)

def box21995_2_gram59 : Tree 12 := .close 33 0x74ba745354714351b741543174ba738543757153b7327532713254b17491978191b0b460321074ba97b8738598b3b753b253715375327132b351b251b05121505310
private theorem box21995_2_gram59_checked : box21995_2_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram57_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram59_run (by decide +kernel)

def box21995_2_gram57 : Tree 12 := .split 4 0xb690b4909783b051 0 5 (194106485619143) box21995_2_gram58 box21995_2_gram59
private theorem box21995_2_gram57_checked : box21995_2_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram56_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram57_run box21995_2_gram57_left_eq box21995_2_gram57_right_eq box21995_2_gram58_checked box21995_2_gram59_checked

private def box21995_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram56_right.bind (run row21995Orientation.signs 32 0xa9719741a194719491848491978194819841847584537532548174ba73858475745384b2b73275325431423174ba84a773854375b73275327491543174ba97b8738571854375b732753254b1a891b46074ba7385b732753291b0b690b4607385b2537153753298b1b351b251b051))).map Grid.toRows)
private def box21995_2_gram60_run0 : Option (Grid 12) := box21995_2_gram60_run0Rows.map Grid.ofRows
private theorem box21995_2_gram60_run0_eq : (box21995_2_gram56_right.bind (run row21995Orientation.signs 32 0xa9719741a194719491848491978194819841847584537532548174ba73858475745384b2b73275325431423174ba84a773854375b73275327491543174ba97b8738571854375b732753254b1a891b46074ba7385b732753291b0b690b4607385b2537153753298b1b351b251b051)) = box21995_2_gram60_run0 := by decide +kernel

private def box21995_2_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram60_run0.bind (run row21995Orientation.signs 23 0xa9719741a194719491848491978194819841847584537532548174ba73858475745384b2b73275325431423174ba))).map Grid.toRows)
private def box21995_2_gram60_run32 : Option (Grid 12) := box21995_2_gram60_run32Rows.map Grid.ofRows
private theorem box21995_2_gram60_run32_eq : (box21995_2_gram60_run0.bind (run row21995Orientation.signs 23 0xa9719741a194719491848491978194819841847584537532548174ba73858475745384b2b73275325431423174ba)) = box21995_2_gram60_run32 := by decide +kernel

private theorem box21995_2_gram60_run : box21995_2_gram56_right.bind (run row21995Orientation.signs 55 0xa9719741a194719491848491978194819841847584537532548174ba73858475745384b2b73275325431423174ba84a773854375b73275327491543174ba97b8738571854375b732753254b1a891b46074ba7385b732753291b0b690b4607385b2537153753298b1b351b251b051) = box21995_2_gram60_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xa9719741a194719491848491978194819841847584537532548174ba73858475745384b2b73275325431423174ba84a773854375b73275327491543174ba97b8738571854375b732753254b1a891b46074ba7385b732753291b0b690b4607385b2537153753298b1b351b251b051 box21995_2_gram60_run0_eq (box21995_2_gram60_run32_eq)

def box21995_2_gram60 : Tree 12 := .close 55 0xa9719741a194719491848491978194819841847584537532548174ba73858475745384b2b73275325431423174ba84a773854375b73275327491543174ba97b8738571854375b732753254b1a891b46074ba7385b732753291b0b690b4607385b2537153753298b1b351b251b051
private theorem box21995_2_gram60_checked : box21995_2_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram56_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram60_run (by decide +kernel)

def box21995_2_gram56 : Tree 12 := .split 15 0x738582537532321073852153753232107385215375323210215321505310 1 11 (122146276700063) box21995_2_gram57 box21995_2_gram60
private theorem box21995_2_gram56_checked : box21995_2_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram52_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram56_run box21995_2_gram56_left_eq box21995_2_gram56_right_eq box21995_2_gram57_checked box21995_2_gram60_checked

def box21995_2_gram52 : Tree 12 := .split 2 0xb690b051 0 5 (183316780378975) box21995_2_gram53 box21995_2_gram56
private theorem box21995_2_gram52_checked : box21995_2_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram51_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram52_run box21995_2_gram52_left_eq box21995_2_gram52_right_eq box21995_2_gram53_checked box21995_2_gram56_checked

private def box21995_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram51_right.bind (run row21995Orientation.signs 3 0xb690b251b051))).map Grid.toRows)
private def box21995_2_gram61_run0 : Option (Grid 12) := box21995_2_gram61_run0Rows.map Grid.ofRows
private theorem box21995_2_gram61_run0_eq : (box21995_2_gram51_right.bind (run row21995Orientation.signs 3 0xb690b251b051)) = box21995_2_gram61_run0 := by decide +kernel

private theorem box21995_2_gram61_run : box21995_2_gram51_right.bind (run row21995Orientation.signs 3 0xb690b251b051) = box21995_2_gram61_run0 :=
  box21995_2_gram61_run0_eq

private def box21995_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram61_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box21995_2_gram61_left : Option (Grid 12) := box21995_2_gram61_leftRows.map Grid.ofRows
private theorem box21995_2_gram61_left_eq : splitChild? row21995Orientation.signs box21995_2_gram61_run0 0 0 0 5 (183316780378975) false = box21995_2_gram61_left := by decide +kernel

private def box21995_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram61_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box21995_2_gram61_right : Option (Grid 12) := box21995_2_gram61_rightRows.map Grid.ofRows
private theorem box21995_2_gram61_right_eq : splitChild? row21995Orientation.signs box21995_2_gram61_run0 0 0 0 5 (183316780378975) true = box21995_2_gram61_right := by decide +kernel

private def box21995_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram61_left.bind (run row21995Orientation.signs 22 0x9741946074ba97b8718560b2b7327532409191b0b690b4903210738598b3b2537532b351b051325021505310))).map Grid.toRows)
private def box21995_2_gram62_run0 : Option (Grid 12) := box21995_2_gram62_run0Rows.map Grid.ofRows
private theorem box21995_2_gram62_run0_eq : (box21995_2_gram61_left.bind (run row21995Orientation.signs 22 0x9741946074ba97b8718560b2b7327532409191b0b690b4903210738598b3b2537532b351b051325021505310)) = box21995_2_gram62_run0 := by decide +kernel

private theorem box21995_2_gram62_run : box21995_2_gram61_left.bind (run row21995Orientation.signs 22 0x9741946074ba97b8718560b2b7327532409191b0b690b4903210738598b3b2537532b351b051325021505310) = box21995_2_gram62_run0 :=
  box21995_2_gram62_run0_eq

def box21995_2_gram62 : Tree 12 := .close 22 0x9741946074ba97b8718560b2b7327532409191b0b690b4903210738598b3b2537532b351b051325021505310
private theorem box21995_2_gram62_checked : box21995_2_gram62.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box21995_2_gram62_run (by decide +kernel)

private def box21995_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram61_right.bind (run row21995Orientation.signs 32 0x978198719741946074ba71858175719460b2b732753274914091b690b460946074ba97b87385718560b2b732753291b0b4603210738598b3b2532153b351b05121505310))).map Grid.toRows)
private def box21995_2_gram63_run0 : Option (Grid 12) := box21995_2_gram63_run0Rows.map Grid.ofRows
private theorem box21995_2_gram63_run0_eq : (box21995_2_gram61_right.bind (run row21995Orientation.signs 32 0x978198719741946074ba71858175719460b2b732753274914091b690b460946074ba97b87385718560b2b732753291b0b4603210738598b3b2532153b351b05121505310)) = box21995_2_gram63_run0 := by decide +kernel

private def box21995_2_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram63_run0.bind (run row21995Orientation.signs 2 0x97819871))).map Grid.toRows)
private def box21995_2_gram63_run32 : Option (Grid 12) := box21995_2_gram63_run32Rows.map Grid.ofRows
private theorem box21995_2_gram63_run32_eq : (box21995_2_gram63_run0.bind (run row21995Orientation.signs 2 0x97819871)) = box21995_2_gram63_run32 := by decide +kernel

private theorem box21995_2_gram63_run : box21995_2_gram61_right.bind (run row21995Orientation.signs 34 0x978198719741946074ba71858175719460b2b732753274914091b690b460946074ba97b87385718560b2b732753291b0b4603210738598b3b2532153b351b05121505310) = box21995_2_gram63_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x978198719741946074ba71858175719460b2b732753274914091b690b460946074ba97b87385718560b2b732753291b0b4603210738598b3b2532153b351b05121505310 box21995_2_gram63_run0_eq (box21995_2_gram63_run32_eq)

def box21995_2_gram63 : Tree 12 := .close 34 0x978198719741946074ba71858175719460b2b732753274914091b690b460946074ba97b87385718560b2b732753291b0b4603210738598b3b2532153b351b05121505310
private theorem box21995_2_gram63_checked : box21995_2_gram63.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram61_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram63_run (by decide +kernel)

def box21995_2_gram61 : Tree 12 := .split 3 0xb690b251b051 0 5 (183316780378975) box21995_2_gram62 box21995_2_gram63
private theorem box21995_2_gram61_checked : box21995_2_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram51_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram61_run box21995_2_gram61_left_eq box21995_2_gram61_right_eq box21995_2_gram62_checked box21995_2_gram63_checked

def box21995_2_gram51 : Tree 12 := .split 0 0x0 1 11 (133967693008527) box21995_2_gram52 box21995_2_gram61
private theorem box21995_2_gram51_checked : box21995_2_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram49_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram51_run box21995_2_gram51_left_eq box21995_2_gram51_right_eq box21995_2_gram52_checked box21995_2_gram61_checked

def box21995_2_gram49 : Tree 12 := .split 0 0x0 0 5 (161737369898638) box21995_2_gram50 box21995_2_gram51
private theorem box21995_2_gram49_checked : box21995_2_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram48_left = true :=
  Tree.checkToFrom_split_eq box21995_2_gram49_run box21995_2_gram49_left_eq box21995_2_gram49_right_eq box21995_2_gram50_checked box21995_2_gram51_checked

private def box21995_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram48_right.bind (run row21995Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box21995_2_gram64_run0 : Option (Grid 12) := box21995_2_gram64_run0Rows.map Grid.ofRows
private theorem box21995_2_gram64_run0_eq : (box21995_2_gram48_right.bind (run row21995Orientation.signs 3 0xb031b39898b1)) = box21995_2_gram64_run0 := by decide +kernel

private theorem box21995_2_gram64_run : box21995_2_gram48_right.bind (run row21995Orientation.signs 3 0xb031b39898b1) = box21995_2_gram64_run0 :=
  box21995_2_gram64_run0_eq

def box21995_2_gram64 : Tree 12 := .close 3 0xb031b39898b1
private theorem box21995_2_gram64_checked : box21995_2_gram64.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram48_right = true :=
  Tree.checkToFrom_close_eq box21995_2_gram64_run (by decide +kernel)

def box21995_2_gram48 : Tree 12 := .split 14 0x50212130321021532130321021532130321021303210215398b13210 1 11 (157610525625455) box21995_2_gram49 box21995_2_gram64
theorem box21995_2_gram48_checked : box21995_2_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_2_gram48_run box21995_2_gram48_left_eq box21995_2_gram48_right_eq box21995_2_gram49_checked box21995_2_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
