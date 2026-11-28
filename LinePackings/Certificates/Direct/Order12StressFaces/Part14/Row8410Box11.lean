module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box8410_11_start : Option (Grid 12) := box8410_11_startRows.map Grid.ofRows
private theorem box8410_11_start_eq : (some (angleStart row8410Pattern row8410Cuts (207851678114774, 208221114021707))) = box8410_11_start := by decide +kernel

private def box8410_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_11_start.bind (run row8410Orientation.signs 32 0xb285a285a26582654265714343714031321087ba95ba76b964b9b5a865a882a664a5b685a285b475a865714343712130321065a8b5a6b685a865a4b965a8b5a6a865b194))).map Grid.toRows)
private def box8410_11_gram0_run0 : Option (Grid 12) := box8410_11_gram0_run0Rows.map Grid.ofRows
private theorem box8410_11_gram0_run0_eq : (box8410_11_start.bind (run row8410Orientation.signs 32 0xb285a285a26582654265714343714031321087ba95ba76b964b9b5a865a882a664a5b685a285b475a865714343712130321065a8b5a6b685a865a4b965a8b5a6a865b194)) = box8410_11_gram0_run0 := by decide +kernel

private def box8410_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_11_gram0_run0.bind (run row8410Orientation.signs 2 0xb285a285))).map Grid.toRows)
private def box8410_11_gram0_run32 : Option (Grid 12) := box8410_11_gram0_run32Rows.map Grid.ofRows
private theorem box8410_11_gram0_run32_eq : (box8410_11_gram0_run0.bind (run row8410Orientation.signs 2 0xb285a285)) = box8410_11_gram0_run32 := by decide +kernel

private theorem box8410_11_gram0_run : box8410_11_start.bind (run row8410Orientation.signs 34 0xb285a285a26582654265714343714031321087ba95ba76b964b9b5a865a882a664a5b685a285b475a865714343712130321065a8b5a6b685a865a4b965a8b5a6a865b194) = box8410_11_gram0_run32 :=
  run_from_eq row8410Orientation.signs 32 2 0xb285a285a26582654265714343714031321087ba95ba76b964b9b5a865a882a664a5b685a285b475a865714343712130321065a8b5a6b685a865a4b965a8b5a6a865b194 box8410_11_gram0_run0_eq (box8410_11_gram0_run32_eq)

private def box8410_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_11_gram0_run32 0 0 1 11 (80965886066853) false).map Grid.toRows)
private def box8410_11_gram0_left : Option (Grid 12) := box8410_11_gram0_leftRows.map Grid.ofRows
private theorem box8410_11_gram0_left_eq : splitChild? row8410Orientation.signs box8410_11_gram0_run32 0 0 1 11 (80965886066853) false = box8410_11_gram0_left := by decide +kernel

private def box8410_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_11_gram0_run32 0 0 1 11 (80965886066853) true).map Grid.toRows)
private def box8410_11_gram0_right : Option (Grid 12) := box8410_11_gram0_rightRows.map Grid.ofRows
private theorem box8410_11_gram0_right_eq : splitChild? row8410Orientation.signs box8410_11_gram0_run32 0 0 1 11 (80965886066853) true = box8410_11_gram0_right := by decide +kernel

private def box8410_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_11_gram0_left.bind (run row8410Orientation.signs 27 0xa052a042a241a03121a0a420a09742a54075a154a243a052a432907190417031324071304320407550747031a1b9a1b7b197715451b9))).map Grid.toRows)
private def box8410_11_gram1_run0 : Option (Grid 12) := box8410_11_gram1_run0Rows.map Grid.ofRows
private theorem box8410_11_gram1_run0_eq : (box8410_11_gram0_left.bind (run row8410Orientation.signs 27 0xa052a042a241a03121a0a420a09742a54075a154a243a052a432907190417031324071304320407550747031a1b9a1b7b197715451b9)) = box8410_11_gram1_run0 := by decide +kernel

private theorem box8410_11_gram1_run : box8410_11_gram0_left.bind (run row8410Orientation.signs 27 0xa052a042a241a03121a0a420a09742a54075a154a243a052a432907190417031324071304320407550747031a1b9a1b7b197715451b9) = box8410_11_gram1_run0 :=
  box8410_11_gram1_run0_eq

def box8410_11_gram1 : Tree 12 := .close 27 0xa052a042a241a03121a0a420a09742a54075a154a243a052a432907190417031324071304320407550747031a1b9a1b7b197715451b9
private theorem box8410_11_gram1_checked : box8410_11_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box8410_11_gram1_run (by decide +kernel)

private theorem box8410_11_gram2_run : box8410_11_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_11_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_11_gram0_right

private def box8410_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_11_gram0_right 0 0 1 11 (144593500044280) false).map Grid.toRows)
private def box8410_11_gram2_left : Option (Grid 12) := box8410_11_gram2_leftRows.map Grid.ofRows
private theorem box8410_11_gram2_left_eq : splitChild? row8410Orientation.signs box8410_11_gram0_right 0 0 1 11 (144593500044280) false = box8410_11_gram2_left := by decide +kernel

private def box8410_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_11_gram0_right 0 0 1 11 (144593500044280) true).map Grid.toRows)
private def box8410_11_gram2_right : Option (Grid 12) := box8410_11_gram2_rightRows.map Grid.ofRows
private theorem box8410_11_gram2_right_eq : splitChild? row8410Orientation.signs box8410_11_gram0_right 0 0 1 11 (144593500044280) true = box8410_11_gram2_right := by decide +kernel

private def box8410_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_11_gram2_left.bind (run row8410Orientation.signs 32 0xa4204210a087a08580754075a24380a280625062a0526052703121a0321080a66075a07460745074a24371433240214043204075a052703140315074a073714343717031a1b971b9a1b7))).map Grid.toRows)
private def box8410_11_gram3_run0 : Option (Grid 12) := box8410_11_gram3_run0Rows.map Grid.ofRows
private theorem box8410_11_gram3_run0_eq : (box8410_11_gram2_left.bind (run row8410Orientation.signs 32 0xa4204210a087a08580754075a24380a280625062a0526052703121a0321080a66075a07460745074a24371433240214043204075a052703140315074a073714343717031a1b971b9a1b7)) = box8410_11_gram3_run0 := by decide +kernel

private def box8410_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_11_gram3_run0.bind (run row8410Orientation.signs 5 0xa4204210a087a0858075))).map Grid.toRows)
private def box8410_11_gram3_run32 : Option (Grid 12) := box8410_11_gram3_run32Rows.map Grid.ofRows
private theorem box8410_11_gram3_run32_eq : (box8410_11_gram3_run0.bind (run row8410Orientation.signs 5 0xa4204210a087a0858075)) = box8410_11_gram3_run32 := by decide +kernel

private theorem box8410_11_gram3_run : box8410_11_gram2_left.bind (run row8410Orientation.signs 37 0xa4204210a087a08580754075a24380a280625062a0526052703121a0321080a66075a07460745074a24371433240214043204075a052703140315074a073714343717031a1b971b9a1b7) = box8410_11_gram3_run32 :=
  run_from_eq row8410Orientation.signs 32 5 0xa4204210a087a08580754075a24380a280625062a0526052703121a0321080a66075a07460745074a24371433240214043204075a052703140315074a073714343717031a1b971b9a1b7 box8410_11_gram3_run0_eq (box8410_11_gram3_run32_eq)

def box8410_11_gram3 : Tree 12 := .close 37 0xa4204210a087a08580754075a24380a280625062a0526052703121a0321080a66075a07460745074a24371433240214043204075a052703140315074a073714343717031a1b971b9a1b7
private theorem box8410_11_gram3_checked : box8410_11_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box8410_11_gram3_run (by decide +kernel)

private def box8410_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_11_gram2_right.bind (run row8410Orientation.signs 3 0x93b793bab341))).map Grid.toRows)
private def box8410_11_gram4_run0 : Option (Grid 12) := box8410_11_gram4_run0Rows.map Grid.ofRows
private theorem box8410_11_gram4_run0_eq : (box8410_11_gram2_right.bind (run row8410Orientation.signs 3 0x93b793bab341)) = box8410_11_gram4_run0 := by decide +kernel

private theorem box8410_11_gram4_run : box8410_11_gram2_right.bind (run row8410Orientation.signs 3 0x93b793bab341) = box8410_11_gram4_run0 :=
  box8410_11_gram4_run0_eq

private def box8410_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_11_gram4_run0 0 0 4 11 (74177534952574) false).map Grid.toRows)
private def box8410_11_gram4_left : Option (Grid 12) := box8410_11_gram4_leftRows.map Grid.ofRows
private theorem box8410_11_gram4_left_eq : splitChild? row8410Orientation.signs box8410_11_gram4_run0 0 0 4 11 (74177534952574) false = box8410_11_gram4_left := by decide +kernel

private def box8410_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_11_gram4_run0 0 0 4 11 (74177534952574) true).map Grid.toRows)
private def box8410_11_gram4_right : Option (Grid 12) := box8410_11_gram4_rightRows.map Grid.ofRows
private theorem box8410_11_gram4_right_eq : splitChild? row8410Orientation.signs box8410_11_gram4_run0 0 0 4 11 (74177534952574) true = box8410_11_gram4_right := by decide +kernel

private def box8410_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_11_gram4_left.bind (run row8410Orientation.signs 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341))).map Grid.toRows)
private def box8410_11_gram5_run0 : Option (Grid 12) := box8410_11_gram5_run0Rows.map Grid.ofRows
private theorem box8410_11_gram5_run0_eq : (box8410_11_gram4_left.bind (run row8410Orientation.signs 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341)) = box8410_11_gram5_run0 := by decide +kernel

private theorem box8410_11_gram5_run : box8410_11_gram4_left.bind (run row8410Orientation.signs 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341) = box8410_11_gram5_run0 :=
  box8410_11_gram5_run0_eq

def box8410_11_gram5 : Tree 12 := .close 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341
private theorem box8410_11_gram5_checked : box8410_11_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box8410_11_gram5_run (by decide +kernel)

private def box8410_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_11_gram4_right.bind (run row8410Orientation.signs 14 0x3241213043a942a5a465426532a4659443a2a4b964b942b9a49595b4))).map Grid.toRows)
private def box8410_11_gram6_run0 : Option (Grid 12) := box8410_11_gram6_run0Rows.map Grid.ofRows
private theorem box8410_11_gram6_run0_eq : (box8410_11_gram4_right.bind (run row8410Orientation.signs 14 0x3241213043a942a5a465426532a4659443a2a4b964b942b9a49595b4)) = box8410_11_gram6_run0 := by decide +kernel

private theorem box8410_11_gram6_run : box8410_11_gram4_right.bind (run row8410Orientation.signs 14 0x3241213043a942a5a465426532a4659443a2a4b964b942b9a49595b4) = box8410_11_gram6_run0 :=
  box8410_11_gram6_run0_eq

def box8410_11_gram6 : Tree 12 := .close 14 0x3241213043a942a5a465426532a4659443a2a4b964b942b9a49595b4
private theorem box8410_11_gram6_checked : box8410_11_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box8410_11_gram6_run (by decide +kernel)

def box8410_11_gram4 : Tree 12 := .split 3 0x93b793bab341 4 11 (74177534952574) box8410_11_gram5 box8410_11_gram6
private theorem box8410_11_gram4_checked : box8410_11_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box8410_11_gram4_run box8410_11_gram4_left_eq box8410_11_gram4_right_eq box8410_11_gram5_checked box8410_11_gram6_checked

def box8410_11_gram2 : Tree 12 := .split 0 0x0 1 11 (144593500044280) box8410_11_gram3 box8410_11_gram4
private theorem box8410_11_gram2_checked : box8410_11_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_11_gram2_run box8410_11_gram2_left_eq box8410_11_gram2_right_eq box8410_11_gram3_checked box8410_11_gram4_checked

def box8410_11_gram0 : Tree 12 := .split 34 0xb285a285a26582654265714343714031321087ba95ba76b964b9b5a865a882a664a5b685a285b475a865714343712130321065a8b5a6b685a865a4b965a8b5a6a865b194 1 11 (80965886066853) box8410_11_gram1 box8410_11_gram2
private theorem box8410_11_gram0_checked : box8410_11_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_11_start = true :=
  Tree.checkToFrom_split_eq box8410_11_gram0_run box8410_11_gram0_left_eq box8410_11_gram0_right_eq box8410_11_gram1_checked box8410_11_gram2_checked

def box8410_11 : CoherenceTree 12 := .box box8410_11_gram0

theorem box8410_11_checked : box8410_11.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box8410_11_gram0)
    box8410_11_start_eq box8410_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
