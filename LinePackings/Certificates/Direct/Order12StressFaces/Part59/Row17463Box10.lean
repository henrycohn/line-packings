module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17463 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17463_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17463Pattern row17463Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box17463_10_start : Option (Grid 12) := box17463_10_startRows.map Grid.ofRows
private theorem box17463_10_start_eq : (some (angleStart row17463Pattern row17463Cuts (209329421742506, 209698857649439))) = box17463_10_start := by decide +kernel

private def box17463_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_start.bind (run row17463Orientation.signs 7 0x64bab943b6a2b6724391b2876194))).map Grid.toRows)
private def box17463_10_gram0_run0 : Option (Grid 12) := box17463_10_gram0_run0Rows.map Grid.ofRows
private theorem box17463_10_gram0_run0_eq : (box17463_10_start.bind (run row17463Orientation.signs 7 0x64bab943b6a2b6724391b2876194)) = box17463_10_gram0_run0 := by decide +kernel

private theorem box17463_10_gram0_run : box17463_10_start.bind (run row17463Orientation.signs 7 0x64bab943b6a2b6724391b2876194) = box17463_10_gram0_run0 :=
  box17463_10_gram0_run0_eq

private def box17463_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_10_gram0_run0 0 0 7 10 (-142095651534902) false).map Grid.toRows)
private def box17463_10_gram0_left : Option (Grid 12) := box17463_10_gram0_leftRows.map Grid.ofRows
private theorem box17463_10_gram0_left_eq : splitChild? row17463Orientation.signs box17463_10_gram0_run0 0 0 7 10 (-142095651534902) false = box17463_10_gram0_left := by decide +kernel

private def box17463_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_10_gram0_run0 0 0 7 10 (-142095651534902) true).map Grid.toRows)
private def box17463_10_gram0_right : Option (Grid 12) := box17463_10_gram0_rightRows.map Grid.ofRows
private theorem box17463_10_gram0_right_eq : splitChild? row17463Orientation.signs box17463_10_gram0_run0 0 0 7 10 (-142095651534902) true = box17463_10_gram0_right := by decide +kernel

private def box17463_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram0_left.bind (run row17463Orientation.signs 20 0x64bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4))).map Grid.toRows)
private def box17463_10_gram1_run0 : Option (Grid 12) := box17463_10_gram1_run0Rows.map Grid.ofRows
private theorem box17463_10_gram1_run0_eq : (box17463_10_gram0_left.bind (run row17463Orientation.signs 20 0x64bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4)) = box17463_10_gram1_run0 := by decide +kernel

private theorem box17463_10_gram1_run : box17463_10_gram0_left.bind (run row17463Orientation.signs 20 0x64bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4) = box17463_10_gram1_run0 :=
  box17463_10_gram1_run0_eq

private def box17463_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_10_gram1_run0 0 0 7 10 (-175897254592171) false).map Grid.toRows)
private def box17463_10_gram1_left : Option (Grid 12) := box17463_10_gram1_leftRows.map Grid.ofRows
private theorem box17463_10_gram1_left_eq : splitChild? row17463Orientation.signs box17463_10_gram1_run0 0 0 7 10 (-175897254592171) false = box17463_10_gram1_left := by decide +kernel

private def box17463_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_10_gram1_run0 0 0 7 10 (-175897254592171) true).map Grid.toRows)
private def box17463_10_gram1_right : Option (Grid 12) := box17463_10_gram1_rightRows.map Grid.ofRows
private theorem box17463_10_gram1_right_eq : splitChild? row17463Orientation.signs box17463_10_gram1_run0 0 0 7 10 (-175897254592171) true = box17463_10_gram1_right := by decide +kernel

private def box17463_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram1_left.bind (run row17463Orientation.signs 1 0xa964))).map Grid.toRows)
private def box17463_10_gram2_run0 : Option (Grid 12) := box17463_10_gram2_run0Rows.map Grid.ofRows
private theorem box17463_10_gram2_run0_eq : (box17463_10_gram1_left.bind (run row17463Orientation.signs 1 0xa964)) = box17463_10_gram2_run0 := by decide +kernel

private theorem box17463_10_gram2_run : box17463_10_gram1_left.bind (run row17463Orientation.signs 1 0xa964) = box17463_10_gram2_run0 :=
  box17463_10_gram2_run0_eq

private def box17463_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_10_gram2_run0 0 0 7 10 (-192798056120805) false).map Grid.toRows)
private def box17463_10_gram2_left : Option (Grid 12) := box17463_10_gram2_leftRows.map Grid.ofRows
private theorem box17463_10_gram2_left_eq : splitChild? row17463Orientation.signs box17463_10_gram2_run0 0 0 7 10 (-192798056120805) false = box17463_10_gram2_left := by decide +kernel

private def box17463_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_10_gram2_run0 0 0 7 10 (-192798056120805) true).map Grid.toRows)
private def box17463_10_gram2_right : Option (Grid 12) := box17463_10_gram2_rightRows.map Grid.ofRows
private theorem box17463_10_gram2_right_eq : splitChild? row17463Orientation.signs box17463_10_gram2_run0 0 0 7 10 (-192798056120805) true = box17463_10_gram2_right := by decide +kernel

private def box17463_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram2_left.bind (run row17463Orientation.signs 32 0x82b982a992b8b29892a682a6b28692a58695a985a8b498b4a5b4b974b574a96486a265928492b9827562984264ba84b7b29797a692a692a58795869582954295b985a9859485a8b498b4a5b4b694b974b574a96465a28492756284b797a692a692a58795b985a985a5b4b57465a297a6a9859485a5b4b5949874b964a964948598749485987484b7847587b282b78795756265a297a6a9856574a96498a264ba92a6a9859874b574a964926487b284b2b6a274ba64ba42bab9a7b6a7b2a7a276))).map Grid.toRows)
private def box17463_10_gram3_run0 : Option (Grid 12) := box17463_10_gram3_run0Rows.map Grid.ofRows
private theorem box17463_10_gram3_run0_eq : (box17463_10_gram2_left.bind (run row17463Orientation.signs 32 0x82b982a992b8b29892a682a6b28692a58695a985a8b498b4a5b4b974b574a96486a265928492b9827562984264ba84b7b29797a692a692a58795869582954295b985a9859485a8b498b4a5b4b694b974b574a96465a28492756284b797a692a692a58795b985a985a5b4b57465a297a6a9859485a5b4b5949874b964a964948598749485987484b7847587b282b78795756265a297a6a9856574a96498a264ba92a6a9859874b574a964926487b284b2b6a274ba64ba42bab9a7b6a7b2a7a276)) = box17463_10_gram3_run0 := by decide +kernel

private def box17463_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram3_run0.bind (run row17463Orientation.signs 32 0x82b982a992b8b29892a682a6b28692a58695a985a8b498b4a5b4b974b574a96486a265928492b9827562984264ba84b7b29797a692a692a58795869582954295b985a9859485a8b498b4a5b4b694b974b574a96465a28492756284b797a692a692a58795b985a985a5b4b57465a297a6a9859485a5b4b5949874b964a9649485))).map Grid.toRows)
private def box17463_10_gram3_run32 : Option (Grid 12) := box17463_10_gram3_run32Rows.map Grid.ofRows
private theorem box17463_10_gram3_run32_eq : (box17463_10_gram3_run0.bind (run row17463Orientation.signs 32 0x82b982a992b8b29892a682a6b28692a58695a985a8b498b4a5b4b974b574a96486a265928492b9827562984264ba84b7b29797a692a692a58795869582954295b985a9859485a8b498b4a5b4b694b974b574a96465a28492756284b797a692a692a58795b985a985a5b4b57465a297a6a9859485a5b4b5949874b964a9649485)) = box17463_10_gram3_run32 := by decide +kernel

private def box17463_10_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram3_run32.bind (run row17463Orientation.signs 32 0x82b982a992b8b29892a682a6b28692a58695a985a8b498b4a5b4b974b574a96486a265928492b9827562984264ba84b7b29797a692a692a58795869582954295))).map Grid.toRows)
private def box17463_10_gram3_run64 : Option (Grid 12) := box17463_10_gram3_run64Rows.map Grid.ofRows
private theorem box17463_10_gram3_run64_eq : (box17463_10_gram3_run32.bind (run row17463Orientation.signs 32 0x82b982a992b8b29892a682a6b28692a58695a985a8b498b4a5b4b974b574a96486a265928492b9827562984264ba84b7b29797a692a692a58795869582954295)) = box17463_10_gram3_run64 := by decide +kernel

private theorem box17463_10_gram3_run : box17463_10_gram2_left.bind (run row17463Orientation.signs 96 0x82b982a992b8b29892a682a6b28692a58695a985a8b498b4a5b4b974b574a96486a265928492b9827562984264ba84b7b29797a692a692a58795869582954295b985a9859485a8b498b4a5b4b694b974b574a96465a28492756284b797a692a692a58795b985a985a5b4b57465a297a6a9859485a5b4b5949874b964a964948598749485987484b7847587b282b78795756265a297a6a9856574a96498a264ba92a6a9859874b574a964926487b284b2b6a274ba64ba42bab9a7b6a7b2a7a276) = box17463_10_gram3_run64 :=
  run_from_eq row17463Orientation.signs 32 64 0x82b982a992b8b29892a682a6b28692a58695a985a8b498b4a5b4b974b574a96486a265928492b9827562984264ba84b7b29797a692a692a58795869582954295b985a9859485a8b498b4a5b4b694b974b574a96465a28492756284b797a692a692a58795b985a985a5b4b57465a297a6a9859485a5b4b5949874b964a964948598749485987484b7847587b282b78795756265a297a6a9856574a96498a264ba92a6a9859874b574a964926487b284b2b6a274ba64ba42bab9a7b6a7b2a7a276 box17463_10_gram3_run0_eq (run_from_eq row17463Orientation.signs 32 32 0x82b982a992b8b29892a682a6b28692a58695a985a8b498b4a5b4b974b574a96486a265928492b9827562984264ba84b7b29797a692a692a58795869582954295b985a9859485a8b498b4a5b4b694b974b574a96465a28492756284b797a692a692a58795b985a985a5b4b57465a297a6a9859485a5b4b5949874b964a9649485 box17463_10_gram3_run32_eq (box17463_10_gram3_run64_eq))

def box17463_10_gram3 : Tree 12 := .close 96 0x82b982a992b8b29892a682a6b28692a58695a985a8b498b4a5b4b974b574a96486a265928492b9827562984264ba84b7b29797a692a692a58795869582954295b985a9859485a8b498b4a5b4b694b974b574a96465a28492756284b797a692a692a58795b985a985a5b4b57465a297a6a9859485a5b4b5949874b964a964948598749485987484b7847587b282b78795756265a297a6a9856574a96498a264ba92a6a9859874b574a964926487b284b2b6a274ba64ba42bab9a7b6a7b2a7a276
private theorem box17463_10_gram3_checked : box17463_10_gram3.checkToFrom row17463Orientation.signs (fun _ => false) box17463_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box17463_10_gram3_run (by decide +kernel)

private def box17463_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram2_right.bind (run row17463Orientation.signs 32 0x97a6a985a5b4a964a8b2b5a265a282b78795947597a6a985a5b4a8b282b78795756297a6a985b5a265a2a5b46574a96498a2b5a264ba92a6a9859874b574a96487b284b2b6a274ba64ba42bab6a7b2a7a276))).map Grid.toRows)
private def box17463_10_gram4_run0 : Option (Grid 12) := box17463_10_gram4_run0Rows.map Grid.ofRows
private theorem box17463_10_gram4_run0_eq : (box17463_10_gram2_right.bind (run row17463Orientation.signs 32 0x97a6a985a5b4a964a8b2b5a265a282b78795947597a6a985a5b4a8b282b78795756297a6a985b5a265a2a5b46574a96498a2b5a264ba92a6a9859874b574a96487b284b2b6a274ba64ba42bab6a7b2a7a276)) = box17463_10_gram4_run0 := by decide +kernel

private def box17463_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram4_run0.bind (run row17463Orientation.signs 9 0x97a6a985a5b4a964a8b2b5a265a282b78795))).map Grid.toRows)
private def box17463_10_gram4_run32 : Option (Grid 12) := box17463_10_gram4_run32Rows.map Grid.ofRows
private theorem box17463_10_gram4_run32_eq : (box17463_10_gram4_run0.bind (run row17463Orientation.signs 9 0x97a6a985a5b4a964a8b2b5a265a282b78795)) = box17463_10_gram4_run32 := by decide +kernel

private theorem box17463_10_gram4_run : box17463_10_gram2_right.bind (run row17463Orientation.signs 41 0x97a6a985a5b4a964a8b2b5a265a282b78795947597a6a985a5b4a8b282b78795756297a6a985b5a265a2a5b46574a96498a2b5a264ba92a6a9859874b574a96487b284b2b6a274ba64ba42bab6a7b2a7a276) = box17463_10_gram4_run32 :=
  run_from_eq row17463Orientation.signs 32 9 0x97a6a985a5b4a964a8b2b5a265a282b78795947597a6a985a5b4a8b282b78795756297a6a985b5a265a2a5b46574a96498a2b5a264ba92a6a9859874b574a96487b284b2b6a274ba64ba42bab6a7b2a7a276 box17463_10_gram4_run0_eq (box17463_10_gram4_run32_eq)

private def box17463_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_10_gram4_run32 0 0 7 10 (-184347655356488) false).map Grid.toRows)
private def box17463_10_gram4_left : Option (Grid 12) := box17463_10_gram4_leftRows.map Grid.ofRows
private theorem box17463_10_gram4_left_eq : splitChild? row17463Orientation.signs box17463_10_gram4_run32 0 0 7 10 (-184347655356488) false = box17463_10_gram4_left := by decide +kernel

private def box17463_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_10_gram4_run32 0 0 7 10 (-184347655356488) true).map Grid.toRows)
private def box17463_10_gram4_right : Option (Grid 12) := box17463_10_gram4_rightRows.map Grid.ofRows
private theorem box17463_10_gram4_right_eq : splitChild? row17463Orientation.signs box17463_10_gram4_run32 0 0 7 10 (-184347655356488) true = box17463_10_gram4_right := by decide +kernel

private def box17463_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram4_left.bind (run row17463Orientation.signs 18 0x948784b697a68695a985a5b4a964a8b287b286a2b5a265a264ba86b7b6a784a7b2a7a276))).map Grid.toRows)
private def box17463_10_gram5_run0 : Option (Grid 12) := box17463_10_gram5_run0Rows.map Grid.ofRows
private theorem box17463_10_gram5_run0_eq : (box17463_10_gram4_left.bind (run row17463Orientation.signs 18 0x948784b697a68695a985a5b4a964a8b287b286a2b5a265a264ba86b7b6a784a7b2a7a276)) = box17463_10_gram5_run0 := by decide +kernel

private theorem box17463_10_gram5_run : box17463_10_gram4_left.bind (run row17463Orientation.signs 18 0x948784b697a68695a985a5b4a964a8b287b286a2b5a265a264ba86b7b6a784a7b2a7a276) = box17463_10_gram5_run0 :=
  box17463_10_gram5_run0_eq

def box17463_10_gram5 : Tree 12 := .close 18 0x948784b697a68695a985a5b4a964a8b287b286a2b5a265a264ba86b7b6a784a7b2a7a276
private theorem box17463_10_gram5_checked : box17463_10_gram5.checkToFrom row17463Orientation.signs (fun _ => false) box17463_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box17463_10_gram5_run (by decide +kernel)

private def box17463_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram4_right.bind (run row17463Orientation.signs 32 0x948784b697a68496a98698a587958695a9859475a5b49874b574a964a8b287b286b284b2b6a265a2756274ba64ba86b782b7b6a7b2a797a6a2768795a9859475a5b4b5a265a27562))).map Grid.toRows)
private def box17463_10_gram6_run0 : Option (Grid 12) := box17463_10_gram6_run0Rows.map Grid.ofRows
private theorem box17463_10_gram6_run0_eq : (box17463_10_gram4_right.bind (run row17463Orientation.signs 32 0x948784b697a68496a98698a587958695a9859475a5b49874b574a964a8b287b286b284b2b6a265a2756274ba64ba86b782b7b6a7b2a797a6a2768795a9859475a5b4b5a265a27562)) = box17463_10_gram6_run0 := by decide +kernel

private def box17463_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram6_run0.bind (run row17463Orientation.signs 4 0x948784b697a68496))).map Grid.toRows)
private def box17463_10_gram6_run32 : Option (Grid 12) := box17463_10_gram6_run32Rows.map Grid.ofRows
private theorem box17463_10_gram6_run32_eq : (box17463_10_gram6_run0.bind (run row17463Orientation.signs 4 0x948784b697a68496)) = box17463_10_gram6_run32 := by decide +kernel

private theorem box17463_10_gram6_run : box17463_10_gram4_right.bind (run row17463Orientation.signs 36 0x948784b697a68496a98698a587958695a9859475a5b49874b574a964a8b287b286b284b2b6a265a2756274ba64ba86b782b7b6a7b2a797a6a2768795a9859475a5b4b5a265a27562) = box17463_10_gram6_run32 :=
  run_from_eq row17463Orientation.signs 32 4 0x948784b697a68496a98698a587958695a9859475a5b49874b574a964a8b287b286b284b2b6a265a2756274ba64ba86b782b7b6a7b2a797a6a2768795a9859475a5b4b5a265a27562 box17463_10_gram6_run0_eq (box17463_10_gram6_run32_eq)

def box17463_10_gram6 : Tree 12 := .close 36 0x948784b697a68496a98698a587958695a9859475a5b49874b574a964a8b287b286b284b2b6a265a2756274ba64ba86b782b7b6a7b2a797a6a2768795a9859475a5b4b5a265a27562
private theorem box17463_10_gram6_checked : box17463_10_gram6.checkToFrom row17463Orientation.signs (fun _ => false) box17463_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box17463_10_gram6_run (by decide +kernel)

def box17463_10_gram4 : Tree 12 := .split 41 0x97a6a985a5b4a964a8b2b5a265a282b78795947597a6a985a5b4a8b282b78795756297a6a985b5a265a2a5b46574a96498a2b5a264ba92a6a9859874b574a96487b284b2b6a274ba64ba42bab6a7b2a7a276 7 10 (-184347655356488) box17463_10_gram5 box17463_10_gram6
private theorem box17463_10_gram4_checked : box17463_10_gram4.checkToFrom row17463Orientation.signs (fun _ => false) box17463_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box17463_10_gram4_run box17463_10_gram4_left_eq box17463_10_gram4_right_eq box17463_10_gram5_checked box17463_10_gram6_checked

def box17463_10_gram2 : Tree 12 := .split 1 0xa964 7 10 (-192798056120805) box17463_10_gram3 box17463_10_gram4
private theorem box17463_10_gram2_checked : box17463_10_gram2.checkToFrom row17463Orientation.signs (fun _ => false) box17463_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box17463_10_gram2_run box17463_10_gram2_left_eq box17463_10_gram2_right_eq box17463_10_gram3_checked box17463_10_gram4_checked

private def box17463_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram1_right.bind (run row17463Orientation.signs 32 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba42ba98a7a7b697a6b276a27682a58795a985a5b421b4b6a4b5746574a8b2a1b2b6a2b5a275622130321074ba64ba42ba98a7a7b6b27682a5a5b421b4b6a46574a964a8b287b2b6a2b5a2756240312130432064ba42bab276b6a46574b6a232414031213064ba42bab276b6a4b574b6a265a2328074ba64bab6a7b2a7a276b6a4))).map Grid.toRows)
private def box17463_10_gram7_run0 : Option (Grid 12) := box17463_10_gram7_run0Rows.map Grid.ofRows
private theorem box17463_10_gram7_run0_eq : (box17463_10_gram1_right.bind (run row17463Orientation.signs 32 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba42ba98a7a7b697a6b276a27682a58795a985a5b421b4b6a4b5746574a8b2a1b2b6a2b5a275622130321074ba64ba42ba98a7a7b6b27682a5a5b421b4b6a46574a964a8b287b2b6a2b5a2756240312130432064ba42bab276b6a46574b6a232414031213064ba42bab276b6a4b574b6a265a2328074ba64bab6a7b2a7a276b6a4)) = box17463_10_gram7_run0 := by decide +kernel

private def box17463_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram7_run0.bind (run row17463Orientation.signs 32 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba42ba98a7a7b697a6b276a27682a58795a985a5b421b4b6a4b5746574a8b2a1b2b6a2b5a275622130321074ba64ba42ba98a7a7b6b27682a5a5b421b4b6a46574))).map Grid.toRows)
private def box17463_10_gram7_run32 : Option (Grid 12) := box17463_10_gram7_run32Rows.map Grid.ofRows
private theorem box17463_10_gram7_run32_eq : (box17463_10_gram7_run0.bind (run row17463Orientation.signs 32 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba42ba98a7a7b697a6b276a27682a58795a985a5b421b4b6a4b5746574a8b2a1b2b6a2b5a275622130321074ba64ba42ba98a7a7b6b27682a5a5b421b4b6a46574)) = box17463_10_gram7_run32 := by decide +kernel

private def box17463_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram7_run32.bind (run row17463Orientation.signs 32 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba))).map Grid.toRows)
private def box17463_10_gram7_run64 : Option (Grid 12) := box17463_10_gram7_run64Rows.map Grid.ofRows
private theorem box17463_10_gram7_run64_eq : (box17463_10_gram7_run32.bind (run row17463Orientation.signs 32 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba)) = box17463_10_gram7_run64 := by decide +kernel

private def box17463_10_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram7_run64.bind (run row17463Orientation.signs 32 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2))).map Grid.toRows)
private def box17463_10_gram7_run96 : Option (Grid 12) := box17463_10_gram7_run96Rows.map Grid.ofRows
private theorem box17463_10_gram7_run96_eq : (box17463_10_gram7_run64.bind (run row17463Orientation.signs 32 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2)) = box17463_10_gram7_run96 := by decide +kernel

private def box17463_10_gram7_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram7_run96.bind (run row17463Orientation.signs 32 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b9))).map Grid.toRows)
private def box17463_10_gram7_run128 : Option (Grid 12) := box17463_10_gram7_run128Rows.map Grid.ofRows
private theorem box17463_10_gram7_run128_eq : (box17463_10_gram7_run96.bind (run row17463Orientation.signs 32 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b9)) = box17463_10_gram7_run128 := by decide +kernel

private def box17463_10_gram7_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram7_run128.bind (run row17463Orientation.signs 2 0x619898b7))).map Grid.toRows)
private def box17463_10_gram7_run160 : Option (Grid 12) := box17463_10_gram7_run160Rows.map Grid.ofRows
private theorem box17463_10_gram7_run160_eq : (box17463_10_gram7_run128.bind (run row17463Orientation.signs 2 0x619898b7)) = box17463_10_gram7_run160 := by decide +kernel

private theorem box17463_10_gram7_run : box17463_10_gram1_right.bind (run row17463Orientation.signs 162 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba42ba98a7a7b697a6b276a27682a58795a985a5b421b4b6a4b5746574a8b2a1b2b6a2b5a275622130321074ba64ba42ba98a7a7b6b27682a5a5b421b4b6a46574a964a8b287b2b6a2b5a2756240312130432064ba42bab276b6a46574b6a232414031213064ba42bab276b6a4b574b6a265a2328074ba64bab6a7b2a7a276b6a4) = box17463_10_gram7_run160 :=
  run_from_eq row17463Orientation.signs 32 130 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba42ba98a7a7b697a6b276a27682a58795a985a5b421b4b6a4b5746574a8b2a1b2b6a2b5a275622130321074ba64ba42ba98a7a7b6b27682a5a5b421b4b6a46574a964a8b287b2b6a2b5a2756240312130432064ba42bab276b6a46574b6a232414031213064ba42bab276b6a4b574b6a265a2328074ba64bab6a7b2a7a276b6a4 box17463_10_gram7_run0_eq (run_from_eq row17463Orientation.signs 32 98 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba42ba98a7a7b697a6b276a27682a58795a985a5b421b4b6a4b5746574a8b2a1b2b6a2b5a275622130321074ba64ba42ba98a7a7b6b27682a5a5b421b4b6a46574 box17463_10_gram7_run32_eq (run_from_eq row17463Orientation.signs 32 66 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba box17463_10_gram7_run64_eq (run_from_eq row17463Orientation.signs 32 34 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2 box17463_10_gram7_run96_eq (run_from_eq row17463Orientation.signs 32 2 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b9 box17463_10_gram7_run128_eq (box17463_10_gram7_run160_eq)))))

def box17463_10_gram7 : Tree 12 := .close 162 0x619898b7b987918797a68196a98687958695a9859875a5b46194b964918381639143a8b287b286b263b281b261b2b6a2b5a265a2b38298627562b3212130321064ba63b992b821a8b39886b782b7b9879187a7b697a694a692a6b276a27687958695b985a9859875a5b471b461b4b6a4b1a463946574b964a8b287b2a1b2b6a2b5a265a2b3827562b321213043207120321074ba64ba82b7a7b697a6b276a2768795a9859475a5b421b4b6a4b1a465747064a8b2b6a2b5a265a275622130321074ba64ba42ba98a7a7b697a6b276a27682a58795a985a5b421b4b6a4b5746574a8b2a1b2b6a2b5a275622130321074ba64ba42ba98a7a7b6b27682a5a5b421b4b6a46574a964a8b287b2b6a2b5a2756240312130432064ba42bab276b6a46574b6a232414031213064ba42bab276b6a4b574b6a265a2328074ba64bab6a7b2a7a276b6a4
private theorem box17463_10_gram7_checked : box17463_10_gram7.checkToFrom row17463Orientation.signs (fun _ => false) box17463_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box17463_10_gram7_run (by decide +kernel)

def box17463_10_gram1 : Tree 12 := .split 20 0x64bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4 7 10 (-175897254592171) box17463_10_gram2 box17463_10_gram7
private theorem box17463_10_gram1_checked : box17463_10_gram1.checkToFrom row17463Orientation.signs (fun _ => false) box17463_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box17463_10_gram1_run box17463_10_gram1_left_eq box17463_10_gram1_right_eq box17463_10_gram2_checked box17463_10_gram7_checked

private def box17463_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_10_gram0_right.bind (run row17463Orientation.signs 5 0xba76b6a464bab6a7b6a4))).map Grid.toRows)
private def box17463_10_gram8_run0 : Option (Grid 12) := box17463_10_gram8_run0Rows.map Grid.ofRows
private theorem box17463_10_gram8_run0_eq : (box17463_10_gram0_right.bind (run row17463Orientation.signs 5 0xba76b6a464bab6a7b6a4)) = box17463_10_gram8_run0 := by decide +kernel

private theorem box17463_10_gram8_run : box17463_10_gram0_right.bind (run row17463Orientation.signs 5 0xba76b6a464bab6a7b6a4) = box17463_10_gram8_run0 :=
  box17463_10_gram8_run0_eq

def box17463_10_gram8 : Tree 12 := .close 5 0xba76b6a464bab6a7b6a4
private theorem box17463_10_gram8_checked : box17463_10_gram8.checkToFrom row17463Orientation.signs (fun _ => false) box17463_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box17463_10_gram8_run (by decide +kernel)

def box17463_10_gram0 : Tree 12 := .split 7 0x64bab943b6a2b6724391b2876194 7 10 (-142095651534902) box17463_10_gram1 box17463_10_gram8
private theorem box17463_10_gram0_checked : box17463_10_gram0.checkToFrom row17463Orientation.signs (fun _ => false) box17463_10_start = true :=
  Tree.checkToFrom_split_eq box17463_10_gram0_run box17463_10_gram0_left_eq box17463_10_gram0_right_eq box17463_10_gram1_checked box17463_10_gram8_checked

def box17463_10 : CoherenceTree 12 := .box box17463_10_gram0

theorem box17463_10_checked : box17463_10.withAngles row17463Pattern row17463Orientation.signs row17463Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17463Pattern) (s := row17463Orientation.signs) (cuts := row17463Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17463_10_gram0)
    box17463_10_start_eq box17463_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
