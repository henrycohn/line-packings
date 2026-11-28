module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21991_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box21991_4_start : Option (Grid 12) := box21991_4_startRows.map Grid.ofRows
private theorem box21991_4_start_eq : (some (angleStart row21991Pattern row21991Cuts (205635062673177, 206004498580110))) = box21991_4_start := by decide +kernel

private def box21991_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_start.bind (run row21991Orientation.signs 32 0x70322130321073b8b37597a3a27321532130321097b873b8b375215398402130321073b8b375a0842153805150212130321073b8b4a57485b37597baa5b785b7a5877385215354813251946021303210))).map Grid.toRows)
private def box21991_4_gram0_run0 : Option (Grid 12) := box21991_4_gram0_run0Rows.map Grid.ofRows
private theorem box21991_4_gram0_run0_eq : (box21991_4_start.bind (run row21991Orientation.signs 32 0x70322130321073b8b37597a3a27321532130321097b873b8b375215398402130321073b8b375a0842153805150212130321073b8b4a57485b37597baa5b785b7a5877385215354813251946021303210)) = box21991_4_gram0_run0 := by decide +kernel

private def box21991_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram0_run0.bind (run row21991Orientation.signs 8 0x70322130321073b8b37597a3a2732153))).map Grid.toRows)
private def box21991_4_gram0_run32 : Option (Grid 12) := box21991_4_gram0_run32Rows.map Grid.ofRows
private theorem box21991_4_gram0_run32_eq : (box21991_4_gram0_run0.bind (run row21991Orientation.signs 8 0x70322130321073b8b37597a3a2732153)) = box21991_4_gram0_run32 := by decide +kernel

private theorem box21991_4_gram0_run : box21991_4_start.bind (run row21991Orientation.signs 40 0x70322130321073b8b37597a3a27321532130321097b873b8b375215398402130321073b8b375a0842153805150212130321073b8b4a57485b37597baa5b785b7a5877385215354813251946021303210) = box21991_4_gram0_run32 :=
  run_from_eq row21991Orientation.signs 32 8 0x70322130321073b8b37597a3a27321532130321097b873b8b375215398402130321073b8b375a0842153805150212130321073b8b4a57485b37597baa5b785b7a5877385215354813251946021303210 box21991_4_gram0_run0_eq (box21991_4_gram0_run32_eq)

private def box21991_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_4_gram0_run32 0 0 0 7 (129013236545732) false).map Grid.toRows)
private def box21991_4_gram0_left : Option (Grid 12) := box21991_4_gram0_leftRows.map Grid.ofRows
private theorem box21991_4_gram0_left_eq : splitChild? row21991Orientation.signs box21991_4_gram0_run32 0 0 0 7 (129013236545732) false = box21991_4_gram0_left := by decide +kernel

private def box21991_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_4_gram0_run32 0 0 0 7 (129013236545732) true).map Grid.toRows)
private def box21991_4_gram0_right : Option (Grid 12) := box21991_4_gram0_rightRows.map Grid.ofRows
private theorem box21991_4_gram0_right_eq : splitChild? row21991Orientation.signs box21991_4_gram0_run32 0 0 0 7 (129013236545732) true = box21991_4_gram0_right := by decide +kernel

private def box21991_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram0_left.bind (run row21991Orientation.signs 32 0xa096a094a064a69363a26372735176b094a0b690a940a64071303210b6a940b7b07570b4b084b054a27350732153a072807294a0a690a94021303210b4a782a7b083a2732153a072749021303210))).map Grid.toRows)
private def box21991_4_gram1_run0 : Option (Grid 12) := box21991_4_gram1_run0Rows.map Grid.ofRows
private theorem box21991_4_gram1_run0_eq : (box21991_4_gram0_left.bind (run row21991Orientation.signs 32 0xa096a094a064a69363a26372735176b094a0b690a940a64071303210b6a940b7b07570b4b084b054a27350732153a072807294a0a690a94021303210b4a782a7b083a2732153a072749021303210)) = box21991_4_gram1_run0 := by decide +kernel

private def box21991_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram1_run0.bind (run row21991Orientation.signs 7 0xa096a094a064a69363a263727351))).map Grid.toRows)
private def box21991_4_gram1_run32 : Option (Grid 12) := box21991_4_gram1_run32Rows.map Grid.ofRows
private theorem box21991_4_gram1_run32_eq : (box21991_4_gram1_run0.bind (run row21991Orientation.signs 7 0xa096a094a064a69363a263727351)) = box21991_4_gram1_run32 := by decide +kernel

private theorem box21991_4_gram1_run : box21991_4_gram0_left.bind (run row21991Orientation.signs 39 0xa096a094a064a69363a26372735176b094a0b690a940a64071303210b6a940b7b07570b4b084b054a27350732153a072807294a0a690a94021303210b4a782a7b083a2732153a072749021303210) = box21991_4_gram1_run32 :=
  run_from_eq row21991Orientation.signs 32 7 0xa096a094a064a69363a26372735176b094a0b690a940a64071303210b6a940b7b07570b4b084b054a27350732153a072807294a0a690a94021303210b4a782a7b083a2732153a072749021303210 box21991_4_gram1_run0_eq (box21991_4_gram1_run32_eq)

def box21991_4_gram1 : Tree 12 := .close 39 0xa096a094a064a69363a26372735176b094a0b690a940a64071303210b6a940b7b07570b4b084b054a27350732153a072807294a0a690a94021303210b4a782a7b083a2732153a072749021303210
private theorem box21991_4_gram1_checked : box21991_4_gram1.checkToFrom row21991Orientation.signs (fun _ => false) box21991_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box21991_4_gram1_run (by decide +kernel)

private def box21991_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram0_right.bind (run row21991Orientation.signs 1 0x92a3))).map Grid.toRows)
private def box21991_4_gram2_run0 : Option (Grid 12) := box21991_4_gram2_run0Rows.map Grid.ofRows
private theorem box21991_4_gram2_run0_eq : (box21991_4_gram0_right.bind (run row21991Orientation.signs 1 0x92a3)) = box21991_4_gram2_run0 := by decide +kernel

private theorem box21991_4_gram2_run : box21991_4_gram0_right.bind (run row21991Orientation.signs 1 0x92a3) = box21991_4_gram2_run0 :=
  box21991_4_gram2_run0_eq

private def box21991_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_4_gram2_run0 0 0 0 8 (152919337383481) false).map Grid.toRows)
private def box21991_4_gram2_left : Option (Grid 12) := box21991_4_gram2_leftRows.map Grid.ofRows
private theorem box21991_4_gram2_left_eq : splitChild? row21991Orientation.signs box21991_4_gram2_run0 0 0 0 8 (152919337383481) false = box21991_4_gram2_left := by decide +kernel

private def box21991_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_4_gram2_run0 0 0 0 8 (152919337383481) true).map Grid.toRows)
private def box21991_4_gram2_right : Option (Grid 12) := box21991_4_gram2_rightRows.map Grid.ofRows
private theorem box21991_4_gram2_right_eq : splitChild? row21991Orientation.signs box21991_4_gram2_run0 0 0 0 8 (152919337383481) true = box21991_4_gram2_right := by decide +kernel

private def box21991_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram2_left.bind (run row21991Orientation.signs 13 0x841040a980a790a4a09494a09460a08790838051502198408130))).map Grid.toRows)
private def box21991_4_gram3_run0 : Option (Grid 12) := box21991_4_gram3_run0Rows.map Grid.ofRows
private theorem box21991_4_gram3_run0_eq : (box21991_4_gram2_left.bind (run row21991Orientation.signs 13 0x841040a980a790a4a09494a09460a08790838051502198408130)) = box21991_4_gram3_run0 := by decide +kernel

private theorem box21991_4_gram3_run : box21991_4_gram2_left.bind (run row21991Orientation.signs 13 0x841040a980a790a4a09494a09460a08790838051502198408130) = box21991_4_gram3_run0 :=
  box21991_4_gram3_run0_eq

def box21991_4_gram3 : Tree 12 := .close 13 0x841040a980a790a4a09494a09460a08790838051502198408130
private theorem box21991_4_gram3_checked : box21991_4_gram3.checkToFrom row21991Orientation.signs (fun _ => false) box21991_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box21991_4_gram3_run (by decide +kernel)

private def box21991_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram2_right.bind (run row21991Orientation.signs 10 0x976276a4a690a094a064a690a064a690a087b083))).map Grid.toRows)
private def box21991_4_gram4_run0 : Option (Grid 12) := box21991_4_gram4_run0Rows.map Grid.ofRows
private theorem box21991_4_gram4_run0_eq : (box21991_4_gram2_right.bind (run row21991Orientation.signs 10 0x976276a4a690a094a064a690a064a690a087b083)) = box21991_4_gram4_run0 := by decide +kernel

private theorem box21991_4_gram4_run : box21991_4_gram2_right.bind (run row21991Orientation.signs 10 0x976276a4a690a094a064a690a064a690a087b083) = box21991_4_gram4_run0 :=
  box21991_4_gram4_run0_eq

private def box21991_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_4_gram4_run0 0 0 0 7 (167508867562921) false).map Grid.toRows)
private def box21991_4_gram4_left : Option (Grid 12) := box21991_4_gram4_leftRows.map Grid.ofRows
private theorem box21991_4_gram4_left_eq : splitChild? row21991Orientation.signs box21991_4_gram4_run0 0 0 0 7 (167508867562921) false = box21991_4_gram4_left := by decide +kernel

private def box21991_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_4_gram4_run0 0 0 0 7 (167508867562921) true).map Grid.toRows)
private def box21991_4_gram4_right : Option (Grid 12) := box21991_4_gram4_rightRows.map Grid.ofRows
private theorem box21991_4_gram4_right_eq : splitChild? row21991Orientation.signs box21991_4_gram4_run0 0 0 0 7 (167508867562921) true = box21991_4_gram4_right := by decide +kernel

private def box21991_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram4_left.bind (run row21991Orientation.signs 7 0xa960a640a08790a3a07260727690))).map Grid.toRows)
private def box21991_4_gram5_run0 : Option (Grid 12) := box21991_4_gram5_run0Rows.map Grid.ofRows
private theorem box21991_4_gram5_run0_eq : (box21991_4_gram4_left.bind (run row21991Orientation.signs 7 0xa960a640a08790a3a07260727690)) = box21991_4_gram5_run0 := by decide +kernel

private theorem box21991_4_gram5_run : box21991_4_gram4_left.bind (run row21991Orientation.signs 7 0xa960a640a08790a3a07260727690) = box21991_4_gram5_run0 :=
  box21991_4_gram5_run0_eq

def box21991_4_gram5 : Tree 12 := .close 7 0xa960a640a08790a3a07260727690
private theorem box21991_4_gram5_checked : box21991_4_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box21991_4_gram5_run (by decide +kernel)

private def box21991_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram4_right.bind (run row21991Orientation.signs 32 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a690946071302130a3b873b8b38742967485b37576a4a094218492a390a3a273825343a27532428194a032a094602130a3b873b885b782a7b3874296b375a09492a390a3a2738253753294a032a0a3b873b8b375a094a273753294a032a0a6909460a3b873b886a7b387b375a09490a3a273753294a032a0a64073b8b087a087b375a2737320))).map Grid.toRows)
private def box21991_4_gram6_run0 : Option (Grid 12) := box21991_4_gram6_run0Rows.map Grid.ofRows
private theorem box21991_4_gram6_run0_eq : (box21991_4_gram4_right.bind (run row21991Orientation.signs 32 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a690946071302130a3b873b8b38742967485b37576a4a094218492a390a3a273825343a27532428194a032a094602130a3b873b885b782a7b3874296b375a09492a390a3a2738253753294a032a0a3b873b8b375a094a273753294a032a0a6909460a3b873b886a7b387b375a09490a3a273753294a032a0a64073b8b087a087b375a2737320)) = box21991_4_gram6_run0 := by decide +kernel

private def box21991_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram6_run0.bind (run row21991Orientation.signs 32 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a690946071302130a3b873b8b38742967485b37576a4a094218492a390a3a273825343a27532428194a032a094602130a3b873b885b782a7b3874296b375a09492a390a3a273))).map Grid.toRows)
private def box21991_4_gram6_run32 : Option (Grid 12) := box21991_4_gram6_run32Rows.map Grid.ofRows
private theorem box21991_4_gram6_run32_eq : (box21991_4_gram6_run0.bind (run row21991Orientation.signs 32 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a690946071302130a3b873b8b38742967485b37576a4a094218492a390a3a273825343a27532428194a032a094602130a3b873b885b782a7b3874296b375a09492a390a3a273)) = box21991_4_gram6_run32 := by decide +kernel

private def box21991_4_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram6_run32.bind (run row21991Orientation.signs 32 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a69094607130))).map Grid.toRows)
private def box21991_4_gram6_run64 : Option (Grid 12) := box21991_4_gram6_run64Rows.map Grid.ofRows
private theorem box21991_4_gram6_run64_eq : (box21991_4_gram6_run32.bind (run row21991Orientation.signs 32 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a69094607130)) = box21991_4_gram6_run64 := by decide +kernel

private def box21991_4_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram6_run64.bind (run row21991Orientation.signs 32 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a0))).map Grid.toRows)
private def box21991_4_gram6_run96 : Option (Grid 12) := box21991_4_gram6_run96Rows.map Grid.ofRows
private theorem box21991_4_gram6_run96_eq : (box21991_4_gram6_run64.bind (run row21991Orientation.signs 32 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a0)) = box21991_4_gram6_run96 := by decide +kernel

private def box21991_4_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram6_run96.bind (run row21991Orientation.signs 32 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b490))).map Grid.toRows)
private def box21991_4_gram6_run128 : Option (Grid 12) := box21991_4_gram6_run128Rows.map Grid.ofRows
private theorem box21991_4_gram6_run128_eq : (box21991_4_gram6_run96.bind (run row21991Orientation.signs 32 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b490)) = box21991_4_gram6_run128 := by decide +kernel

private def box21991_4_gram6_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_4_gram6_run128.bind (run row21991Orientation.signs 3 0x816281428432))).map Grid.toRows)
private def box21991_4_gram6_run160 : Option (Grid 12) := box21991_4_gram6_run160Rows.map Grid.ofRows
private theorem box21991_4_gram6_run160_eq : (box21991_4_gram6_run128.bind (run row21991Orientation.signs 3 0x816281428432)) = box21991_4_gram6_run160 := by decide +kernel

private theorem box21991_4_gram6_run : box21991_4_gram4_right.bind (run row21991Orientation.signs 163 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a690946071302130a3b873b8b38742967485b37576a4a094218492a390a3a273825343a27532428194a032a094602130a3b873b885b782a7b3874296b375a09492a390a3a2738253753294a032a0a3b873b8b375a094a273753294a032a0a6909460a3b873b886a7b387b375a09490a3a273753294a032a0a64073b8b087a087b375a2737320) = box21991_4_gram6_run160 :=
  run_from_eq row21991Orientation.signs 32 131 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a690946071302130a3b873b8b38742967485b37576a4a094218492a390a3a273825343a27532428194a032a094602130a3b873b885b782a7b3874296b375a09492a390a3a2738253753294a032a0a3b873b8b375a094a273753294a032a0a6909460a3b873b886a7b387b375a09490a3a273753294a032a0a64073b8b087a087b375a2737320 box21991_4_gram6_run0_eq (run_from_eq row21991Orientation.signs 32 99 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a690946071302130a3b873b8b38742967485b37576a4a094218492a390a3a273825343a27532428194a032a094602130a3b873b885b782a7b3874296b375a09492a390a3a273 box21991_4_gram6_run32_eq (run_from_eq row21991Orientation.signs 32 67 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a69094607130 box21991_4_gram6_run64_eq (run_from_eq row21991Orientation.signs 32 35 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a0 box21991_4_gram6_run96_eq (run_from_eq row21991Orientation.signs 32 3 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b490 box21991_4_gram6_run128_eq (box21991_4_gram6_run160_eq)))))

def box21991_4_gram6 : Tree 12 := .close 163 0x81628142843286b1824142314321b69086402130321084bab4a7429674b5b475b17571a461a421a4a26492a390a3a273825343a27532a1325481b061423194a0b690a690b4909460a940a1302130321074ba54baa3b873b8a5b785b7b39742967485b375b17561a421a4a09492a390a3a27386a243a297627532a1325481b0614231403194a032a0b690a690b4909460a3b873b885b7b4a7b3974296b375b17561a4a094218492a390a3b083a27343a297627532a13271324231403194a032a0a690946071302130a3b873b8b38742967485b37576a4a094218492a390a3a273825343a27532428194a032a094602130a3b873b885b782a7b3874296b375a09492a390a3a2738253753294a032a0a3b873b8b375a094a273753294a032a0a6909460a3b873b886a7b387b375a09490a3a273753294a032a0a64073b8b087a087b375a2737320
private theorem box21991_4_gram6_checked : box21991_4_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box21991_4_gram6_run (by decide +kernel)

def box21991_4_gram4 : Tree 12 := .split 10 0x976276a4a690a094a064a690a064a690a087b083 0 7 (167508867562921) box21991_4_gram5 box21991_4_gram6
private theorem box21991_4_gram4_checked : box21991_4_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box21991_4_gram4_run box21991_4_gram4_left_eq box21991_4_gram4_right_eq box21991_4_gram5_checked box21991_4_gram6_checked

def box21991_4_gram2 : Tree 12 := .split 1 0x92a3 0 8 (152919337383481) box21991_4_gram3 box21991_4_gram4
private theorem box21991_4_gram2_checked : box21991_4_gram2.checkToFrom row21991Orientation.signs (fun _ => false) box21991_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_4_gram2_run box21991_4_gram2_left_eq box21991_4_gram2_right_eq box21991_4_gram3_checked box21991_4_gram4_checked

def box21991_4_gram0 : Tree 12 := .split 40 0x70322130321073b8b37597a3a27321532130321097b873b8b375215398402130321073b8b375a0842153805150212130321073b8b4a57485b37597baa5b785b7a5877385215354813251946021303210 0 7 (129013236545732) box21991_4_gram1 box21991_4_gram2
private theorem box21991_4_gram0_checked : box21991_4_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_4_start = true :=
  Tree.checkToFrom_split_eq box21991_4_gram0_run box21991_4_gram0_left_eq box21991_4_gram0_right_eq box21991_4_gram1_checked box21991_4_gram2_checked

def box21991_4 : CoherenceTree 12 := .box box21991_4_gram0

theorem box21991_4_checked : box21991_4.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21991_4_gram0)
    box21991_4_start_eq box21991_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
