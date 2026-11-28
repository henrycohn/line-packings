module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

/-! # Gram checks for row 23072 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram121_left.bind (run row23072Orientation.signs 20 0x70527532713273857532a19491b0b49071203210738581538053605275327032b051325021505310))).map Grid.toRows)
private def box23072_15_gram122_run0 : Option (Grid 12) := box23072_15_gram122_run0Rows.map Grid.ofRows
private theorem box23072_15_gram122_run0_eq : (box23072_15_gram121_left.bind (run row23072Orientation.signs 20 0x70527532713273857532a19491b0b49071203210738581538053605275327032b051325021505310)) = box23072_15_gram122_run0 := by decide +kernel

private theorem box23072_15_gram122_run : box23072_15_gram121_left.bind (run row23072Orientation.signs 20 0x70527532713273857532a19491b0b49071203210738581538053605275327032b051325021505310) = box23072_15_gram122_run0 :=
  box23072_15_gram122_run0_eq

private def box23072_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram122_run0 0 0 1 11 (110002405984511) false).map Grid.toRows)
private def box23072_15_gram122_left : Option (Grid 12) := box23072_15_gram122_leftRows.map Grid.ofRows
private theorem box23072_15_gram122_left_eq : splitChild? row23072Orientation.signs box23072_15_gram122_run0 0 0 1 11 (110002405984511) false = box23072_15_gram122_left := by decide +kernel

private def box23072_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram122_run0 0 0 1 11 (110002405984511) true).map Grid.toRows)
private def box23072_15_gram122_right : Option (Grid 12) := box23072_15_gram122_rightRows.map Grid.ofRows
private theorem box23072_15_gram122_right_eq : splitChild? row23072Orientation.signs box23072_15_gram122_run0 0 0 1 11 (110002405984511) true = box23072_15_gram122_right := by decide +kernel

private def box23072_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram122_left.bind (run row23072Orientation.signs 32 0x40b1b4a0b49040b1b4a0b490a16440b1b4a0b4906490b96040b1b4a040b1b4a0a087a86161b0a1648153605286b185b140b1867161b0b4906490b960b460a194815365b285b140b1b251b05191b0))).map Grid.toRows)
private def box23072_15_gram123_run0 : Option (Grid 12) := box23072_15_gram123_run0Rows.map Grid.ofRows
private theorem box23072_15_gram123_run0_eq : (box23072_15_gram122_left.bind (run row23072Orientation.signs 32 0x40b1b4a0b49040b1b4a0b490a16440b1b4a0b4906490b96040b1b4a040b1b4a0a087a86161b0a1648153605286b185b140b1867161b0b4906490b960b460a194815365b285b140b1b251b05191b0)) = box23072_15_gram123_run0 := by decide +kernel

private def box23072_15_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram123_run0.bind (run row23072Orientation.signs 7 0x40b1b4a0b49040b1b4a0b490a164))).map Grid.toRows)
private def box23072_15_gram123_run32 : Option (Grid 12) := box23072_15_gram123_run32Rows.map Grid.ofRows
private theorem box23072_15_gram123_run32_eq : (box23072_15_gram123_run0.bind (run row23072Orientation.signs 7 0x40b1b4a0b49040b1b4a0b490a164)) = box23072_15_gram123_run32 := by decide +kernel

private theorem box23072_15_gram123_run : box23072_15_gram122_left.bind (run row23072Orientation.signs 39 0x40b1b4a0b49040b1b4a0b490a16440b1b4a0b4906490b96040b1b4a040b1b4a0a087a86161b0a1648153605286b185b140b1867161b0b4906490b960b460a194815365b285b140b1b251b05191b0) = box23072_15_gram123_run32 :=
  run_from_eq row23072Orientation.signs 32 7 0x40b1b4a0b49040b1b4a0b490a16440b1b4a0b4906490b96040b1b4a040b1b4a0a087a86161b0a1648153605286b185b140b1867161b0b4906490b960b460a194815365b285b140b1b251b05191b0 box23072_15_gram123_run0_eq (box23072_15_gram123_run32_eq)

private def box23072_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram123_run32 0 0 0 5 (201640992974081) false).map Grid.toRows)
private def box23072_15_gram123_left : Option (Grid 12) := box23072_15_gram123_leftRows.map Grid.ofRows
private theorem box23072_15_gram123_left_eq : splitChild? row23072Orientation.signs box23072_15_gram123_run32 0 0 0 5 (201640992974081) false = box23072_15_gram123_left := by decide +kernel

private def box23072_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram123_run32 0 0 0 5 (201640992974081) true).map Grid.toRows)
private def box23072_15_gram123_right : Option (Grid 12) := box23072_15_gram123_rightRows.map Grid.ofRows
private theorem box23072_15_gram123_right_eq : splitChild? row23072Orientation.signs box23072_15_gram123_run32 0 0 0 5 (201640992974081) true = box23072_15_gram123_right := by decide +kernel

private def box23072_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram123_left.bind (run row23072Orientation.signs 32 0xb0a4a072a2b140b1a27171baa187a1b4b7a47461b7217621b4a0b490b96074ba71baa087a1b48153705260527532a2b140b1b781a861b4a0b490b960b72071203210a087805365b2705260527532b251b051325021505310))).map Grid.toRows)
private def box23072_15_gram124_run0 : Option (Grid 12) := box23072_15_gram124_run0Rows.map Grid.ofRows
private theorem box23072_15_gram124_run0_eq : (box23072_15_gram123_left.bind (run row23072Orientation.signs 32 0xb0a4a072a2b140b1a27171baa187a1b4b7a47461b7217621b4a0b490b96074ba71baa087a1b48153705260527532a2b140b1b781a861b4a0b490b960b72071203210a087805365b2705260527532b251b051325021505310)) = box23072_15_gram124_run0 := by decide +kernel

private def box23072_15_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram124_run0.bind (run row23072Orientation.signs 12 0xb0a4a072a2b140b1a27171baa187a1b4b7a47461b7217621))).map Grid.toRows)
private def box23072_15_gram124_run32 : Option (Grid 12) := box23072_15_gram124_run32Rows.map Grid.ofRows
private theorem box23072_15_gram124_run32_eq : (box23072_15_gram124_run0.bind (run row23072Orientation.signs 12 0xb0a4a072a2b140b1a27171baa187a1b4b7a47461b7217621)) = box23072_15_gram124_run32 := by decide +kernel

private theorem box23072_15_gram124_run : box23072_15_gram123_left.bind (run row23072Orientation.signs 44 0xb0a4a072a2b140b1a27171baa187a1b4b7a47461b7217621b4a0b490b96074ba71baa087a1b48153705260527532a2b140b1b781a861b4a0b490b960b72071203210a087805365b2705260527532b251b051325021505310) = box23072_15_gram124_run32 :=
  run_from_eq row23072Orientation.signs 32 12 0xb0a4a072a2b140b1a27171baa187a1b4b7a47461b7217621b4a0b490b96074ba71baa087a1b48153705260527532a2b140b1b781a861b4a0b490b960b72071203210a087805365b2705260527532b251b051325021505310 box23072_15_gram124_run0_eq (box23072_15_gram124_run32_eq)

def box23072_15_gram124 : Tree 12 := .close 44 0xb0a4a072a2b140b1a27171baa187a1b4b7a47461b7217621b4a0b490b96074ba71baa087a1b48153705260527532a2b140b1b781a861b4a0b490b960b72071203210a087805365b2705260527532b251b051325021505310
private theorem box23072_15_gram124_checked : box23072_15_gram124.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram124_run (by decide +kernel)

private def box23072_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram123_right.bind (run row23072Orientation.signs 32 0xb490b470b96074ba90b6b7a490a370a2a0726052653274b1a2b1a0b140b1b7a1a271b721a321b4a0b490b940a94074ba71ba63a9a087a1b4a0b4b7a470527532a132a2b140b1a2717461a341b7217621a6b064b043b061b0b4a0b4906490b960a94074ba71baa1b8a0877385a1b4a0b4a2b3815370526052753240b1b781a8614351a1b0b4a0b490b960b72071203210a3b8a087738585b38153805365b270526052753285b165b154b140b1a861b351b251b051b4a0b490325021505310))).map Grid.toRows)
private def box23072_15_gram125_run0 : Option (Grid 12) := box23072_15_gram125_run0Rows.map Grid.ofRows
private theorem box23072_15_gram125_run0_eq : (box23072_15_gram123_right.bind (run row23072Orientation.signs 32 0xb490b470b96074ba90b6b7a490a370a2a0726052653274b1a2b1a0b140b1b7a1a271b721a321b4a0b490b940a94074ba71ba63a9a087a1b4a0b4b7a470527532a132a2b140b1a2717461a341b7217621a6b064b043b061b0b4a0b4906490b960a94074ba71baa1b8a0877385a1b4a0b4a2b3815370526052753240b1b781a8614351a1b0b4a0b490b960b72071203210a3b8a087738585b38153805365b270526052753285b165b154b140b1a861b351b251b051b4a0b490325021505310)) = box23072_15_gram125_run0 := by decide +kernel

private def box23072_15_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram125_run0.bind (run row23072Orientation.signs 32 0xb490b470b96074ba90b6b7a490a370a2a0726052653274b1a2b1a0b140b1b7a1a271b721a321b4a0b490b940a94074ba71ba63a9a087a1b4a0b4b7a470527532a132a2b140b1a2717461a341b7217621a6b064b043b061b0b4a0b4906490b960a94074ba71baa1b8a0877385a1b4a0b4a2b3815370526052753240b1b781))).map Grid.toRows)
private def box23072_15_gram125_run32 : Option (Grid 12) := box23072_15_gram125_run32Rows.map Grid.ofRows
private theorem box23072_15_gram125_run32_eq : (box23072_15_gram125_run0.bind (run row23072Orientation.signs 32 0xb490b470b96074ba90b6b7a490a370a2a0726052653274b1a2b1a0b140b1b7a1a271b721a321b4a0b490b940a94074ba71ba63a9a087a1b4a0b4b7a470527532a132a2b140b1a2717461a341b7217621a6b064b043b061b0b4a0b4906490b960a94074ba71baa1b8a0877385a1b4a0b4a2b3815370526052753240b1b781)) = box23072_15_gram125_run32 := by decide +kernel

private def box23072_15_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram125_run32.bind (run row23072Orientation.signs 31 0xb490b470b96074ba90b6b7a490a370a2a0726052653274b1a2b1a0b140b1b7a1a271b721a321b4a0b490b940a94074ba71ba63a9a087a1b4a0b4b7a47052))).map Grid.toRows)
private def box23072_15_gram125_run64 : Option (Grid 12) := box23072_15_gram125_run64Rows.map Grid.ofRows
private theorem box23072_15_gram125_run64_eq : (box23072_15_gram125_run32.bind (run row23072Orientation.signs 31 0xb490b470b96074ba90b6b7a490a370a2a0726052653274b1a2b1a0b140b1b7a1a271b721a321b4a0b490b940a94074ba71ba63a9a087a1b4a0b4b7a47052)) = box23072_15_gram125_run64 := by decide +kernel

private theorem box23072_15_gram125_run : box23072_15_gram123_right.bind (run row23072Orientation.signs 95 0xb490b470b96074ba90b6b7a490a370a2a0726052653274b1a2b1a0b140b1b7a1a271b721a321b4a0b490b940a94074ba71ba63a9a087a1b4a0b4b7a470527532a132a2b140b1a2717461a341b7217621a6b064b043b061b0b4a0b4906490b960a94074ba71baa1b8a0877385a1b4a0b4a2b3815370526052753240b1b781a8614351a1b0b4a0b490b960b72071203210a3b8a087738585b38153805365b270526052753285b165b154b140b1a861b351b251b051b4a0b490325021505310) = box23072_15_gram125_run64 :=
  run_from_eq row23072Orientation.signs 32 63 0xb490b470b96074ba90b6b7a490a370a2a0726052653274b1a2b1a0b140b1b7a1a271b721a321b4a0b490b940a94074ba71ba63a9a087a1b4a0b4b7a470527532a132a2b140b1a2717461a341b7217621a6b064b043b061b0b4a0b4906490b960a94074ba71baa1b8a0877385a1b4a0b4a2b3815370526052753240b1b781a8614351a1b0b4a0b490b960b72071203210a3b8a087738585b38153805365b270526052753285b165b154b140b1a861b351b251b051b4a0b490325021505310 box23072_15_gram125_run0_eq (run_from_eq row23072Orientation.signs 32 31 0xb490b470b96074ba90b6b7a490a370a2a0726052653274b1a2b1a0b140b1b7a1a271b721a321b4a0b490b940a94074ba71ba63a9a087a1b4a0b4b7a470527532a132a2b140b1a2717461a341b7217621a6b064b043b061b0b4a0b4906490b960a94074ba71baa1b8a0877385a1b4a0b4a2b3815370526052753240b1b781 box23072_15_gram125_run32_eq (box23072_15_gram125_run64_eq))

def box23072_15_gram125 : Tree 12 := .close 95 0xb490b470b96074ba90b6b7a490a370a2a0726052653274b1a2b1a0b140b1b7a1a271b721a321b4a0b490b940a94074ba71ba63a9a087a1b4a0b4b7a470527532a132a2b140b1a2717461a341b7217621a6b064b043b061b0b4a0b4906490b960a94074ba71baa1b8a0877385a1b4a0b4a2b3815370526052753240b1b781a8614351a1b0b4a0b490b960b72071203210a3b8a087738585b38153805365b270526052753285b165b154b140b1a861b351b251b051b4a0b490325021505310
private theorem box23072_15_gram125_checked : box23072_15_gram125.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram125_run (by decide +kernel)

def box23072_15_gram123 : Tree 12 := .split 39 0x40b1b4a0b49040b1b4a0b490a16440b1b4a0b4906490b96040b1b4a040b1b4a0a087a86161b0a1648153605286b185b140b1867161b0b4906490b960b460a194815365b285b140b1b251b05191b0 0 5 (201640992974081) box23072_15_gram124 box23072_15_gram125
private theorem box23072_15_gram123_checked : box23072_15_gram123.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram122_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram123_run box23072_15_gram123_left_eq box23072_15_gram123_right_eq box23072_15_gram124_checked box23072_15_gram125_checked

private def box23072_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram122_right.bind (run row23072Orientation.signs 32 0xa16440b1b4a0b49040b1b4a0b49040b1b4a040b1b4a0b490649040b1b4a0b49040b1b4a0b49040b1b4a0b490a08740b1a86161b0b490b960b460a1646052867161b0649061b565b2605286b165b140b1b781b251b05161b0))).map Grid.toRows)
private def box23072_15_gram126_run0 : Option (Grid 12) := box23072_15_gram126_run0Rows.map Grid.ofRows
private theorem box23072_15_gram126_run0_eq : (box23072_15_gram122_right.bind (run row23072Orientation.signs 32 0xa16440b1b4a0b49040b1b4a0b49040b1b4a040b1b4a0b490649040b1b4a0b49040b1b4a0b49040b1b4a0b490a08740b1a86161b0b490b960b460a1646052867161b0649061b565b2605286b165b140b1b781b251b05161b0)) = box23072_15_gram126_run0 := by decide +kernel

private def box23072_15_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram126_run0.bind (run row23072Orientation.signs 12 0xa16440b1b4a0b49040b1b4a0b49040b1b4a040b1b4a0b490))).map Grid.toRows)
private def box23072_15_gram126_run32 : Option (Grid 12) := box23072_15_gram126_run32Rows.map Grid.ofRows
private theorem box23072_15_gram126_run32_eq : (box23072_15_gram126_run0.bind (run row23072Orientation.signs 12 0xa16440b1b4a0b49040b1b4a0b49040b1b4a040b1b4a0b490)) = box23072_15_gram126_run32 := by decide +kernel

private theorem box23072_15_gram126_run : box23072_15_gram122_right.bind (run row23072Orientation.signs 44 0xa16440b1b4a0b49040b1b4a0b49040b1b4a040b1b4a0b490649040b1b4a0b49040b1b4a0b49040b1b4a0b490a08740b1a86161b0b490b960b460a1646052867161b0649061b565b2605286b165b140b1b781b251b05161b0) = box23072_15_gram126_run32 :=
  run_from_eq row23072Orientation.signs 32 12 0xa16440b1b4a0b49040b1b4a0b49040b1b4a040b1b4a0b490649040b1b4a0b49040b1b4a0b49040b1b4a0b490a08740b1a86161b0b490b960b460a1646052867161b0649061b565b2605286b165b140b1b781b251b05161b0 box23072_15_gram126_run0_eq (box23072_15_gram126_run32_eq)

private def box23072_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram126_run32 0 0 0 5 (201640992974081) false).map Grid.toRows)
private def box23072_15_gram126_left : Option (Grid 12) := box23072_15_gram126_leftRows.map Grid.ofRows
private theorem box23072_15_gram126_left_eq : splitChild? row23072Orientation.signs box23072_15_gram126_run32 0 0 0 5 (201640992974081) false = box23072_15_gram126_left := by decide +kernel

private def box23072_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram126_run32 0 0 0 5 (201640992974081) true).map Grid.toRows)
private def box23072_15_gram126_right : Option (Grid 12) := box23072_15_gram126_rightRows.map Grid.ofRows
private theorem box23072_15_gram126_right_eq : splitChild? row23072Orientation.signs box23072_15_gram126_run32 0 0 0 5 (201640992974081) true = box23072_15_gram126_right := by decide +kernel

private def box23072_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram126_left.bind (run row23072Orientation.signs 32 0xb7a1b741b4a0b490b9607460764074ba71baa187a08771a6a1b4b7a4706490b3764242b140b17461b7217621a6b064b061b0b4a0b4906490b960b94074ba71baa087a1b4b7a4a064815370526052753240b174617621a6b061b0b4a0b4906490b960b7207120321074baa087738585b3805365b27052605275327132a0b140b1b351b251b051b4a0b490325021505310))).map Grid.toRows)
private def box23072_15_gram127_run0 : Option (Grid 12) := box23072_15_gram127_run0Rows.map Grid.ofRows
private theorem box23072_15_gram127_run0_eq : (box23072_15_gram126_left.bind (run row23072Orientation.signs 32 0xb7a1b741b4a0b490b9607460764074ba71baa187a08771a6a1b4b7a4706490b3764242b140b17461b7217621a6b064b061b0b4a0b4906490b960b94074ba71baa087a1b4b7a4a064815370526052753240b174617621a6b061b0b4a0b4906490b960b7207120321074baa087738585b3805365b27052605275327132a0b140b1b351b251b051b4a0b490325021505310)) = box23072_15_gram127_run0 := by decide +kernel

private def box23072_15_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram127_run0.bind (run row23072Orientation.signs 32 0xb7a1b741b4a0b490b9607460764074ba71baa187a08771a6a1b4b7a4706490b3764242b140b17461b7217621a6b064b061b0b4a0b4906490b960b94074ba71baa087a1b4b7a4a0648153705260527532))).map Grid.toRows)
private def box23072_15_gram127_run32 : Option (Grid 12) := box23072_15_gram127_run32Rows.map Grid.ofRows
private theorem box23072_15_gram127_run32_eq : (box23072_15_gram127_run0.bind (run row23072Orientation.signs 32 0xb7a1b741b4a0b490b9607460764074ba71baa187a08771a6a1b4b7a4706490b3764242b140b17461b7217621a6b064b061b0b4a0b4906490b960b94074ba71baa087a1b4b7a4a0648153705260527532)) = box23072_15_gram127_run32 := by decide +kernel

private def box23072_15_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram127_run32.bind (run row23072Orientation.signs 8 0xb7a1b741b4a0b490b9607460764074ba))).map Grid.toRows)
private def box23072_15_gram127_run64 : Option (Grid 12) := box23072_15_gram127_run64Rows.map Grid.ofRows
private theorem box23072_15_gram127_run64_eq : (box23072_15_gram127_run32.bind (run row23072Orientation.signs 8 0xb7a1b741b4a0b490b9607460764074ba)) = box23072_15_gram127_run64 := by decide +kernel

private theorem box23072_15_gram127_run : box23072_15_gram126_left.bind (run row23072Orientation.signs 72 0xb7a1b741b4a0b490b9607460764074ba71baa187a08771a6a1b4b7a4706490b3764242b140b17461b7217621a6b064b061b0b4a0b4906490b960b94074ba71baa087a1b4b7a4a064815370526052753240b174617621a6b061b0b4a0b4906490b960b7207120321074baa087738585b3805365b27052605275327132a0b140b1b351b251b051b4a0b490325021505310) = box23072_15_gram127_run64 :=
  run_from_eq row23072Orientation.signs 32 40 0xb7a1b741b4a0b490b9607460764074ba71baa187a08771a6a1b4b7a4706490b3764242b140b17461b7217621a6b064b061b0b4a0b4906490b960b94074ba71baa087a1b4b7a4a064815370526052753240b174617621a6b061b0b4a0b4906490b960b7207120321074baa087738585b3805365b27052605275327132a0b140b1b351b251b051b4a0b490325021505310 box23072_15_gram127_run0_eq (run_from_eq row23072Orientation.signs 32 8 0xb7a1b741b4a0b490b9607460764074ba71baa187a08771a6a1b4b7a4706490b3764242b140b17461b7217621a6b064b061b0b4a0b4906490b960b94074ba71baa087a1b4b7a4a0648153705260527532 box23072_15_gram127_run32_eq (box23072_15_gram127_run64_eq))

def box23072_15_gram127 : Tree 12 := .close 72 0xb7a1b741b4a0b490b9607460764074ba71baa187a08771a6a1b4b7a4706490b3764242b140b17461b7217621a6b064b061b0b4a0b4906490b960b94074ba71baa087a1b4b7a4a064815370526052753240b174617621a6b061b0b4a0b4906490b960b7207120321074baa087738585b3805365b27052605275327132a0b140b1b351b251b051b4a0b490325021505310
private theorem box23072_15_gram127_checked : box23072_15_gram127.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram126_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram127_run (by decide +kernel)

private def box23072_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram126_right.bind (run row23072Orientation.signs 32 0xb47074bab7a4706474b140b1b7a1b721b4a074ba71baa187a08771a6a1b4b7a47064764242b140b17461b7217621a6b064b061b0b4a0b4906490b96074ba71baa087a1b4a0b4705260527532813240b1b781b4a0b490b960b72071203210a087738582538153805365b270526052753240b1b251b051325021505310))).map Grid.toRows)
private def box23072_15_gram128_run0 : Option (Grid 12) := box23072_15_gram128_run0Rows.map Grid.ofRows
private theorem box23072_15_gram128_run0_eq : (box23072_15_gram126_right.bind (run row23072Orientation.signs 32 0xb47074bab7a4706474b140b1b7a1b721b4a074ba71baa187a08771a6a1b4b7a47064764242b140b17461b7217621a6b064b061b0b4a0b4906490b96074ba71baa087a1b4a0b4705260527532813240b1b781b4a0b490b960b72071203210a087738582538153805365b270526052753240b1b251b051325021505310)) = box23072_15_gram128_run0 := by decide +kernel

private def box23072_15_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram128_run0.bind (run row23072Orientation.signs 30 0xb47074bab7a4706474b140b1b7a1b721b4a074ba71baa187a08771a6a1b4b7a47064764242b140b17461b7217621a6b064b061b0b4a0b4906490b960))).map Grid.toRows)
private def box23072_15_gram128_run32 : Option (Grid 12) := box23072_15_gram128_run32Rows.map Grid.ofRows
private theorem box23072_15_gram128_run32_eq : (box23072_15_gram128_run0.bind (run row23072Orientation.signs 30 0xb47074bab7a4706474b140b1b7a1b721b4a074ba71baa187a08771a6a1b4b7a47064764242b140b17461b7217621a6b064b061b0b4a0b4906490b960)) = box23072_15_gram128_run32 := by decide +kernel

private theorem box23072_15_gram128_run : box23072_15_gram126_right.bind (run row23072Orientation.signs 62 0xb47074bab7a4706474b140b1b7a1b721b4a074ba71baa187a08771a6a1b4b7a47064764242b140b17461b7217621a6b064b061b0b4a0b4906490b96074ba71baa087a1b4a0b4705260527532813240b1b781b4a0b490b960b72071203210a087738582538153805365b270526052753240b1b251b051325021505310) = box23072_15_gram128_run32 :=
  run_from_eq row23072Orientation.signs 32 30 0xb47074bab7a4706474b140b1b7a1b721b4a074ba71baa187a08771a6a1b4b7a47064764242b140b17461b7217621a6b064b061b0b4a0b4906490b96074ba71baa087a1b4a0b4705260527532813240b1b781b4a0b490b960b72071203210a087738582538153805365b270526052753240b1b251b051325021505310 box23072_15_gram128_run0_eq (box23072_15_gram128_run32_eq)

def box23072_15_gram128 : Tree 12 := .close 62 0xb47074bab7a4706474b140b1b7a1b721b4a074ba71baa187a08771a6a1b4b7a47064764242b140b17461b7217621a6b064b061b0b4a0b4906490b96074ba71baa087a1b4a0b4705260527532813240b1b781b4a0b490b960b72071203210a087738582538153805365b270526052753240b1b251b051325021505310
private theorem box23072_15_gram128_checked : box23072_15_gram128.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram128_run (by decide +kernel)

def box23072_15_gram126 : Tree 12 := .split 44 0xa16440b1b4a0b49040b1b4a0b49040b1b4a040b1b4a0b490649040b1b4a0b49040b1b4a0b49040b1b4a0b490a08740b1a86161b0b490b960b460a1646052867161b0649061b565b2605286b165b140b1b781b251b05161b0 0 5 (201640992974081) box23072_15_gram127 box23072_15_gram128
private theorem box23072_15_gram126_checked : box23072_15_gram126.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram122_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram126_run box23072_15_gram126_left_eq box23072_15_gram126_right_eq box23072_15_gram127_checked box23072_15_gram128_checked

def box23072_15_gram122 : Tree 12 := .split 20 0x70527532713273857532a19491b0b49071203210738581538053605275327032b051325021505310 1 11 (110002405984511) box23072_15_gram123 box23072_15_gram126
theorem box23072_15_gram122_checked : box23072_15_gram122.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram121_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram122_run box23072_15_gram122_left_eq box23072_15_gram122_right_eq box23072_15_gram123_checked box23072_15_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
