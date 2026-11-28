module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds

/-! # Gram checks for row 22839 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram60_right.bind (run row22839Orientation.signs 3 0xb49595404051))).map Grid.toRows)
private def box22839_15_gram72_run0 : Option (Grid 12) := box22839_15_gram72_run0Rows.map Grid.ofRows
private theorem box22839_15_gram72_run0_eq : (box22839_15_gram60_right.bind (run row22839Orientation.signs 3 0xb49595404051)) = box22839_15_gram72_run0 := by decide +kernel

private theorem box22839_15_gram72_run : box22839_15_gram60_right.bind (run row22839Orientation.signs 3 0xb49595404051) = box22839_15_gram72_run0 :=
  box22839_15_gram72_run0_eq

private def box22839_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram72_run0 0 0 0 5 (202631117513296) false).map Grid.toRows)
private def box22839_15_gram72_left : Option (Grid 12) := box22839_15_gram72_leftRows.map Grid.ofRows
private theorem box22839_15_gram72_left_eq : splitChild? row22839Orientation.signs box22839_15_gram72_run0 0 0 0 5 (202631117513296) false = box22839_15_gram72_left := by decide +kernel

private def box22839_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram72_run0 0 0 0 5 (202631117513296) true).map Grid.toRows)
private def box22839_15_gram72_right : Option (Grid 12) := box22839_15_gram72_rightRows.map Grid.ofRows
private theorem box22839_15_gram72_right_eq : splitChild? row22839Orientation.signs box22839_15_gram72_run0 0 0 0 5 (202631117513296) true = box22839_15_gram72_right := by decide +kernel

private def box22839_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram72_left.bind (run row22839Orientation.signs 10 0xb9a6b35460527532435180518531325065405310))).map Grid.toRows)
private def box22839_15_gram73_run0 : Option (Grid 12) := box22839_15_gram73_run0Rows.map Grid.ofRows
private theorem box22839_15_gram73_run0_eq : (box22839_15_gram72_left.bind (run row22839Orientation.signs 10 0xb9a6b35460527532435180518531325065405310)) = box22839_15_gram73_run0 := by decide +kernel

private theorem box22839_15_gram73_run : box22839_15_gram72_left.bind (run row22839Orientation.signs 10 0xb9a6b35460527532435180518531325065405310) = box22839_15_gram73_run0 :=
  box22839_15_gram73_run0_eq

private def box22839_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram73_run0 0 0 4 5 (123402506069931) false).map Grid.toRows)
private def box22839_15_gram73_left : Option (Grid 12) := box22839_15_gram73_leftRows.map Grid.ofRows
private theorem box22839_15_gram73_left_eq : splitChild? row22839Orientation.signs box22839_15_gram73_run0 0 0 4 5 (123402506069931) false = box22839_15_gram73_left := by decide +kernel

private def box22839_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram73_run0 0 0 4 5 (123402506069931) true).map Grid.toRows)
private def box22839_15_gram73_right : Option (Grid 12) := box22839_15_gram73_rightRows.map Grid.ofRows
private theorem box22839_15_gram73_right_eq : splitChild? row22839Orientation.signs box22839_15_gram73_run0 0 0 4 5 (123402506069931) true = box22839_15_gram73_right := by decide +kernel

private def box22839_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram73_left.bind (run row22839Orientation.signs 26 0xa78484bab895b960b460b054b460b054b460a587a784b05498538571954164908430b495847571549143b0439043435140519540))).map Grid.toRows)
private def box22839_15_gram74_run0 : Option (Grid 12) := box22839_15_gram74_run0Rows.map Grid.ofRows
private theorem box22839_15_gram74_run0_eq : (box22839_15_gram73_left.bind (run row22839Orientation.signs 26 0xa78484bab895b960b460b054b460b054b460a587a784b05498538571954164908430b495847571549143b0439043435140519540)) = box22839_15_gram74_run0 := by decide +kernel

private theorem box22839_15_gram74_run : box22839_15_gram73_left.bind (run row22839Orientation.signs 26 0xa78484bab895b960b460b054b460b054b460a587a784b05498538571954164908430b495847571549143b0439043435140519540) = box22839_15_gram74_run0 :=
  box22839_15_gram74_run0_eq

private def box22839_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram74_run0 0 0 0 5 (199097247445224) false).map Grid.toRows)
private def box22839_15_gram74_left : Option (Grid 12) := box22839_15_gram74_leftRows.map Grid.ofRows
private theorem box22839_15_gram74_left_eq : splitChild? row22839Orientation.signs box22839_15_gram74_run0 0 0 0 5 (199097247445224) false = box22839_15_gram74_left := by decide +kernel

private def box22839_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram74_run0 0 0 0 5 (199097247445224) true).map Grid.toRows)
private def box22839_15_gram74_right : Option (Grid 12) := box22839_15_gram74_rightRows.map Grid.ofRows
private theorem box22839_15_gram74_right_eq : splitChild? row22839Orientation.signs box22839_15_gram74_run0 0 0 0 5 (199097247445224) true = box22839_15_gram74_right := by decide +kernel

private def box22839_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram74_left.bind (run row22839Orientation.signs 32 0x804384bab8a4b854b4a0b46084bab8a9b895b054a054b4a06490b960b460a0988475a974a574a7549754b054a054985380539543904360528532753282717351435140513250215085305310))).map Grid.toRows)
private def box22839_15_gram75_run0 : Option (Grid 12) := box22839_15_gram75_run0Rows.map Grid.ofRows
private theorem box22839_15_gram75_run0_eq : (box22839_15_gram74_left.bind (run row22839Orientation.signs 32 0x804384bab8a4b854b4a0b46084bab8a9b895b054a054b4a06490b960b460a0988475a974a574a7549754b054a054985380539543904360528532753282717351435140513250215085305310)) = box22839_15_gram75_run0 := by decide +kernel

private def box22839_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram75_run0.bind (run row22839Orientation.signs 6 0x804384bab8a4b854b4a0b460))).map Grid.toRows)
private def box22839_15_gram75_run32 : Option (Grid 12) := box22839_15_gram75_run32Rows.map Grid.ofRows
private theorem box22839_15_gram75_run32_eq : (box22839_15_gram75_run0.bind (run row22839Orientation.signs 6 0x804384bab8a4b854b4a0b460)) = box22839_15_gram75_run32 := by decide +kernel

private theorem box22839_15_gram75_run : box22839_15_gram74_left.bind (run row22839Orientation.signs 38 0x804384bab8a4b854b4a0b46084bab8a9b895b054a054b4a06490b960b460a0988475a974a574a7549754b054a054985380539543904360528532753282717351435140513250215085305310) = box22839_15_gram75_run32 :=
  run_from_eq row22839Orientation.signs 32 6 0x804384bab8a4b854b4a0b46084bab8a9b895b054a054b4a06490b960b460a0988475a974a574a7549754b054a054985380539543904360528532753282717351435140513250215085305310 box22839_15_gram75_run0_eq (box22839_15_gram75_run32_eq)

def box22839_15_gram75 : Tree 12 := .close 38 0x804384bab8a4b854b4a0b46084bab8a9b895b054a054b4a06490b960b460a0988475a974a574a7549754b054a054985380539543904360528532753282717351435140513250215085305310
private theorem box22839_15_gram75_checked : box22839_15_gram75.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram75_run (by decide +kernel)

private def box22839_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram74_right.bind (run row22839Orientation.signs 32 0x804384ba8475b8548541b4a0b46084bab8a9a098b895a97485749754b054b4a0b960b46084bab89597858475a784b054a0549853853275328271b4a06490b960b4609540321084baa098b895b095a974a57497547154b054a054985380539543904385327532827173514351405185313250215095405310))).map Grid.toRows)
private def box22839_15_gram76_run0 : Option (Grid 12) := box22839_15_gram76_run0Rows.map Grid.ofRows
private theorem box22839_15_gram76_run0_eq : (box22839_15_gram74_right.bind (run row22839Orientation.signs 32 0x804384ba8475b8548541b4a0b46084bab8a9a098b895a97485749754b054b4a0b960b46084bab89597858475a784b054a0549853853275328271b4a06490b960b4609540321084baa098b895b095a974a57497547154b054a054985380539543904385327532827173514351405185313250215095405310)) = box22839_15_gram76_run0 := by decide +kernel

private def box22839_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram76_run0.bind (run row22839Orientation.signs 28 0x804384ba8475b8548541b4a0b46084bab8a9a098b895a97485749754b054b4a0b960b46084bab89597858475a784b054a054985385327532))).map Grid.toRows)
private def box22839_15_gram76_run32 : Option (Grid 12) := box22839_15_gram76_run32Rows.map Grid.ofRows
private theorem box22839_15_gram76_run32_eq : (box22839_15_gram76_run0.bind (run row22839Orientation.signs 28 0x804384ba8475b8548541b4a0b46084bab8a9a098b895a97485749754b054b4a0b960b46084bab89597858475a784b054a054985385327532)) = box22839_15_gram76_run32 := by decide +kernel

private theorem box22839_15_gram76_run : box22839_15_gram74_right.bind (run row22839Orientation.signs 60 0x804384ba8475b8548541b4a0b46084bab8a9a098b895a97485749754b054b4a0b960b46084bab89597858475a784b054a0549853853275328271b4a06490b960b4609540321084baa098b895b095a974a57497547154b054a054985380539543904385327532827173514351405185313250215095405310) = box22839_15_gram76_run32 :=
  run_from_eq row22839Orientation.signs 32 28 0x804384ba8475b8548541b4a0b46084bab8a9a098b895a97485749754b054b4a0b960b46084bab89597858475a784b054a0549853853275328271b4a06490b960b4609540321084baa098b895b095a974a57497547154b054a054985380539543904385327532827173514351405185313250215095405310 box22839_15_gram76_run0_eq (box22839_15_gram76_run32_eq)

def box22839_15_gram76 : Tree 12 := .close 60 0x804384ba8475b8548541b4a0b46084bab8a9a098b895a97485749754b054b4a0b960b46084bab89597858475a784b054a0549853853275328271b4a06490b960b4609540321084baa098b895b095a974a57497547154b054a054985380539543904385327532827173514351405185313250215095405310
private theorem box22839_15_gram76_checked : box22839_15_gram76.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram76_run (by decide +kernel)

def box22839_15_gram74 : Tree 12 := .split 26 0xa78484bab895b960b460b054b460b054b460a587a784b05498538571954164908430b495847571549143b0439043435140519540 0 5 (199097247445224) box22839_15_gram75 box22839_15_gram76
private theorem box22839_15_gram74_checked : box22839_15_gram74.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram74_run box22839_15_gram74_left_eq box22839_15_gram74_right_eq box22839_15_gram75_checked box22839_15_gram76_checked

private def box22839_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram73_right.bind (run row22839Orientation.signs 27 0xa78484bab895b960b460b054b460b054b460b054b460a587a784b05498538571649095408430b495847571549543b043904343514051))).map Grid.toRows)
private def box22839_15_gram77_run0 : Option (Grid 12) := box22839_15_gram77_run0Rows.map Grid.ofRows
private theorem box22839_15_gram77_run0_eq : (box22839_15_gram73_right.bind (run row22839Orientation.signs 27 0xa78484bab895b960b460b054b460b054b460b054b460a587a784b05498538571649095408430b495847571549543b043904343514051)) = box22839_15_gram77_run0 := by decide +kernel

private theorem box22839_15_gram77_run : box22839_15_gram73_right.bind (run row22839Orientation.signs 27 0xa78484bab895b960b460b054b460b054b460b054b460a587a784b05498538571649095408430b495847571549543b043904343514051) = box22839_15_gram77_run0 :=
  box22839_15_gram77_run0_eq

private def box22839_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram77_run0 0 0 0 5 (199097247445224) false).map Grid.toRows)
private def box22839_15_gram77_left : Option (Grid 12) := box22839_15_gram77_leftRows.map Grid.ofRows
private theorem box22839_15_gram77_left_eq : splitChild? row22839Orientation.signs box22839_15_gram77_run0 0 0 0 5 (199097247445224) false = box22839_15_gram77_left := by decide +kernel

private def box22839_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram77_run0 0 0 0 5 (199097247445224) true).map Grid.toRows)
private def box22839_15_gram77_right : Option (Grid 12) := box22839_15_gram77_rightRows.map Grid.ofRows
private theorem box22839_15_gram77_right_eq : splitChild? row22839Orientation.signs box22839_15_gram77_run0 0 0 0 5 (199097247445224) true = box22839_15_gram77_right := by decide +kernel

private def box22839_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram77_left.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a587a5b485b4b8a4b854b4a0b960b46084baa098b895b0549853853275328271b4a06490b960b46095403210a0988475a9749754b054a054985380539543904360528532753281328271735143514051823132502150954085305310))).map Grid.toRows)
private def box22839_15_gram78_run0 : Option (Grid 12) := box22839_15_gram78_run0Rows.map Grid.ofRows
private theorem box22839_15_gram78_run0_eq : (box22839_15_gram77_left.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9a587a5b485b4b8a4b854b4a0b960b46084baa098b895b0549853853275328271b4a06490b960b46095403210a0988475a9749754b054a054985380539543904360528532753281328271735143514051823132502150954085305310)) = box22839_15_gram78_run0 := by decide +kernel

private def box22839_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram78_run0.bind (run row22839Orientation.signs 18 0x854185ba84baa5b9a587a5b485b4b8a4b854b4a0b960b46084baa098b895b05498538532))).map Grid.toRows)
private def box22839_15_gram78_run32 : Option (Grid 12) := box22839_15_gram78_run32Rows.map Grid.ofRows
private theorem box22839_15_gram78_run32_eq : (box22839_15_gram78_run0.bind (run row22839Orientation.signs 18 0x854185ba84baa5b9a587a5b485b4b8a4b854b4a0b960b46084baa098b895b05498538532)) = box22839_15_gram78_run32 := by decide +kernel

private theorem box22839_15_gram78_run : box22839_15_gram77_left.bind (run row22839Orientation.signs 50 0x854185ba84baa5b9a587a5b485b4b8a4b854b4a0b960b46084baa098b895b0549853853275328271b4a06490b960b46095403210a0988475a9749754b054a054985380539543904360528532753281328271735143514051823132502150954085305310) = box22839_15_gram78_run32 :=
  run_from_eq row22839Orientation.signs 32 18 0x854185ba84baa5b9a587a5b485b4b8a4b854b4a0b960b46084baa098b895b0549853853275328271b4a06490b960b46095403210a0988475a9749754b054a054985380539543904360528532753281328271735143514051823132502150954085305310 box22839_15_gram78_run0_eq (box22839_15_gram78_run32_eq)

def box22839_15_gram78 : Tree 12 := .close 50 0x854185ba84baa5b9a587a5b485b4b8a4b854b4a0b960b46084baa098b895b0549853853275328271b4a06490b960b46095403210a0988475a9749754b054a054985380539543904360528532753281328271735143514051823132502150954085305310
private theorem box22839_15_gram78_checked : box22839_15_gram78.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram78_run (by decide +kernel)

private def box22839_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram77_right.bind (run row22839Orientation.signs 32 0x825385438243854184bab854b4a0b46084baa098b8958475b8a4a9749754b054985342538053853275328271b4a06490b960b4609540321084baa098b895b095a97497547154b054a0549853805395439043853275328271735143514051853182313250215095405310))).map Grid.toRows)
private def box22839_15_gram79_run0 : Option (Grid 12) := box22839_15_gram79_run0Rows.map Grid.ofRows
private theorem box22839_15_gram79_run0_eq : (box22839_15_gram77_right.bind (run row22839Orientation.signs 32 0x825385438243854184bab854b4a0b46084baa098b8958475b8a4a9749754b054985342538053853275328271b4a06490b960b4609540321084baa098b895b095a97497547154b054a0549853805395439043853275328271735143514051853182313250215095405310)) = box22839_15_gram79_run0 := by decide +kernel

private def box22839_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram79_run0.bind (run row22839Orientation.signs 21 0x825385438243854184bab854b4a0b46084baa098b8958475b8a4a9749754b05498534253805385327532))).map Grid.toRows)
private def box22839_15_gram79_run32 : Option (Grid 12) := box22839_15_gram79_run32Rows.map Grid.ofRows
private theorem box22839_15_gram79_run32_eq : (box22839_15_gram79_run0.bind (run row22839Orientation.signs 21 0x825385438243854184bab854b4a0b46084baa098b8958475b8a4a9749754b05498534253805385327532)) = box22839_15_gram79_run32 := by decide +kernel

private theorem box22839_15_gram79_run : box22839_15_gram77_right.bind (run row22839Orientation.signs 53 0x825385438243854184bab854b4a0b46084baa098b8958475b8a4a9749754b054985342538053853275328271b4a06490b960b4609540321084baa098b895b095a97497547154b054a0549853805395439043853275328271735143514051853182313250215095405310) = box22839_15_gram79_run32 :=
  run_from_eq row22839Orientation.signs 32 21 0x825385438243854184bab854b4a0b46084baa098b8958475b8a4a9749754b054985342538053853275328271b4a06490b960b4609540321084baa098b895b095a97497547154b054a0549853805395439043853275328271735143514051853182313250215095405310 box22839_15_gram79_run0_eq (box22839_15_gram79_run32_eq)

def box22839_15_gram79 : Tree 12 := .close 53 0x825385438243854184bab854b4a0b46084baa098b8958475b8a4a9749754b054985342538053853275328271b4a06490b960b4609540321084baa098b895b095a97497547154b054a0549853805395439043853275328271735143514051853182313250215095405310
private theorem box22839_15_gram79_checked : box22839_15_gram79.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram79_run (by decide +kernel)

def box22839_15_gram77 : Tree 12 := .split 27 0xa78484bab895b960b460b054b460b054b460b054b460a587a784b05498538571649095408430b495847571549543b043904343514051 0 5 (199097247445224) box22839_15_gram78 box22839_15_gram79
private theorem box22839_15_gram77_checked : box22839_15_gram77.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram77_run box22839_15_gram77_left_eq box22839_15_gram77_right_eq box22839_15_gram78_checked box22839_15_gram79_checked

def box22839_15_gram73 : Tree 12 := .split 10 0xb9a6b35460527532435180518531325065405310 4 5 (123402506069931) box22839_15_gram74 box22839_15_gram77
private theorem box22839_15_gram73_checked : box22839_15_gram73.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram73_run box22839_15_gram73_left_eq box22839_15_gram73_right_eq box22839_15_gram74_checked box22839_15_gram77_checked

private def box22839_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram72_right.bind (run row22839Orientation.signs 13 0xb9a6b043753280323210b495b354954391438271435121505310))).map Grid.toRows)
private def box22839_15_gram80_run0 : Option (Grid 12) := box22839_15_gram80_run0Rows.map Grid.ofRows
private theorem box22839_15_gram80_run0_eq : (box22839_15_gram72_right.bind (run row22839Orientation.signs 13 0xb9a6b043753280323210b495b354954391438271435121505310)) = box22839_15_gram80_run0 := by decide +kernel

private theorem box22839_15_gram80_run : box22839_15_gram72_right.bind (run row22839Orientation.signs 13 0xb9a6b043753280323210b495b354954391438271435121505310) = box22839_15_gram80_run0 :=
  box22839_15_gram80_run0_eq

private def box22839_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram80_run0 0 0 4 5 (123402506069931) false).map Grid.toRows)
private def box22839_15_gram80_left : Option (Grid 12) := box22839_15_gram80_leftRows.map Grid.ofRows
private theorem box22839_15_gram80_left_eq : splitChild? row22839Orientation.signs box22839_15_gram80_run0 0 0 4 5 (123402506069931) false = box22839_15_gram80_left := by decide +kernel

private def box22839_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram80_run0 0 0 4 5 (123402506069931) true).map Grid.toRows)
private def box22839_15_gram80_right : Option (Grid 12) := box22839_15_gram80_rightRows.map Grid.ofRows
private theorem box22839_15_gram80_right_eq : splitChild? row22839Orientation.signs box22839_15_gram80_run0 0 0 4 5 (123402506069931) true = box22839_15_gram80_right := by decide +kernel

private def box22839_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram80_left.bind (run row22839Orientation.signs 15 0xb960b460a587b054b460b0956490b960b054a7439543a043904343514051))).map Grid.toRows)
private def box22839_15_gram81_run0 : Option (Grid 12) := box22839_15_gram81_run0Rows.map Grid.ofRows
private theorem box22839_15_gram81_run0_eq : (box22839_15_gram80_left.bind (run row22839Orientation.signs 15 0xb960b460a587b054b460b0956490b960b054a7439543a043904343514051)) = box22839_15_gram81_run0 := by decide +kernel

private theorem box22839_15_gram81_run : box22839_15_gram80_left.bind (run row22839Orientation.signs 15 0xb960b460a587b054b460b0956490b960b054a7439543a043904343514051) = box22839_15_gram81_run0 :=
  box22839_15_gram81_run0_eq

private def box22839_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram81_run0 0 0 0 5 (206164987581367) false).map Grid.toRows)
private def box22839_15_gram81_left : Option (Grid 12) := box22839_15_gram81_leftRows.map Grid.ofRows
private theorem box22839_15_gram81_left_eq : splitChild? row22839Orientation.signs box22839_15_gram81_run0 0 0 0 5 (206164987581367) false = box22839_15_gram81_left := by decide +kernel

private def box22839_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram81_run0 0 0 0 5 (206164987581367) true).map Grid.toRows)
private def box22839_15_gram81_right : Option (Grid 12) := box22839_15_gram81_rightRows.map Grid.ofRows
private theorem box22839_15_gram81_right_eq : splitChild? row22839Orientation.signs box22839_15_gram81_run0 0 0 0 5 (206164987581367) true = box22839_15_gram81_right := by decide +kernel

private def box22839_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram81_left.bind (run row22839Orientation.signs 32 0x85438541843084ba8574b85480538541b4a0b46084baa098b895b8a4a9748574b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b960b460843084bab895b0959785a784b0549853805385328271b960b460843084bab895b09597547154b0549853805385327532827173216490b960b46095403210b0957154b054a0549543904360527532735143514051853132502150954065405310))).map Grid.toRows)
private def box22839_15_gram82_run0 : Option (Grid 12) := box22839_15_gram82_run0Rows.map Grid.ofRows
private theorem box22839_15_gram82_run0_eq : (box22839_15_gram81_left.bind (run row22839Orientation.signs 32 0x85438541843084ba8574b85480538541b4a0b46084baa098b895b8a4a9748574b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b960b460843084bab895b0959785a784b0549853805385328271b960b460843084bab895b09597547154b0549853805385327532827173216490b960b46095403210b0957154b054a0549543904360527532735143514051853132502150954065405310)) = box22839_15_gram82_run0 := by decide +kernel

private def box22839_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram82_run0.bind (run row22839Orientation.signs 32 0x85438541843084ba8574b85480538541b4a0b46084baa098b895b8a4a9748574b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b960b460843084bab895b0959785a784b0549853805385328271b960b460843084bab895))).map Grid.toRows)
private def box22839_15_gram82_run32 : Option (Grid 12) := box22839_15_gram82_run32Rows.map Grid.ofRows
private theorem box22839_15_gram82_run32_eq : (box22839_15_gram82_run0.bind (run row22839Orientation.signs 32 0x85438541843084ba8574b85480538541b4a0b46084baa098b895b8a4a9748574b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b960b460843084bab895b0959785a784b0549853805385328271b960b460843084bab895)) = box22839_15_gram82_run32 := by decide +kernel

private def box22839_15_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram82_run32.bind (run row22839Orientation.signs 30 0x85438541843084ba8574b85480538541b4a0b46084baa098b895b8a4a9748574b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084ba))).map Grid.toRows)
private def box22839_15_gram82_run64 : Option (Grid 12) := box22839_15_gram82_run64Rows.map Grid.ofRows
private theorem box22839_15_gram82_run64_eq : (box22839_15_gram82_run32.bind (run row22839Orientation.signs 30 0x85438541843084ba8574b85480538541b4a0b46084baa098b895b8a4a9748574b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084ba)) = box22839_15_gram82_run64 := by decide +kernel

private theorem box22839_15_gram82_run : box22839_15_gram81_left.bind (run row22839Orientation.signs 94 0x85438541843084ba8574b85480538541b4a0b46084baa098b895b8a4a9748574b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b960b460843084bab895b0959785a784b0549853805385328271b960b460843084bab895b09597547154b0549853805385327532827173216490b960b46095403210b0957154b054a0549543904360527532735143514051853132502150954065405310) = box22839_15_gram82_run64 :=
  run_from_eq row22839Orientation.signs 32 62 0x85438541843084ba8574b85480538541b4a0b46084baa098b895b8a4a9748574b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b960b460843084bab895b0959785a784b0549853805385328271b960b460843084bab895b09597547154b0549853805385327532827173216490b960b46095403210b0957154b054a0549543904360527532735143514051853132502150954065405310 box22839_15_gram82_run0_eq (run_from_eq row22839Orientation.signs 32 30 0x85438541843084ba8574b85480538541b4a0b46084baa098b895b8a4a9748574b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b960b460843084bab895b0959785a784b0549853805385328271b960b460843084bab895 box22839_15_gram82_run32_eq (box22839_15_gram82_run64_eq))

def box22839_15_gram82 : Tree 12 := .close 94 0x85438541843084ba8574b85480538541b4a0b46084baa098b895b8a4a9748574b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b4a0b960b46084baa098b895a784a974b054b960b460843084bab895b0959785a784b0549853805385328271b960b460843084bab895b09597547154b0549853805385327532827173216490b960b46095403210b0957154b054a0549543904360527532735143514051853132502150954065405310
private theorem box22839_15_gram82_checked : box22839_15_gram82.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram82_run (by decide +kernel)

private def box22839_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram81_right.bind (run row22839Orientation.signs 32 0x825385438243854184bab854b4a0b46084baa098b895b8a4a974b054b4a0b960b460a098a784a974b054b4a0b46084baa098b895b095a784a974b054b4a0b960b46084bab895b0959785a784b054b4a0b960b460843084baa098b895b095b05498539753425380538532753282716490b960b4603210b4957154b054a054954390434351405121505310))).map Grid.toRows)
private def box22839_15_gram83_run0 : Option (Grid 12) := box22839_15_gram83_run0Rows.map Grid.ofRows
private theorem box22839_15_gram83_run0_eq : (box22839_15_gram81_right.bind (run row22839Orientation.signs 32 0x825385438243854184bab854b4a0b46084baa098b895b8a4a974b054b4a0b960b460a098a784a974b054b4a0b46084baa098b895b095a784a974b054b4a0b960b46084bab895b0959785a784b054b4a0b960b460843084baa098b895b095b05498539753425380538532753282716490b960b4603210b4957154b054a054954390434351405121505310)) = box22839_15_gram83_run0 := by decide +kernel

private def box22839_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram83_run0.bind (run row22839Orientation.signs 32 0x825385438243854184bab854b4a0b46084baa098b895b8a4a974b054b4a0b960b460a098a784a974b054b4a0b46084baa098b895b095a784a974b054b4a0b960b46084bab895b0959785))).map Grid.toRows)
private def box22839_15_gram83_run32 : Option (Grid 12) := box22839_15_gram83_run32Rows.map Grid.ofRows
private theorem box22839_15_gram83_run32_eq : (box22839_15_gram83_run0.bind (run row22839Orientation.signs 32 0x825385438243854184bab854b4a0b46084baa098b895b8a4a974b054b4a0b960b460a098a784a974b054b4a0b46084baa098b895b095a784a974b054b4a0b960b46084bab895b0959785)) = box22839_15_gram83_run32 := by decide +kernel

private def box22839_15_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram83_run32.bind (run row22839Orientation.signs 5 0x825385438243854184ba))).map Grid.toRows)
private def box22839_15_gram83_run64 : Option (Grid 12) := box22839_15_gram83_run64Rows.map Grid.ofRows
private theorem box22839_15_gram83_run64_eq : (box22839_15_gram83_run32.bind (run row22839Orientation.signs 5 0x825385438243854184ba)) = box22839_15_gram83_run64 := by decide +kernel

private theorem box22839_15_gram83_run : box22839_15_gram81_right.bind (run row22839Orientation.signs 69 0x825385438243854184bab854b4a0b46084baa098b895b8a4a974b054b4a0b960b460a098a784a974b054b4a0b46084baa098b895b095a784a974b054b4a0b960b46084bab895b0959785a784b054b4a0b960b460843084baa098b895b095b05498539753425380538532753282716490b960b4603210b4957154b054a054954390434351405121505310) = box22839_15_gram83_run64 :=
  run_from_eq row22839Orientation.signs 32 37 0x825385438243854184bab854b4a0b46084baa098b895b8a4a974b054b4a0b960b460a098a784a974b054b4a0b46084baa098b895b095a784a974b054b4a0b960b46084bab895b0959785a784b054b4a0b960b460843084baa098b895b095b05498539753425380538532753282716490b960b4603210b4957154b054a054954390434351405121505310 box22839_15_gram83_run0_eq (run_from_eq row22839Orientation.signs 32 5 0x825385438243854184bab854b4a0b46084baa098b895b8a4a974b054b4a0b960b460a098a784a974b054b4a0b46084baa098b895b095a784a974b054b4a0b960b46084bab895b0959785 box22839_15_gram83_run32_eq (box22839_15_gram83_run64_eq))

def box22839_15_gram83 : Tree 12 := .close 69 0x825385438243854184bab854b4a0b46084baa098b895b8a4a974b054b4a0b960b460a098a784a974b054b4a0b46084baa098b895b095a784a974b054b4a0b960b46084bab895b0959785a784b054b4a0b960b460843084baa098b895b095b05498539753425380538532753282716490b960b4603210b4957154b054a054954390434351405121505310
private theorem box22839_15_gram83_checked : box22839_15_gram83.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram83_run (by decide +kernel)

def box22839_15_gram81 : Tree 12 := .split 15 0xb960b460a587b054b460b0956490b960b054a7439543a043904343514051 0 5 (206164987581367) box22839_15_gram82 box22839_15_gram83
private theorem box22839_15_gram81_checked : box22839_15_gram81.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram81_run box22839_15_gram81_left_eq box22839_15_gram81_right_eq box22839_15_gram82_checked box22839_15_gram83_checked

private def box22839_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram80_right.bind (run row22839Orientation.signs 28 0xa587a78484bab895b960b460b054b460b095b054b960b460b095b054b960b460b05498536490b4607154b0549543a0439043435140519541))).map Grid.toRows)
private def box22839_15_gram84_run0 : Option (Grid 12) := box22839_15_gram84_run0Rows.map Grid.ofRows
private theorem box22839_15_gram84_run0_eq : (box22839_15_gram80_right.bind (run row22839Orientation.signs 28 0xa587a78484bab895b960b460b054b460b095b054b960b460b095b054b960b460b05498536490b4607154b0549543a0439043435140519541)) = box22839_15_gram84_run0 := by decide +kernel

private theorem box22839_15_gram84_run : box22839_15_gram80_right.bind (run row22839Orientation.signs 28 0xa587a78484bab895b960b460b054b460b095b054b960b460b095b054b960b460b05498536490b4607154b0549543a0439043435140519541) = box22839_15_gram84_run0 :=
  box22839_15_gram84_run0_eq

private def box22839_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram84_run0 0 0 0 5 (206164987581367) false).map Grid.toRows)
private def box22839_15_gram84_left : Option (Grid 12) := box22839_15_gram84_leftRows.map Grid.ofRows
private theorem box22839_15_gram84_left_eq : splitChild? row22839Orientation.signs box22839_15_gram84_run0 0 0 0 5 (206164987581367) false = box22839_15_gram84_left := by decide +kernel

private def box22839_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram84_run0 0 0 0 5 (206164987581367) true).map Grid.toRows)
private def box22839_15_gram84_right : Option (Grid 12) := box22839_15_gram84_rightRows.map Grid.ofRows
private theorem box22839_15_gram84_right_eq : splitChild? row22839Orientation.signs box22839_15_gram84_run0 0 0 0 5 (206164987581367) true = box22839_15_gram84_right := by decide +kernel

private def box22839_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram84_left.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a4a584b85484538541b4a0b960b46084baa098a9748574b854b054b4a06490b46084baa098b895a784a974b0546042b4a06490b960b460843084baa098b895a784a974b0546042b4a06490b960b46084baa098b8959785a7849754b054985342538053604285327532b4a06490b960b460425095408430321084baa098b895b095b054a0549853425380539543904360528532827143514051853132502150954065405310))).map Grid.toRows)
private def box22839_15_gram85_run0 : Option (Grid 12) := box22839_15_gram85_run0Rows.map Grid.ofRows
private theorem box22839_15_gram85_run0_eq : (box22839_15_gram84_left.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a4a584b85484538541b4a0b960b46084baa098a9748574b854b054b4a06490b46084baa098b895a784a974b0546042b4a06490b960b460843084baa098b895a784a974b0546042b4a06490b960b46084baa098b8959785a7849754b054985342538053604285327532b4a06490b960b460425095408430321084baa098b895b095b054a0549853425380539543904360528532827143514051853132502150954065405310)) = box22839_15_gram85_run0 := by decide +kernel

private def box22839_15_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram85_run0.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a4a584b85484538541b4a0b960b46084baa098a9748574b854b054b4a06490b46084baa098b895a784a974b0546042b4a06490b960b460843084baa098b895a784a974b0546042b4a06490b960b46084baa098b8959785a7849754b0549853425380536042))).map Grid.toRows)
private def box22839_15_gram85_run32 : Option (Grid 12) := box22839_15_gram85_run32Rows.map Grid.ofRows
private theorem box22839_15_gram85_run32_eq : (box22839_15_gram85_run0.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a4a584b85484538541b4a0b960b46084baa098a9748574b854b054b4a06490b46084baa098b895a784a974b0546042b4a06490b960b460843084baa098b895a784a974b0546042b4a06490b960b46084baa098b8959785a7849754b0549853425380536042)) = box22839_15_gram85_run32 := by decide +kernel

private def box22839_15_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram85_run32.bind (run row22839Orientation.signs 23 0x854185ba84baa5b9b8a4a584b85484538541b4a0b960b46084baa098a9748574b854b054b4a06490b46084baa098))).map Grid.toRows)
private def box22839_15_gram85_run64 : Option (Grid 12) := box22839_15_gram85_run64Rows.map Grid.ofRows
private theorem box22839_15_gram85_run64_eq : (box22839_15_gram85_run32.bind (run row22839Orientation.signs 23 0x854185ba84baa5b9b8a4a584b85484538541b4a0b960b46084baa098a9748574b854b054b4a06490b46084baa098)) = box22839_15_gram85_run64 := by decide +kernel

private theorem box22839_15_gram85_run : box22839_15_gram84_left.bind (run row22839Orientation.signs 87 0x854185ba84baa5b9b8a4a584b85484538541b4a0b960b46084baa098a9748574b854b054b4a06490b46084baa098b895a784a974b0546042b4a06490b960b460843084baa098b895a784a974b0546042b4a06490b960b46084baa098b8959785a7849754b054985342538053604285327532b4a06490b960b460425095408430321084baa098b895b095b054a0549853425380539543904360528532827143514051853132502150954065405310) = box22839_15_gram85_run64 :=
  run_from_eq row22839Orientation.signs 32 55 0x854185ba84baa5b9b8a4a584b85484538541b4a0b960b46084baa098a9748574b854b054b4a06490b46084baa098b895a784a974b0546042b4a06490b960b460843084baa098b895a784a974b0546042b4a06490b960b46084baa098b8959785a7849754b054985342538053604285327532b4a06490b960b460425095408430321084baa098b895b095b054a0549853425380539543904360528532827143514051853132502150954065405310 box22839_15_gram85_run0_eq (run_from_eq row22839Orientation.signs 32 23 0x854185ba84baa5b9b8a4a584b85484538541b4a0b960b46084baa098a9748574b854b054b4a06490b46084baa098b895a784a974b0546042b4a06490b960b460843084baa098b895a784a974b0546042b4a06490b960b46084baa098b8959785a7849754b0549853425380536042 box22839_15_gram85_run32_eq (box22839_15_gram85_run64_eq))

def box22839_15_gram85 : Tree 12 := .close 87 0x854185ba84baa5b9b8a4a584b85484538541b4a0b960b46084baa098a9748574b854b054b4a06490b46084baa098b895a784a974b0546042b4a06490b960b460843084baa098b895a784a974b0546042b4a06490b960b46084baa098b8959785a7849754b054985342538053604285327532b4a06490b960b460425095408430321084baa098b895b095b054a0549853425380539543904360528532827143514051853132502150954065405310
private theorem box22839_15_gram85_checked : box22839_15_gram85.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram85_run (by decide +kernel)

private def box22839_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram84_right.bind (run row22839Orientation.signs 32 0x804384bab8a4b8548541b4a0b460843084baa098b895b0549853b4a06490b960b460b05460428532b4a06490b4603210a098b095b054a054985342538053954390438532827143514051325021505310))).map Grid.toRows)
private def box22839_15_gram86_run0 : Option (Grid 12) := box22839_15_gram86_run0Rows.map Grid.ofRows
private theorem box22839_15_gram86_run0_eq : (box22839_15_gram84_right.bind (run row22839Orientation.signs 32 0x804384bab8a4b8548541b4a0b460843084baa098b895b0549853b4a06490b960b460b05460428532b4a06490b4603210a098b095b054a054985342538053954390438532827143514051325021505310)) = box22839_15_gram86_run0 := by decide +kernel

private def box22839_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram86_run0.bind (run row22839Orientation.signs 8 0x804384bab8a4b8548541b4a0b4608430))).map Grid.toRows)
private def box22839_15_gram86_run32 : Option (Grid 12) := box22839_15_gram86_run32Rows.map Grid.ofRows
private theorem box22839_15_gram86_run32_eq : (box22839_15_gram86_run0.bind (run row22839Orientation.signs 8 0x804384bab8a4b8548541b4a0b4608430)) = box22839_15_gram86_run32 := by decide +kernel

private theorem box22839_15_gram86_run : box22839_15_gram84_right.bind (run row22839Orientation.signs 40 0x804384bab8a4b8548541b4a0b460843084baa098b895b0549853b4a06490b960b460b05460428532b4a06490b4603210a098b095b054a054985342538053954390438532827143514051325021505310) = box22839_15_gram86_run32 :=
  run_from_eq row22839Orientation.signs 32 8 0x804384bab8a4b8548541b4a0b460843084baa098b895b0549853b4a06490b960b460b05460428532b4a06490b4603210a098b095b054a054985342538053954390438532827143514051325021505310 box22839_15_gram86_run0_eq (box22839_15_gram86_run32_eq)

def box22839_15_gram86 : Tree 12 := .close 40 0x804384bab8a4b8548541b4a0b460843084baa098b895b0549853b4a06490b960b460b05460428532b4a06490b4603210a098b095b054a054985342538053954390438532827143514051325021505310
private theorem box22839_15_gram86_checked : box22839_15_gram86.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram86_run (by decide +kernel)

def box22839_15_gram84 : Tree 12 := .split 28 0xa587a78484bab895b960b460b054b460b095b054b960b460b095b054b960b460b05498536490b4607154b0549543a0439043435140519541 0 5 (206164987581367) box22839_15_gram85 box22839_15_gram86
private theorem box22839_15_gram84_checked : box22839_15_gram84.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram84_run box22839_15_gram84_left_eq box22839_15_gram84_right_eq box22839_15_gram85_checked box22839_15_gram86_checked

def box22839_15_gram80 : Tree 12 := .split 13 0xb9a6b043753280323210b495b354954391438271435121505310 4 5 (123402506069931) box22839_15_gram81 box22839_15_gram84
private theorem box22839_15_gram80_checked : box22839_15_gram80.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram80_run box22839_15_gram80_left_eq box22839_15_gram80_right_eq box22839_15_gram81_checked box22839_15_gram84_checked

def box22839_15_gram72 : Tree 12 := .split 3 0xb49595404051 0 5 (202631117513296) box22839_15_gram73 box22839_15_gram80
theorem box22839_15_gram72_checked : box22839_15_gram72.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram72_run box22839_15_gram72_left_eq box22839_15_gram72_right_eq box22839_15_gram73_checked box22839_15_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
